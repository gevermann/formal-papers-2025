module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius Herb, Felix Fritzen, "Accelerating
   Conjugate Gradient Solvers for Homogenization Problems with Unitary Neural Operators",
   arXiv:2508.02681, https://arxiv.org/abs/2508.02681v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Papers.arxiv_2508_02681.UnitaryPreconditioner

/-!
# Fast Second-Order Training Foundations for Unitary Neural Operator Preconditioners

Formalization of discrete preconditioner training objectives, naive gradient descent, unitary
Plancherel loss reduction, condensed linear-complexity loss, and exact first-order gradients and
second-order Hessians for $c = 1, 2$ nodal degrees of freedom from Sections 4.1, 4.3, and 4.4 of
Julius Herb and Felix Fritzen, *Accelerating Conjugate Gradient Solvers for Homogenization Problems
with Unitary Neural Operators* (`arXiv:2508.02681v2`, 2026-02-04), under standard Lean axioms.
Three-component ($c = 3$) condensed derivatives (Appendix B.2), chain rules, compression ratios,
and Algorithm 4 Newton–Raphson updates live in `Papers.arxiv_2508_02681.NewtonTraining`.

## Main declarations

* **Training data, empirical loss, and naive gradient descent**: `IsDiscreteTrainingData`,
  `precondTrainLoss`, `mseSampleLoss`, `unoTrainLoss`, `naiveGDStep`, `naiveGDRun`.
* **Unitary Plancherel loss reduction**: `mseSampleLoss_unoPrecond_eq`,
  `mseSampleLoss_unoPrecond_re`, `mseSampleLoss_unoPrecondComplex_eq`,
  `mseSampleLoss_unoPrecondReal_eq`, `unoTrainLoss_eq_complex_avg_of_map_eq`,
  `unoSparseMatrix_complex_mulVec`.
* **Condensed features, loss, gradient, and Hessian ($c = 1, 2$)**:
  `condensedAlpha1`, `condensedBeta1`, `condensedDelta`, `condensedLoss1`, `condensedGrad1`,
  `condensedHess1`, `unoTrainLoss_c1_eq_condensedLoss1`, `unoTrainLoss_of_map_eq_condensedLoss1`,
  `unoTrainLoss_dft2D_eq_condensedLoss1`, `hasFDerivAt_condensedLoss1`,
  `hasFDerivAt_condensedGrad1`, `condensedAlpha2`, `condensedBeta2`, `condensedLoss2`,
  `condensedGrad2`, `condensedHess2`, `isSymm_condensedHess2`, `unoTrainLoss_c2_eq_condensedLoss2`,
  `unoTrainLoss_of_map_eq_condensedLoss2`, `unoTrainLoss_dft2D_eq_condensedLoss2`,
  `hasFDerivAt_condensedLoss2`, `hasFDerivAt_condensedGrad2`.

## Source correspondence

* `main.tex` (`arXiv:2508.02681v2`, 2026-02-04):
  * Section 4.1: `IsDiscreteTrainingData`, `precondTrainLoss`.
  * Section 4.3: `mseSampleLoss`, `unoTrainLoss`, `naiveGDStep`,
    `naiveGDRun`.
  * Section 4.4: `mseSampleLoss_unoPrecond_eq` through `hasFDerivAt_condensedGrad2`.
-/

public section

namespace Papers.arxiv_2508_02681

open scoped BigOperators InnerProductSpace Matrix

/-! ### Section 4.1 & 4.3: Training Data, Empirical Loss, and Naive Gradient Descent -/

section TrainingObjectiveAndNaiveGD

/-- Discrete training pairs $(r_j, s_j)_{j=1}^{N_s}$ satisfy $A_j s_j = r_j$. -/
def IsDiscreteTrainingData {N_s : ℕ} {I : Type*} [Fintype I]
    (A : Fin N_s → Matrix I I ℝ) (r s : Fin N_s → I → ℝ) : Prop :=
  ∀ j : Fin N_s, A j *ᵥ s j = r j

theorem isDiscreteTrainingData_def {N_s : ℕ} {I : Type*} [Fintype I]
    (A : Fin N_s → Matrix I I ℝ) (r s : Fin N_s → I → ℝ) :
    IsDiscreteTrainingData A r s = ∀ j : Fin N_s, A j *ᵥ s j = r j := by rfl

@[simp, grind =] theorem isDiscreteTrainingData_iff {N_s : ℕ} {I : Type*} [Fintype I]
    (A : Fin N_s → Matrix I I ℝ) (r s : Fin N_s → I → ℝ) :
    IsDiscreteTrainingData A r s ↔ ∀ j : Fin N_s, A j *ᵥ s j = r j := Iff.rfl

/-- Empirical preconditioner training loss $\mathcal{L} = \frac{1}{N_s} \sum_{j=1}^{N_s}
\ell(P(r_j), s_j)$. -/
noncomputable def precondTrainLoss {N_s : ℕ} {V : Type*} (lossFn : V → V → ℝ) (P : V → V)
    (r s : Fin N_s → V) : ℝ :=
  (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, lossFn (P (r j)) (s j)

@[simp, grind =] theorem precondTrainLoss_apply {N_s : ℕ} {V : Type*} (lossFn : V → V → ℝ)
    (P : V → V) (r s : Fin N_s → V) :
    precondTrainLoss lossFn P r s = (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, lossFn (P (r j)) (s j) := by rfl

/-- `precondTrainLoss` over zero samples vanishes. -/
theorem precondTrainLoss_zero {V : Type*} (lossFn : V → V → ℝ) (P : V → V)
    (r s : Fin 0 → V) : precondTrainLoss lossFn P r s = 0 := by simp

/-- `precondTrainLoss` is nonnegative whenever every sample loss is nonnegative. -/
theorem precondTrainLoss_nonneg {N_s : ℕ} {V : Type*} {lossFn : V → V → ℝ} {P : V → V}
    {r s : Fin N_s → V} (h : ∀ j : Fin N_s, 0 ≤ lossFn (P (r j)) (s j)) :
    0 ≤ precondTrainLoss lossFn P r s :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N_s)) (Finset.sum_nonneg fun j _ ↦ h j)

/-- `precondTrainLoss` vanishes when $P(r_j) = s_j$ and $\ell(s_j, s_j) = 0$ for all $j$. -/
theorem precondTrainLoss_eq_zero_of_exact_inv {N_s : ℕ} {V : Type*} {lossFn : V → V → ℝ}
    {P : V → V} {r s : Fin N_s → V} (hinv : ∀ j : Fin N_s, P (r j) = s j)
    (hzero : ∀ j : Fin N_s, lossFn (s j) (s j) = 0) :
    precondTrainLoss lossFn P r s = 0 := by simp [hinv, hzero]

/-- Sample-wise squared Euclidean loss $\ell_j = \|p - s\|_2^2$. -/
noncomputable def mseSampleLoss {I : Type*} [Fintype I] (p s : I → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (p - s)‖ ^ 2

theorem mseSampleLoss_def {I : Type*} [Fintype I] (p s : I → ℝ) :
    mseSampleLoss p s = ‖WithLp.toLp 2 (p - s)‖ ^ 2 := by rfl

/-- Coordinate-sum expansion $\ell_j = \sum_i (p_i - s_i)^2$ of `mseSampleLoss`. -/
theorem mseSampleLoss_eq_sum {I : Type*} [Fintype I] (p s : I → ℝ) :
    mseSampleLoss p s = ∑ i : I, (p i - s i) ^ 2 := by
  rw [mseSampleLoss_def, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

@[simp] theorem mseSampleLoss_self {I : Type*} [Fintype I] (s : I → ℝ) :
    mseSampleLoss s s = 0 := by simp [mseSampleLoss_def]

/-- `mseSampleLoss` is always nonnegative. -/
theorem mseSampleLoss_nonneg {I : Type*} [Fintype I] (p s : I → ℝ) :
    0 ≤ mseSampleLoss p s := by rw [mseSampleLoss_def]; positivity

/-- `mseSampleLoss p s = 0` if and only if `p = s`. -/
theorem mseSampleLoss_eq_zero_iff {I : Type*} [Fintype I] (p s : I → ℝ) :
    mseSampleLoss p s = 0 ↔ p = s := by
  rw [mseSampleLoss_def, sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun h ↦ sub_eq_zero.mp (congrArg WithLp.ofLp h), fun h ↦ ?_⟩; subst h; simp

/-- Discrete UNO MSE training loss $\mathcal{L} = \frac{1}{N_s} \sum_{j=1}^{N_s}
\|P r_j - s_j\|_2^2$. -/
noncomputable def unoTrainLoss {N_s : ℕ} {I : Type*} [Fintype I]
    (P : Matrix I I ℝ) (r s : Fin N_s → I → ℝ) : ℝ :=
  precondTrainLoss mseSampleLoss (fun x ↦ P *ᵥ x) r s

theorem unoTrainLoss_def {N_s : ℕ} {I : Type*} [Fintype I]
    (P : Matrix I I ℝ) (r s : Fin N_s → I → ℝ) :
    unoTrainLoss P r s = (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, mseSampleLoss (P *ᵥ r j) (s j) := by rfl

/-- `unoTrainLoss` is always nonnegative. -/
theorem unoTrainLoss_nonneg {N_s : ℕ} {I : Type*} [Fintype I]
    (P : Matrix I I ℝ) (r s : Fin N_s → I → ℝ) : 0 ≤ unoTrainLoss P r s :=
  precondTrainLoss_nonneg fun j ↦ mseSampleLoss_nonneg _ (s j)

/-- Single naive gradient descent update $\theta \gets \theta - \eta \nabla_\theta \mathcal{L}$. -/
def naiveGDStep {W : Type*} [Sub W] [SMul ℝ W] (grad : W → W) (η : ℝ) (θ : W) : W :=
  θ - η • grad θ

@[simp, grind =] theorem naiveGDStep_apply {W : Type*} [Sub W] [SMul ℝ W]
    (grad : W → W) (η : ℝ) (θ : W) : naiveGDStep grad η θ = θ - η • grad θ := by rfl

/-- Multi-epoch naive gradient descent trajectory (`nEpochs` iterations of `naiveGDStep`). -/
def naiveGDRun {W : Type*} [Sub W] [SMul ℝ W]
    (grad : W → W) (η : ℝ) (nEpochs : ℕ) (θ₀ : W) : W :=
  Nat.iterate (naiveGDStep grad η) nEpochs θ₀

@[simp] theorem naiveGDRun_zero {W : Type*} [Sub W] [SMul ℝ W]
    (grad : W → W) (η : ℝ) (θ₀ : W) : naiveGDRun grad η 0 θ₀ = θ₀ := by rfl

@[simp] theorem naiveGDRun_succ {W : Type*} [Sub W] [SMul ℝ W]
    (grad : W → W) (η : ℝ) (nEpochs : ℕ) (θ₀ : W) :
    naiveGDRun grad η (nEpochs + 1) θ₀ = naiveGDStep grad η (naiveGDRun grad η nEpochs θ₀) :=
  Function.iterate_succ_apply' (naiveGDStep grad η) nEpochs θ₀

end TrainingObjectiveAndNaiveGD

/-! ### Section 4.4: Unitary Plancherel Loss Reduction -/

section UnitaryPlancherelLoss

private lemma norm_toLp_complex_sq {m : Type*} [Fintype m] (z : m → ℂ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = (star z ⬝ᵥ z).re := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Pi.star_apply, RCLike.star_def, dotProduct, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, Complex.normSq_apply,
    Complex.sq_norm]

private lemma star_dotProduct_comm {m : Type*} [Fintype m] (u v : m → ℂ) :
    star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, mul_comm]

private lemma star_dotProduct_self_eq_re {m : Type*} [Fintype m] (z : m → ℂ) :
    star z ⬝ᵥ z = ((star z ⬝ᵥ z).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun _ _ ↦ by ring

private lemma norm_toLp_conjTranspose_unitary_mulVec_sq {m : Type*} [Fintype m] [DecidableEq m]
    {T : Matrix m m ℂ} (hT : T ∈ Matrix.unitaryGroup m ℂ) (z : m → ℂ) :
    ‖WithLp.toLp 2 (Tᴴ *ᵥ z)‖ ^ 2 = ‖WithLp.toLp 2 z‖ ^ 2 := by
  have hTT : T * Tᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hT
  rw [norm_toLp_complex_sq, norm_toLp_complex_sq, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hTT,
    Matrix.one_mulVec]

private lemma norm_toLp_ofReal_eq {m : Type*} [Fintype m] (x : m → ℝ) :
    ‖WithLp.toLp 2 (fun p ↦ (x p : ℂ))‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp [Complex.norm_real]

private lemma isHermitian_ofReal_map {m : Type*} {Q : Matrix m m ℝ} (hQ : Q.IsSymm) :
    (Q.map Complex.ofReal).IsHermitian := by
  ext p q; simp [hQ.apply q p]

/-- Plancherel loss reduction in complex transformed coordinates: for unitary $T$ and real
symmetric $Q$, $\|T^{\mathrm{H}} Q T r - s\|_2^2$ reduces to a quadratic form in $\hat{r} = T r$
and $\hat{s} = T s$. -/
theorem mseSampleLoss_unoPrecond_eq {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin c × I) (Fin c × I) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin c × I) ℂ)
    {Q : Matrix (Fin c × I) (Fin c × I) ℝ} (hQ : Q.IsSymm) (r s : Fin c × I → ℝ) :
    let rℂ : Fin c × I → ℂ := fun p ↦ (r p : ℂ)
    let sℂ : Fin c × I → ℂ := fun p ↦ (s p : ℂ)
    let rHat : Fin c × I → ℂ := T *ᵥ rℂ
    let sHat : Fin c × I → ℂ := T *ᵥ sℂ
    let Qℂ : Matrix (Fin c × I) (Fin c × I) ℂ := Q.map Complex.ofReal
    ‖WithLp.toLp 2 ((Tᴴ * Qℂ * T) *ᵥ rℂ - sℂ)‖ ^ 2 =
      ((star rHat ⬝ᵥ (Qℂ *ᵥ (Qℂ *ᵥ rHat))) -
        2 * ((star rHat ⬝ᵥ (Qℂ *ᵥ sHat)).re : ℂ) + (‖WithLp.toLp 2 s‖ ^ 2 : ℂ)).re := by
  intro rℂ sℂ rHat sHat Qℂ
  have hTT' : Tᴴ * T = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hT
  have hQH : Qℂᴴ = Qℂ := isHermitian_ofReal_map hQ
  have hvec : (Tᴴ * Qℂ * T) *ᵥ rℂ - sℂ = Tᴴ *ᵥ (Qℂ *ᵥ rHat - sHat) := by
    rw [Matrix.mulVec_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change Tᴴ *ᵥ (Qℂ *ᵥ rHat) - sℂ = _; congr 1
    rw [show sHat = T *ᵥ sℂ from rfl, Matrix.mulVec_mulVec, hTT', Matrix.one_mulVec]
  rw [hvec, norm_toLp_conjTranspose_unitary_mulVec_sq hT, norm_toLp_complex_sq]
  have ht1 : star (Qℂ *ᵥ rHat) ⬝ᵥ (Qℂ *ᵥ rHat) = star rHat ⬝ᵥ (Qℂ *ᵥ (Qℂ *ᵥ rHat)) := by
    rw [Matrix.star_mulVec, hQH, ← Matrix.dotProduct_mulVec]
  have ht2 : star (Qℂ *ᵥ rHat) ⬝ᵥ sHat = star rHat ⬝ᵥ (Qℂ *ᵥ sHat) := by
    rw [Matrix.star_mulVec, hQH, ← Matrix.dotProduct_mulVec]
  have ht3 : star sHat ⬝ᵥ (Qℂ *ᵥ rHat) = star (star rHat ⬝ᵥ (Qℂ *ᵥ sHat)) := by
    rw [star_dotProduct_comm, ht2]
  have ht4 : star sHat ⬝ᵥ sHat = (‖WithLp.toLp 2 s‖ ^ 2 : ℂ) := by
    rw [star_dotProduct_self_eq_re, ← norm_toLp_complex_sq]
    have h1 : sℂ = Tᴴ *ᵥ sHat := by
      rw [show sHat = T *ᵥ sℂ from rfl, Matrix.mulVec_mulVec, hTT', Matrix.one_mulVec]
    have hsq : ‖WithLp.toLp 2 sHat‖ ^ 2 = ‖WithLp.toLp 2 s‖ ^ 2 := by
      rw [← norm_toLp_ofReal_eq s, show (fun p ↦ (s p : ℂ)) = sℂ from rfl, h1,
        norm_toLp_conjTranspose_unitary_mulVec_sq hT]
    exact_mod_cast hsq
  have hexp : star (Qℂ *ᵥ rHat - sHat) ⬝ᵥ (Qℂ *ᵥ rHat - sHat) =
      star (Qℂ *ᵥ rHat) ⬝ᵥ (Qℂ *ᵥ rHat) - star (Qℂ *ᵥ rHat) ⬝ᵥ sHat -
        star sHat ⬝ᵥ (Qℂ *ᵥ rHat) + star sHat ⬝ᵥ sHat := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
  rw [hexp, ht1, ht2, ht3, ht4]; congr 1
  have hconj := Complex.add_conj (star rHat ⬝ᵥ (Qℂ *ᵥ sHat))
  push_cast at hconj; rw [RCLike.star_def]; linear_combination -hconj

/-- Real-valued Plancherel loss identity for any symmetric matrix $Q$ and unitary $T$. -/
theorem mseSampleLoss_unoPrecond_re {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin c × I) (Fin c × I) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin c × I) ℂ)
    {Q : Matrix (Fin c × I) (Fin c × I) ℝ} (hQ : Q.IsSymm) (r s : Fin c × I → ℝ) :
    let rHat : Fin c × I → ℂ := T *ᵥ (fun p ↦ (r p : ℂ))
    let sHat : Fin c × I → ℂ := T *ᵥ (fun p ↦ (s p : ℂ))
    let Qℂ : Matrix (Fin c × I) (Fin c × I) ℂ := Q.map Complex.ofReal
    ‖WithLp.toLp 2 ((Tᴴ * Qℂ * T) *ᵥ (fun p ↦ (r p : ℂ)) - fun p ↦ (s p : ℂ))‖ ^ 2 =
      (star rHat ⬝ᵥ (Qℂ *ᵥ (Qℂ *ᵥ rHat))).re -
        2 * (star rHat ⬝ᵥ (Qℂ *ᵥ sHat)).re + ‖WithLp.toLp 2 s‖ ^ 2 := by
  intro rHat sHat Qℂ
  rw [mseSampleLoss_unoPrecond_eq hT hQ r s]
  simp [rHat, sHat, Qℂ, ← Complex.ofReal_pow]

/-- Real-extracted Plancherel loss identity for `unoPrecondComplex T Φ`. -/
theorem mseSampleLoss_unoPrecondComplex_eq {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin c × I) (Fin c × I) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin c × I) ℂ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hΦ : ∀ i : I, (Φ i).IsSymm) (r s : Fin c × I → ℝ) :
    let rHat : Fin c × I → ℂ := T *ᵥ (fun p ↦ (r p : ℂ))
    let sHat : Fin c × I → ℂ := T *ᵥ (fun p ↦ (s p : ℂ))
    let Qℂ : Matrix (Fin c × I) (Fin c × I) ℂ := (unoSparseMatrix Φ).map Complex.ofReal
    ‖WithLp.toLp 2 (unoPrecondComplex T Φ *ᵥ (fun p ↦ (r p : ℂ)) - fun p ↦ (s p : ℂ))‖ ^ 2 =
      (star rHat ⬝ᵥ (Qℂ *ᵥ (Qℂ *ᵥ rHat))).re -
        2 * (star rHat ⬝ᵥ (Qℂ *ᵥ sHat)).re + ‖WithLp.toLp 2 s‖ ^ 2 := by
  intro rHat sHat Qℂ
  rw [unoPrecondComplex_def]
  exact mseSampleLoss_unoPrecond_re hT ((isSymm_unoSparseMatrix_iff Φ).mpr hΦ) r s

/-- Real orthogonal Plancherel loss reduction for `unoPrecondReal T Φ`. -/
theorem mseSampleLoss_unoPrecondReal_eq {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin c × I) (Fin c × I) ℝ} (hT : T ∈ Matrix.orthogonalGroup (Fin c × I) ℝ)
    {Φ : I → Matrix (Fin c) (Fin c) ℝ} (hΦ : ∀ i : I, (Φ i).IsSymm) (r s : Fin c × I → ℝ) :
    let rHat : Fin c × I → ℝ := T *ᵥ r
    let sHat : Fin c × I → ℝ := T *ᵥ s
    let Q : Matrix (Fin c × I) (Fin c × I) ℝ := unoSparseMatrix Φ
    mseSampleLoss (unoPrecondReal T Φ *ᵥ r) s =
      (rHat ⬝ᵥ (Q *ᵥ (Q *ᵥ rHat))) - 2 * (rHat ⬝ᵥ (Q *ᵥ sHat)) + ‖WithLp.toLp 2 s‖ ^ 2 := by
  intro rHat sHat Q
  have hTT : T * Tᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hT
  have hTT' : Tᵀ * T = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hT
  have hQ : Q.IsSymm := (isSymm_unoSparseMatrix_iff Φ).mpr hΦ
  have hsymQ : ∀ u w : Fin c × I → ℝ, (Q *ᵥ u) ⬝ᵥ w = u ⬝ᵥ (Q *ᵥ w) := fun u w ↦ by
    rw [← Matrix.vecMul_transpose, hQ.eq, Matrix.dotProduct_mulVec]
  have hvec : unoPrecondReal T Φ *ᵥ r - s = Tᵀ *ᵥ (Q *ᵥ rHat - sHat) := by
    rw [unoPrecondReal_def, Matrix.mulVec_sub, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
    change Tᵀ *ᵥ (Q *ᵥ rHat) - s = _; congr 1
    rw [show sHat = T *ᵥ s from rfl, Matrix.mulVec_mulVec, hTT', Matrix.one_mulVec]
  have horth : ∀ z : Fin c × I → ℝ, ‖WithLp.toLp 2 (Tᵀ *ᵥ z)‖ ^ 2 = z ⬝ᵥ z := by
    intro z; rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∑ p : Fin c × I, ‖(Tᵀ *ᵥ z) p‖ ^ 2 = (Tᵀ *ᵥ z) ⬝ᵥ (Tᵀ *ᵥ z) := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hsum, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hTT, Matrix.one_mulVec]
  have h1 : (Q *ᵥ rHat) ⬝ᵥ (Q *ᵥ rHat) = rHat ⬝ᵥ (Q *ᵥ (Q *ᵥ rHat)) := hsymQ rHat (Q *ᵥ rHat)
  have h2 : (Q *ᵥ rHat) ⬝ᵥ sHat = rHat ⬝ᵥ (Q *ᵥ sHat) := hsymQ rHat sHat
  have h3 : sHat ⬝ᵥ (Q *ᵥ rHat) = rHat ⬝ᵥ (Q *ᵥ sHat) := by rw [dotProduct_comm, h2]
  have h4 : sHat ⬝ᵥ sHat = ‖WithLp.toLp 2 s‖ ^ 2 := by
    have hs : s = Tᵀ *ᵥ sHat := by
      rw [show sHat = T *ᵥ s from rfl, Matrix.mulVec_mulVec, hTT', Matrix.one_mulVec]
    conv_rhs => rw [hs, horth]
  rw [mseSampleLoss_def, hvec, horth, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    h1, h2, h3, h4]
  ring

/-- Complexified sample-average representation of `unoTrainLoss P r s` when
`P.map Complex.ofReal = Pℂ`. -/
theorem unoTrainLoss_eq_complex_avg_of_map_eq {N_s : ℕ} {m : Type*} [Fintype m]
    {P : Matrix m m ℝ} {Pℂ : Matrix m m ℂ} (hP : P.map Complex.ofReal = Pℂ)
    (r s : Fin N_s → m → ℝ) :
    unoTrainLoss P r s = (N_s : ℝ)⁻¹ * ∑ j : Fin N_s,
      ‖WithLp.toLp 2 (Pℂ *ᵥ (fun p ↦ (r j p : ℂ)) - fun p ↦ (s j p : ℂ))‖ ^ 2 := by
  rw [unoTrainLoss_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mseSampleLoss_def, ← norm_toLp_ofReal_eq (P *ᵥ r j - s j)]
  congr 2; ext p; rw [← hP]
  simp [Matrix.mulVec, dotProduct]

/-- Modewise action of complexified `unoSparseMatrix Φ` on `Fin c × I → ℂ`. -/
theorem unoSparseMatrix_complex_mulVec {c : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (Φ : I → Matrix (Fin c) (Fin c) ℝ) (z : Fin c × I → ℂ) (a : Fin c) (i : I) :
    ((unoSparseMatrix Φ).map Complex.ofReal *ᵥ z) (a, i) =
      ∑ b : Fin c, (Φ i a b : ℂ) * z (b, i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, unoSparseMatrix_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hxi; simp [Ne.symm hxi]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

end UnitaryPlancherelLoss

/-! ### Continuous Linear Maps and Fréchet Calculus Helpers -/

section FDerivHelpers

/-- Continuous linear functional `x ↦ b ⬝ᵥ x` on `ι → ℝ`. -/
noncomputable def dotCLM {ι : Type*} [Fintype ι] (b : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ b ⬝ᵥ x, map_add' := dotProduct_add b,
      map_smul' := fun r x ↦ by simp [dotProduct_smul] }

@[simp] theorem dotCLM_apply {ι : Type*} [Fintype ι] (b x : ι → ℝ) :
    dotCLM b x = b ⬝ᵥ x := by rfl

/-- Continuous linear operator `x ↦ H *ᵥ x` on `m → ℝ`. -/
noncomputable def mulVecCLM {m : Type*} [Fintype m] (H : Matrix m m ℝ) :
    (m → ℝ) →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin H)

@[simp] theorem mulVecCLM_apply {m : Type*} [Fintype m] (H : Matrix m m ℝ) (x : m → ℝ) :
    mulVecCLM H x = H *ᵥ x := by rfl

private noncomputable def blockProjCLM {k : ℕ} {I : Type*} [Fintype I] (b : Fin k) :
    (Fin k × I → ℝ) →L[ℝ] (I → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ v (b, i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma blockProjCLM_apply {k : ℕ} {I : Type*} [Fintype I] (b : Fin k)
    (v : Fin k × I → ℝ) (i : I) : blockProjCLM b v i = v (b, i) := rfl

private lemma hasFDerivAt_dot_hadamardProd {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (a : ι → ℝ) {f g : E → ι → ℝ} {f' g' : ι → E →L[ℝ] ℝ} (x : E)
    (hf : ∀ i : ι, HasFDerivAt (fun z ↦ f z i) (f' i) x)
    (hg : ∀ i : ι, HasFDerivAt (fun z ↦ g z i) (g' i) x) :
    HasFDerivAt (fun z ↦ a ⬝ᵥ hadamardProd (f z) (g z))
      (∑ i : ι, (a i) • ((f x i) • g' i + (g x i) • f' i)) x := by
  refine (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
    ((hf i).mul (hg i)).const_mul (a i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [dotProduct, hadamardProd_apply, Finset.sum_apply]

private lemma hasFDerivAt_blockCoord {k : ℕ} {I : Type*} (b : Fin k) (i : I)
    (v : Fin k × I → ℝ) :
    HasFDerivAt (fun z : Fin k × I → ℝ ↦ z (b, i))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k × I ↦ ℝ) (b, i)) v :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k × I ↦ ℝ) (b, i)).hasFDerivAt

private lemma hasFDerivAt_affine_mulVec_sub {m : Type*} [Fintype m]
    (H : Matrix m m ℝ) (b v : m → ℝ) :
    HasFDerivAt (fun z : m → ℝ ↦ H *ᵥ z - b) (mulVecCLM H) v :=
  (mulVecCLM H).hasFDerivAt.sub_const b

private lemma avg_sum_comm {N_s : ℕ} {I : Type*} [Fintype I] (f : Fin N_s → I → ℝ) :
    (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, ∑ i : I, f j i =
      ∑ i : I, (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, f j i := by
  rw [Finset.sum_comm, Finset.mul_sum]

end FDerivHelpers

/-! ### Section 4.4: Condensed Loss, Exact Gradient, and Exact Hessian ($c = 1$) -/

section SpecialCaseC1

/-- Precomputed scalar feature $\alpha_1 \in \mathbb{R}^I$ for $c = 1$. -/
noncomputable def condensedAlpha1 {N_s : ℕ} {I : Type*} (rHat : Fin N_s → Fin 1 × I → ℂ) :
    I → ℝ :=
  fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, (star (rHat j (0, i)) * rHat j (0, i)).re

theorem condensedAlpha1_def {N_s : ℕ} {I : Type*} (rHat : Fin N_s → Fin 1 × I → ℂ) :
    condensedAlpha1 rHat =
      fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, (star (rHat j (0, i)) * rHat j (0, i)).re := by rfl

@[simp, grind =] theorem condensedAlpha1_apply {N_s : ℕ} {I : Type*}
    (rHat : Fin N_s → Fin 1 × I → ℂ) (i : I) :
    condensedAlpha1 rHat i =
      (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, (star (rHat j (0, i)) * rHat j (0, i)).re := by rfl

/-- Precomputed scalar feature $\beta_1 \in \mathbb{R}^I$ for $c = 1$. -/
noncomputable def condensedBeta1 {N_s : ℕ} {I : Type*}
    (rHat sHat : Fin N_s → Fin 1 × I → ℂ) : I → ℝ :=
  fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s, (star (rHat j (0, i)) * sHat j (0, i)).re

theorem condensedBeta1_def {N_s : ℕ} {I : Type*} (rHat sHat : Fin N_s → Fin 1 × I → ℂ) :
    condensedBeta1 rHat sHat =
      fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s, (star (rHat j (0, i)) * sHat j (0, i)).re := by rfl

@[simp, grind =] theorem condensedBeta1_apply {N_s : ℕ} {I : Type*}
    (rHat sHat : Fin N_s → Fin 1 × I → ℂ) (i : I) :
    condensedBeta1 rHat sHat i =
      (2 / (N_s : ℝ)) * ∑ j : Fin N_s, (star (rHat j (0, i)) * sHat j (0, i)).re := by rfl

/-- Precomputed scalar offset $\delta = \frac{1}{N_s} \sum_{j=1}^{N_s} \|s_j\|_2^2$. -/
noncomputable def condensedDelta {N_s : ℕ} {m : Type*} [Fintype m]
    (s : Fin N_s → m → ℝ) : ℝ :=
  (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, ‖WithLp.toLp 2 (s j)‖ ^ 2

theorem condensedDelta_def {N_s : ℕ} {m : Type*} [Fintype m] (s : Fin N_s → m → ℝ) :
    condensedDelta s = (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, ‖WithLp.toLp 2 (s j)‖ ^ 2 := by rfl

@[simp, grind =] theorem condensedDelta_apply {N_s : ℕ} {m : Type*} [Fintype m]
    (s : Fin N_s → m → ℝ) :
    condensedDelta s = (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, ‖WithLp.toLp 2 (s j)‖ ^ 2 := by rfl

/-- Condensed linear-complexity training loss $\mathcal{L}(v) = \alpha_1 \cdot (v \odot v) -
\beta_1 \cdot v + \delta$ for $c = 1$. -/
noncomputable def condensedLoss1 {I : Type*} [Fintype I]
    (α₁ β₁ : I → ℝ) (δ : ℝ) (v : I → ℝ) : ℝ :=
  (α₁ ⬝ᵥ hadamardProd v v) - (β₁ ⬝ᵥ v) + δ

theorem condensedLoss1_def {I : Type*} [Fintype I] (α₁ β₁ : I → ℝ) (δ : ℝ) (v : I → ℝ) :
    condensedLoss1 α₁ β₁ δ v = (α₁ ⬝ᵥ hadamardProd v v) - (β₁ ⬝ᵥ v) + δ := by rfl

@[simp, grind =] theorem condensedLoss1_apply {I : Type*} [Fintype I]
    (α₁ β₁ : I → ℝ) (δ : ℝ) (v : I → ℝ) :
    condensedLoss1 α₁ β₁ δ v = (α₁ ⬝ᵥ hadamardProd v v) - (β₁ ⬝ᵥ v) + δ := by rfl

/-- Condensed gradient $\nabla_v \mathcal{L} = 2 \alpha_1 \odot v - \beta_1$ for $c = 1$. -/
def condensedGrad1 {I : Type*} (α₁ β₁ v : I → ℝ) : I → ℝ :=
  (2 : ℝ) • hadamardProd α₁ v - β₁

theorem condensedGrad1_def {I : Type*} (α₁ β₁ v : I → ℝ) :
    condensedGrad1 α₁ β₁ v = (2 : ℝ) • hadamardProd α₁ v - β₁ := by rfl

@[simp, grind =] theorem condensedGrad1_apply {I : Type*} (α₁ β₁ v : I → ℝ) (i : I) :
    condensedGrad1 α₁ β₁ v i = 2 * α₁ i * v i - β₁ i := by simp [condensedGrad1, mul_assoc]

/-- Condensed diagonal Hessian $\nabla_v^2 \mathcal{L} = 2\,\mathrm{diag}(\alpha_1)$ for $c = 1$. -/
def condensedHess1 {I : Type*} [DecidableEq I] (α₁ : I → ℝ) : Matrix I I ℝ :=
  (2 : ℝ) • Matrix.diagonal α₁

theorem condensedHess1_def {I : Type*} [DecidableEq I] (α₁ : I → ℝ) :
    condensedHess1 α₁ = (2 : ℝ) • Matrix.diagonal α₁ := by rfl

@[simp, grind =] theorem condensedHess1_apply {I : Type*} [DecidableEq I] (α₁ : I → ℝ) (i j : I) :
    condensedHess1 α₁ i j = 2 * Matrix.diagonal α₁ i j := by rfl

/-- Symmetry of `condensedHess1 α₁`. -/
theorem isSymm_condensedHess1 {I : Type*} [DecidableEq I] (α₁ : I → ℝ) :
    (condensedHess1 α₁).IsSymm := (Matrix.isSymm_diagonal α₁).smul 2

/-- Affine representation `condensedGrad1 α₁ β₁ v = condensedHess1 α₁ *ᵥ v - β₁`. -/
theorem condensedGrad1_eq_hess_mulVec_sub {I : Type*} [Fintype I] [DecidableEq I]
    (α₁ β₁ v : I → ℝ) : condensedGrad1 α₁ β₁ v = condensedHess1 α₁ *ᵥ v - β₁ := by
  ext i; simp [condensedHess1, Matrix.smul_mulVec, Matrix.mulVec_diagonal, mul_assoc]

/-- Exact equivalence between unitary $c = 1$ UNO training loss and `condensedLoss1`. -/
theorem unoTrainLoss_c1_eq_condensedLoss1 {N_s : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin 1 × I) (Fin 1 × I) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin 1 × I) ℂ)
    (r s : Fin N_s → Fin 1 × I → ℝ) (v : I → ℝ) :
    let rHat : Fin N_s → Fin 1 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (r j p : ℂ))
    let sHat : Fin N_s → Fin 1 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (s j p : ℂ))
    let Qℂ : Matrix (Fin 1 × I) (Fin 1 × I) ℂ := (unoSparseMatrix1 v).map Complex.ofReal
    (N_s : ℝ)⁻¹ * ∑ j : Fin N_s,
      ‖WithLp.toLp 2 ((Tᴴ * Qℂ * T) *ᵥ (fun p ↦ (r j p : ℂ)) - fun p ↦ (s j p : ℂ))‖ ^ 2 =
      condensedLoss1 (condensedAlpha1 rHat) (condensedBeta1 rHat sHat) (condensedDelta s) v := by
  intro rHat sHat Qℂ
  let Φ₁ : I → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ Matrix.of fun _ _ ↦ v k
  have hQsymm : (unoSparseMatrix1 v).IsSymm := by
    rw [unoSparseMatrix1_def, isSymm_unoSparseMatrix_iff]
    intro i; ext a b; rfl
  have hQmul : ∀ (z : Fin 1 × I → ℂ) (i : I), (Qℂ *ᵥ z) (0, i) = (v i : ℂ) * z (0, i) :=
    fun z i ↦ by
      simpa [Qℂ, unoSparseMatrix1_def, Φ₁, Fin.sum_univ_one] using
        unoSparseMatrix_complex_mulVec Φ₁ z 0 i
  have hsample : ∀ j : Fin N_s,
      ‖WithLp.toLp 2 ((Tᴴ * Qℂ * T) *ᵥ (fun p ↦ (r j p : ℂ)) - fun p ↦ (s j p : ℂ))‖ ^ 2 =
        ∑ i : I, ((star (rHat j (0, i)) * rHat j (0, i)).re * (v i * v i) -
          2 * (star (rHat j (0, i)) * sHat j (0, i)).re * v i) +
          ‖WithLp.toLp 2 (s j)‖ ^ 2 := by
    intro j
    have ht1 : (star (rHat j) ⬝ᵥ (Qℂ *ᵥ (Qℂ *ᵥ rHat j))).re =
        ∑ i : I, (star (rHat j (0, i)) * rHat j (0, i)).re * (v i * v i) := by
      simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.star_apply, hQmul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrew : star (rHat j (0, i)) * ((v i : ℂ) * ((v i : ℂ) * rHat j (0, i))) =
          (star (rHat j (0, i)) * rHat j (0, i)) * ((v i * v i : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have ht2 : (star (rHat j) ⬝ᵥ (Qℂ *ᵥ sHat j)).re =
        ∑ i : I, (star (rHat j (0, i)) * sHat j (0, i)).re * v i := by
      simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Pi.star_apply, hQmul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrew : star (rHat j (0, i)) * ((v i : ℂ) * sHat j (0, i)) =
          (star (rHat j (0, i)) * sHat j (0, i)) * (v i : ℂ) := by ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hmse := mseSampleLoss_unoPrecond_re hT hQsymm (r j) (s j)
    dsimp only at hmse
    rw [hmse, ht1, ht2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hsample, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
  rw [avg_sum_comm, avg_sum_comm]
  simp only [condensedLoss1, condensedAlpha1, condensedBeta1, condensedDelta, dotProduct,
    hadamardProd_apply, div_eq_mul_inv]
  congr 1; congr 1
  all_goals
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Direct bridge from real `unoTrainLoss P r s` ($c = 1$) to `condensedLoss1` whenever `P`
realizes $T^{\mathrm{H}} Q T$ on real vectors. -/
theorem unoTrainLoss_of_map_eq_condensedLoss1 {N_s : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin 1 × I) (Fin 1 × I) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin 1 × I) ℂ)
    {P : Matrix (Fin 1 × I) (Fin 1 × I) ℝ} (v : I → ℝ)
    (hP : P.map Complex.ofReal = Tᴴ * (unoSparseMatrix1 v).map Complex.ofReal * T)
    (r s : Fin N_s → Fin 1 × I → ℝ) :
    let rHat : Fin N_s → Fin 1 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (r j p : ℂ))
    let sHat : Fin N_s → Fin 1 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (s j p : ℂ))
    unoTrainLoss P r s =
      condensedLoss1 (condensedAlpha1 rHat) (condensedBeta1 rHat sHat) (condensedDelta s) v :=
  (unoTrainLoss_eq_complex_avg_of_map_eq hP r s).trans (unoTrainLoss_c1_eq_condensedLoss1 hT r s v)

/-- Periodic 2D DFT specialization of `unoTrainLoss_of_map_eq_condensedLoss1` ($c = 1$): under
negation symmetry $v(-\xi_1, -\xi_2) = v(\xi_1, \xi_2)$, `unoTrainLoss` on
`unoPrecondFromComplex (unoTransformDFT2D 1 nr nc)` equals `condensedLoss1`. -/
theorem unoTrainLoss_dft2D_eq_condensedLoss1 {N_s nr nc : ℕ} [NeZero nr] [NeZero nc]
    {v : Fin nr × Fin nc → ℝ} (hv : ∀ ξ : Fin nr × Fin nc, v (-ξ.1, -ξ.2) = v ξ)
    (r s : Fin N_s → Fin 1 × (Fin nr × Fin nc) → ℝ) :
    let T := unoTransformDFT2D 1 nr nc
    let Φ : Fin nr × Fin nc → Matrix (Fin 1) (Fin 1) ℝ := fun ξ ↦ Matrix.of fun _ _ ↦ v ξ
    let rHat : Fin N_s → Fin 1 × (Fin nr × Fin nc) → ℂ := fun j ↦ T *ᵥ fun p ↦ (r j p : ℂ)
    let sHat : Fin N_s → Fin 1 × (Fin nr × Fin nc) → ℂ := fun j ↦ T *ᵥ fun p ↦ (s j p : ℂ)
    unoTrainLoss (unoPrecondFromComplex T Φ) r s =
      condensedLoss1 (condensedAlpha1 rHat) (condensedBeta1 rHat sHat) (condensedDelta s) v := by
  refine unoTrainLoss_of_map_eq_condensedLoss1 (unoTransformDFT2D_mem_unitaryGroup 1 nr nc) v ?_ r s
  rw [unoSparseMatrix1_def, ← unoPrecondComplex_def]
  exact map_ofReal_unoPrecondFromComplex_dft2D fun ξ ↦ by ext a b; simp [hv ξ]

/-- Exact first-order Fréchet derivative of `condensedLoss1` with gradient `condensedGrad1`. -/
theorem hasFDerivAt_condensedLoss1 {I : Type*} [Fintype I]
    (α₁ β₁ : I → ℝ) (δ : ℝ) (v : I → ℝ) :
    HasFDerivAt (condensedLoss1 α₁ β₁ δ) (dotCLM (condensedGrad1 α₁ β₁ v)) v := by
  have hq := hasFDerivAt_dot_hadamardProd α₁ v
    (fun i ↦ (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt)
    (fun i ↦ (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt)
  convert (hq.sub (dotCLM β₁).hasFDerivAt).add_const δ using 1
  · ext z; simp only [condensedLoss1, Pi.sub_apply, dotCLM_apply, ContinuousLinearMap.proj_apply]
  · ext dv; simp only [sub_apply, sum_apply, smul_apply, add_apply,
      ContinuousLinearMap.proj_apply, dotCLM_apply, dotProduct, condensedGrad1_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [smul_eq_mul]; ring

/-- Exact second-order Fréchet derivative of `condensedLoss1` (`HasFDerivAt` of `condensedGrad1`)
with diagonal Hessian `condensedHess1 α₁`. -/
theorem hasFDerivAt_condensedGrad1 {I : Type*} [Fintype I] [DecidableEq I]
    (α₁ β₁ v : I → ℝ) :
    HasFDerivAt (condensedGrad1 α₁ β₁) (mulVecCLM (condensedHess1 α₁)) v := by
  rw [show condensedGrad1 α₁ β₁ = fun z ↦ condensedHess1 α₁ *ᵥ z - β₁ from
    funext (condensedGrad1_eq_hess_mulVec_sub α₁ β₁)]
  exact hasFDerivAt_affine_mulVec_sub (condensedHess1 α₁) β₁ v

end SpecialCaseC1

/-! ### Section 4.4: Condensed Loss, Exact Gradient, and Exact Hessian ($c = 2$) -/

section SpecialCaseC2

/-- Precomputed features $(\alpha_1, \alpha_2, \alpha_3)$ for $c = 2$. -/
noncomputable def condensedAlpha2 {N_s : ℕ} {I : Type*} (rHat : Fin N_s → Fin 2 × I → ℂ) :
    Fin 3 → I → ℝ :=
  ![fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, (star (rHat j (0, i)) * rHat j (0, i)).re,
    fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s, (star (rHat j (1, i)) * rHat j (1, i)).re,
    fun i ↦ (N_s : ℝ)⁻¹ * ∑ j : Fin N_s,
      (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)).re]

/-- Precomputed features $(\beta_1, \beta_2, \beta_3)$ for $c = 2$. -/
noncomputable def condensedBeta2 {N_s : ℕ} {I : Type*}
    (rHat sHat : Fin N_s → Fin 2 × I → ℂ) : Fin 3 → I → ℝ :=
  ![fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s, (star (rHat j (0, i)) * sHat j (0, i)).re,
    fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s, (star (rHat j (1, i)) * sHat j (1, i)).re,
    fun i ↦ (2 / (N_s : ℝ)) * ∑ j : Fin N_s,
      (star (rHat j (0, i)) * sHat j (1, i) + star (rHat j (1, i)) * sHat j (0, i)).re]

/-- Condensed linear-complexity training loss for $c = 2$ on $v = (v_1, v_2, v_3) \in
\mathbb{R}^{3I}$. -/
noncomputable def condensedLoss2 {I : Type*} [Fintype I]
    (α₁ α₂ α₃ β₁ β₂ β₃ : I → ℝ) (δ : ℝ) (v : Fin 3 × I → ℝ) : ℝ :=
  let v₁ : I → ℝ := fun i ↦ v (0, i)
  let v₂ : I → ℝ := fun i ↦ v (1, i)
  let v₃ : I → ℝ := fun i ↦ v (2, i)
  α₁ ⬝ᵥ (hadamardProd v₁ v₁ + hadamardProd v₃ v₃) +
    α₂ ⬝ᵥ (hadamardProd v₂ v₂ + hadamardProd v₃ v₃) +
    α₃ ⬝ᵥ (hadamardProd v₁ v₃ + hadamardProd v₂ v₃) -
    β₁ ⬝ᵥ v₁ - β₂ ⬝ᵥ v₂ - β₃ ⬝ᵥ v₃ + δ

/-- Three-block condensed gradient $\nabla_v \mathcal{L} \in \mathbb{R}^{3I}$ for $c = 2$. -/
def condensedGrad2 {I : Type*}
    (α₁ α₂ α₃ β₁ β₂ β₃ : I → ℝ) (v : Fin 3 × I → ℝ) : Fin 3 × I → ℝ :=
  fun ⟨b, i⟩ ↦
    let v₁ : I → ℝ := fun k ↦ v (0, k)
    let v₂ : I → ℝ := fun k ↦ v (1, k)
    let v₃ : I → ℝ := fun k ↦ v (2, k)
    ![(2 : ℝ) • hadamardProd α₁ v₁ + hadamardProd α₃ v₃ - β₁,
      (2 : ℝ) • hadamardProd α₂ v₂ + hadamardProd α₃ v₃ - β₂,
      (2 : ℝ) • hadamardProd α₁ v₃ + (2 : ℝ) • hadamardProd α₂ v₃ +
        hadamardProd α₃ (v₁ + v₂) - β₃] b i

/-- $3 \times 3$ block-diagonal condensed Hessian $\nabla_v^2 \mathcal{L} \in
\mathbb{R}^{3I \times 3I}$ for $c = 2$. -/
def condensedHess2 {I : Type*} [DecidableEq I] (α₁ α₂ α₃ : I → ℝ) :
    Matrix (Fin 3 × I) (Fin 3 × I) ℝ :=
  unoSparseMatrix fun i ↦
    Matrix.of ![![2 * α₁ i, 0, α₃ i], ![0, 2 * α₂ i, α₃ i], ![α₃ i, α₃ i, 2 * (α₁ i + α₂ i)]]

/-- Symmetry of `condensedHess2 α₁ α₂ α₃`. -/
theorem isSymm_condensedHess2 {I : Type*} [DecidableEq I] (α₁ α₂ α₃ : I → ℝ) :
    (condensedHess2 α₁ α₂ α₃).IsSymm := by
  rw [condensedHess2, isSymm_unoSparseMatrix_iff]
  intro i; ext a b; fin_cases a <;> fin_cases b <;> rfl

/-- Affine representation of `condensedGrad2` via `condensedHess2`. -/
theorem condensedGrad2_eq_hess_mulVec_sub {I : Type*} [Fintype I] [DecidableEq I]
    (α₁ α₂ α₃ β₁ β₂ β₃ : I → ℝ) (v : Fin 3 × I → ℝ) :
    condensedGrad2 α₁ α₂ α₃ β₁ β₂ β₃ v =
      condensedHess2 α₁ α₂ α₃ *ᵥ v - fun ⟨b, i⟩ ↦ ![β₁, β₂, β₃] b i := by
  ext ⟨b, i⟩
  simp only [condensedHess2, condensedGrad2, Pi.sub_apply, Matrix.mulVec, dotProduct,
    unoSparseMatrix_apply, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three, Matrix.of_apply]
  fin_cases b <;> simp <;> ring

/-- Exact equivalence between unitary $c = 2$ UNO training loss and `condensedLoss2`. -/
theorem unoTrainLoss_c2_eq_condensedLoss2 {N_s : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin 2 × I) (Fin 2 × I) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin 2 × I) ℂ)
    (r s : Fin N_s → Fin 2 × I → ℝ) (v : Fin 3 × I → ℝ) :
    let rHat : Fin N_s → Fin 2 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (r j p : ℂ))
    let sHat : Fin N_s → Fin 2 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (s j p : ℂ))
    let Q := unoSparseMatrix2 (fun i ↦ v (0, i)) (fun i ↦ v (1, i)) (fun i ↦ v (2, i))
    let Qℂ : Matrix (Fin 2 × I) (Fin 2 × I) ℂ := Q.map Complex.ofReal
    (N_s : ℝ)⁻¹ * ∑ j : Fin N_s,
      ‖WithLp.toLp 2 ((Tᴴ * Qℂ * T) *ᵥ (fun p ↦ (r j p : ℂ)) - fun p ↦ (s j p : ℂ))‖ ^ 2 =
      condensedLoss2 (condensedAlpha2 rHat 0) (condensedAlpha2 rHat 1) (condensedAlpha2 rHat 2)
        (condensedBeta2 rHat sHat 0) (condensedBeta2 rHat sHat 1) (condensedBeta2 rHat sHat 2)
        (condensedDelta s) v := by
  intro rHat sHat Q Qℂ
  let Φ₂ : I → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    Matrix.of ![![v (0, k), v (2, k)], ![v (2, k), v (1, k)]]
  have hQ : Q = unoSparseMatrix Φ₂ := unoSparseMatrix2_def _ _ _
  have hQsymm : Q.IsSymm := by
    rw [hQ, isSymm_unoSparseMatrix_iff]
    intro i; ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hQ0 : ∀ (z : Fin 2 × I → ℂ) (i : I),
      (Qℂ *ᵥ z) (0, i) = (v (0, i) : ℂ) * z (0, i) + (v (2, i) : ℂ) * z (1, i) := fun z i ↦ by
    simpa [Qℂ, hQ, Φ₂, Fin.sum_univ_two] using unoSparseMatrix_complex_mulVec Φ₂ z 0 i
  have hQ1 : ∀ (z : Fin 2 × I → ℂ) (i : I),
      (Qℂ *ᵥ z) (1, i) = (v (2, i) : ℂ) * z (0, i) + (v (1, i) : ℂ) * z (1, i) := fun z i ↦ by
    simpa [Qℂ, hQ, Φ₂, Fin.sum_univ_two] using unoSparseMatrix_complex_mulVec Φ₂ z 1 i
  have hsample : ∀ j : Fin N_s,
      ‖WithLp.toLp 2 ((Tᴴ * Qℂ * T) *ᵥ (fun p ↦ (r j p : ℂ)) - fun p ↦ (s j p : ℂ))‖ ^ 2 =
        ∑ i : I, ((star (rHat j (0, i)) * rHat j (0, i)).re *
            (v (0, i) * v (0, i) + v (2, i) * v (2, i)) +
          (star (rHat j (1, i)) * rHat j (1, i)).re *
            (v (1, i) * v (1, i) + v (2, i) * v (2, i)) +
          (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)).re *
            (v (0, i) * v (2, i) + v (1, i) * v (2, i)) -
          2 * (star (rHat j (0, i)) * sHat j (0, i)).re * v (0, i) -
          2 * (star (rHat j (1, i)) * sHat j (1, i)).re * v (1, i) -
          2 * (star (rHat j (0, i)) * sHat j (1, i) +
            star (rHat j (1, i)) * sHat j (0, i)).re * v (2, i)) +
          ‖WithLp.toLp 2 (s j)‖ ^ 2 := by
    intro j
    have ht1 : (star (rHat j) ⬝ᵥ (Qℂ *ᵥ (Qℂ *ᵥ rHat j))).re =
        ∑ i : I, ((star (rHat j (0, i)) * rHat j (0, i)).re *
            (v (0, i) * v (0, i) + v (2, i) * v (2, i)) +
          (star (rHat j (1, i)) * rHat j (1, i)).re *
            (v (1, i) * v (1, i) + v (2, i) * v (2, i)) +
          (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)).re *
            (v (0, i) * v (2, i) + v (1, i) * v (2, i))) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, hQ0, hQ1]
      rw [← Finset.sum_add_distrib, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrew : star (rHat j (0, i)) * ((v (0, i) : ℂ) * ((v (0, i) : ℂ) * rHat j (0, i) +
              (v (2, i) : ℂ) * rHat j (1, i)) + (v (2, i) : ℂ) * ((v (2, i) : ℂ) * rHat j (0, i) +
              (v (1, i) : ℂ) * rHat j (1, i))) +
            star (rHat j (1, i)) * ((v (2, i) : ℂ) * ((v (0, i) : ℂ) * rHat j (0, i) +
              (v (2, i) : ℂ) * rHat j (1, i)) + (v (1, i) : ℂ) * ((v (2, i) : ℂ) * rHat j (0, i) +
              (v (1, i) : ℂ) * rHat j (1, i))) =
          (star (rHat j (0, i)) * rHat j (0, i)) *
            ((v (0, i) * v (0, i) + v (2, i) * v (2, i) : ℝ) : ℂ) +
          (star (rHat j (1, i)) * rHat j (1, i)) *
            ((v (1, i) * v (1, i) + v (2, i) * v (2, i) : ℝ) : ℂ) +
          (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)) *
            ((v (0, i) * v (2, i) + v (1, i) * v (2, i) : ℝ) : ℂ) := by push_cast; ring
      rw [hrew]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have ht2 : (star (rHat j) ⬝ᵥ (Qℂ *ᵥ sHat j)).re =
        ∑ i : I, ((star (rHat j (0, i)) * sHat j (0, i)).re * v (0, i) +
          (star (rHat j (1, i)) * sHat j (1, i)).re * v (1, i) +
          (star (rHat j (0, i)) * sHat j (1, i) +
            star (rHat j (1, i)) * sHat j (0, i)).re * v (2, i)) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, hQ0, hQ1]
      rw [← Finset.sum_add_distrib, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hrew : star (rHat j (0, i)) * ((v (0, i) : ℂ) * sHat j (0, i) +
              (v (2, i) : ℂ) * sHat j (1, i)) +
            star (rHat j (1, i)) * ((v (2, i) : ℂ) * sHat j (0, i) +
              (v (1, i) : ℂ) * sHat j (1, i)) =
          (star (rHat j (0, i)) * sHat j (0, i)) * (v (0, i) : ℂ) +
          (star (rHat j (1, i)) * sHat j (1, i)) * (v (1, i) : ℂ) +
          (star (rHat j (0, i)) * sHat j (1, i) + star (rHat j (1, i)) * sHat j (0, i)) *
            (v (2, i) : ℂ) := by ring
      rw [hrew]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hmse := mseSampleLoss_unoPrecond_re hT hQsymm (r j) (s j)
    dsimp only at hmse
    rw [hmse, ht1, ht2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hA : condensedAlpha2 rHat 0 =
      (fun i ↦ (N_s : ℝ)⁻¹ * ∑ j, (star (rHat j (0, i)) * rHat j (0, i)).re) ∧
      condensedAlpha2 rHat 1 =
      (fun i ↦ (N_s : ℝ)⁻¹ * ∑ j, (star (rHat j (1, i)) * rHat j (1, i)).re) ∧
      condensedAlpha2 rHat 2 = (fun i ↦ (N_s : ℝ)⁻¹ * ∑ j,
        (star (rHat j (0, i)) * rHat j (1, i) + star (rHat j (1, i)) * rHat j (0, i)).re) :=
    ⟨rfl, rfl, rfl⟩
  have hB : condensedBeta2 rHat sHat 0 =
      (fun i ↦ (2 / (N_s : ℝ)) * ∑ j, (star (rHat j (0, i)) * sHat j (0, i)).re) ∧
      condensedBeta2 rHat sHat 1 =
      (fun i ↦ (2 / (N_s : ℝ)) * ∑ j, (star (rHat j (1, i)) * sHat j (1, i)).re) ∧
      condensedBeta2 rHat sHat 2 = (fun i ↦ (2 / (N_s : ℝ)) * ∑ j,
        (star (rHat j (0, i)) * sHat j (1, i) + star (rHat j (1, i)) * sHat j (0, i)).re) :=
    ⟨rfl, rfl, rfl⟩
  rw [hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2]
  simp_rw [hsample, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
  simp_rw [avg_sum_comm]
  simp only [condensedLoss2, condensedDelta, dotProduct, hadamardProd_apply, Pi.add_apply,
    div_eq_mul_inv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_add, mul_assoc, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Direct bridge from real `unoTrainLoss P r s` ($c = 2$) to `condensedLoss2` whenever `P`
realizes $T^{\mathrm{H}} Q T$ on real vectors. -/
theorem unoTrainLoss_of_map_eq_condensedLoss2 {N_s : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {T : Matrix (Fin 2 × I) (Fin 2 × I) ℂ} (hT : T ∈ Matrix.unitaryGroup (Fin 2 × I) ℂ)
    {P : Matrix (Fin 2 × I) (Fin 2 × I) ℝ} (v : Fin 3 × I → ℝ)
    (hP : P.map Complex.ofReal = Tᴴ * (unoSparseMatrix2 (fun i ↦ v (0, i)) (fun i ↦ v (1, i))
      (fun i ↦ v (2, i))).map Complex.ofReal * T)
    (r s : Fin N_s → Fin 2 × I → ℝ) :
    let rHat : Fin N_s → Fin 2 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (r j p : ℂ))
    let sHat : Fin N_s → Fin 2 × I → ℂ := fun j ↦ T *ᵥ (fun p ↦ (s j p : ℂ))
    unoTrainLoss P r s =
      condensedLoss2 (condensedAlpha2 rHat 0) (condensedAlpha2 rHat 1) (condensedAlpha2 rHat 2)
        (condensedBeta2 rHat sHat 0) (condensedBeta2 rHat sHat 1) (condensedBeta2 rHat sHat 2)
        (condensedDelta s) v :=
  (unoTrainLoss_eq_complex_avg_of_map_eq hP r s).trans (unoTrainLoss_c2_eq_condensedLoss2 hT r s v)

/-- Periodic 2D DFT specialization of `unoTrainLoss_of_map_eq_condensedLoss2` ($c = 2$): under
negation symmetry $v(b, (-\xi_1, -\xi_2)) = v(b, (\xi_1, \xi_2))$, `unoTrainLoss` on
`unoPrecondFromComplex (unoTransformDFT2D 2 nr nc)` equals `condensedLoss2`. -/
theorem unoTrainLoss_dft2D_eq_condensedLoss2 {N_s nr nc : ℕ} [NeZero nr] [NeZero nc]
    {v : Fin 3 × (Fin nr × Fin nc) → ℝ}
    (hv : ∀ (b : Fin 3) (ξ : Fin nr × Fin nc), v (b, (-ξ.1, -ξ.2)) = v (b, ξ))
    (r s : Fin N_s → Fin 2 × (Fin nr × Fin nc) → ℝ) :
    let T := unoTransformDFT2D 2 nr nc
    let Φ : Fin nr × Fin nc → Matrix (Fin 2) (Fin 2) ℝ :=
      fun ξ ↦ Matrix.of ![![v (0, ξ), v (2, ξ)], ![v (2, ξ), v (1, ξ)]]
    let rHat : Fin N_s → Fin 2 × (Fin nr × Fin nc) → ℂ := fun j ↦ T *ᵥ fun p ↦ (r j p : ℂ)
    let sHat : Fin N_s → Fin 2 × (Fin nr × Fin nc) → ℂ := fun j ↦ T *ᵥ fun p ↦ (s j p : ℂ)
    unoTrainLoss (unoPrecondFromComplex T Φ) r s =
      condensedLoss2 (condensedAlpha2 rHat 0) (condensedAlpha2 rHat 1) (condensedAlpha2 rHat 2)
        (condensedBeta2 rHat sHat 0) (condensedBeta2 rHat sHat 1) (condensedBeta2 rHat sHat 2)
        (condensedDelta s) v := by
  refine unoTrainLoss_of_map_eq_condensedLoss2 (unoTransformDFT2D_mem_unitaryGroup 2 nr nc) v ?_ r s
  rw [unoSparseMatrix2_def, ← unoPrecondComplex_def]
  exact map_ofReal_unoPrecondFromComplex_dft2D fun ξ ↦ by
    ext a b; fin_cases a <;> fin_cases b <;> simp [hv _ ξ]

/-- Exact first-order Fréchet derivative of `condensedLoss2` with gradient `condensedGrad2`. -/
theorem hasFDerivAt_condensedLoss2 {I : Type*} [Fintype I]
    (α₁ α₂ α₃ β₁ β₂ β₃ : I → ℝ) (δ : ℝ) (v : Fin 3 × I → ℝ) :
    HasFDerivAt (condensedLoss2 α₁ α₂ α₃ β₁ β₂ β₃ δ)
      (dotCLM (condensedGrad2 α₁ α₂ α₃ β₁ β₂ β₃ v)) v := by
  have hc (b : Fin 3) (i : I) := hasFDerivAt_blockCoord b i v
  have hb (b : Fin 3) (β : I → ℝ) :
      HasFDerivAt (fun z : Fin 3 × I → ℝ ↦ β ⬝ᵥ fun i ↦ z (b, i))
        (dotCLM β ∘L blockProjCLM b) v :=
    (dotCLM β).hasFDerivAt.comp v (blockProjCLM b).hasFDerivAt
  have htot := (((((((hasFDerivAt_dot_hadamardProd α₁ v (hc 0) (hc 0)).add
    (hasFDerivAt_dot_hadamardProd α₁ v (hc 2) (hc 2))).add
    ((hasFDerivAt_dot_hadamardProd α₂ v (hc 1) (hc 1)).add
      (hasFDerivAt_dot_hadamardProd α₂ v (hc 2) (hc 2)))).add
    ((hasFDerivAt_dot_hadamardProd α₃ v (hc 0) (hc 2)).add
      (hasFDerivAt_dot_hadamardProd α₃ v (hc 1) (hc 2)))).sub
    (hb 0 β₁)).sub (hb 1 β₂)).sub (hb 2 β₃)).add_const δ
  have hg : ∀ i : I,
      condensedGrad2 α₁ α₂ α₃ β₁ β₂ β₃ v (0, i) =
        2 * α₁ i * v (0, i) + α₃ i * v (2, i) - β₁ i ∧
      condensedGrad2 α₁ α₂ α₃ β₁ β₂ β₃ v (1, i) =
        2 * α₂ i * v (1, i) + α₃ i * v (2, i) - β₂ i ∧
      condensedGrad2 α₁ α₂ α₃ β₁ β₂ β₃ v (2, i) =
        2 * α₁ i * v (2, i) + 2 * α₂ i * v (2, i) +
          α₃ i * (v (0, i) + v (1, i)) - β₃ i := fun i ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [condensedGrad2] <;> ring
  convert htot using 1
  · ext z; simp only [condensedLoss2, dotProduct_add, Pi.add_apply, Pi.sub_apply]
  · ext dv; simp only [add_apply, sub_apply, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, dotCLM_apply,
      blockProjCLM_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, (hg _).1,
      (hg _).2.1, (hg _).2.2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [smul_eq_mul]; ring

/-- Exact second-order Fréchet derivative of `condensedLoss2` (`HasFDerivAt` of `condensedGrad2`)
with $3 \times 3$ block-diagonal Hessian `condensedHess2`. -/
theorem hasFDerivAt_condensedGrad2 {I : Type*} [Fintype I] [DecidableEq I]
    (α₁ α₂ α₃ β₁ β₂ β₃ : I → ℝ) (v : Fin 3 × I → ℝ) :
    HasFDerivAt (condensedGrad2 α₁ α₂ α₃ β₁ β₂ β₃) (mulVecCLM (condensedHess2 α₁ α₂ α₃)) v := by
  rw [show condensedGrad2 α₁ α₂ α₃ β₁ β₂ β₃ =
      fun z ↦ condensedHess2 α₁ α₂ α₃ *ᵥ z - fun ⟨b, i⟩ ↦ ![β₁, β₂, β₃] b i from
    funext (condensedGrad2_eq_hess_mulVec_sub α₁ α₂ α₃ β₁ β₂ β₃)]
  exact hasFDerivAt_affine_mulVec_sub (condensedHess2 α₁ α₂ α₃) _ v

end SpecialCaseC2

end Papers.arxiv_2508_02681
