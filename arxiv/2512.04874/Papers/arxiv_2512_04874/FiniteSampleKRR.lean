module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Shorting Dynamics and
   Structured Kernel Regularization", arXiv:2512.04874 (v1), https://arxiv.org/abs/2512.04874.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04874.FiniteSampleGram

/-!
# Dynamic Kernel Ridge Regression on Finite Samples

Formalization of Theorem 4.3 in Section 4 of James Tian, *Shorting Dynamics and Structured
Kernel Regularization* (`arXiv:2512.04874v1`) (building on Lemma 4.1 and Proposition 4.2 in
`Papers.«arxiv-2512.04874».FiniteSampleGram`):

1. **Dynamic kernel ridge regression on finite samples**:
   uniqueness and global optimality of the KRR estimator `f_n(t) = ∑_i K_n(t, s_i) c_{n, i}`
   solving `(G_n + λ 1) c_n = y` and its strong/pointwise convergence `f_n(t) → f_∞(t)`.
2. **Telescoping resolvent path**:
   resolvent increment formula `c_N - c_0 = ∑_{k=0}^{N-1} (G_{k+1} + λ 1)⁻¹ (ΔG^{(k)} c_k)`
   with nonnegative inner-product pairings against `y` and `ΔG^{(k)} c_k`.
3. **Dynamic nuisance removal**:
   under subspace support `T_n = P_U T_n P_U` and exhaustion `⟪x, R_n x⟫ → 0` on `U`, every
   `g ∈ U` satisfies `⟪f_n, g⟫_{K_0} → 0` as `n → ∞`.

## Main declarations

* `Papers.«arxiv-2512.04874».shortingKRRCoeffs`,
  `Papers.«arxiv-2512.04874».shortingKRRCoeffs_def`,
  `Papers.«arxiv-2512.04874».shortingGramOp_add_smul_shortingKRRCoeffs`,
  `Papers.«arxiv-2512.04874».norm_shortingKRRCoeffs_le`,
  `Papers.«arxiv-2512.04874».shortingLimitKRRCoeffs`,
  `Papers.«arxiv-2512.04874».shortingLimitKRRCoeffs_def`,
  `Papers.«arxiv-2512.04874».tendsto_shortingKRRCoeffs`.
* `Papers.«arxiv-2512.04874».shortingKRRPredictor`,
  `Papers.«arxiv-2512.04874».shortingKRRPredictor_def`,
  `Papers.«arxiv-2512.04874».shortingKRRPredictor_apply`,
  `Papers.«arxiv-2512.04874».krrObjective`,
  `Papers.«arxiv-2512.04874».krrObjective_def`,
  `Papers.«arxiv-2512.04874».krrObjective_shortingKRRPredictor_le`,
  `Papers.«arxiv-2512.04874».eq_shortingKRRPredictor_of_krrObjective_eq`.
* `Papers.«arxiv-2512.04874».shortingKRRCoeffs_succ_sub`,
  `Papers.«arxiv-2512.04874».shortingKRRCoeffs_sub_zero`,
  `Papers.«arxiv-2512.04874».re_inner_shortingKRRCoeffs_step_nonneg`,
  `Papers.«arxiv-2512.04874».re_inner_residual_shortingKRRCoeffs_step_nonneg`.
* `Papers.«arxiv-2512.04874».shortingKRRAmbient`,
  `Papers.«arxiv-2512.04874».shortingKRRAmbient_def`,
  `Papers.«arxiv-2512.04874».shortingKRRAmbient_apply`,
  `Papers.«arxiv-2512.04874».shortingKRRAmbient_eq_shortingKRRPredictor`,
  `Papers.«arxiv-2512.04874».shortingLimitKRRAmbient`,
  `Papers.«arxiv-2512.04874».shortingLimitKRRAmbient_def`,
  `Papers.«arxiv-2512.04874».shortingLimitKRRAmbient_apply`,
  `Papers.«arxiv-2512.04874».tendsto_shortingKRRAmbient`,
  `Papers.«arxiv-2512.04874».tendsto_shortingKRRPredictor_apply`,
  `Papers.«arxiv-2512.04874».tendsto_inner_shortingKRRAmbient_zero`.

## Source correspondence

* `skernel.tex` (`arXiv:2512.04874v1`, `\label{sec:4}`):
  - Theorem 4.3 (`skernel.tex:806-879`, `\label{thm:4-3}`): `shortingKRRCoeffs`,
    `shortingLimitKRRCoeffs`, `tendsto_shortingKRRCoeffs`, `shortingKRRPredictor`,
    `krrObjective`, `krrObjective_shortingKRRPredictor_le`,
    `eq_shortingKRRPredictor_of_krrObjective_eq`, `shortingKRRCoeffs_succ_sub`,
    `shortingKRRCoeffs_sub_zero`, `re_inner_shortingKRRCoeffs_step_nonneg`,
    `re_inner_residual_shortingKRRCoeffs_step_nonneg`, `shortingKRRAmbient`,
    `shortingLimitKRRAmbient`, `tendsto_shortingKRRAmbient`,
    `tendsto_shortingKRRPredictor_apply`, `tendsto_inner_shortingKRRAmbient_zero`
    (with Lemma 4.1 and Proposition 4.2 formalized in `FiniteSampleGram.lean`).
-/

public section

noncomputable section

open Filter Topology InnerProductSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2512_04874

/-! ### Dynamic kernel ridge regression, resolvent path, and nuisance removal -/

section DynamicKRR

variable {𝕜 S H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- KRR coefficient vector `c_n = (G_n + λ 1)⁻¹ y` in `H^m` at shorting step `n`. -/
@[expose] def shortingKRRCoeffs (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    SampleSpace H m :=
  ContinuousLinearMap.resolventOp (shortingGramOp K T s n)
    (shortingGramOp_nonneg K T hT s n) hlam y

/-- Definitional unfolding of `shortingKRRCoeffs`. -/
theorem shortingKRRCoeffs_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    shortingKRRCoeffs K T hT s y hlam n =
      ContinuousLinearMap.resolventOp (shortingGramOp K T s n)
        (shortingGramOp_nonneg K T hT s n) hlam y := rfl

/-- Linear system characterization `(G_n + λ 1) c_n = y` for `shortingKRRCoeffs`. -/
@[simp]
theorem shortingGramOp_add_smul_shortingKRRCoeffs (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    shortingGramOp K T s n (shortingKRRCoeffs K T hT s y hlam n) +
      (lam : 𝕜) • shortingKRRCoeffs K T hT s y hlam n = y :=
  ContinuousLinearMap.apply_add_smul_resolventOp
    (shortingGramOp K T s n) (shortingGramOp_nonneg K T hT s n) hlam y

/-- Uniform norm bound `‖c_n‖ ≤ λ⁻¹ ‖y‖` for KRR coefficients along the shorting trajectory. -/
theorem norm_shortingKRRCoeffs_le (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ‖shortingKRRCoeffs K T hT s y hlam n‖ ≤ lam⁻¹ * ‖y‖ :=
  ContinuousLinearMap.norm_resolventOp_apply_le
    (shortingGramOp K T s n) (shortingGramOp_nonneg K T hT s n) hlam y

/-- Limit KRR coefficient vector `c_∞ = (G_∞ + λ 1)⁻¹ y` in `H^m`. -/
@[expose] def shortingLimitKRRCoeffs (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) :
    SampleSpace H m :=
  ContinuousLinearMap.resolventOp (shortingLimitGramOp K T hT s)
    (shortingLimitGramOp_nonneg K T hT s) hlam y

/-- Definitional unfolding of `shortingLimitKRRCoeffs`. -/
theorem shortingLimitKRRCoeffs_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) :
    shortingLimitKRRCoeffs K T hT s y hlam =
      ContinuousLinearMap.resolventOp (shortingLimitGramOp K T hT s)
        (shortingLimitGramOp_nonneg K T hT s) hlam y := rfl

/-- Strong convergence `c_n → c_∞` of the KRR coefficient vectors in `H^m`. -/
theorem tendsto_shortingKRRCoeffs (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (shortingKRRCoeffs K T hT s y hlam) atTop
      (𝓝 (shortingLimitKRRCoeffs K T hT s y hlam)) :=
  ContinuousLinearMap.tendsto_resolventOp_of_tendsto_pointwise
    (shortingGramOp_nonneg K T hT s) (shortingLimitGramOp_nonneg K T hT s) hlam
    (tendsto_shortingGramOp_apply K T hT s) y

/-- KRR estimator `f_n = ∑ i, kerFun (shortingKernel K T n) (s i) c_{n, i}` in
`RKHS.OfKernel (shortingKernel K T n)`. -/
@[expose] def shortingKRRPredictor (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    [Fact (shortingKernel K T n).PosSemidef] :
    RKHS.OfKernel (shortingKernel K T n) :=
  ∑ i : Fin m, RKHS.kerFun (RKHS.OfKernel (shortingKernel K T n)) (s i)
    ((shortingKRRCoeffs K T hT s y hlam n).ofLp i)

/-- Definitional unfolding of `shortingKRRPredictor`. -/
theorem shortingKRRPredictor_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    [Fact (shortingKernel K T n).PosSemidef] :
    shortingKRRPredictor K T hT s y hlam n =
      ∑ i : Fin m, RKHS.kerFun (RKHS.OfKernel (shortingKernel K T n)) (s i)
        ((shortingKRRCoeffs K T hT s y hlam n).ofLp i) := rfl

/-- Pointwise evaluation `f_n(t) = ∑ i, K_n(t, s_i) c_{n, i}` of `shortingKRRPredictor`. -/
@[simp]
theorem shortingKRRPredictor_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    [Fact (shortingKernel K T n).PosSemidef] (t : S) :
    shortingKRRPredictor K T hT s y hlam n t =
      ∑ i : Fin m, shortingKernel K T n t (s i) ((shortingKRRCoeffs K T hT s y hlam n).ofLp i) := by
  rw [shortingKRRPredictor_def, ← RKHS.coeCLM_apply (𝕜 := 𝕜), map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RKHS.coeCLM_apply, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]

/-- Regularized empirical KRR objective `∑ i, ‖f (s i) - y_i‖² + lam * ‖f‖²`. -/
@[expose] def krrObjective {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) (lam : ℝ)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [RKHS 𝕜 F S H] (f : F) : ℝ :=
  (∑ i : Fin m, ‖f (s i) - y.ofLp i‖ ^ 2) + lam * ‖f‖ ^ 2

omit [CompleteSpace H] in
/-- Definitional unfolding of `krrObjective`. -/
theorem krrObjective_def {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) (lam : ℝ)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [RKHS 𝕜 F S H] (f : F) :
    krrObjective (𝕜 := 𝕜) s y lam f =
      (∑ i : Fin m, ‖f (s i) - y.ofLp i‖ ^ 2) + lam * ‖f‖ ^ 2 := rfl

private lemma krrObjective_expand (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    [Fact (shortingKernel K T n).PosSemidef]
    (f : RKHS.OfKernel (shortingKernel K T n)) :
    krrObjective (𝕜 := 𝕜) s y lam f =
      krrObjective (𝕜 := 𝕜) s y lam (shortingKRRPredictor K T hT s y hlam n) +
        ((∑ i : Fin m, ‖f (s i) - shortingKRRPredictor K T hT s y hlam n (s i)‖ ^ 2) +
          lam * ‖f - shortingKRRPredictor K T hT s y hlam n‖ ^ 2) := by
  set fn := shortingKRRPredictor K T hT s y hlam n
  set d := f - fn
  have hf_eq : f = fn + d := (add_sub_cancel fn f).symm
  have hsample_eq (i : Fin m) : fn (s i) - y.ofLp i =
      -((lam : 𝕜) • (shortingKRRCoeffs K T hT s y hlam n).ofLp i) := by
    have hsys := congrArg (fun v : SampleSpace H m ↦ v.ofLp i)
      (shortingGramOp_add_smul_shortingKRRCoeffs K T hT s y hlam n)
    simp only [PiLp.add_apply, PiLp.smul_apply, shortingGramOp_apply] at hsys
    rw [shortingKRRPredictor_apply, ← hsys]
    abel
  have hcross_inner :
      (∑ i : Fin m, RCLike.re ⟪fn (s i) - y.ofLp i, d (s i)⟫_𝕜) +
        lam * RCLike.re ⟪fn, d⟫_𝕜 = 0 := by
    have h1 : (∑ i : Fin m, RCLike.re ⟪fn (s i) - y.ofLp i, d (s i)⟫_𝕜) =
        -(lam * ∑ i : Fin m,
          RCLike.re ⟪(shortingKRRCoeffs K T hT s y hlam n).ofLp i, d (s i)⟫_𝕜) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsample_eq i, inner_neg_left, inner_smul_left, RCLike.conj_ofReal, map_neg,
        RCLike.re_ofReal_mul]
    have h2 : RCLike.re ⟪fn, d⟫_𝕜 =
        ∑ i : Fin m, RCLike.re ⟪(shortingKRRCoeffs K T hT s y hlam n).ofLp i, d (s i)⟫_𝕜 := by
      dsimp only [fn]
      rw [shortingKRRPredictor_def, sum_inner, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RKHS.kerFun_inner]
    rw [h1, h2]
    ring
  have hterm_sq (i : Fin m) :
      ‖f (s i) - y.ofLp i‖ ^ 2 =
        ‖fn (s i) - y.ofLp i‖ ^ 2 + 2 * RCLike.re ⟪fn (s i) - y.ofLp i, d (s i)⟫_𝕜 +
          ‖d (s i)‖ ^ 2 := by
    have hrew : f (s i) - y.ofLp i = (fn (s i) - y.ofLp i) + d (s i) := by
      simp only [d, RKHS.coe_sub, Pi.sub_apply]
      abel
    rw [hrew, norm_add_sq (𝕜 := 𝕜)]
  have hnorm_sq : ‖f‖ ^ 2 = ‖fn‖ ^ 2 + 2 * RCLike.re ⟪fn, d⟫_𝕜 + ‖d‖ ^ 2 := by
    rw [hf_eq, norm_add_sq (𝕜 := 𝕜)]
  simp only [krrObjective_def]
  simp_rw [hterm_sq, Finset.sum_add_distrib, ← Finset.mul_sum, hnorm_sq]
  have hd_val (i : Fin m) : d (s i) = f (s i) - fn (s i) := by simp [d]
  simp_rw [hd_val]
  calc (∑ x, ‖fn (s x) - y.ofLp x‖ ^ 2 +
          2 * ∑ x, RCLike.re ⟪fn (s x) - y.ofLp x, f (s x) - fn (s x)⟫_𝕜 +
          ∑ x, ‖f (s x) - fn (s x)‖ ^ 2) +
        lam * (‖fn‖ ^ 2 + 2 * RCLike.re ⟪fn, d⟫_𝕜 + ‖d‖ ^ 2)
      = (∑ x, ‖fn (s x) - y.ofLp x‖ ^ 2 + lam * ‖fn‖ ^ 2) +
          ((∑ x, ‖f (s x) - fn (s x)‖ ^ 2 + lam * ‖d‖ ^ 2) +
            2 * ((∑ x, RCLike.re ⟪fn (s x) - y.ofLp x, f (s x) - fn (s x)⟫_𝕜) +
              lam * RCLike.re ⟪fn, d⟫_𝕜)) := by ring
    _ = (∑ x, ‖fn (s x) - y.ofLp x‖ ^ 2 + lam * ‖fn‖ ^ 2) +
          (∑ x, ‖f (s x) - fn (s x)‖ ^ 2 + lam * ‖d‖ ^ 2) := by
        have hcross' : (∑ x, RCLike.re ⟪fn (s x) - y.ofLp x, f (s x) - fn (s x)⟫_𝕜) +
            lam * RCLike.re ⟪fn, d⟫_𝕜 = 0 := by
          simpa [hd_val] using hcross_inner
        rw [hcross', mul_zero, add_zero]

/-- Variational KRR optimality: `shortingKRRPredictor K T hT s y hlam n` globally minimizes
`krrObjective s y lam` over `RKHS.OfKernel (shortingKernel K T n)`. -/
theorem krrObjective_shortingKRRPredictor_le (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    [Fact (shortingKernel K T n).PosSemidef]
    (f : RKHS.OfKernel (shortingKernel K T n)) :
    krrObjective (𝕜 := 𝕜) s y lam (shortingKRRPredictor K T hT s y hlam n) ≤
      krrObjective (𝕜 := 𝕜) s y lam f := by
  rw [krrObjective_expand K T hT s y hlam n f]
  have h1 : 0 ≤ ∑ i : Fin m, ‖f (s i) - shortingKRRPredictor K T hT s y hlam n (s i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ lam * ‖f - shortingKRRPredictor K T hT s y hlam n‖ ^ 2 :=
    mul_nonneg hlam.le (sq_nonneg _)
  linarith

/-- Strict uniqueness of the KRR minimizer: any `f : RKHS.OfKernel (shortingKernel K T n)`
attaining `krrObjective s y lam f = krrObjective s y lam (shortingKRRPredictor ...)` equals
`shortingKRRPredictor K T hT s y hlam n`. -/
theorem eq_shortingKRRPredictor_of_krrObjective_eq
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    [Fact (shortingKernel K T n).PosSemidef]
    {f : RKHS.OfKernel (shortingKernel K T n)}
    (heq : krrObjective (𝕜 := 𝕜) s y lam f =
      krrObjective (𝕜 := 𝕜) s y lam (shortingKRRPredictor K T hT s y hlam n)) :
    f = shortingKRRPredictor K T hT s y hlam n := by
  rw [krrObjective_expand K T hT s y hlam n f] at heq
  have h1 : 0 ≤ ∑ i : Fin m, ‖f (s i) - shortingKRRPredictor K T hT s y hlam n (s i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ lam * ‖f - shortingKRRPredictor K T hT s y hlam n‖ ^ 2 :=
    mul_nonneg hlam.le (sq_nonneg _)
  have hnorm_zero : ‖f - shortingKRRPredictor K T hT s y hlam n‖ ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))

/-- Single-step KRR coefficient difference:
`c_{k+1} - c_k = (G_{k+1} + λ 1)⁻¹ (ΔG^{(k)} c_k)`. -/
theorem shortingKRRCoeffs_succ_sub (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    shortingKRRCoeffs K T hT s y hlam (k + 1) - shortingKRRCoeffs K T hT s y hlam k =
      ContinuousLinearMap.resolventOp (shortingGramOp K T s (k + 1))
        (shortingGramOp_nonneg K T hT s (k + 1)) hlam
        (shortingResidualGramOp K T s k (shortingKRRCoeffs K T hT s y hlam k)) := by
  have hid := congrArg (fun L : SampleSpace H m →L[𝕜] SampleSpace H m ↦ L y)
    (ContinuousLinearMap.resolventOp_sub_resolventOp'
      (shortingGramOp_nonneg K T hT s (k + 1)) (shortingGramOp_nonneg K T hT s k) hlam)
  simp only [sub_apply, ContinuousLinearMap.comp_apply] at hid
  rw [← shortingKRRCoeffs_def K T hT s y hlam (k + 1),
    ← shortingKRRCoeffs_def K T hT s y hlam k,
    ← sub_apply, shortingGramOp_sub_succ K T hT s k] at hid
  exact hid

/-- Telescoping KRR coefficient path:
`c_N - c_0 = ∑ k ∈ Finset.range N, (G_{k+1} + λ 1)⁻¹ (ΔG^{(k)} c_k)`. -/
theorem shortingKRRCoeffs_sub_zero (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    shortingKRRCoeffs K T hT s y hlam N - shortingKRRCoeffs K T hT s y hlam 0 =
      ∑ k ∈ Finset.range N,
        ContinuousLinearMap.resolventOp (shortingGramOp K T s (k + 1))
          (shortingGramOp_nonneg K T hT s (k + 1)) hlam
          (shortingResidualGramOp K T s k (shortingKRRCoeffs K T hT s y hlam k)) := by
  have hsum : (∑ k ∈ Finset.range N,
      ContinuousLinearMap.resolventOp (shortingGramOp K T s (k + 1))
        (shortingGramOp_nonneg K T hT s (k + 1)) hlam
        (shortingResidualGramOp K T s k (shortingKRRCoeffs K T hT s y hlam k))) =
      ∑ k ∈ Finset.range N,
        (shortingKRRCoeffs K T hT s y hlam (k + 1) - shortingKRRCoeffs K T hT s y hlam k) :=
    Finset.sum_congr rfl fun k _ ↦ (shortingKRRCoeffs_succ_sub K T hT s y hlam k).symm
  rw [hsum, Finset.sum_range_sub (shortingKRRCoeffs K T hT s y hlam) N]

/-- Nonnegativity of each resolvent step paired against `y`:
`0 ≤ RCLike.re ⟪y, (G_{k+1} + λ 1)⁻¹ (ΔG^{(k)} c_k)⟫_𝕜`. -/
theorem re_inner_shortingKRRCoeffs_step_nonneg (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 ≤ RCLike.re ⟪y, ContinuousLinearMap.resolventOp (shortingGramOp K T s (k + 1))
      (shortingGramOp_nonneg K T hT s (k + 1)) hlam
      (shortingResidualGramOp K T s k (shortingKRRCoeffs K T hT s y hlam k))⟫_𝕜 := by
  rw [← shortingKRRCoeffs_succ_sub K T hT s y hlam k]
  have hanti : ContinuousLinearMap.resolventOp (shortingGramOp K T s k)
      (shortingGramOp_nonneg K T hT s k) hlam ≤
      ContinuousLinearMap.resolventOp (shortingGramOp K T s (k + 1))
        (shortingGramOp_nonneg K T hT s (k + 1)) hlam :=
    ContinuousLinearMap.resolventOp_antitone
      (shortingGramOp_nonneg K T hT s (k + 1)) (shortingGramOp_nonneg K T hT s k)
      (shortingGramOp_succ_le K T hT s k) hlam
  simpa [shortingKRRCoeffs_def] using
    (ContinuousLinearMap.le_def.mp hanti).re_inner_nonneg_right y

/-- Nonnegativity of each resolvent step paired against `ΔG^{(k)} c_k`:
`0 ≤ RCLike.re ⟪ΔG^{(k)} c_k, (G_{k+1} + λ 1)⁻¹ (ΔG^{(k)} c_k)⟫_𝕜`. -/
theorem re_inner_residual_shortingKRRCoeffs_step_nonneg
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 ≤ RCLike.re ⟪shortingResidualGramOp K T s k (shortingKRRCoeffs K T hT s y hlam k),
      ContinuousLinearMap.resolventOp (shortingGramOp K T s (k + 1))
        (shortingGramOp_nonneg K T hT s (k + 1)) hlam
        (shortingResidualGramOp K T s k (shortingKRRCoeffs K T hT s y hlam k))⟫_𝕜 :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (ContinuousLinearMap.resolventOp_nonneg (shortingGramOp K T s (k + 1))
      (shortingGramOp_nonneg K T hT s (k + 1)) hlam)).re_inner_nonneg_right _

/-- Canonical realization `u_n = R_n (V_X c_n)` of the `n`-th KRR estimator inside the ambient
initial RKHS `RKHS.OfKernel K`. -/
@[expose] def shortingKRRAmbient (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    RKHS.OfKernel K :=
  shortingSeq T n (samplingOp K s (shortingKRRCoeffs K T hT s y hlam n))

/-- Definitional unfolding of `shortingKRRAmbient`. -/
theorem shortingKRRAmbient_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    shortingKRRAmbient K T hT s y hlam n =
      shortingSeq T n (samplingOp K s (shortingKRRCoeffs K T hT s y hlam n)) := rfl

/-- Pointwise evaluation of `shortingKRRAmbient`, agreeing identically with
`shortingKRRPredictor`. -/
@[simp]
theorem shortingKRRAmbient_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (t : S) :
    shortingKRRAmbient K T hT s y hlam n t =
      ∑ i : Fin m, shortingKernel K T n t (s i) ((shortingKRRCoeffs K T hT s y hlam n).ofLp i) := by
  refine ext_inner_left 𝕜 fun h ↦ ?_
  rw [← RKHS.kerFun_inner, ← RKHS.canonicalFeatureMap_def]
  change ⟪RKHS.canonicalFeatureMap K t h,
    shortingSeq T n (samplingOp K s (shortingKRRCoeffs K T hT s y hlam n))⟫_𝕜 =
    ⟪h, ∑ i : Fin m, shortingKernel K T n t (s i)
      ((shortingKRRCoeffs K T hT s y hlam n).ofLp i)⟫_𝕜
  rw [samplingOp_apply, map_sum, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shortingKernel_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- Function-level equality between `shortingKRRAmbient` in `RKHS.OfKernel K` and
`shortingKRRPredictor` in `RKHS.OfKernel (shortingKernel K T n)`. -/
theorem shortingKRRAmbient_eq_shortingKRRPredictor
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    [Fact (shortingKernel K T n).PosSemidef] (t : S) :
    shortingKRRAmbient K T hT s y hlam n t = shortingKRRPredictor K T hT s y hlam n t := by
  rw [shortingKRRAmbient_apply, shortingKRRPredictor_apply]

/-- Canonical limit realization `u_∞ = R_∞ (V_X c_∞)` inside `RKHS.OfKernel K`. -/
@[expose] def shortingLimitKRRAmbient (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) :
    RKHS.OfKernel K :=
  shortingLimit T hT (samplingOp K s (shortingLimitKRRCoeffs K T hT s y hlam))

/-- Definitional unfolding of `shortingLimitKRRAmbient`. -/
theorem shortingLimitKRRAmbient_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) :
    shortingLimitKRRAmbient K T hT s y hlam =
      shortingLimit T hT (samplingOp K s (shortingLimitKRRCoeffs K T hT s y hlam)) := rfl

/-- Pointwise evaluation of `shortingLimitKRRAmbient` in terms of `K_∞` and `c_∞`. -/
@[simp]
theorem shortingLimitKRRAmbient_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) (t : S) :
    shortingLimitKRRAmbient K T hT s y hlam t =
      ∑ i : Fin m,
        shortingLimitKernel K T hT t (s i) ((shortingLimitKRRCoeffs K T hT s y hlam).ofLp i) := by
  refine ext_inner_left 𝕜 fun h ↦ ?_
  rw [← RKHS.kerFun_inner, ← RKHS.canonicalFeatureMap_def]
  change ⟪RKHS.canonicalFeatureMap K t h,
    shortingLimit T hT (samplingOp K s (shortingLimitKRRCoeffs K T hT s y hlam))⟫_𝕜 =
    ⟪h, ∑ i : Fin m, shortingLimitKernel K T hT t (s i)
      ((shortingLimitKRRCoeffs K T hT s y hlam).ofLp i)⟫_𝕜
  rw [samplingOp_apply, map_sum, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shortingLimitKernel_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

/-- Strong convergence `u_n → u_∞` of the ambient KRR estimators in `RKHS.OfKernel K`. -/
theorem tendsto_shortingKRRAmbient (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (shortingKRRAmbient K T hT s y hlam) atTop
      (𝓝 (shortingLimitKRRAmbient K T hT s y hlam)) := by
  set v := fun n ↦ samplingOp K s (shortingKRRCoeffs K T hT s y hlam n)
  set vinf := samplingOp K s (shortingLimitKRRCoeffs K T hT s y hlam)
  have hv_lim : Tendsto v atTop (𝓝 vinf) :=
    ((samplingOp K s).continuous.tendsto _).comp (tendsto_shortingKRRCoeffs K T hT s y hlam)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hle (n : ℕ) :
      ‖shortingKRRAmbient K T hT s y hlam n - shortingLimitKRRAmbient K T hT s y hlam‖ ≤
        ‖v n - vinf‖ + ‖shortingSeq T n vinf - shortingLimit T hT vinf‖ := by
    have hsplit : shortingKRRAmbient K T hT s y hlam n - shortingLimitKRRAmbient K T hT s y hlam =
        shortingSeq T n (v n - vinf) + (shortingSeq T n vinf - shortingLimit T hT vinf) := by
      simp [shortingKRRAmbient_def, shortingLimitKRRAmbient_def, v, vinf, map_sub]
    have hop_le : ‖shortingSeq T n (v n - vinf)‖ ≤ 1 * ‖v n - vinf‖ := by
      refine (shortingSeq T n).le_opNorm _ |>.trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hpos : (shortingSeq T n).IsPositive :=
        ContinuousLinearMap.nonneg_iff_isPositive.mp (shortingSeq_nonneg T hT n)
      refine hpos.opNorm_le_of_re_inner_le zero_le_one fun z ↦ ?_
      have hle1 : 0 ≤ RCLike.re ⟪(1 - shortingSeq T n) z, z⟫_𝕜 :=
        (ContinuousLinearMap.le_def.mp (shortingSeq_le_one T hT n)).re_inner_nonneg_left z
      rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow, RCLike.ofReal_re] at hle1
      linarith
    rw [one_mul] at hop_le
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_left hop_le _)
  have hzero : Tendsto (fun n ↦ ‖v n - vinf‖ + ‖shortingSeq T n vinf - shortingLimit T hT vinf‖)
      atTop (𝓝 (0 + 0)) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hv_lim).add
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_shortingSeq_apply T hT vinf))
  rw [add_zero] at hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun _ ↦ norm_nonneg _) hle

/-- Pointwise convergence `f_n(t) → f_∞(t)` for every `t : S`. -/
theorem tendsto_shortingKRRPredictor_apply
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam)
    [∀ n, Fact (shortingKernel K T n).PosSemidef] (t : S) :
    Tendsto (fun n ↦ shortingKRRPredictor K T hT s y hlam n t) atTop
      (𝓝 (shortingLimitKRRAmbient K T hT s y hlam t)) := by
  have hrew : (fun n ↦ shortingKRRPredictor K T hT s y hlam n t) =
      fun n ↦ RKHS.eval (RKHS.OfKernel K) t (shortingKRRAmbient K T hT s y hlam n) :=
    funext fun n ↦ by rw [← shortingKRRAmbient_eq_shortingKRRPredictor, RKHS.eval_apply]
  rw [hrew, ← RKHS.eval_apply t]
  exact ((RKHS.eval (RKHS.OfKernel K) t).continuous.tendsto _).comp
    (tendsto_shortingKRRAmbient K T hT s y hlam)

/-- Dynamic nuisance removal: under subspace support `T_n = P_U T_n P_U` and exhaustion
`⟪x, R_n x⟫ → 0` on `U`, every `g ∈ U` satisfies `⟪f_n, g⟫_{K_0} → 0` as `n → ∞`. -/
theorem tendsto_inner_shortingKRRAmbient_zero
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    (U : Submodule 𝕜 (RKHS.OfKernel K)) [CompleteSpace U]
    (T : ℕ → RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) (hT : ∀ n ≥ 1, 0 ≤ T n ∧ T n ≤ 1)
    (hTU : ∀ n ≥ 1, T n = U.starProjection ∘L T n ∘L U.starProjection)
    (hexh : ∀ x ∈ U, Tendsto (fun n ↦ ⟪x, shortingSeq T n x⟫_𝕜) atTop (𝓝 0))
    {m : ℕ} (s : Fin m → S) (y : SampleSpace H m) {lam : ℝ} (hlam : 0 < lam)
    {g : RKHS.OfKernel K} (hg : g ∈ U) :
    Tendsto (fun n ↦ ⟪shortingKRRAmbient K T hT s y hlam n, g⟫_𝕜) atTop (𝓝 0) := by
  have hadj (n : ℕ) :
      ⟪shortingKRRAmbient K T hT s y hlam n, g⟫_𝕜 =
        ⟪samplingOp K s (shortingKRRCoeffs K T hT s y hlam n), shortingSeq T n g⟫_𝕜 := by
    have hsa : IsSelfAdjoint (shortingSeq T n) := isSelfAdjoint_shortingSeq T hT n
    rw [shortingKRRAmbient_def, ← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa]
  simp_rw [hadj]
  set C : ℝ := ‖samplingOp K s‖ * (lam⁻¹ * ‖y‖)
  have hnorm_le (n : ℕ) :
      ‖⟪samplingOp K s (shortingKRRCoeffs K T hT s y hlam n), shortingSeq T n g⟫_𝕜‖ ≤
        C * ‖shortingSeq T n g‖ := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc ‖samplingOp K s (shortingKRRCoeffs K T hT s y hlam n)‖
        ≤ ‖samplingOp K s‖ * ‖shortingKRRCoeffs K T hT s y hlam n‖ :=
          (samplingOp K s).le_opNorm _
      _ ≤ ‖samplingOp K s‖ * (lam⁻¹ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (norm_shortingKRRCoeffs_le K T hT s y hlam n) (norm_nonneg _)
  have hRg_zero : Tendsto (fun n ↦ shortingSeq T n g) atTop (𝓝 0) := by
    have hlim := tendsto_shortingSeq_apply T hT g
    rw [shortingLimit_eq_starProjection_orthogonal U T hT hTU hexh,
      Submodule.starProjection_apply,
      (Uᗮ : Submodule 𝕜 (RKHS.OfKernel K)).orthogonalProjectionOnto_eq_zero_iff.mpr
        (U.le_orthogonal_orthogonal hg),
      Submodule.coe_zero] at hlim
    exact hlim
  have hzero : Tendsto (fun n ↦ C * ‖shortingSeq T n g‖) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hRg_zero.norm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ norm_nonneg _) hnorm_le)

end DynamicKRR

end Papers.arxiv_2512_04874

end
