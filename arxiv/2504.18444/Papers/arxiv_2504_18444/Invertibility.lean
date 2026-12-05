module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinay Kanakeri, Aritra Mitra,
   "Boosting-Enabled Robust System Identification of Partially Observed LTI Systems Under
   Heavy-Tailed Noise", arXiv:2504.18444 (v1), https://arxiv.org/abs/2504.18444. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_18444.Preliminaries

/-!
# Heavy-Tailed Noise/Excitation Models and Lemma 1 (Invertibility of $U_j U_j^\top$)

This module formalizes the heavy-tailed second-moment noise assumptions (Assumption 1) and
fourth-moment input excitation model,
together with Lemma 1 and its full Appendix B.1 proof from Sections 2, 4, and Appendix B.1 of
`arXiv:2504.18444v1`.

## Main declarations

- `Papers.arxiv_2504_18444.IsSecondMomentSeq`,
  `Papers.arxiv_2504_18444.IsFourthMomentInputSeq`,
  `Papers.arxiv_2504_18444.jointCoordFamily`,
  `Papers.arxiv_2504_18444.AreMutuallyIndepSeqs`:
  zero-mean isotropic second-moment stochastic sequences, fourth-moment
  input excitation sequences, and mutual independence across rollout and
  time-step random vectors.
- `Papers.arxiv_2504_18444.bucketInputMatrix_mul_transpose_eq_sum_vecMulVec`,
  `Papers.arxiv_2504_18444.minEigenvalue_last_slice_le_bucketInputMatrix_mul_transpose`:
  decomposition
  $U_j U_j^\top = \sum_{t=0}^{T-1} \sum_{l=1}^M \hat{u}_t^{(l)} (\hat{u}_t^{(l)})^\top$
  and Weyl lower bound $\lambda_{\min}(U_j U_j^\top) \ge
  \lambda_{\min}(\sum_{l=1}^M \hat{u}_{T-1}^{(l)} (\hat{u}_{T-1}^{(l)})^\top)$ (Appendix B.1).
- `Papers.arxiv_2504_18444.matrixExpectation_last_stackVec_vecMulVec`,
  `Papers.arxiv_2504_18444.eqn_den_1`,
  `Papers.arxiv_2504_18444.expectation_frobenius_norm_sq_last_stackVec_vecMulVec_le`,
  `Papers.arxiv_2504_18444.eqn_den_2`,
  `Papers.arxiv_2504_18444.lemma_invertibility`:
  Appendix B.1 equations `\label{eqn:den_1}` and `\label{eqn:den_2}`, and Lemma 1.

## Source correspondence

- `arXiv_V1.tex` (`arXiv:2504.18444v1`):
  - Assumption 1 (`\label{eqn:noise_model}`, L187–190) and `\label{eqn:input_model}` (L199–203):
    `IsSecondMomentSeq`, `IsFourthMomentInputSeq`, `AreMutuallyIndepSeqs`,
    `IsSecondMomentSeq.matrixExpectation_vecMulVec_self`,
    `IsFourthMomentInputSeq.pow_four_le`.
  - Lemma 1 (`\label{lemma:invertibility}`, L307–309) and Appendix B.1 (`\label{eqn:den_1}`,
    L412–449):
    `bucketInputMatrix_mul_transpose_eq_sum_vecMulVec`,
    `minEigenvalue_last_slice_le_bucketInputMatrix_mul_transpose`,
    `matrixExpectation_last_stackVec_vecMulVec`, `eqn_den_1`,
    `expectation_frobenius_norm_sq_last_stackVec_vecMulVec_le`, `eqn_den_2`,
    `lemma_invertibility`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix BigOperators RealInnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_18444

/-! ### 1. Heavy-Tailed Second-Moment Noise and Fourth-Moment Input Excitation Hypotheses -/

section StochasticHypotheses

variable {Ω : Type*} [MeasurableSpace Ω] {M T d d₁ d₂ m : ℕ}

private lemma integrable_finset_sum_set {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq :
        (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
          fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_set {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq :
        (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
          fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    have hint_s : ∀ i ∈ s, Integrable (f i) P :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_set s hint_s), Finset.sum_insert ha, ih hint_s]

private lemma integrable_pow_four_of_memLp_four {f : Ω → ℝ} {P : Measure Ω}
    (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ (f ω) ^ 4) P := by
  have h4 := hf.integrable_norm_rpow (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat] at h4
  refine h4.congr (Eventually.of_forall fun ω ↦ ?_)
  have hpow : |f ω| ^ (4 : ℝ) = (f ω) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact Even.pow_abs (by decide) _
  simpa [Real.norm_eq_abs] using hpow

private lemma memLp_two_mul_of_memLp_four {f g : Ω → ℝ} {P : Measure Ω}
    (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ f ω * g ω) P :=
    hf.aestronglyMeasurable.mul hg.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hf4 := integrable_pow_four_of_memLp_four hf
  have hg4 := integrable_pow_four_of_memLp_four hg
  refine (hf4.add hg4).mono' (hmeas.pow 2) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  have halg :
      (f ω) ^ 4 + (g ω) ^ 4 - (f ω * g ω) ^ 2 =
        ((f ω) ^ 2 - (g ω) ^ 2) ^ 2 + (f ω * g ω) ^ 2 := by ring
  linarith [sq_nonneg ((f ω) ^ 2 - (g ω) ^ 2), sq_nonneg (f ω * g ω)]

/-- A bucket-indexed collection of random vectors
$z : \Omega \to \mathrm{Fin}\, M \to \mathrm{Fin}\, T \to \mathrm{Fin}\, d \to \mathbb{R}$
satisfies Assumption 1 (`\label{eqn:noise_model}`, L187–190) with variance scale $\sigma \ge 0$ if
its entries are measurable and square-integrable with zero mean, isotropic covariance
$\mathbb{E}[z_t^{(l)} (z_t^{(l)})^\top] = \sigma^2 I_d$, and mutual independence across rollouts
$l \in \mathrm{Fin}\, M$ and time steps $(l, t) \in \mathrm{Fin}\, M \times \mathrm{Fin}\, T$. -/
def IsSecondMomentSeq (P : Measure Ω)
    (z : Ω → Fin M → Fin T → Fin d → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧
    (∀ l t a, Measurable (fun ω ↦ z ω l t a)) ∧
    (∀ l t a, MemLp (fun ω ↦ z ω l t a) 2 P) ∧
    (∀ l t a, ∫ ω, z ω l t a ∂P = 0) ∧
    (∀ l t a b, ∫ ω, z ω l t a * z ω l t b ∂P = if a = b then σ ^ 2 else 0) ∧
    iIndepFun (fun l ω ↦ z ω l) P ∧
    iIndepFun (fun (lt : Fin M × Fin T) ω ↦ z ω lt.1 lt.2) P

/-- Unfolding theorem for `IsSecondMomentSeq`. -/
theorem isSecondMomentSeq_def (P : Measure Ω)
    (z : Ω → Fin M → Fin T → Fin d → ℝ) (σ : ℝ) :
    IsSecondMomentSeq P z σ ↔
      0 ≤ σ ∧
        (∀ l t a, Measurable (fun ω ↦ z ω l t a)) ∧
        (∀ l t a, MemLp (fun ω ↦ z ω l t a) 2 P) ∧
        (∀ l t a, ∫ ω, z ω l t a ∂P = 0) ∧
        (∀ l t a b, ∫ ω, z ω l t a * z ω l t b ∂P = if a = b then σ ^ 2 else 0) ∧
        iIndepFun (fun l ω ↦ z ω l) P ∧
        iIndepFun (fun (lt : Fin M × Fin T) ω ↦ z ω lt.1 lt.2) P := Iff.rfl

/-- Under `IsSecondMomentSeq P z σ`, the covariance matrix of $z_t^{(l)}$ is $\sigma^2 I_d$
(`\label{eqn:noise_model}`, L189; `\label{eqn:input_model}`, L201). -/
theorem IsSecondMomentSeq.matrixExpectation_vecMulVec_self {P : Measure Ω}
    {z : Ω → Fin M → Fin T → Fin d → ℝ} {σ : ℝ}
    (hz : IsSecondMomentSeq P z σ) (l : Fin M) (t : Fin T) :
    matrixExpectation P (fun ω ↦ vecMulVec (z ω l t) (z ω l t)) =
      (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext a b
  rw [matrixExpectation_apply]
  simp only [vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  exact hz.2.2.2.2.1 l t a b

/-- Under `IsSecondMomentSeq P z σ`, $\mathbb{E}[\|z_t^{(l)}\|_2^2] = d \sigma^2$. -/
theorem IsSecondMomentSeq.integral_sum_sq {P : Measure Ω}
    {z : Ω → Fin M → Fin T → Fin d → ℝ} {σ : ℝ}
    (hz : IsSecondMomentSeq P z σ) (l : Fin M) (t : Fin T) :
    (∫ ω, (∑ a : Fin d, (z ω l t a) ^ 2) ∂P) = (d : ℝ) * σ ^ 2 := by
  have hint : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun ω ↦ (z ω l t a) ^ 2) P :=
    fun a _ ↦ (hz.2.2.1 l t a).integrable_sq
  rw [integral_finset_sum_set Finset.univ hint]
  have hcoord : ∀ a : Fin d, (∫ ω, (z ω l t a) ^ 2 ∂P) = σ ^ 2 := by
    intro a
    have h1 := hz.2.2.2.2.1 l t a a
    simpa [sq] using h1
  simp [hcoord]

/-- An input sequence $u : \Omega \to \mathrm{Fin}\, M \to \mathrm{Fin}\, T \to \mathrm{Fin}\, m \to
\mathbb{R}$ satisfies the fourth-moment excitation model (`\label{eqn:input_model}`, L199–202) with
second-moment scale $\sigma_u \ge 0$ and fourth-moment scale $\tilde{\sigma}_u \ge 0$ if it
satisfies `IsSecondMomentSeq P u σ_u` and each coordinate $u_t^{(l)}(a)$ has finite fourth moment
$\mathbb{E}[(u_t^{(l)}(a))^4] = \tilde{\sigma}_u^4$. -/
def IsFourthMomentInputSeq (P : Measure Ω)
    (u : Ω → Fin M → Fin T → Fin m → ℝ) (σ_u σ_tilde_u : ℝ) : Prop :=
  IsSecondMomentSeq P u σ_u ∧
    0 ≤ σ_tilde_u ∧
    (∀ l t a, MemLp (fun ω ↦ u ω l t a) 4 P) ∧
    (∀ l t a, ∫ ω, (u ω l t a) ^ 4 ∂P = σ_tilde_u ^ 4)

/-- Unfolding theorem for `IsFourthMomentInputSeq`. -/
theorem isFourthMomentInputSeq_def (P : Measure Ω)
    (u : Ω → Fin M → Fin T → Fin m → ℝ) (σ_u σ_tilde_u : ℝ) :
    IsFourthMomentInputSeq P u σ_u σ_tilde_u ↔
      IsSecondMomentSeq P u σ_u ∧
        0 ≤ σ_tilde_u ∧
        (∀ l t a, MemLp (fun ω ↦ u ω l t a) 4 P) ∧
        (∀ l t a, ∫ ω, (u ω l t a) ^ 4 ∂P = σ_tilde_u ^ 4) := Iff.rfl

/-- Jensen inequality $\sigma_u^4 \le \tilde{\sigma}_u^4$ for any nonempty fourth-moment input
sequence on a probability space (Appendix B.1, step `(e)`). -/
theorem IsFourthMomentInputSeq.pow_four_le {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero M] [NeZero T] [NeZero m]
    {u : Ω → Fin M → Fin T → Fin m → ℝ} {σ_u σ_tilde_u : ℝ}
    (hu : IsFourthMomentInputSeq P u σ_u σ_tilde_u) :
    σ_u ^ 4 ≤ σ_tilde_u ^ 4 := by
  let l₀ : Fin M := ⟨0, NeZero.pos M⟩
  let t₀ : Fin T := ⟨0, NeZero.pos T⟩
  let a₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hmem4 : MemLp (fun ω ↦ u ω l₀ t₀ a₀) 4 P := hu.2.2.1 l₀ t₀ a₀
  have hmem2_sq : MemLp (fun ω ↦ (u ω l₀ t₀ a₀) ^ 2) 2 P := by
    have hmul := memLp_two_mul_of_memLp_four hmem4 hmem4
    simpa [sq] using hmul
  have hvar_nonneg : 0 ≤ variance (fun ω ↦ (u ω l₀ t₀ a₀) ^ 2) P :=
    variance_nonneg _ P
  rw [variance_eq_sub hmem2_sq] at hvar_nonneg
  have hE2 : (∫ ω, (u ω l₀ t₀ a₀) ^ 2 ∂P) = σ_u ^ 2 := by
    have h := hu.1.2.2.2.2.1 l₀ t₀ a₀ a₀
    simpa [sq] using h
  have hE4 : (∫ ω, ((fun ω' ↦ u ω' l₀ t₀ a₀ ^ 2) ^ 2) ω ∂P) = σ_tilde_u ^ 4 := by
    have h := hu.2.2.2 l₀ t₀ a₀
    simpa [Pi.pow_apply, show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using h
  rw [hE2, hE4] at hvar_nonneg
  linarith [show (σ_u ^ 2) ^ 2 = σ_u ^ 4 by ring]

/-- Combined `(Fin M × Fin T) ⊕ (Fin M × Fin T)`-indexed scalar family of coordinate random
variables from two bucket sequences `z₁` (coordinate `a`) and `z₂` (coordinate `b`). -/
def jointCoordFamily
    (z₁ : Ω → Fin M → Fin T → Fin d₁ → ℝ)
    (z₂ : Ω → Fin M → Fin T → Fin d₂ → ℝ)
    (a : Fin d₁) (b : Fin d₂) :
    (Fin M × Fin T) ⊕ (Fin M × Fin T) → Ω → ℝ
  | Sum.inl lt => fun ω ↦ z₁ ω lt.1 lt.2 a
  | Sum.inr lt => fun ω ↦ z₂ ω lt.1 lt.2 b

omit [MeasurableSpace Ω] in
/-- Function-level evaluation of `jointCoordFamily` on `Sum.inl`. -/
@[simp]
theorem jointCoordFamily_inl_eq
    (z₁ : Ω → Fin M → Fin T → Fin d₁ → ℝ)
    (z₂ : Ω → Fin M → Fin T → Fin d₂ → ℝ)
    (a : Fin d₁) (b : Fin d₂) (lt : Fin M × Fin T) :
    jointCoordFamily z₁ z₂ a b (Sum.inl lt) = fun ω ↦ z₁ ω lt.1 lt.2 a := by rfl

omit [MeasurableSpace Ω] in
/-- Function-level evaluation of `jointCoordFamily` on `Sum.inr`. -/
@[simp]
theorem jointCoordFamily_inr_eq
    (z₁ : Ω → Fin M → Fin T → Fin d₁ → ℝ)
    (z₂ : Ω → Fin M → Fin T → Fin d₂ → ℝ)
    (a : Fin d₁) (b : Fin d₂) (lt : Fin M × Fin T) :
    jointCoordFamily z₁ z₂ a b (Sum.inr lt) = fun ω ↦ z₂ ω lt.1 lt.2 b := by rfl

omit [MeasurableSpace Ω] in
/-- Pointwise evaluation of `jointCoordFamily` on `Sum.inl`. -/
theorem jointCoordFamily_inl
    (z₁ : Ω → Fin M → Fin T → Fin d₁ → ℝ)
    (z₂ : Ω → Fin M → Fin T → Fin d₂ → ℝ)
    (a : Fin d₁) (b : Fin d₂) (lt : Fin M × Fin T) (ω : Ω) :
    jointCoordFamily z₁ z₂ a b (Sum.inl lt) ω = z₁ ω lt.1 lt.2 a := by rfl

omit [MeasurableSpace Ω] in
/-- Pointwise evaluation of `jointCoordFamily` on `Sum.inr`. -/
theorem jointCoordFamily_inr
    (z₁ : Ω → Fin M → Fin T → Fin d₁ → ℝ)
    (z₂ : Ω → Fin M → Fin T → Fin d₂ → ℝ)
    (a : Fin d₁) (b : Fin d₂) (lt : Fin M × Fin T) (ω : Ω) :
    jointCoordFamily z₁ z₂ a b (Sum.inr lt) ω = z₂ ω lt.1 lt.2 b := by rfl

/-- Two bucket vector sequences `z₁` and `z₂` are mutually independent across all rollouts and time
steps (`\label{eqn:noise_model}`, L187, L203) when any time-step vector of `z₁` is independent of
any time-step vector of `z₂` and the combined coordinate families `jointCoordFamily z₁ z₂ a b` are
mutually independent (`iIndepFun`). -/
def AreMutuallyIndepSeqs (P : Measure Ω)
    (z₁ : Ω → Fin M → Fin T → Fin d₁ → ℝ)
    (z₂ : Ω → Fin M → Fin T → Fin d₂ → ℝ) : Prop :=
  (∀ l₁ t₁ l₂ t₂, IndepFun (fun ω ↦ z₁ ω l₁ t₁) (fun ω ↦ z₂ ω l₂ t₂) P) ∧
    (∀ a b, iIndepFun (jointCoordFamily z₁ z₂ a b) P)

/-- Unfolding theorem for `AreMutuallyIndepSeqs`. -/
theorem areMutuallyIndepSeqs_def (P : Measure Ω)
    (z₁ : Ω → Fin M → Fin T → Fin d₁ → ℝ)
    (z₂ : Ω → Fin M → Fin T → Fin d₂ → ℝ) :
    AreMutuallyIndepSeqs P z₁ z₂ ↔
      (∀ l₁ t₁ l₂ t₂, IndepFun (fun ω ↦ z₁ ω l₁ t₁) (fun ω ↦ z₂ ω l₂ t₂) P) ∧
        (∀ a b, iIndepFun (jointCoordFamily z₁ z₂ a b) P) := Iff.rfl

end StochasticHypotheses

/-! ### 2. Proof of Lemma 1 (`\label{lemma:invertibility}`, Appendix B.1) -/

section LemmaInvertibility

variable {Ω : Type*} [MeasurableSpace Ω] {M T m : ℕ}

/-- Algebraic decomposition of $U_j U_j^\top$ as the sum of outer products of stacked input columns
$\hat{u}_t^{(l)}$ across time steps $t \in \mathrm{Fin}\, T$ and rollouts $l \in \mathrm{Fin}\, M$
(Appendix B.1, L419–420):
$U_j U_j^\top = \sum_{t \in \mathrm{Fin}\, T} \sum_{l \in \mathrm{Fin}\, M}
\hat{u}_t^{(l)} (\hat{u}_t^{(l)})^\top$. -/
theorem bucketInputMatrix_mul_transpose_eq_sum_vecMulVec
    (u : Fin M → Fin T → Fin m → ℝ) :
    bucketInputMatrix u * (bucketInputMatrix u)ᵀ =
      ∑ t : Fin T, ∑ l : Fin M, vecMulVec (rolloutStackVec (u l) t) (rolloutStackVec (u l) t) := by
  ext ka kb
  simp only [Matrix.mul_apply, Matrix.transpose_apply, bucketInputMatrix_apply,
    Matrix.sum_apply, vecMulVec_apply, rolloutStackVec_def]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- For each time step $t \in \mathrm{Fin}\, T$, the time-slice Gram matrix
$\sum_{l \in \mathrm{Fin}\, M} \hat{u}_t^{(l)} (\hat{u}_t^{(l)})^\top$ is positive semidefinite
(Appendix B.1, L422). -/
theorem posSemidef_sum_vecMulVec_rolloutStackVec
    (u : Fin M → Fin T → Fin m → ℝ) (t : Fin T) :
    (∑ l : Fin M, vecMulVec (rolloutStackVec (u l) t) (rolloutStackVec (u l) t)).PosSemidef :=
  posSemidef_sum Finset.univ fun l _ ↦ posSemidef_vecMulVec_self (rolloutStackVec (u l) t)

/-- For each time step $t \in \mathrm{Fin}\, T$, the time-slice Gram matrix
$\sum_{l \in \mathrm{Fin}\, M} \hat{u}_t^{(l)} (\hat{u}_t^{(l)})^\top$ is Hermitian. -/
theorem isHermitian_sum_vecMulVec_rolloutStackVec
    (u : Fin M → Fin T → Fin m → ℝ) (t : Fin T) :
    (∑ l : Fin M, vecMulVec (rolloutStackVec (u l) t) (rolloutStackVec (u l) t)).IsHermitian :=
  (posSemidef_sum_vecMulVec_rolloutStackVec u t).isHermitian

/-- The bucket Gram matrix $U_j U_j^\top$ is positive semidefinite. -/
theorem posSemidef_bucketInputMatrix_mul_transpose
    (u : Fin M → Fin T → Fin m → ℝ) :
    (bucketInputMatrix u * (bucketInputMatrix u)ᵀ).PosSemidef := by
  rw [bucketInputMatrix_mul_transpose_eq_sum_vecMulVec]
  exact posSemidef_sum Finset.univ fun t _ ↦ posSemidef_sum_vecMulVec_rolloutStackVec u t

/-- The bucket Gram matrix $U_j U_j^\top$ is Hermitian. -/
theorem isHermitian_bucketInputMatrix_mul_transpose
    (u : Fin M → Fin T → Fin m → ℝ) :
    (bucketInputMatrix u * (bucketInputMatrix u)ᵀ).IsHermitian :=
  (posSemidef_bucketInputMatrix_mul_transpose u).isHermitian

/-- Last time index $T - 1 \in \mathrm{Fin}\, T$ for `[NeZero T]`. -/
def lastTimeIndex [NeZero T] : Fin T :=
  ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩

/-- Unfolding lemma for `lastTimeIndex`. -/
theorem lastTimeIndex_def [NeZero T] :
    (lastTimeIndex : Fin T) = ⟨T - 1, Nat.sub_lt (NeZero.pos T) Nat.one_pos⟩ := by rfl

/-- Value of `lastTimeIndex`. -/
@[simp]
theorem lastTimeIndex_val [NeZero T] : (lastTimeIndex : Fin T).1 = T - 1 := by rfl

/-- Weyl lower bound from Appendix B.1 (L421–425):
$\lambda_{\min}(U_j U_j^\top) \ge
\lambda_{\min}(\sum_{l \in \mathrm{Fin}\, M} \hat{u}_{T-1}^{(l)} (\hat{u}_{T-1}^{(l)})^\top)$. -/
theorem minEigenvalue_last_slice_le_bucketInputMatrix_mul_transpose
    [NeZero T] [NeZero m] (u : Fin M → Fin T → Fin m → ℝ) :
    (isHermitian_sum_vecMulVec_rolloutStackVec u lastTimeIndex).minEigenvalue ≤
      (isHermitian_bucketInputMatrix_mul_transpose u).minEigenvalue := by
  let S : Fin T → Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ :=
    fun t ↦ ∑ l : Fin M, vecMulVec (rolloutStackVec (u l) t) (rolloutStackVec (u l) t)
  let R : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ :=
    ∑ t ∈ Finset.univ.erase (lastTimeIndex : Fin T), S t
  have hR_psd : R.PosSemidef :=
    posSemidef_sum _ fun t _ ↦ posSemidef_sum_vecMulVec_rolloutStackVec u t
  have hS_herm : (S lastTimeIndex).IsHermitian :=
    isHermitian_sum_vecMulVec_rolloutStackVec u lastTimeIndex
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hdecomp : bucketInputMatrix u * (bucketInputMatrix u)ᵀ = S lastTimeIndex + R := by
    rw [bucketInputMatrix_mul_transpose_eq_sum_vecMulVec]
    exact (Finset.add_sum_erase Finset.univ S (Finset.mem_univ lastTimeIndex)).symm
  have hR_nonneg : 0 ≤ hR_herm.minEigenvalue :=
    (hR_herm.posSemidef_iff_minEigenvalue_nonneg).mp hR_psd
  have hadd := hS_herm.le_minEigenvalue_add hR_herm
  rw [(hS_herm.add hR_herm).minEigenvalue_congr hdecomp.symm
    (isHermitian_bucketInputMatrix_mul_transpose u)] at hadd
  linarith

/-- At the last time index $t = T - 1$, $\hat{u}_{T-1}^{(l)}(k, a) = u_{T - 1 - k}^{(l)}(a)$ for
every $(k, a) \in \mathrm{Fin}\, T \times \mathrm{Fin}\, m$. -/
theorem rolloutStackVec_lastTimeIndex_apply [NeZero T]
    (u : Fin T → Fin m → ℝ) (ka : Fin T × Fin m) :
    rolloutStackVec u lastTimeIndex ka =
      u ⟨T - 1 - ka.1.1, by omega⟩ ka.2 := by
  rw [rolloutStackVec_apply]
  have hle : ka.1.1 ≤ (lastTimeIndex : Fin T).1 := by
    rw [lastTimeIndex_val]
    omega
  simp only [hle, ↓reduceDIte]
  rfl

/-- Expected outer product of the last stacked input column $\hat{u}_{T-1}^{(l)}$ is
$\sigma_u^2 I_{mT}$ (Appendix B.1, L429):
$\mathbb{E}[\hat{u}_{T-1}^{(l)} (\hat{u}_{T-1}^{(l)})^\top] = \sigma_u^2 I_{mT}$. -/
theorem matrixExpectation_last_stackVec_vecMulVec {P : Measure Ω}
    [NeZero T] {u : Ω → Fin M → Fin T → Fin m → ℝ} {σ_u : ℝ}
    (hu : IsSecondMomentSeq P u σ_u) (l : Fin M) :
    matrixExpectation P
        (fun ω ↦ vecMulVec (rolloutStackVec (u ω l) lastTimeIndex)
          (rolloutStackVec (u ω l) lastTimeIndex)) =
      (σ_u ^ 2) • (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) := by
  ext ka kb
  rw [matrixExpectation_apply]
  simp only [vecMulVec_apply, rolloutStackVec_lastTimeIndex_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  let t₁ : Fin T := ⟨T - 1 - ka.1.1, by omega⟩
  let t₂ : Fin T := ⟨T - 1 - kb.1.1, by omega⟩
  by_cases hk : ka.1 = kb.1
  · have ht : t₁ = t₂ := by
      ext
      dsimp only [t₁, t₂]
      rw [hk]
    have hite : (if ka = kb then σ_u ^ 2 else 0) = if ka.2 = kb.2 then σ_u ^ 2 else 0 := by
      by_cases h2 : ka.2 = kb.2
      · have hprod : ka = kb := Prod.ext hk h2
        simp only [hprod, ↓reduceIte]
      · have hprod : ka ≠ kb := fun h ↦ h2 (congrArg Prod.snd h)
        simp only [hprod, h2, ↓reduceIte]
    rw [hite]
    simpa [t₁, t₂, ht] using hu.2.2.2.2.1 l t₁ ka.2 kb.2
  · have hne_prod : ka ≠ kb := fun h ↦ hk (congrArg Prod.fst h)
    have ht_ne : (l, t₁) ≠ (l, t₂) := by
      intro hlt
      have ht_eq : T - 1 - ka.1.1 = T - 1 - kb.1.1 :=
        congrArg Fin.val (Prod.mk.inj hlt).2
      apply hk
      ext
      have h1 := ka.1.2
      have h2 := kb.1.2
      omega
    have hind_vec : IndepFun (fun ω ↦ u ω l t₁) (fun ω ↦ u ω l t₂) P :=
      hu.2.2.2.2.2.2.indepFun ht_ne
    have hind_coord :
        IndepFun (fun ω ↦ u ω l t₁ ka.2) (fun ω ↦ u ω l t₂ kb.2) P :=
      hind_vec.comp (measurable_pi_apply ka.2) (measurable_pi_apply kb.2)
    simp only [hne_prod, ↓reduceIte]
    change (∫ ω, ((fun ω' ↦ u ω' l t₁ ka.2) * (fun ω' ↦ u ω' l t₂ kb.2)) ω ∂P) = 0
    rw [hind_coord.integral_mul_eq_mul_integral
      (hu.2.1 l t₁ ka.2).aestronglyMeasurable (hu.2.1 l t₂ kb.2).aestronglyMeasurable,
      hu.2.2.2.1 l t₁ ka.2, zero_mul]

/-- Centred Gram matrix perturbation $X \triangleq
\sum_{l \in \mathrm{Fin}\, M} \hat{u}_{T-1}^{(l)} (\hat{u}_{T-1}^{(l)})^\top - M \sigma_u^2 I_{mT}$
from Appendix B.1 (`\label{eqn:den_1}`, L427–430). -/
def lastSliceCenteredPerturbation [NeZero T]
    (u : Fin M → Fin T → Fin m → ℝ) (σ_u : ℝ) :
    Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ :=
  (∑ l : Fin M,
      vecMulVec (rolloutStackVec (u l) lastTimeIndex) (rolloutStackVec (u l) lastTimeIndex)) -
    ((M : ℝ) * σ_u ^ 2) • (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)

/-- Unfolding lemma for `lastSliceCenteredPerturbation`. -/
theorem lastSliceCenteredPerturbation_def [NeZero T]
    (u : Fin M → Fin T → Fin m → ℝ) (σ_u : ℝ) :
    lastSliceCenteredPerturbation u σ_u =
      (∑ l : Fin M,
          vecMulVec (rolloutStackVec (u l) lastTimeIndex) (rolloutStackVec (u l) lastTimeIndex)) -
        ((M : ℝ) * σ_u ^ 2) • (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) := by rfl

/-- Appendix B.1, equation `\label{eqn:den_1}` (L427–430):
$\sum_{l \in \mathrm{Fin}\, M} \hat{u}_{T-1}^{(l)} (\hat{u}_{T-1}^{(l)})^\top =
\mathbb{E}[\sum_{l \in \mathrm{Fin}\, M} \hat{u}_{T-1}^{(l)} (\hat{u}_{T-1}^{(l)})^\top] + X =
M \sigma_u^2 I_{mT} + X$. -/
theorem eqn_den_1 {P : Measure Ω} [NeZero T]
    {u : Ω → Fin M → Fin T → Fin m → ℝ} {σ_u : ℝ}
    (hu : IsSecondMomentSeq P u σ_u) (ω : Ω) :
    matrixExpectation P
        (fun ω' ↦ ∑ l : Fin M,
          vecMulVec (rolloutStackVec (u ω' l) lastTimeIndex)
            (rolloutStackVec (u ω' l) lastTimeIndex)) =
      ((M : ℝ) * σ_u ^ 2) • (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) ∧
    (∑ l : Fin M,
        vecMulVec (rolloutStackVec (u ω l) lastTimeIndex)
          (rolloutStackVec (u ω l) lastTimeIndex)) =
      ((M : ℝ) * σ_u ^ 2) • (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) +
        lastSliceCenteredPerturbation (u ω) σ_u := by
  refine ⟨?_, ?_⟩
  · rw [matrixExpectation_finset_sum P Finset.univ]
    · simp_rw [matrixExpectation_last_stackVec_vecMulVec hu]
      ext ka kb
      simp [Matrix.sum_apply, mul_assoc]
    · intro l _ ka kb
      simp only [vecMulVec_apply, rolloutStackVec_lastTimeIndex_apply]
      exact (hu.2.2.1 l ⟨T - 1 - ka.1.1, by omega⟩ ka.2).integrable_mul
        (hu.2.2.1 l ⟨T - 1 - kb.1.1, by omega⟩ kb.2)
  · rw [lastSliceCenteredPerturbation_def, add_sub_cancel]

private lemma sq_sum_sq_le_card_mul_sum_pow_four {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i : ι, (x i) ^ 2) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (x i) ^ 4 := by
  have hcs :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun _ : ι ↦ (1 : ℝ)) (fun i : ι ↦ (x i) ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    show ∀ i : ι, ((x i) ^ 2) ^ 2 = (x i) ^ 4 by intro i; ring] at hcs
  exact hcs

/-- Appendix B.1, steps `(c)–(e)` (L439–446): for each rollout $l \in \mathrm{Fin}\, M$,
$\mathbb{E}[\|\hat{u}_{T-1}^{(l)} (\hat{u}_{T-1}^{(l)})^\top\|_F^2] =
\mathbb{E}[\|\hat{u}_{T-1}^{(l)}\|_2^4] \le (mT)^2 \tilde{\sigma}_u^4$. -/
theorem expectation_frobenius_norm_sq_last_stackVec_vecMulVec_le
    {P : Measure Ω} [NeZero T]
    {u : Ω → Fin M → Fin T → Fin m → ℝ} {σ_u σ_tilde_u : ℝ}
    (hu : IsFourthMomentInputSeq P u σ_u σ_tilde_u) (l : Fin M) :
    (∫ ω,
        ‖vecMulVec (rolloutStackVec (u ω l) lastTimeIndex)
          (rolloutStackVec (u ω l) lastTimeIndex)‖ ^ 2 ∂P) ≤
      ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4 := by
  have hpoint : ∀ ω : Ω,
      ‖vecMulVec (rolloutStackVec (u ω l) lastTimeIndex)
        (rolloutStackVec (u ω l) lastTimeIndex)‖ ^ 2 ≤
        ((T * m : ℕ) : ℝ) *
          ∑ ka : Fin T × Fin m, (u ω l ⟨T - 1 - ka.1.1, by omega⟩ ka.2) ^ 4 := by
    intro ω
    rw [frobenius_norm_sq_vecMulVec, ← sq]
    have h1 := sq_sum_sq_le_card_mul_sum_pow_four
      (fun ka : Fin T × Fin m ↦ u ω l ⟨T - 1 - ka.1.1, by omega⟩ ka.2)
    have hsum2 :
        (∑ ka : Fin T × Fin m, (rolloutStackVec (u ω l) lastTimeIndex ka) ^ 2) =
          ∑ ka : Fin T × Fin m, (u ω l ⟨T - 1 - ka.1.1, by omega⟩ ka.2) ^ 2 := by
      refine Finset.sum_congr rfl fun ka _ ↦ ?_
      rw [rolloutStackVec_lastTimeIndex_apply]
    rw [hsum2]
    simpa [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using h1
  have hint_pow4 : ∀ ka : Fin T × Fin m,
      Integrable (fun ω ↦ (u ω l ⟨T - 1 - ka.1.1, by omega⟩ ka.2) ^ 4) P :=
    fun ka ↦ integrable_pow_four_of_memLp_four (hu.2.2.1 l ⟨T - 1 - ka.1.1, by omega⟩ ka.2)
  have hint_rhs :
      Integrable (fun ω ↦ ((T * m : ℕ) : ℝ) *
        ∑ ka : Fin T × Fin m, (u ω l ⟨T - 1 - ka.1.1, by omega⟩ ka.2) ^ 4) P :=
    (integrable_finset_sum_set Finset.univ fun ka _ ↦ hint_pow4 ka).const_mul _
  have hint_lhs :
      Integrable (fun ω ↦
        ‖vecMulVec (rolloutStackVec (u ω l) lastTimeIndex)
          (rolloutStackVec (u ω l) lastTimeIndex)‖ ^ 2) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦
        ‖vecMulVec (rolloutStackVec (u ω l) lastTimeIndex)
          (rolloutStackVec (u ω l) lastTimeIndex)‖ ^ 2) P := by
      have heq : (fun ω ↦
          ‖vecMulVec (rolloutStackVec (u ω l) lastTimeIndex)
            (rolloutStackVec (u ω l) lastTimeIndex)‖ ^ 2) =
          fun ω ↦ (∑ ka : Fin T × Fin m, (u ω l ⟨T - 1 - ka.1.1, by omega⟩ ka.2) ^ 2) ^ 2 := by
        ext ω
        rw [frobenius_norm_sq_vecMulVec, ← sq]
        congr 1
        refine Finset.sum_congr rfl fun ka _ ↦ ?_
        rw [rolloutStackVec_lastTimeIndex_apply]
      rw [heq]
      refine (Measurable.pow_const ?_ 2).aestronglyMeasurable
      refine Finset.measurable_sum Finset.univ fun ka _ ↦ ?_
      exact (hu.1.2.1 l ⟨T - 1 - ka.1.1, by omega⟩ ka.2).pow_const 2
    refine hint_rhs.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint ω
  have hle_int :
      (∫ ω,
          ‖vecMulVec (rolloutStackVec (u ω l) lastTimeIndex)
            (rolloutStackVec (u ω l) lastTimeIndex)‖ ^ 2 ∂P) ≤
        ∫ ω, (((T * m : ℕ) : ℝ) *
          ∑ ka : Fin T × Fin m, (u ω l ⟨T - 1 - ka.1.1, by omega⟩ ka.2) ^ 4) ∂P :=
    integral_mono hint_lhs hint_rhs hpoint
  rw [integral_const_mul, integral_finset_sum_set Finset.univ (fun ka _ ↦ hint_pow4 ka)]
    at hle_int
  have hsum_eq :
      (∑ ka : Fin T × Fin m, ∫ ω, (u ω l ⟨T - 1 - ka.1.1, by omega⟩ ka.2) ^ 4 ∂P) =
        ((T * m : ℕ) : ℝ) * σ_tilde_u ^ 4 := by
    simp_rw [hu.2.2.2]
    simp [Nat.cast_mul, mul_assoc]
  rw [hsum_eq] at hle_int
  refine hle_int.trans_eq ?_
  push_cast
  ring

/-- Appendix B.1, equation `\label{eqn:den_2}` (L431–438): for any $\gamma > 0$,
$\mathbb{E}[\|X\|_F^2] \le M (mT)^2 \tilde{\sigma}_u^4$ and
$\mathbb{P}(\|X\|_F^2 \ge \gamma^2) \le M (mT)^2 \tilde{\sigma}_u^4 / \gamma^2$. -/
theorem eqn_den_2 {P : Measure Ω} [IsProbabilityMeasure P] [NeZero T]
    {u : Ω → Fin M → Fin T → Fin m → ℝ} {σ_u σ_tilde_u : ℝ}
    (hu : IsFourthMomentInputSeq P u σ_u σ_tilde_u) :
    (∫ ω, ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2 ∂P) ≤
        (M : ℝ) * ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4 ∧
      ∀ {γ : ℝ}, 0 < γ →
        P.real {ω | γ ^ 2 ≤ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2} ≤
          ((M : ℝ) * ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4) / γ ^ 2 := by
  let Y : Fin M → Ω → Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ :=
    fun l ω ↦ vecMulVec (rolloutStackVec (u ω l) lastTimeIndex)
      (rolloutStackVec (u ω l) lastTimeIndex)
  have hY_memLp : ∀ l ∈ (Finset.univ : Finset (Fin M)), ∀ ka kb,
      MemLp (fun ω ↦ Y l ω ka kb) 2 P := by
    intro l _ ka kb
    have heq : (fun ω ↦ Y l ω ka kb) =
        fun ω ↦ u ω l ⟨T - 1 - ka.1.1, by omega⟩ ka.2 *
          u ω l ⟨T - 1 - kb.1.1, by omega⟩ kb.2 := by
      ext ω
      dsimp only [Y]
      rw [vecMulVec_apply, rolloutStackVec_lastTimeIndex_apply, rolloutStackVec_lastTimeIndex_apply]
    rw [heq]
    exact memLp_two_mul_of_memLp_four
      (hu.2.2.1 l ⟨T - 1 - ka.1.1, by omega⟩ ka.2)
      (hu.2.2.1 l ⟨T - 1 - kb.1.1, by omega⟩ kb.2)
  have hY_indep : ∀ ka kb,
      Set.Pairwise ((Finset.univ : Finset (Fin M)) : Set (Fin M)) fun l₁ l₂ ↦
        IndepFun (fun ω ↦ Y l₁ ω ka kb) (fun ω ↦ Y l₂ ω ka kb) P := by
    intro ka kb l₁ _ l₂ _ hne
    have hind : IndepFun (fun ω ↦ u ω l₁) (fun ω ↦ u ω l₂) P :=
      hu.1.2.2.2.2.2.1.indepFun hne
    let φ : (Fin T → Fin m → ℝ) → ℝ :=
      fun ul ↦ ul ⟨T - 1 - ka.1.1, by omega⟩ ka.2 * ul ⟨T - 1 - kb.1.1, by omega⟩ kb.2
    have hφ : Measurable φ := by
      have h1 : Measurable (fun ul : Fin T → Fin m → ℝ ↦ ul ⟨T - 1 - ka.1.1, by omega⟩ ka.2) :=
        (measurable_pi_apply ka.2).comp (measurable_pi_apply _)
      have h2 : Measurable (fun ul : Fin T → Fin m → ℝ ↦ ul ⟨T - 1 - kb.1.1, by omega⟩ kb.2) :=
        (measurable_pi_apply kb.2).comp (measurable_pi_apply _)
      exact h1.mul h2
    have hcomp := hind.comp hφ hφ
    have heq₁ : (fun ω ↦ Y l₁ ω ka kb) = φ ∘ (fun ω ↦ u ω l₁) := by
      ext ω
      dsimp only [Y, φ, Function.comp_apply]
      rw [vecMulVec_apply, rolloutStackVec_lastTimeIndex_apply, rolloutStackVec_lastTimeIndex_apply]
    have heq₂ : (fun ω ↦ Y l₂ ω ka kb) = φ ∘ (fun ω ↦ u ω l₂) := by
      ext ω
      dsimp only [Y, φ, Function.comp_apply]
      rw [vecMulVec_apply, rolloutStackVec_lastTimeIndex_apply, rolloutStackVec_lastTimeIndex_apply]
    rw [heq₁, heq₂]
    exact hcomp
  have hX_eq_var :
      (∫ ω, ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2 ∂P) =
        matrixVar P (fun ω ↦ ∑ l : Fin M, Y l ω) := by
    have hY_exp : ∀ l : Fin M,
        matrixExpectation P (Y l) =
          (σ_u ^ 2) • (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) :=
      fun l ↦ matrixExpectation_last_stackVec_vecMulVec hu.1 l
    have hexp :
        matrixExpectation P (fun ω ↦ ∑ l : Fin M, Y l ω) =
          ((M : ℝ) * σ_u ^ 2) • (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ) := by
      rw [matrixExpectation_finset_sum P Finset.univ]
      · simp_rw [hY_exp]
        ext ka kb
        simp [Matrix.sum_apply, mul_assoc]
      · intro l hl ka kb
        exact (hY_memLp l hl ka kb).integrable one_le_two
    rw [matrixVar_def, hexp]
    rfl
  have hvar_sum :
      matrixVar P (fun ω ↦ ∑ l : Fin M, Y l ω) = ∑ l : Fin M, matrixVar P (Y l) :=
    matrixVar_sum Finset.univ Y hY_memLp hY_indep
  have hvar_le : ∀ l : Fin M,
      matrixVar P (Y l) ≤ ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4 := by
    intro l
    rw [matrixVar_eq_expectation_norm_sq_sub (hY_memLp l (Finset.mem_univ l))]
    have hnonneg : 0 ≤ ‖matrixExpectation P (Y l)‖ ^ 2 := sq_nonneg _
    linarith [expectation_frobenius_norm_sq_last_stackVec_vecMulVec_le hu l]
  have hE_le :
      (∫ ω, ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2 ∂P) ≤
        (M : ℝ) * ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4 := by
    rw [hX_eq_var, hvar_sum]
    have hsum_le :
        ∑ l : Fin M, matrixVar P (Y l) ≤
          ∑ _l : Fin M, (((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4) :=
      Finset.sum_le_sum fun l _ ↦ hvar_le l
    simpa [mul_assoc] using hsum_le
  refine ⟨hE_le, fun {γ} hγ ↦ ?_⟩
  have hX_memLp : ∀ ka kb,
      MemLp (fun ω ↦ lastSliceCenteredPerturbation (u ω) σ_u ka kb) 2 P := by
    intro ka kb
    have heq : (fun ω ↦ lastSliceCenteredPerturbation (u ω) σ_u ka kb) =
        ((∑ l : Fin M, fun ω ↦ Y l ω ka kb) -
          fun _ ↦
            (((M : ℝ) * σ_u ^ 2) •
              (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)) ka kb) := by
      ext ω
      simp [lastSliceCenteredPerturbation_def, Y, Matrix.sum_apply]
    rw [heq]
    exact (memLp_finsetSum' Finset.univ fun l hl ↦ hY_memLp l hl ka kb).sub (memLp_const _)
  have hint_X : Integrable (fun ω ↦ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2) P :=
    integrable_frobenius_norm_sq P hX_memLp
  exact (measureReal_frobenius_norm_sq_ge_le P hint_X hγ).trans
    (div_le_div_of_nonneg_right hE_le (sq_nonneg γ))

/-- Any real scalar multiple of the identity matrix is Hermitian. -/
theorem isHermitian_smul_one {I : Type*} [DecidableEq I] (c : ℝ) :
    (c • (1 : Matrix I I ℝ)).IsHermitian := by
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- The minimum eigenvalue of $c I$ is $c$. -/
theorem minEigenvalue_smul_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (c : ℝ) :
    (isHermitian_smul_one (I := I) c).minEigenvalue = c := by
  let hA := isHermitian_smul_one (I := I) c
  obtain ⟨i, hi⟩ := hA.isLeast_range_eigenvalues_minEigenvalue.1
  refine hi.symm.trans ?_
  have hv := hA.mulVec_eigenvectorBasis i
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  have hne : (hA.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have hnorm := hA.eigenvectorBasis.norm_eq_one i
    rw [show hA.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact (smul_left_injective ℝ hne hv).symm

/-- Deterministic invertibility and inverse spectral-norm bound when the centred perturbation $X$
satisfies $\|X\|_F^2 < (M \sigma_u^2 / 2)^2$ (Appendix B.1, L446–449). -/
theorem minEigenvalue_and_inv_bound_of_lastSliceCenteredPerturbation_lt
    [NeZero M] [NeZero T] [NeZero m]
    (u : Fin M → Fin T → Fin m → ℝ) {σ_u : ℝ} (hσ_u : 0 < σ_u)
    (hlt : ‖lastSliceCenteredPerturbation u σ_u‖ ^ 2 < ((M : ℝ) * σ_u ^ 2 / 2) ^ 2) :
    (M : ℝ) * σ_u ^ 2 / 2 ≤
        (isHermitian_bucketInputMatrix_mul_transpose u).minEigenvalue ∧
      IsUnit (bucketInputMatrix u * (bucketInputMatrix u)ᵀ) ∧
      spectralNorm (bucketInputMatrix u * (bucketInputMatrix u)ᵀ)⁻¹ ≤
        2 / ((M : ℝ) * σ_u ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let γ : ℝ := (M : ℝ) * σ_u ^ 2 / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hnorm_le : ‖lastSliceCenteredPerturbation u σ_u‖ ≤ γ := by
    by_contra hgt
    push Not at hgt
    have hsq_lt : γ ^ 2 < ‖lastSliceCenteredPerturbation u σ_u‖ ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos hγ_pos, abs_of_nonneg (norm_nonneg _)])
    dsimp only [γ] at hsq_lt
    linarith
  have hspec_le : spectralNorm (lastSliceCenteredPerturbation u σ_u) ≤ γ :=
    (spectralNorm_le_frobenius_norm _).trans hnorm_le
  let S_last :=
    ∑ l : Fin M, vecMulVec (rolloutStackVec (u l) lastTimeIndex)
      (rolloutStackVec (u l) lastTimeIndex)
  let M_id : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ :=
    ((M : ℝ) * σ_u ^ 2) • (1 : Matrix (Fin T × Fin m) (Fin T × Fin m) ℝ)
  have hS_herm : S_last.IsHermitian :=
    isHermitian_sum_vecMulVec_rolloutStackVec u lastTimeIndex
  have hMid_herm : M_id.IsHermitian :=
    isHermitian_smul_one ((M : ℝ) * σ_u ^ 2)
  have hMid_min : hMid_herm.minEigenvalue = (M : ℝ) * σ_u ^ 2 :=
    minEigenvalue_smul_one ((M : ℝ) * σ_u ^ 2)
  have hweyl := hS_herm.abs_minEigenvalue_sub_le_l2_opNorm hMid_herm
  change |hS_herm.minEigenvalue - hMid_herm.minEigenvalue| ≤
    spectralNorm (S_last - M_id) at hweyl
  rw [hMid_min] at hweyl
  have hS_ge : (M : ℝ) * σ_u ^ 2 / 2 ≤ hS_herm.minEigenvalue := by
    have habs := (abs_le.mp (hweyl.trans hspec_le)).1
    dsimp only [γ] at habs
    linarith
  have hU_ge :
      (M : ℝ) * σ_u ^ 2 / 2 ≤
        (isHermitian_bucketInputMatrix_mul_transpose u).minEigenvalue :=
    hS_ge.trans (minEigenvalue_last_slice_le_bucketInputMatrix_mul_transpose u)
  have hU_posDef : (bucketInputMatrix u * (bucketInputMatrix u)ᵀ).PosDef :=
    ((isHermitian_bucketInputMatrix_mul_transpose u).posDef_iff_minEigenvalue_pos).mpr
      (hγ_pos.trans_le hU_ge)
  have hU_unit : IsUnit (bucketInputMatrix u * (bucketInputMatrix u)ᵀ) :=
    hU_posDef.isUnit
  have hinv_norm :
      spectralNorm (bucketInputMatrix u * (bucketInputMatrix u)ᵀ)⁻¹ ≤
        2 / ((M : ℝ) * σ_u ^ 2) := by
    have hinv_eq := hU_posDef.l2_opNorm_inv_eq_inv_minEigenvalue
    change spectralNorm (bucketInputMatrix u * (bucketInputMatrix u)ᵀ)⁻¹ =
      (isHermitian_bucketInputMatrix_mul_transpose u).minEigenvalue⁻¹ at hinv_eq
    rw [hinv_eq, ← inv_div]
    exact inv_anti₀ hγ_pos hU_ge
  exact ⟨hU_ge, hU_unit, hinv_norm⟩

/-- Lemma 1 (`\label{lemma:invertibility}`, Section 4 L307–309 and Appendix B.1 L446–449):
fix $q \in (0, 1)$. Provided $M \ge 12 (1 / q) (mT)^2 (\tilde{\sigma}_u^4 / \sigma_u^4)$ (with
universal constant $c_1 = 12$), with probability at least $1 - q / 3$,
$\lambda_{\min}(U_j U_j^\top) \ge M \sigma_u^2 / 2$, and on this event $U_j U_j^\top$ is invertible
with $\|(U_j U_j^\top)^{-1}\|_2 \le 2 / (M \sigma_u^2)$. -/
theorem lemma_invertibility {P : Measure Ω} [IsProbabilityMeasure P]
    [NeZero M] [NeZero T] [NeZero m]
    {u : Ω → Fin M → Fin T → Fin m → ℝ} {σ_u σ_tilde_u q : ℝ}
    (hu : IsFourthMomentInputSeq P u σ_u σ_tilde_u)
    (hσ_u : 0 < σ_u) (hq₀ : 0 < q)
    (hM : 12 * (1 / q) * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) ≤ (M : ℝ)) :
    P.real {ω |
        (isHermitian_bucketInputMatrix_mul_transpose (u ω)).minEigenvalue <
          (M : ℝ) * σ_u ^ 2 / 2} ≤ q / 3 ∧
      1 - q / 3 ≤
        P.real {ω |
          (M : ℝ) * σ_u ^ 2 / 2 ≤
            (isHermitian_bucketInputMatrix_mul_transpose (u ω)).minEigenvalue ∧
          IsUnit (bucketInputMatrix (u ω) * (bucketInputMatrix (u ω))ᵀ) ∧
          spectralNorm (bucketInputMatrix (u ω) * (bucketInputMatrix (u ω))ᵀ)⁻¹ ≤
            2 / ((M : ℝ) * σ_u ^ 2)} := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  let γ : ℝ := (M : ℝ) * σ_u ^ 2 / 2
  have hγ_pos : 0 < γ := by positivity
  have hmarkov := (eqn_den_2 hu).2 hγ_pos
  have hbound_q3 :
      ((M : ℝ) * ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4) / γ ^ 2 ≤ q / 3 := by
    dsimp only [γ]
    have hσ4_pos : 0 < σ_u ^ 4 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have hM' : 12 * ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4 ≤ q * (M : ℝ) * σ_u ^ 4 := by
      have h1 :
          12 * (1 / q) * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) * (q * σ_u ^ 4) ≤
            (M : ℝ) * (q * σ_u ^ 4) :=
        mul_le_mul_of_nonneg_right hM (by positivity)
      have h2 :
          12 * (1 / q) * ((m * T : ℕ) : ℝ) ^ 2 * (σ_tilde_u ^ 4 / σ_u ^ 4) * (q * σ_u ^ 4) =
            12 * ((m * T : ℕ) : ℝ) ^ 2 * σ_tilde_u ^ 4 := by
        field_simp [hq₀.ne', hσ4_pos.ne']
      linarith
    nlinarith
  have hbad_sub :
      {ω | (isHermitian_bucketInputMatrix_mul_transpose (u ω)).minEigenvalue <
          (M : ℝ) * σ_u ^ 2 / 2} ⊆
        {ω | γ ^ 2 ≤ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2} := by
    intro ω hω
    rw [Set.mem_ofPred] at hω ⊢
    by_contra hlt
    push Not at hlt
    exact not_le_of_gt hω
      (minEigenvalue_and_inv_bound_of_lastSliceCenteredPerturbation_lt (u ω) hσ_u hlt).1
  have hbad_le :
      P.real {ω | (isHermitian_bucketInputMatrix_mul_transpose (u ω)).minEigenvalue <
          (M : ℝ) * σ_u ^ 2 / 2} ≤ q / 3 :=
    (measureReal_mono hbad_sub (measure_ne_top P _)).trans (hmarkov.trans hbound_q3)
  have hgood_sub :
      {ω | γ ^ 2 ≤ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2}ᶜ ⊆
        {ω |
          (M : ℝ) * σ_u ^ 2 / 2 ≤
            (isHermitian_bucketInputMatrix_mul_transpose (u ω)).minEigenvalue ∧
          IsUnit (bucketInputMatrix (u ω) * (bucketInputMatrix (u ω))ᵀ) ∧
          spectralNorm (bucketInputMatrix (u ω) * (bucketInputMatrix (u ω))ᵀ)⁻¹ ≤
            2 / ((M : ℝ) * σ_u ^ 2)} := by
    intro ω hω
    rw [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hω
    exact minEigenvalue_and_inv_bound_of_lastSliceCenteredPerturbation_lt (u ω) hσ_u hω
  have hX_meas : MeasurableSet {ω | γ ^ 2 ≤ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2} := by
    refine measurableSet_le measurable_const ?_
    have heq : (fun ω ↦ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2) =
        fun ω ↦ ∑ ka : Fin T × Fin m, ∑ kb : Fin T × Fin m,
          (lastSliceCenteredPerturbation (u ω) σ_u ka kb) ^ 2 := by
      ext ω
      exact frobenius_norm_sq_eq_sum_sq _
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun ka _ ↦ ?_
    refine Finset.measurable_sum Finset.univ fun kb _ ↦ ?_
    refine Measurable.pow_const ?_ 2
    simp only [lastSliceCenteredPerturbation_def, Matrix.sub_apply, Matrix.sum_apply,
      vecMulVec_apply, rolloutStackVec_lastTimeIndex_apply]
    refine (Finset.measurable_sum Finset.univ fun l _ ↦ ?_).sub measurable_const
    exact (hu.1.2.1 l ⟨T - 1 - ka.1.1, by omega⟩ ka.2).mul
      (hu.1.2.1 l ⟨T - 1 - kb.1.1, by omega⟩ kb.2)
  have hgood_ge :
      1 - q / 3 ≤
        P.real {ω |
          (M : ℝ) * σ_u ^ 2 / 2 ≤
            (isHermitian_bucketInputMatrix_mul_transpose (u ω)).minEigenvalue ∧
          IsUnit (bucketInputMatrix (u ω) * (bucketInputMatrix (u ω))ᵀ) ∧
          spectralNorm (bucketInputMatrix (u ω) * (bucketInputMatrix (u ω))ᵀ)⁻¹ ≤
            2 / ((M : ℝ) * σ_u ^ 2)} := by
    have hcompl :
        P.real {ω | γ ^ 2 ≤ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2}ᶜ =
          1 - P.real {ω | γ ^ 2 ≤ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2} := by
      rw [measureReal_compl hX_meas, probReal_univ]
    have h1 : 1 - q / 3 ≤ P.real {ω | γ ^ 2 ≤ ‖lastSliceCenteredPerturbation (u ω) σ_u‖ ^ 2}ᶜ := by
      linarith [hmarkov.trans hbound_q3]
    exact h1.trans (measureReal_mono hgood_sub (measure_ne_top P _))
  exact ⟨hbad_le, hgood_ge⟩

end LemmaInvertibility

end Papers.arxiv_2504_18444
