module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Döring, Benedikt Wille, Maximilian
   Birr, Mihail Bîrsan, Martin Slowik, "ADDQ: Adaptive Distributional Double Q-Learning",
   arXiv:2506.19478 (v1), https://arxiv.org/abs/2506.19478. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import Papers.arxiv_2506_19478.DistributionalUpdates

/-!
# Empirical Sample-Variance Distribution in Cyclic Distributional Q-Learning

Formalizes Propositions 2.2 (`\label{prop3}`, `main.tex:343-351`) and A.3 (`\label{prop1}`,
`main.tex:994-1046`) for `twoSidedBanditKernel` (`arXiv:2506.19478v1`) under standard Lean axioms:
`distQLearningStep id` empirical-measure induction, `empiricalBesselVariance`, `γ^2` scaling under
`bootstrapPushforward`, Cochran arm-independence via `argmaxArm`, repaired `γ^2`/`γ^4` laws,
and a genuine-carrier counterexample (`not_prop_a3_without_gamma_sq`) at `γ = 1/2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators

/-! ### 0. Bandit Arm Injectivity and Kernel Marginals -/

section BanditKernelMarginals

/-- Injectivity of `banditLeftArm`. -/
lemma banditLeftArm_injective {k₁ k₂ : ℕ} [NeZero k₂] :
    Function.Injective (banditLeftArm (k₁ := k₁) (k₂ := k₂)) := fun _ _ h ↦ by
  simp only [banditLeftArm_def, Prod.mk.injEq] at h; exact h.2.1

/-- Injectivity of `banditRightArm`. -/
lemma banditRightArm_injective {k₁ k₂ : ℕ} [NeZero k₁] :
    Function.Injective (banditRightArm (k₁ := k₁) (k₂ := k₂)) := fun _ _ h ↦ by
  simp only [banditRightArm_def, Prod.mk.injEq] at h; exact h.2.2

/-- Immediate reward marginal of `twoSidedBanditKernel` at state `s1`. -/
@[simp] theorem map_fst_twoSidedBanditKernel_s1 {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ)
    (a : BanditAction k₁ k₂) : (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂ .s1 a).map Prod.fst =
      gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ := by
  rw [twoSidedBanditKernel_s1, Measure.map_fst_prod]; simp

/-- Immediate reward marginal of `twoSidedBanditKernel` at state `s2`. -/
@[simp] theorem map_fst_twoSidedBanditKernel_s2 {k₁ k₂ : ℕ} (μ₁ σ₁ μ₂ σ₂ : ℝ)
    (a : BanditAction k₁ k₂) : (twoSidedBanditKernel μ₁ σ₁ μ₂ σ₂ .s2 a).map Prod.fst =
      gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩ := by
  rw [twoSidedBanditKernel_s2, Measure.map_fst_prod]; simp

end BanditKernelMarginals

/-! ### 1. Empirical Measures, `distQLearningStep` Induction, and Variance Scaling -/

section EmpiricalMeasures

/-- Uniform empirical measure `(N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (x j)`. -/
def empiricalMeasure {N : ℕ} (x : Fin N → ℝ) : Measure ℝ :=
  ((N : ℝ≥0∞)⁻¹) • ∑ j : Fin N, Measure.dirac (x j)

/-- Definitional unfolding of `empiricalMeasure`. -/
lemma empiricalMeasure_def {N : ℕ} (x : Fin N → ℝ) :
    empiricalMeasure x = ((N : ℝ≥0∞)⁻¹) • ∑ j : Fin N, Measure.dirac (x j) := (rfl)

/-- When `1 ≤ N`, `empiricalMeasure x` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    IsProbabilityMeasure (empiricalMeasure x) := ⟨by
  simp only [empiricalMeasure_def, smul_apply, sum_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N)⟩

/-- Integral of any function against `empiricalMeasure x`. -/
theorem integral_empiricalMeasure {N : ℕ} (x : Fin N → ℝ) (f : ℝ → ℝ) :
    ∫ z, f z ∂empiricalMeasure x = (N : ℝ)⁻¹ * ∑ j : Fin N, f (x j) := by
  rw [empiricalMeasure_def, integral_smul_measure, smul_eq_mul, integral_finsetSum_measure
    (fun _ _ ↦ integrable_dirac eNorm_lt_top), ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp [integral_dirac]

/-- Expectation of `id` under `empiricalMeasure x` equals `sampleMean x`. -/
@[simp] theorem integral_id_empiricalMeasure {N : ℕ} (x : Fin N → ℝ) :
    ∫ z, z ∂empiricalMeasure x = sampleMean x := by
  rw [integral_empiricalMeasure, sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]

/-- `returnVariance` of an `N`-atom empirical measure equals `N⁻¹ * sampleSumSqDev x`. -/
theorem returnVariance_empiricalMeasure {N : ℕ} (x : Fin N → ℝ) :
    returnVariance (empiricalMeasure x) = (N : ℝ)⁻¹ * sampleSumSqDev x := by
  rw [returnVariance_def, integral_id_empiricalMeasure, integral_empiricalMeasure,
    sampleSumSqDev_apply]

/-- Unnormalized empirical Bessel sample variance `(N : ℝ) * besselReturnVariance N ν`. -/
def empiricalBesselVariance (N : ℕ) (ν : Measure ℝ) : ℝ := (N : ℝ) * besselReturnVariance N ν

/-- Definitional unfolding of `empiricalBesselVariance`. -/
lemma empiricalBesselVariance_def (N : ℕ) (ν : Measure ℝ) :
    empiricalBesselVariance N ν = (N : ℝ) * besselReturnVariance N ν := (rfl)

/-- On an `N`-atom empirical measure (`1 ≤ N`), `empiricalBesselVariance` is Bessel's `S²`. -/
theorem empiricalBesselVariance_empiricalMeasure {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    empiricalBesselVariance N (empiricalMeasure x) = ((N : ℝ) - 1)⁻¹ * sampleSumSqDev x := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [empiricalBesselVariance_def, besselReturnVariance_def, returnVariance_empiricalMeasure]
  field_simp [hN0]

/-- `returnVariance ν` coincides with Mathlib's `variance id ν`. -/
theorem returnVariance_eq_variance_id (ν : Measure ℝ) : returnVariance ν = variance id ν := by
  rw [returnVariance_def, variance_eq_integral aemeasurable_id]; rfl

/-- Exact quadratic scaling of `returnVariance` under `bootstrapPushforward r γ`. -/
theorem returnVariance_bootstrapPushforward (r γ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    returnVariance (bootstrapPushforward r γ ν) = γ ^ 2 * returnVariance ν := by
  rw [returnVariance_eq_variance_id, bootstrapPushforward_def,
    variance_map aemeasurable_id (by fun_prop), Function.comp_def]
  dsimp only [id_eq]
  rw [variance_const_add (by fun_prop), variance_const_mul,
    show (fun ω : ℝ ↦ ω) = id from rfl, ← returnVariance_eq_variance_id]

/-- Exact quadratic scaling of `empiricalBesselVariance` under `bootstrapPushforward r γ`. -/
theorem empiricalBesselVariance_bootstrapPushforward (N : ℕ) (r γ : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : empiricalBesselVariance N (bootstrapPushforward r γ ν) =
      γ ^ 2 * empiricalBesselVariance N ν := by
  rw [empiricalBesselVariance_def, besselReturnVariance_def, returnVariance_bootstrapPushforward,
    empiricalBesselVariance_def, besselReturnVariance_def]; ring

end EmpiricalMeasures

section CyclicQLearningInduction

/-- Iterated `distQLearningStep id` at `saUpd` with step sizes `α_j = 1 / (j + 1)`. -/
def cyclicPairUpdate {S A : Type*} (γ : ℝ) (saUpd : S × A) (s' : S) (aStar : A)
    (x : ℕ → ℝ) (η₀ : S × A → Measure ℝ) : ℕ → S × A → Measure ℝ
  | 0 => η₀
  | n + 1 => distQLearningStep id ((1 : ℝ) / ((n : ℝ) + 1)) γ (x n)
      (cyclicPairUpdate γ saUpd s' aStar x η₀ n) saUpd s' aStar

/-- Any state-action pair other than `saUpd` is unchanged by `cyclicPairUpdate`. -/
theorem cyclicPairUpdate_of_ne {S A : Type*} (γ : ℝ) {saUpd sa : S × A} (hne : sa ≠ saUpd)
    (s' : S) (aStar : A) (x : ℕ → ℝ) (η₀ : S × A → Measure ℝ) (n : ℕ) :
    cyclicPairUpdate γ saUpd s' aStar x η₀ n sa = η₀ sa := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [cyclicPairUpdate, distQLearningStep_of_ne _ _ _ _ _ hne, ih]

/-- After `n ≥ 1` cyclic `distQLearningStep id` updates at `saUpd` with `α_j = 1 / (j + 1)` and
next-state distribution `Measure.dirac 0`, the updated estimate equals `empiricalMeasure`. -/
theorem cyclicPairUpdate_eq_empirical {S A : Type*} (γ : ℝ) {saUpd : S × A} {s' : S}
    {aStar : A} (hne : (s', aStar) ≠ saUpd) (x : ℕ → ℝ) {η₀ : S × A → Measure ℝ}
    (hη₀ : η₀ (s', aStar) = Measure.dirac 0) {n : ℕ} (hn : 1 ≤ n) :
    cyclicPairUpdate γ saUpd s' aStar x η₀ n saUpd = empiricalMeasure (fun j : Fin n ↦ x j) := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hboot : bootstrapPushforward (x m) γ (Measure.dirac 0) = Measure.dirac (x m) := by
      rw [bootstrapPushforward_def, Measure.map_dirac 0, mul_zero, add_zero]
    rw [cyclicPairUpdate, distQLearningStep_self,
      cyclicPairUpdate_of_ne γ hne s' aStar x η₀ m, hη₀, hboot]
    rcases m with _ | m
    · simp [empiricalMeasure_def]
    · rw [ih (Nat.succ_pos m), empiricalMeasure_def, empiricalMeasure_def]
      have hpos : (0 : ℝ) < (m + 1 : ℕ) + 1 := by positivity
      have hs1 : ENNReal.ofReal (1 - 1 / ((m + 1 : ℕ) + 1 : ℝ)) =
          ((m + 1 : ℕ) : ℝ≥0∞) * ((m + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [show 1 - 1 / ((m + 1 : ℕ) + 1 : ℝ) = ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ) by
            field_simp [hpos.ne']; ring,
          ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, div_eq_mul_inv]
        congr 2; norm_cast
      have hs2 : ENNReal.ofReal (1 / ((m + 1 : ℕ) + 1 : ℝ)) = ((m + 2 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hpos]; congr 1; norm_cast
      rw [hs1, hs2, smul_smul, mul_right_comm, ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (ENNReal.natCast_ne_top (m + 1)),
        one_mul, id_eq, ← smul_add]
      symm; rw [Fin.sum_univ_castSucc]; rfl

/-- Sequential exploration of all `k₁` left arms at `.s1`, updating each arm `N` times. -/
def cyclicLeftArmExplore {k₁ k₂ : ℕ} [NeZero k₂] (γ : ℝ) (N : ℕ)
    (x : Fin k₁ → Fin N → ℝ) (η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ) :
    BanditState × BanditAction k₁ k₂ → Measure ℝ :=
  (List.finRange k₁).foldl (fun η i ↦ cyclicPairUpdate γ (.s1, banditLeftArm i)
    .terminal (banditLeftArm i) (fun j ↦ if hj : j < N then x i ⟨j, hj⟩ else 0) η N) η₀

/-- Sequential exploration of all `k₂` right arms at `.s2`, updating each arm `N` times. -/
def cyclicRightArmExplore {k₁ k₂ : ℕ} [NeZero k₁] (γ : ℝ) (N : ℕ)
    (y : Fin k₂ → Fin N → ℝ) (η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ) :
    BanditState × BanditAction k₁ k₂ → Measure ℝ :=
  (List.finRange k₂).foldl (fun η j ↦ cyclicPairUpdate γ (.s2, banditRightArm j)
    .terminal (banditRightArm j) (fun n ↦ if hn : n < N then y j ⟨n, hn⟩ else 0) η N) η₀

private lemma armFoldl_invariant {k k₁ k₂ : ℕ} (s : BanditState) (hs : s ≠ .terminal)
    (arm : Fin k → BanditAction k₁ k₂) (harm : Function.Injective arm) (γ : ℝ) (N : ℕ)
    (hN : 1 ≤ N) (x : Fin k → Fin N → ℝ) (L : List (Fin k)) (hL : L.Nodup)
    (η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ)
    (hη₀ : ∀ a, η₀ (.terminal, a) = Measure.dirac 0) :
    let η := L.foldl (fun η i ↦ cyclicPairUpdate γ (s, arm i) .terminal (arm i)
      (fun j ↦ if hj : j < N then x i ⟨j, hj⟩ else 0) η N) η₀
    (∀ a, η (.terminal, a) = Measure.dirac 0) ∧ (∀ i ∈ L, η (s, arm i) = empiricalMeasure (x i)) ∧
      (∀ sa, (∀ i ∈ L, sa ≠ (s, arm i)) → η sa = η₀ sa) := by
  induction L generalizing η₀ with
  | nil => exact ⟨hη₀, by simp, fun _ _ ↦ rfl⟩
  | cons i₀ rest ih =>
    rw [List.nodup_cons] at hL
    have hne : ∀ a, (BanditState.terminal, a) ≠ (s, arm i₀) :=
      fun _ h ↦ hs ((Prod.ext_iff.mp h).1.symm)
    let η₁ := cyclicPairUpdate γ (s, arm i₀) .terminal (arm i₀)
      (fun j ↦ if hj : j < N then x i₀ ⟨j, hj⟩ else 0) η₀ N
    obtain ⟨hterm, hmem, hother⟩ := ih hL.2 η₁ fun a ↦ by
      dsimp only [η₁]; rw [cyclicPairUpdate_of_ne γ (hne a), hη₀]
    refine ⟨hterm, fun i hi ↦ ?_, fun sa hsa ↦ ?_⟩
    · rcases List.mem_cons.mp hi with rfl | hrest
      · rw [List.foldl_cons, hother (s, arm i) fun j hj hEq ↦
            hL.1 (harm (Prod.ext_iff.mp hEq).2 ▸ hj)]
        dsimp only [η₁]; rw [cyclicPairUpdate_eq_empirical γ (hne (arm i)) _ (hη₀ _) hN]
        congr 1; ext j; simp [j.isLt]
      · simpa only [List.foldl_cons] using hmem i hrest
    · rw [List.foldl_cons, hother sa fun j hj ↦ hsa j (List.mem_cons_of_mem i₀ hj)]
      exact cyclicPairUpdate_of_ne γ (hsa i₀ List.mem_cons_self) _ _ _ _ _

/-- `cyclicLeftArmExplore` yields `empiricalMeasure (x i)` at `(s1, banditLeftArm i)`. -/
theorem cyclicLeftArmExplore_eq_empirical {k₁ k₂ : ℕ} [NeZero k₂] {N : ℕ} (hN : 1 ≤ N)
    (γ : ℝ) (x : Fin k₁ → Fin N → ℝ) {η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ}
    (hη₀ : ∀ a, η₀ (.terminal, a) = Measure.dirac 0) (i : Fin k₁) :
    cyclicLeftArmExplore γ N x η₀ (.s1, banditLeftArm i) = empiricalMeasure (x i) :=
  (armFoldl_invariant .s1 (by decide) banditLeftArm banditLeftArm_injective γ N hN x
    (List.finRange k₁) (List.nodup_finRange k₁) η₀ hη₀).2.1 i (List.mem_finRange i)

/-- `cyclicRightArmExplore` yields `empiricalMeasure (y j)` at `(s2, banditRightArm j)`. -/
theorem cyclicRightArmExplore_eq_empirical {k₁ k₂ : ℕ} [NeZero k₁] {N : ℕ} (hN : 1 ≤ N)
    (γ : ℝ) (y : Fin k₂ → Fin N → ℝ) {η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ}
    (hη₀ : ∀ a, η₀ (.terminal, a) = Measure.dirac 0) (j : Fin k₂) :
    cyclicRightArmExplore γ N y η₀ (.s2, banditRightArm j) = empiricalMeasure (y j) :=
  (armFoldl_invariant .s2 (by decide) banditRightArm banditRightArm_injective γ N hN y
    (List.finRange k₂) (List.nodup_finRange k₂) η₀ hη₀).2.1 j (List.mem_finRange j)

end CyclicQLearningInduction

section ArgmaxAndCyclicTarget

private def argmaxAux {k : ℕ} (M : Fin k → ℝ) : (n : ℕ) → n < k → Fin k
  | 0, h => ⟨0, h⟩
  | n + 1, h =>
    let b := argmaxAux M n (Nat.lt_of_succ_lt h)
    if M b < M ⟨n + 1, h⟩ then ⟨n + 1, h⟩ else b

private lemma le_argmaxAux {k : ℕ} (M : Fin k → ℝ) (n : ℕ) (hn : n < k) :
    ∀ j : ℕ, (hj : j ≤ n) → M ⟨j, Nat.lt_of_le_of_lt hj hn⟩ ≤ M (argmaxAux M n hn) := by
  induction n with
  | zero => intro j hj; obtain rfl := Nat.eq_zero_of_le_zero hj; exact le_rfl
  | succ m ih =>
    intro j hj; rw [argmaxAux]; split_ifs with hlt <;> rcases Nat.eq_or_lt_of_le hj with rfl | hjm
    exacts [le_rfl, (ih _ j (Nat.lt_succ_iff.mp hjm)).trans hlt.le,
      not_lt.mp hlt, ih _ j (Nat.lt_succ_iff.mp hjm)]

private lemma measurable_argmaxAux {k : ℕ} (n : ℕ) (hn : n < k) :
    Measurable fun M : Fin k → ℝ ↦ argmaxAux M n hn := by
  induction n with
  | zero => exact measurable_const
  | succ m ih =>
    have ih' := ih (Nat.lt_of_succ_lt hn)
    have heval : Measurable fun M : Fin k → ℝ ↦ M (argmaxAux M m (Nat.lt_of_succ_lt hn)) := by
      rw [show (fun M : Fin k → ℝ ↦ M (argmaxAux M m (Nat.lt_of_succ_lt hn))) =
          fun M ↦ ∑ i : Fin k, if argmaxAux M m (Nat.lt_of_succ_lt hn) = i then M i else 0 by
        ext M; simp]
      exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
        (ih' (measurableSet_singleton i)) (measurable_pi_apply i) measurable_const
    exact Measurable.ite (measurableSet_lt heval (measurable_pi_apply _)) measurable_const ih'

/-- Measurable greedy arm selector returning the smallest maximizer of `M : Fin k → ℝ`. -/
def argmaxArm {k : ℕ} [NeZero k] (M : Fin k → ℝ) : Fin k :=
  argmaxAux M (k - 1) (Nat.pred_lt (NeZero.ne k))

/-- `argmaxArm M` maximizes `M`. -/
theorem le_argmaxArm {k : ℕ} [NeZero k] (M : Fin k → ℝ) (i : Fin k) : M i ≤ M (argmaxArm M) :=
  le_argmaxAux M (k - 1) (Nat.pred_lt (NeZero.ne k)) i.1 (Nat.le_pred_of_lt i.isLt)

/-- Measurability of `argmaxArm : (Fin k → ℝ) → Fin k`. -/
@[fun_prop] theorem measurable_argmaxArm {k : ℕ} [NeZero k] : Measurable (argmaxArm (k := k)) :=
  measurable_argmaxAux (k - 1) (Nat.pred_lt (NeZero.ne k))

/-- Cyclic target-distribution update at `(s0, "left")` via `distQLearningStep id`. -/
def cyclicTargetLeftStep {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (γ : ℝ) (N : ℕ)
    (x : Fin k₁ → Fin N → ℝ) (η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ) :
    BanditState × BanditAction k₁ k₂ → Measure ℝ :=
  let η₁ := cyclicLeftArmExplore γ N x η₀
  distQLearningStep id 1 γ 0 η₁ (.s0, banditLeftAction) .s1
    (banditLeftArm (argmaxArm (fun i : Fin k₁ ↦ ∫ z, z ∂η₁ (.s1, banditLeftArm i))))

/-- Cyclic target-distribution update at `(s0, "right")` via `distQLearningStep id`. -/
def cyclicTargetRightStep {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (γ : ℝ) (N : ℕ)
    (y : Fin k₂ → Fin N → ℝ) (η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ) :
    BanditState × BanditAction k₁ k₂ → Measure ℝ :=
  let η₁ := cyclicRightArmExplore γ N y η₀
  distQLearningStep id 1 γ 0 η₁ (.s0, banditRightAction) .s2
    (banditRightArm (argmaxArm (fun j : Fin k₂ ↦ ∫ z, z ∂η₁ (.s2, banditRightArm j))))

/-- Closed-form target return-distribution estimate at `(s0, "left")` from arm samples. -/
def cyclicTargetLeftDist {k₁ N : ℕ} [NeZero k₁] (γ : ℝ) (x : Fin k₁ → Fin N → ℝ) : Measure ℝ :=
  bootstrapPushforward 0 γ (empiricalMeasure (x (argmaxArm (fun i ↦ sampleMean (x i)))))

/-- Closed-form target return-distribution estimate at `(s0, "right")` from arm samples. -/
def cyclicTargetRightDist {k₂ N : ℕ} [NeZero k₂] (γ : ℝ) (y : Fin k₂ → Fin N → ℝ) : Measure ℝ :=
  bootstrapPushforward 0 γ (empiricalMeasure (y (argmaxArm (fun j ↦ sampleMean (y j)))))

/-- `cyclicTargetLeftStep` evaluates at `(s0, banditLeftAction)` to `cyclicTargetLeftDist`. -/
theorem cyclicTargetLeftStep_eq_cyclicTargetLeftDist {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) (x : Fin k₁ → Fin N → ℝ)
    {η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ}
    (hη₀ : ∀ a, η₀ (.terminal, a) = Measure.dirac 0) :
    cyclicTargetLeftStep γ N x η₀ (.s0, banditLeftAction) = cyclicTargetLeftDist γ x := by
  rw [cyclicTargetLeftStep, distQLearningStep_self]
  simp_rw [cyclicLeftArmExplore_eq_empirical hN γ x hη₀, integral_id_empiricalMeasure, sub_self,
    ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one, one_smul, id_eq]; rfl

/-- `cyclicTargetRightStep` evaluates at `(s0, banditRightAction)` to `cyclicTargetRightDist`. -/
theorem cyclicTargetRightStep_eq_cyclicTargetRightDist {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) (y : Fin k₂ → Fin N → ℝ)
    {η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ}
    (hη₀ : ∀ a, η₀ (.terminal, a) = Measure.dirac 0) :
    cyclicTargetRightStep γ N y η₀ (.s0, banditRightAction) = cyclicTargetRightDist γ y := by
  rw [cyclicTargetRightStep, distQLearningStep_self]
  simp_rw [cyclicRightArmExplore_eq_empirical hN γ y hη₀, integral_id_empiricalMeasure, sub_self,
    ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one, one_smul, id_eq]; rfl

/-- Bessel sample variance of `cyclicTargetLeftDist` scales by `γ^2`. -/
theorem empiricalBesselVariance_cyclicTargetLeftDist {k₁ N : ℕ} [NeZero k₁] (hN : 1 ≤ N)
    (γ : ℝ) (x : Fin k₁ → Fin N → ℝ) :
    empiricalBesselVariance N (cyclicTargetLeftDist γ x) = γ ^ 2 *
      (((N : ℝ) - 1)⁻¹ * sampleSumSqDev (x (argmaxArm (fun i ↦ sampleMean (x i))))) := by
  have := isProbabilityMeasure_empiricalMeasure hN (x (argmaxArm (fun i ↦ sampleMean (x i))))
  rw [cyclicTargetLeftDist, empiricalBesselVariance_bootstrapPushforward,
    empiricalBesselVariance_empiricalMeasure hN]

/-- Bessel sample variance of `cyclicTargetRightDist` scales by `γ^2`. -/
theorem empiricalBesselVariance_cyclicTargetRightDist {k₂ N : ℕ} [NeZero k₂] (hN : 1 ≤ N)
    (γ : ℝ) (y : Fin k₂ → Fin N → ℝ) :
    empiricalBesselVariance N (cyclicTargetRightDist γ y) = γ ^ 2 *
      (((N : ℝ) - 1)⁻¹ * sampleSumSqDev (y (argmaxArm (fun j ↦ sampleMean (y j))))) := by
  have := isProbabilityMeasure_empiricalMeasure hN (y (argmaxArm (fun j ↦ sampleMean (y j))))
  rw [cyclicTargetRightDist, empiricalBesselVariance_bootstrapPushforward,
    empiricalBesselVariance_empiricalMeasure hN]

end ArgmaxAndCyclicTarget

/-! ### 2. Independence Decomposition Across Arms -/

section ArmIndependence

private lemma indepFun_prod_left_of_indepFun_prod_right {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C)
    (hABC : IndepFun A (fun ω ↦ (B ω, C ω)) P) (hBC : IndepFun B C P) :
    IndepFun (fun ω ↦ (A ω, B ω)) C P := by
  have hAB : IndepFun A B P := hABC.comp measurable_id measurable_fst
  have hmap : P.map (fun ω ↦ ((A ω, B ω), C ω)) =
      (P.map (fun ω ↦ (A ω, B ω))).prod (P.map C) := by
    change P.map ((MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ).symm ∘
        fun ω ↦ (A ω, (B ω, C ω))) = _
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hA.prodMk (hB.prodMk hC)),
      hABC.map_prod_eq_prod_map_map hA.aemeasurable (hB.prodMk hC).aemeasurable,
      hBC.map_prod_eq_prod_map_map hB.aemeasurable hC.aemeasurable,
      (measurePreserving_prodAssoc (P.map A) (P.map B) (P.map C)).symm.map_eq,
      hAB.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hA.prodMk hB).aemeasurable hC.aemeasurable).mpr
    hmap

private lemma indepFun_argmax_sampleSumSqDev_meas {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k N : ℕ} [NeZero k] (hN : 1 ≤ N) {X : Fin k → Fin N → Ω → ℝ}
    {μ σ : ℝ} (hσ : 0 < σ) (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hXm : ∀ i j, Measurable (X i j)) (i : Fin k) :
    IndepFun (fun ω ↦ argmaxArm (fun a ↦ sampleMean (fun j ↦ X a j ω)))
      (fun ω ↦ ((N : ℝ) - 1)⁻¹ * sampleSumSqDev (fun j ↦ X i j ω)) P := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let T_i : Finset (Fin k × Fin N) := {i} ×ˢ Finset.univ
  let T_o : Finset (Fin k × Fin N) := (Finset.univ.erase i) ×ˢ Finset.univ
  have hdisj : Disjoint T_o T_i := Finset.disjoint_left.mpr fun ⟨a, _⟩ h1 h2 ↦ by
    simp only [T_o, T_i, Finset.mem_product, Finset.mem_erase, Finset.mem_singleton] at h1 h2
    exact h1.1.1 h2.1
  have hsm : Measurable (sampleMean : (Fin N → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hSm : Measurable (fun f : Fin N → ℝ ↦ ((N : ℝ) - 1)⁻¹ * sampleSumSqDev f) :=
    measurable_const.mul measurable_sampleSumSqDev
  let φ : (T_o → ℝ) → (Fin k → ℝ) := fun f a ↦ if ha : a = i then 0 else sampleMean fun j ↦
    f ⟨(a, j), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩,
      Finset.mem_univ j⟩⟩
  let g_proj : (T_i → ℝ) → (Fin N → ℝ) := fun g j ↦ g ⟨(i, j), Finset.mem_product.mpr
    ⟨Finset.mem_singleton_self i, Finset.mem_univ j⟩⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun a ↦ by
    by_cases ha : a = i <;> simp only [φ, ha, ↓reduceDIte]
    exacts [measurable_const, hsm.comp (by fun_prop)]
  have hg : Measurable g_proj := by fun_prop
  let A : Ω → Fin k → ℝ := φ ∘ fun ω (p : T_o) ↦ Function.uncurry X p.1 ω
  have hABC : IndepFun A (fun ω ↦ (sampleMean (fun j ↦ X i j ω),
      ((N : ℝ) - 1)⁻¹ * sampleSumSqDev (fun j ↦ X i j ω))) P :=
    (hind.indepFun_finset T_o T_i hdisj (fun p ↦ hXm p.1 p.2)).comp hφ
      ((hsm.comp hg).prodMk (hSm.comp hg))
  have hBC : IndepFun (fun ω ↦ sampleMean (fun j ↦ X i j ω))
      (fun ω ↦ ((N : ℝ) - 1)⁻¹ * sampleSumSqDev (fun j ↦ X i j ω)) P :=
    (indepFun_sampleMean_sampleSumSqDev_of_iIndepFun hσ (hind.precomp
      (g := fun j : Fin N ↦ (i, j)) (fun _ _ h ↦ (Prod.ext_iff.mp h).2)) (hX i)).comp
      measurable_id (measurable_const_mul _)
  have hAB_C := indepFun_prod_left_of_indepFun_prod_right
    (hφ.comp (measurable_pi_iff.mpr fun p ↦ hXm p.1.1 p.1.2))
    (hsm.comp (measurable_pi_iff.mpr fun j ↦ hXm i j))
    (hSm.comp (measurable_pi_iff.mpr fun j ↦ hXm i j)) hABC hBC
  have hmerge : Measurable (fun p : (Fin k → ℝ) × ℝ ↦ fun a ↦ if a = i then p.2 else p.1 a) :=
    measurable_pi_iff.mpr fun a ↦ by
      by_cases ha : a = i <;> simp only [ha, ↓reduceIte]
      exacts [measurable_snd, (measurable_pi_apply a).comp measurable_fst]
  have hM_C := hAB_C.comp hmerge measurable_id
  rw [show (fun p : (Fin k → ℝ) × ℝ ↦ fun a ↦ if a = i then p.2 else p.1 a) ∘ _ =
      fun ω a ↦ sampleMean (fun j ↦ X a j ω) by
    ext ω a; by_cases ha : a = i <;> simp [φ, ha]] at hM_C
  exact hM_C.comp measurable_argmaxArm measurable_id

private theorem hasLaw_argmax_besselSampleVar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k N : ℕ} [NeZero k] (hN : 2 ≤ N) {X : Fin k → Fin N → Ω → ℝ}
    {μ σ : ℝ} (hσ : 0 < σ) (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ ((N : ℝ) - 1)⁻¹ *
        sampleSumSqDev (fun j ↦ X (argmaxArm (fun a ↦ sampleMean (fun j ↦ X a j ω))) j ω))
      ((chiSquaredMeasure ((N : ℝ) - 1)).map (fun x ↦ (σ ^ 2 / ((N : ℝ) - 1)) * x)) P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let X' : Fin k → Fin N → Ω → ℝ := fun i j ↦ (hX i j).aemeasurable.mk (X i j)
  have hX'm : ∀ i j, Measurable (X' i j) := fun i j ↦ (hX i j).aemeasurable.measurable_mk
  have hX'ae : ∀ i j, X i j =ᵐ[P] X' i j := fun i j ↦ (hX i j).aemeasurable.ae_eq_mk
  have hind' : iIndepFun (Function.uncurry X') P := hind.congr (fun p ↦ hX'ae p.1 p.2)
  let M' : Fin k → Ω → ℝ := fun a ω ↦ sampleMean (fun j ↦ X' a j ω)
  let S2' : Fin k → Ω → ℝ := fun a ω ↦ ((N : ℝ) - 1)⁻¹ * sampleSumSqDev (fun j ↦ X' a j ω)
  let A' : Ω → Fin k := fun ω ↦ argmaxArm (fun a ↦ M' a ω)
  let ν : Measure ℝ := (chiSquaredMeasure ((N : ℝ) - 1)).map (fun x ↦ (σ ^ 2 / ((N : ℝ) - 1)) * x)
  have hsm : Measurable (sampleMean : (Fin N → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hA'm : Measurable A' := measurable_argmaxArm.comp
    (measurable_pi_iff.mpr fun a ↦ hsm.comp (measurable_pi_iff.mpr fun j ↦ hX'm a j))
  have hS2'm : ∀ i, Measurable (S2' i) := fun i ↦
    measurable_const.mul (measurable_sampleSumSqDev.comp (measurable_pi_iff.mpr fun j ↦ hX'm i j))
  have hS2'law : ∀ i, HasLaw (S2' i) ν P := fun i ↦ by
    have hchi := hasLaw_sampleSumSqDev_div_sq_of_iIndepFun hσ (hind'.precomp
      (g := fun j : Fin N ↦ (i, j)) (fun _ _ h ↦ (Prod.ext_iff.mp h).2))
      (fun j ↦ (hX i j).congr (hX'ae i j).symm)
    simp only [Fintype.card_fin] at hchi
    exact (show S2' i = fun ω ↦ (σ ^ 2 / ((N : ℝ) - 1)) * (sampleSumSqDev (fun j ↦ X' i j ω) /
      σ ^ 2) from funext fun ω ↦ by simp only [S2']; field_simp [hσ.ne']) ▸
      (hasLaw_map (measurable_const_mul _).aemeasurable).fun_comp hchi
  have hmeas_sel : Measurable (fun ω ↦ S2' (A' ω) ω) := by
    rw [show (fun ω ↦ S2' (A' ω) ω) = fun ω ↦ ∑ i : Fin k, if A' ω = i then S2' i ω else 0 by
      ext ω; simp]
    exact Finset.measurable_sum _ fun i _ ↦
      Measurable.ite (hA'm (measurableSet_singleton i)) (hS2'm i) measurable_const
  have hlaw' : HasLaw (fun ω ↦ S2' (A' ω) ω) ν P := by
    refine ⟨hmeas_sel.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
    have hdisj : Pairwise fun i j : Fin k ↦ Disjoint (A' ⁻¹' {i} ∩ S2' i ⁻¹' B)
        (A' ⁻¹' {j} ∩ S2' j ⁻¹' B) :=
      fun _ _ hij ↦ Set.disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hij (h1.symm.trans h2)
    have hsum_prob : (∑ i : Fin k, P (A' ⁻¹' {i})) = 1 := by
      have hdisjA : Pairwise fun i j : Fin k ↦ Disjoint (A' ⁻¹' {i}) (A' ⁻¹' {j}) :=
        fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2)
      have hts : (∑' i : Fin k, P (A' ⁻¹' {i})) = 1 := by
        rw [← measure_iUnion hdisjA (fun i ↦ hA'm (measurableSet_singleton i)),
          show (⋃ i : Fin k, A' ⁻¹' {i}) = Set.univ by ext; simp, measure_univ]
      rwa [tsum_fintype] at hts
    have hterm : ∀ i : Fin k, P (A' ⁻¹' {i} ∩ S2' i ⁻¹' B) = P (A' ⁻¹' {i}) * ν B := fun i ↦ by
      rw [(indepFun_argmax_sampleSumSqDev_meas (by omega : 1 ≤ N) hσ hind'
          (fun a j ↦ (hX a j).congr (hX'ae a j).symm) hX'm i).measure_inter_preimage_eq_mul
          _ _ (measurableSet_singleton i) hB, ← (hS2'law i).map_eq, Measure.map_apply (hS2'm i) hB]
    rw [Measure.map_apply hmeas_sel hB, show (fun ω ↦ S2' (A' ω) ω) ⁻¹' B =
        ⋃ i : Fin k, (A' ⁻¹' {i} ∩ S2' i ⁻¹' B) by ext; simp,
      measure_iUnion hdisj fun i ↦ (hA'm (measurableSet_singleton i)).inter (hS2'm i hB)]
    simp_rw [hterm, tsum_fintype, ← Finset.sum_mul, hsum_prob, one_mul]
  refine hlaw'.congr ?_
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hX'ae i j] with ω hω
  rw [show (fun a ↦ sampleMean (fun j ↦ X a j ω)) = (fun a ↦ M' a ω) by
    ext a; congr 1; ext j; exact hω a j]
  simp only [S2', A']; congr 2; ext j; exact hω _ j

end ArmIndependence

/-! ### 3. Propositions A.3 & 2.2 (with `γ²`/`γ⁴` Scaling) and Errata Counterexample -/

section PropositionsA3And22

private theorem prop_a3_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k N : ℕ} [NeZero k] (hN : 2 ≤ N) (γ : ℝ) {μ σ : ℝ} (hσ : 0 < σ)
    {X : Fin k → Fin N → Ω → ℝ} (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    let S2 : Ω → ℝ := fun ω ↦ γ ^ 2 * (((N : ℝ) - 1)⁻¹ *
      sampleSumSqDev (fun j ↦ X (argmaxArm (fun a ↦ sampleMean (fun j ↦ X a j ω))) j ω))
    HasLaw S2 ((chiSquaredMeasure ((N : ℝ) - 1)).map
        (fun x ↦ (γ ^ 2 * σ ^ 2 / ((N : ℝ) - 1)) * x)) P ∧
      (∫ ω, S2 ω ∂P = γ ^ 2 * σ ^ 2) ∧ (variance S2 P = 2 * γ ^ 4 * σ ^ 4 / ((N : ℝ) - 1)) := by
  have hkpos : (0 : ℝ) < (N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ N from Nat.ofNat_le_cast.mpr hN]
  have hmap : ((chiSquaredMeasure ((N : ℝ) - 1)).map
      (fun x ↦ (σ ^ 2 / ((N : ℝ) - 1)) * x)).map (fun x ↦ γ ^ 2 * x) =
      (chiSquaredMeasure ((N : ℝ) - 1)).map (fun x ↦ (γ ^ 2 * σ ^ 2 / ((N : ℝ) - 1)) * x) := by
    rw [Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
    congr 1; ext x; dsimp; ring
  have hlaw := hmap ▸ (hasLaw_map (measurable_const_mul (γ ^ 2)).aemeasurable).fun_comp
    (hasLaw_argmax_besselSampleVar hN hσ hind hX)
  refine ⟨hlaw, ?_, ?_⟩
  · change ∫ ω, _ ∂P = _
    rw [hlaw.integral_eq, integral_map (f := fun x : ℝ ↦ x) (measurable_const_mul _).aemeasurable
        aestronglyMeasurable_id, integral_const_mul, integral_id_chiSquaredMeasure hkpos.le]
    field_simp [hkpos.ne']
  · rw [hlaw.variance_eq, variance_map aemeasurable_id (measurable_const_mul _).aemeasurable,
      Function.id_comp, variance_const_mul, show (fun x : ℝ ↦ x) = id from rfl,
      variance_id_chiSquaredMeasure hkpos.le]
    field_simp [hkpos.ne']

/-- **Proposition A.3 & Proposition 2.2 (left side, repaired with `γ²`/`γ⁴` scaling)**. -/
theorem prop_a3_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ N : ℕ} [NeZero k₁] (hN : 2 ≤ N) (γ : ℝ) {μ₁ σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    {X : Fin k₁ → Fin N → Ω → ℝ} (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P) :
    let S2 : Ω → ℝ := fun ω ↦
      empiricalBesselVariance N (cyclicTargetLeftDist γ fun i j ↦ X i j ω)
    HasLaw S2 ((chiSquaredMeasure ((N : ℝ) - 1)).map
        (fun x ↦ (γ ^ 2 * σ₁ ^ 2 / ((N : ℝ) - 1)) * x)) P ∧
      (∫ ω, S2 ω ∂P = γ ^ 2 * σ₁ ^ 2) ∧ (variance S2 P = 2 * γ ^ 4 * σ₁ ^ 4 / ((N : ℝ) - 1)) :=
  (show (fun ω ↦ empiricalBesselVariance N (cyclicTargetLeftDist γ fun i j ↦ X i j ω)) = _ from
    funext fun ω ↦ empiricalBesselVariance_cyclicTargetLeftDist (by omega) γ _) ▸
    prop_a3_core hN γ hσ₁ hind hX

/-- **Proposition A.3 & 2.2 (left side, executed via `distQLearningStep id`)**. -/
theorem prop_a3_left_cyclicStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ k₂ N : ℕ} [NeZero k₁] [NeZero k₂] (hN : 2 ≤ N) (γ : ℝ)
    {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₁ : 0 < σ₁) {η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ}
    (hη₀ : ∀ a, η₀ (.terminal, a) = Measure.dirac 0)
    {X : Fin k₁ → Fin N → Ω → ℝ} (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) ((twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂)
      μ₁ σ₁ μ₂ σ₂ .s1 (banditLeftArm i)).map Prod.fst) P) :
    let S2 : Ω → ℝ := fun ω ↦ empiricalBesselVariance N
      (cyclicTargetLeftStep γ N (fun i j ↦ X i j ω) η₀ (.s0, banditLeftAction))
    HasLaw S2 ((chiSquaredMeasure ((N : ℝ) - 1)).map
        (fun x ↦ (γ ^ 2 * σ₁ ^ 2 / ((N : ℝ) - 1)) * x)) P ∧
      (∫ ω, S2 ω ∂P = γ ^ 2 * σ₁ ^ 2) ∧ (variance S2 P = 2 * γ ^ 4 * σ₁ ^ 4 / ((N : ℝ) - 1)) := by
  have hN1 : 1 ≤ N := by omega
  simp_rw [cyclicTargetLeftStep_eq_cyclicTargetLeftDist hN1 γ _ hη₀,
    map_fst_twoSidedBanditKernel_s1] at *
  exact prop_a3_left hN γ hσ₁ hind hX

/-- **Proposition A.3 & Proposition 2.2 (right side, repaired with `γ²`/`γ⁴` scaling)**. -/
theorem prop_a3_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₂ N : ℕ} [NeZero k₂] (hN : 2 ≤ N) (γ : ℝ) {μ₂ σ₂ : ℝ} (hσ₂ : 0 < σ₂)
    {Y : Fin k₂ → Fin N → Ω → ℝ} (hind : iIndepFun (Function.uncurry Y) P)
    (hY : ∀ j n, HasLaw (Y j n) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    let S2 : Ω → ℝ := fun ω ↦
      empiricalBesselVariance N (cyclicTargetRightDist γ fun j n ↦ Y j n ω)
    HasLaw S2 ((chiSquaredMeasure ((N : ℝ) - 1)).map
        (fun x ↦ (γ ^ 2 * σ₂ ^ 2 / ((N : ℝ) - 1)) * x)) P ∧
      (∫ ω, S2 ω ∂P = γ ^ 2 * σ₂ ^ 2) ∧ (variance S2 P = 2 * γ ^ 4 * σ₂ ^ 4 / ((N : ℝ) - 1)) :=
  (show (fun ω ↦ empiricalBesselVariance N (cyclicTargetRightDist γ fun j n ↦ Y j n ω)) = _ from
    funext fun ω ↦ empiricalBesselVariance_cyclicTargetRightDist (by omega) γ _) ▸
    prop_a3_core hN γ hσ₂ hind hY

/-- **Proposition A.3 & 2.2 (right side, executed via `distQLearningStep id`)**. -/
theorem prop_a3_right_cyclicStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ k₂ N : ℕ} [NeZero k₁] [NeZero k₂] (hN : 2 ≤ N) (γ : ℝ)
    {μ₁ σ₁ μ₂ σ₂ : ℝ} (hσ₂ : 0 < σ₂) {η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ}
    (hη₀ : ∀ a, η₀ (.terminal, a) = Measure.dirac 0)
    {Y : Fin k₂ → Fin N → Ω → ℝ} (hind : iIndepFun (Function.uncurry Y) P)
    (hY : ∀ j n, HasLaw (Y j n) ((twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂)
      μ₁ σ₁ μ₂ σ₂ .s2 (banditRightArm j)).map Prod.fst) P) :
    let S2 : Ω → ℝ := fun ω ↦ empiricalBesselVariance N
      (cyclicTargetRightStep γ N (fun j n ↦ Y j n ω) η₀ (.s0, banditRightAction))
    HasLaw S2 ((chiSquaredMeasure ((N : ℝ) - 1)).map
        (fun x ↦ (γ ^ 2 * σ₂ ^ 2 / ((N : ℝ) - 1)) * x)) P ∧
      (∫ ω, S2 ω ∂P = γ ^ 2 * σ₂ ^ 2) ∧ (variance S2 P = 2 * γ ^ 4 * σ₂ ^ 4 / ((N : ℝ) - 1)) := by
  have hN1 : 1 ≤ N := by omega
  simp_rw [cyclicTargetRightStep_eq_cyclicTargetRightDist hN1 γ _ hη₀,
    map_fst_twoSidedBanditKernel_s2] at *
  exact prop_a3_right hN γ hσ₂ hind hY

/-- Undiscounted (`γ = 1`) specialization matching `main.tex:348, 1005, 1044`. -/
theorem prop_a3_left_gamma_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k₁ N : ℕ} [NeZero k₁] (hN : 2 ≤ N) {μ₁ σ₁ : ℝ} (hσ₁ : 0 < σ₁)
    {X : Fin k₁ → Fin N → Ω → ℝ} (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P) :
    let S2 : Ω → ℝ := fun ω ↦
      empiricalBesselVariance N (cyclicTargetLeftDist 1 fun i j ↦ X i j ω)
    HasLaw S2 ((chiSquaredMeasure ((N : ℝ) - 1)).map (fun x ↦ (σ₁ ^ 2 / ((N : ℝ) - 1)) * x)) P ∧
      (∫ ω, S2 ω ∂P = σ₁ ^ 2) ∧ (variance S2 P = 2 * σ₁ ^ 4 / ((N : ℝ) - 1)) := by
  simpa only [one_pow, one_mul, mul_one] using prop_a3_left hN 1 hσ₁ hind hX

/-- Genuine-carrier witness on `twoSidedBanditKernel` (`γ = 1/2`, `σ₁ = 1`, `k₁ = 2`, `k₂ = 1`,
`N = 2`) where `cyclicTargetLeftStep` has sample variance expectation `1/4 ≠ 1` and variance
`1/8 ≠ 2`, refuting the unscaled formulas of `main.tex:348, 1005, 1044`. -/
theorem bandit_sampleVariance_gamma_half_witness :
    let Ω := Fin 2 × Fin 2 → ℝ
    let P : Measure Ω := Measure.pi fun _ ↦ gaussianReal (0 : ℝ) 1
    let X : Fin 2 → Fin 2 → Ω → ℝ := fun i j ω ↦ ω (i, j)
    let η₀ : BanditState × BanditAction 2 1 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let S2 : Ω → ℝ := fun ω ↦ empiricalBesselVariance 2
      (cyclicTargetLeftStep (1 / 2 : ℝ) 2 (fun i j ↦ X i j ω) η₀ (.s0, banditLeftAction))
    IsProbabilityMeasure P ∧ iIndepFun (Function.uncurry X) P ∧
      (∀ i j, HasLaw (X i j) ((twoSidedBanditKernel (k₁ := 2) (k₂ := 1) 0 1 0 1 .s1
        (banditLeftArm i)).map Prod.fst) P) ∧
      (∫ ω, S2 ω ∂P = 1 / 4) ∧ (∫ ω, S2 ω ∂P ≠ (1 : ℝ) ^ 2) ∧
      (variance S2 P = 1 / 8) ∧ (variance S2 P ≠ 2 * (1 : ℝ) ^ 4 / ((2 : ℝ) - 1)) := by
  intro Ω P X η₀ S2
  have hP : IsProbabilityMeasure P := by
    have := instIsProbabilityMeasureGaussianReal (0 : ℝ) 1
    exact Measure.pi.instIsProbabilityMeasure _
  have hind : iIndepFun (Function.uncurry X) P := by
    have hpi := iIndepFun_pi (μ := fun _ : Fin 2 × Fin 2 ↦ gaussianReal (0 : ℝ) 1)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id.aemeasurable)
    rwa [show (fun i (ω : Ω) ↦ ω i) = Function.uncurry X by ext ⟨i, j⟩ ω; rfl] at hpi
  have hX : ∀ i j, HasLaw (X i j) ((twoSidedBanditKernel (k₁ := 2) (k₂ := 1) 0 1 0 1 .s1
      (banditLeftArm i)).map Prod.fst) P := fun i j ↦ by
    rw [map_fst_twoSidedBanditKernel_s1,
      show (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 by ext; norm_num]
    exact (measurePreserving_eval (fun _ : Fin 2 × Fin 2 ↦ gaussianReal (0 : ℝ) 1) (i, j)).hasLaw
  obtain ⟨_, hint, hvar⟩ := prop_a3_left_cyclicStep (k₁ := 2) (k₂ := 1) (N := 2) le_rfl
    (1 / 2 : ℝ) one_pos (η₀ := η₀) (fun _ ↦ rfl) hind hX
  exact ⟨hP, hind, hX, by rw [hint]; norm_num, by rw [hint]; norm_num,
    by rw [hvar]; norm_num, by rw [hvar]; norm_num⟩

/-- Refutation of the unscaled Proposition A.3 / 2.2 claim for `0 < γ < 1`. -/
theorem not_prop_a3_without_gamma_sq :
    ¬ (∀ (k₁ k₂ N : ℕ) [NeZero k₁] [NeZero k₂], 2 ≤ N →
      ∀ (γ μ₁ σ₁ μ₂ σ₂ : ℝ), 0 < γ → γ < 1 → 0 < σ₁ →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (η₀ : BanditState × BanditAction k₁ k₂ → Measure ℝ),
        (∀ a, η₀ (.terminal, a) = Measure.dirac 0) →
      ∀ (X : Fin k₁ → Fin N → Ω → ℝ), iIndepFun (Function.uncurry X) P →
        (∀ i j, HasLaw (X i j) ((twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂)
          μ₁ σ₁ μ₂ σ₂ .s1 (banditLeftArm i)).map Prod.fst) P) →
        (∫ ω, empiricalBesselVariance N
          (cyclicTargetLeftStep γ N (fun i j ↦ X i j ω) η₀ (.s0, banditLeftAction)) ∂P =
            σ₁ ^ 2) ∧
        (variance (fun ω ↦ empiricalBesselVariance N
          (cyclicTargetLeftStep γ N (fun i j ↦ X i j ω) η₀ (.s0, banditLeftAction))) P =
            2 * σ₁ ^ 4 / ((N : ℝ) - 1))) := by
  intro h
  obtain ⟨hP, hind, hX, _, hne, _, _⟩ := bandit_sampleVariance_gamma_half_witness
  let _ := hP
  exact hne (h 2 1 2 le_rfl (1 / 2) 0 1 0 1 (by norm_num) (by norm_num) one_pos
    (Ω := Fin 2 × Fin 2 → ℝ) (P := Measure.pi fun _ ↦ gaussianReal (0 : ℝ) 1)
    (fun _ ↦ Measure.dirac 0) (fun _ ↦ rfl) (fun i j ω ↦ ω (i, j)) hind hX).1

end PropositionsA3And22

end Papers.arxiv_2506_19478
