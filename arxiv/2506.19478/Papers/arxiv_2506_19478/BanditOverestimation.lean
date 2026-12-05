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

public import PaperLib.Probability.GaussianTail.MaxExpectationBounds
public import Papers.arxiv_2506_19478.Defs

import PaperLib.Statistics.Sufficiency.CochranSampleMean
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2506_19478.DistributionalUpdates

/-!
# Overestimation Bias in the Two-Sided Gaussian Bandit MDP

Formalizes the overestimation lower bounds and Gaussian comparisons for tabular Q-learning on the
two-sided Gaussian bandit MDP in `arXiv:2506.19478v1` (Proposition 2.1, Lemma A.1, Theorem A.2)
under standard Lean axioms, with genuine-carrier counterexamples for two Appendix A errata.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Stochastic Approximation Recursion and Gaussian Sample-Mean Laws -/

/-- Stochastic approximation `z_{n+1} = (1 - (n+1)⁻¹) z_n + (n+1)⁻¹ x_n`, `z_0 = 0`. -/
def saSeq (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - ((n : ℝ) + 1)⁻¹) * saSeq x n + ((n : ℝ) + 1)⁻¹ * x n

/-- Base value `saSeq x 0 = 0`. -/
@[simp] lemma saSeq_zero (x : ℕ → ℝ) : saSeq x 0 = 0 := by rw [saSeq]

/-- One-step recurrence of `saSeq`. -/
@[simp] lemma saSeq_succ (x : ℕ → ℝ) (n : ℕ) :
    saSeq x (n + 1) = (1 - ((n : ℝ) + 1)⁻¹) * saSeq x n + ((n : ℝ) + 1)⁻¹ * x n := by rw [saSeq]

/-- Exact sample-mean identity `saSeq x n = n⁻¹ ∑_{j < n} x j`. -/
theorem saSeq_eq_inv_mul_sum (x : ℕ → ℝ) (n : ℕ) :
    saSeq x n = (n : ℝ)⁻¹ * ∑ j : Fin n, x j.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [saSeq_succ, ih, Fin.sum_univ_castSucc, Nat.cast_add_one]
    simp only [Fin.val_castSucc, Fin.val_last]
    rcases n with _ | n
    · simp
    · have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      push_cast; field_simp [h1, h2]; ring

/-- Grouping an independent family `X : I → ℕ → Ω → ℝ` into finite arm sample means preserves
mutual independence across `i : I`. -/
theorem iIndepFun_sampleMean_fin {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : I → ℕ → Ω → ℝ} (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, AEMeasurable (X i j) P) (m : I → ℕ) :
    iIndepFun (fun i ω ↦ (m i : ℝ)⁻¹ * ∑ j : Fin (m i), X i j.1 ω) P := by
  classical
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let X' : I × ℕ → Ω → ℝ := fun p ↦ (hX p.1 p.2).mk (X p.1 p.2)
  have hX'_meas : ∀ p, Measurable (X' p) := fun p ↦ (hX p.1 p.2).measurable_mk
  have hind' : iIndepFun X' P := hind.congr fun p ↦ (hX p.1 p.2).ae_eq_mk
  let W' : I → Ω → ℝ := fun i ω ↦ (m i : ℝ)⁻¹ * ∑ j : Fin (m i), X' (i, j.1) ω
  have hWW' : ∀ i, (fun ω ↦ (m i : ℝ)⁻¹ * ∑ j : Fin (m i), X i j.1 ω) =ᵐ[P] W' i := fun i ↦ by
    filter_upwards [Filter.eventually_all.2 fun j : Fin (m i) ↦ (hX i j.1).ae_eq_mk] with ω hω
    exact congrArg ((m i : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ hω j)
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun F sets hsets ↦ ?_).congr
    fun i ↦ (hWW' i).symm
  let S : I → Finset (I × ℕ) := fun i ↦ ({i} : Finset I) ×ˢ Finset.range (m i)
  have hS : ∀ i (j : Fin (m i)), (i, j.1) ∈ S i := fun i j ↦
    Finset.mem_product.2 ⟨Finset.mem_singleton_self i, Finset.mem_range.2 j.isLt⟩
  have hdisj_S : ∀ ⦃i₁ i₂ : I⦄, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂) := fun i₁ i₂ hne ↦
    Finset.disjoint_left.2 fun p h₁ h₂ ↦ by
      simp only [S, Finset.mem_product, Finset.mem_singleton] at h₁ h₂
      exact hne (h₁.1.symm.trans h₂.1)
  induction F using Finset.induction with
  | empty => simp
  | insert i₀ F' hi₀ ih =>
    have hdisj : Disjoint (S i₀) (F'.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ hdisj_S fun h ↦ hi₀ (h ▸ hj)
    let φ₀ : ((p : S i₀) → ℝ) → ℝ :=
      fun u ↦ (m i₀ : ℝ)⁻¹ * ∑ j : Fin (m i₀), u ⟨(i₀, j.1), hS i₀ j⟩
    let Φ : ((p : F'.biUnion S) → ℝ) → ((j : F') → ℝ) := fun u j ↦
      (m j.1 : ℝ)⁻¹ * ∑ l : Fin (m j.1), u ⟨(j.1, l.1), Finset.mem_biUnion.2 ⟨j.1, j.2, hS _ l⟩⟩
    have hΦ : Measurable Φ := measurable_pi_iff.2 fun j ↦ by
      dsimp [Φ]
      exact Measurable.const_mul (Finset.measurable_sum _ fun l _ ↦
        measurable_pi_apply (⟨(j.1, l.1), Finset.mem_biUnion.2 ⟨j.1, j.2, hS _ l⟩⟩ :
          (F'.biUnion S))) _
    have hmul := ((hind'.indepFun_finset (S i₀) (F'.biUnion S) hdisj hX'_meas).comp
      (by fun_prop : Measurable φ₀) hΦ).measure_inter_preimage_eq_mul (sets i₀)
      (Set.univ.pi fun j : F' ↦ sets j.1) (hsets i₀ (Finset.mem_insert_self i₀ F'))
      (.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2))
    have hR : (Φ ∘ fun ω (p : F'.biUnion S) ↦ X' p.1 ω) ⁻¹'
        (Set.univ.pi fun j : F' ↦ sets j.1) = ⋂ j ∈ F', W' j ⁻¹' sets j := by
      ext ω; simp only [Φ, W', Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Function.comp_apply, Set.mem_iInter, Subtype.forall]
    rw [show (φ₀ ∘ fun ω (p : S i₀) ↦ X' p.1 ω) = W' i₀ from rfl, hR] at hmul
    rw [Finset.set_biInter_insert, hmul, Finset.prod_insert hi₀,
      ih fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)]

/-- Sample mean of `n > 0` independent `𝒩(μ, σ²)` variables has law `𝒩(μ, σ² / n)`. -/
theorem hasLaw_inv_mul_sum_fin_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → ℝ} {μ σ : ℝ} (hσ : 0 ≤ σ) (hind : iIndepFun Y P)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, Y j ω)
      (gaussianReal μ ⟨σ ^ 2 / n, by positivity⟩) P := by
  have hmean : (fun ω ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, Y j ω) = fun ω ↦ sampleMean (fun j ↦ Y j ω) :=
    funext fun ω ↦ by rw [sampleMean_apply, Fintype.card_fin, div_eq_inv_mul, mul_comm]
  rw [hmean]; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases hσ.lt_or_eq with hσ_pos | rfl
  · simpa [Fintype.card_fin] using hasLaw_sampleMean_of_iIndepFun hσ_pos hind hY
  · have h0 : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = (0 : ℝ≥0) := Subtype.ext (by norm_num)
    have h0' : (⟨(0 : ℝ) ^ 2 / n, by positivity⟩ : ℝ≥0) = (0 : ℝ≥0) := Subtype.ext (by norm_num)
    have hY0 : ∀ j : Fin n, HasLaw (Y j) (Measure.dirac μ) P := fun j ↦
      ⟨(hY j).aemeasurable, by rw [(hY j).map_eq, h0]; exact gaussianReal_zero_var μ⟩
    have : IsProbabilityMeasure P := (hY0 ⟨0, hn⟩).isProbabilityMeasure
    have hdir : HasLaw (fun ω ↦ sampleMean fun j ↦ Y j ω) (Measure.dirac μ) P :=
      hasLaw_dirac_of_ae_eq
        (by filter_upwards [Filter.eventually_all.2 fun j ↦ (hY0 j).ae_eq_of_dirac] with ω hω
            simp [sampleMean_apply, hω, hn.ne'])
    exact ⟨hdir.aemeasurable, by rw [hdir.map_eq, h0']; exact (gaussianReal_zero_var μ).symm⟩

/-- Sample mean of the first `m > 0` observations of arm `i` has law `𝒩(μ, σ² / m)`. -/
theorem hasLaw_sampleMean_fin_gaussianReal {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : I → ℕ → Ω → ℝ} {μ σ : ℝ} (hσ : 0 ≤ σ) (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {m : ℕ} (hm : 0 < m) (i : I) :
    HasLaw (fun ω ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, X i j.1 ω)
      (gaussianReal μ ⟨σ ^ 2 / m, by positivity⟩) P :=
  hasLaw_inv_mul_sum_fin_gaussianReal hm hσ
    (hind.precomp (g := fun j : Fin m ↦ (i, j.1)) fun _ _ h ↦ Fin.ext (Prod.mk.inj h).2)
    fun j ↦ hX i j.1

private lemma infinitePi_gaussianReal_spec {I : Type*} (μ : ℝ) (v : ℝ≥0) :
    let P : Measure (I × ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal μ v
    let X : I → ℕ → (I × ℕ → ℝ) → ℝ := fun i j ω ↦ ω (i, j)
    iIndepFun (Function.uncurry X) P ∧ ∀ i j, HasLaw (X i j) (gaussianReal μ v) P := by
  refine ⟨iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id, fun i j ↦
    ⟨(measurable_pi_apply (i, j)).aemeasurable, ?_⟩⟩
  simpa using Measure.infinitePi_map_eval (μ := fun _ : I × ℕ ↦ gaussianReal μ v) (i, j)

private lemma nnreal_div_sqrt_sq (σ : ℝ) (N : ℕ) :
    (⟨(σ / Real.sqrt N) ^ 2, sq_nonneg _⟩ : ℝ≥0) = ⟨σ ^ 2 / N, by positivity⟩ := by
  ext; change (σ / Real.sqrt N) ^ 2 = σ ^ 2 / N; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-! ### 2. Lemma A.1 and Erratum 1 Counterexample -/

/-- **Lemma A.1, variance-perturbation bound (`\label{lemma:martin}`, repaired
`\eqref{eq:diff:max:estimate}`)**: `|𝔼[max_i Z_i] - 𝔼[max_i Y_i]| ≤ σ√(δ log k) ≤ σ√(2δ log k)`. -/
theorem lemma_a1_diff_bound {k : ℕ} [NeZero k] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin k → ℕ → Ω → ℝ} {μ σ : ℝ} (hσ : 0 ≤ σ) (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ i j : Fin k, i ≠ j → |(1 : ℝ) / m i + 1 / m j - 2 / n| ≤ δ) :
    |∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (m i : ℝ)⁻¹ * ∑ j : Fin (m i), X i j.1 ω) ∂P -
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, X i j.1 ω) ∂P| ≤
      σ * Real.sqrt (δ * Real.log k) ∧
    σ * Real.sqrt (δ * Real.log k) ≤ σ * Real.sqrt (2 * δ * Real.log k) := by
  have hX_meas : ∀ i j, AEMeasurable (X i j) P := fun i j ↦ (hX i j).aemeasurable
  have hbd := abs_sub_integral_sup'_iIndepFun_gaussianReal_le (Δ := σ ^ 2 * δ)
    (vY := fun _ ↦ ⟨σ ^ 2 / n, by positivity⟩) (vZ := fun i ↦ ⟨σ ^ 2 / m i, by positivity⟩)
    (mul_nonneg (sq_nonneg σ) hδ₀) (iIndepFun_sampleMean_fin hind hX_meas fun _ ↦ n)
    (iIndepFun_sampleMean_fin hind hX_meas m)
    (fun i ↦ hasLaw_sampleMean_fin_gaussianReal hσ hind hX hn i)
    (fun i ↦ hasLaw_sampleMean_fin_gaussianReal hσ hind hX (hm i) i) fun i j hij ↦ by
      change |(σ ^ 2 / m i : ℝ) + σ ^ 2 / m j - (σ ^ 2 / n + σ ^ 2 / n)| ≤ σ ^ 2 * δ
      rw [show (σ ^ 2 / m i : ℝ) + σ ^ 2 / m j - (σ ^ 2 / n + σ ^ 2 / n) =
          σ ^ 2 * ((1 : ℝ) / m i + 1 / m j - 2 / n) by ring, abs_mul, abs_of_nonneg (sq_nonneg σ)]
      exact mul_le_mul_of_nonneg_left (hδ i j hij) (sq_nonneg σ)
  rw [Fintype.card_fin, mul_assoc, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ] at hbd
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  exact ⟨hbd, mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by nlinarith [Real.log_nonneg hk1])) hσ⟩

/-- **Lemma A.1, comparison inequality (`\label{lemma:martin}`, `\eqref{eq:comparison:max}`)**:
if `2 / n ≤ 1 / m_i + 1 / m_j` for all `i ≠ j`, then `𝔼[max_i Y_i] ≤ 𝔼[max_i Z_i]`. -/
theorem lemma_a1_comparison {k : ℕ} [NeZero k] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin k → ℕ → Ω → ℝ} {μ σ : ℝ} (hσ : 0 ≤ σ) (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) {n : ℕ} (hn : 0 < n)
    (hcomp : ∀ i j : Fin k, i ≠ j → (2 : ℝ) / n ≤ 1 / m i + 1 / m j) :
    ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (n : ℝ)⁻¹ * ∑ j : Fin n, X i j.1 ω) ∂P ≤
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (m i : ℝ)⁻¹ * ∑ j : Fin (m i), X i j.1 ω) ∂P := by
  have hX_meas : ∀ i j, AEMeasurable (X i j) P := fun i j ↦ (hX i j).aemeasurable
  refine integral_sup'_iIndepFun_gaussianReal_le_of_add_var_le
    (vY := fun _ ↦ ⟨σ ^ 2 / n, by positivity⟩) (vZ := fun i ↦ ⟨σ ^ 2 / m i, by positivity⟩)
    (iIndepFun_sampleMean_fin hind hX_meas fun _ ↦ n) (iIndepFun_sampleMean_fin hind hX_meas m)
    (fun i ↦ hasLaw_sampleMean_fin_gaussianReal hσ hind hX hn i)
    (fun i ↦ hasLaw_sampleMean_fin_gaussianReal hσ hind hX (hm i) i) fun i j hij ↦ ?_
  change (σ ^ 2 / n : ℝ) + σ ^ 2 / n ≤ σ ^ 2 / m i + σ ^ 2 / m j
  linarith [mul_le_mul_of_nonneg_left (hcomp i j hij) (sq_nonneg σ),
    show (σ ^ 2 / n : ℝ) + σ ^ 2 / n = σ ^ 2 * ((2 : ℝ) / n) by ring,
    show (σ ^ 2 / m i : ℝ) + σ ^ 2 / m j = σ ^ 2 * (1 / m i + 1 / m j) by ring]

/-- **Erratum 1 counterexample (`main.tex:880, 894`)**: the paper's unscaled statement of
`\eqref{eq:diff:max:estimate}` omits `σ` and fails at `σ = 20, k = 2, n = 2, m = ![1, 1]`. -/
theorem not_lemma_a1_unscaled_without_sigma :
    ∃ (k n : ℕ) (_ : NeZero k) (m : Fin k → ℕ) (μ σ δ : ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin k → ℕ → Ω → ℝ),
      0 < σ ∧ 0 < n ∧ (∀ i, 0 < m i) ∧ (∑ i, m i ≤ k * n) ∧
      (∀ i j, i ≠ j → |(1 : ℝ) / m i + 1 / m j - 2 / n| ≤ δ) ∧
      iIndepFun (Function.uncurry X) P ∧
      (∀ i j, HasLaw (X i j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) ∧
      Real.sqrt (2 * δ * Real.log k) <
        |∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
            (m i : ℝ)⁻¹ * ∑ j : Fin (m i), X i j.1 ω) ∂P -
          ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i ↦
            (n : ℝ)⁻¹ * ∑ j : Fin n, X i j.1 ω) ∂P| := by
  let v20 : ℝ≥0 := ⟨(20 : ℝ) ^ 2, sq_nonneg 20⟩
  let P : Measure (Fin 2 × ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 v20
  let X : Fin 2 → ℕ → (Fin 2 × ℕ → ℝ) → ℝ := fun i j ω ↦ ω (i, j)
  obtain ⟨hind, hX⟩ := infinitePi_gaussianReal_spec (I := Fin 2) 0 v20
  refine ⟨2, 2, inferInstance, ![1, 1], 0, 20, 1, Fin 2 × ℕ → ℝ, inferInstance, P, X,
    by norm_num, by norm_num, fun i ↦ by fin_cases i <;> decide, by simp, ?_, hind, hX, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · have hX_meas : ∀ i j, AEMeasurable (X i j) P := fun i j ↦ (hX i j).aemeasurable
    have hlawZ : ∀ i : Fin 2, HasLaw (fun ω ↦ ((![1, 1] : Fin 2 → ℕ) i : ℝ)⁻¹ *
        ∑ j : Fin ((![1, 1] : Fin 2 → ℕ) i), X i j.1 ω) (gaussianReal 0 v20) P := fun i ↦ by
      have hm : (0 : ℕ) < (![1, 1] : Fin 2 → ℕ) i := by fin_cases i <;> decide
      have h := hasLaw_sampleMean_fin_gaussianReal (by norm_num) hind hX hm i
      have hv : (⟨(20 : ℝ) ^ 2 / ((![1, 1] : Fin 2 → ℕ) i : ℕ), by positivity⟩ : ℝ≥0) = v20 :=
        NNReal.eq <| by fin_cases i <;> simp [v20]
      rwa [hv] at h
    have hlawY : ∀ i : Fin 2, HasLaw (fun ω ↦ (2 : ℝ)⁻¹ * ∑ j : Fin 2, X i j.1 ω)
        (gaussianReal 0 ⟨(20 / Real.sqrt 2) ^ 2, sq_nonneg _⟩) P := fun i ↦ by
      have h := hasLaw_sampleMean_fin_gaussianReal (by norm_num) hind hX (m := 2) (by decide) i
      rw [← nnreal_div_sqrt_sq 20 2] at h; simpa only [Nat.cast_ofNat] using h
    have hEZ := integral_sup'_iIndepFun_gaussianReal_eq (by norm_num)
      (iIndepFun_sampleMean_fin hind hX_meas ![1, 1]) hlawZ
    have hEY := integral_sup'_iIndepFun_gaussianReal_eq (by positivity)
      (iIndepFun_sampleMean_fin hind hX_meas fun _ ↦ 2) hlawY
    rw [integral_sup'_fin_two_pi_gaussianReal, zero_add] at hEZ hEY; rw [hEZ, hEY]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_rhs : Real.sqrt (2 * 1 * Real.log ((2 : ℕ) : ℝ)) < 2 := by
      rw [Nat.cast_ofNat]
      exact lt_of_lt_of_eq (Real.sqrt_lt_sqrt (by positivity)
        (by linarith [Real.log_two_lt_d9])) hsqrt4
    have hsqrt2 : (1.4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrtpi : Real.sqrt Real.pi < 2 :=
      lt_of_lt_of_eq (Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four) hsqrt4
    have h1 : (20 : ℝ) / Real.sqrt 2 < 20 / 1.4 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt2
    have h2 : (1 / 2 : ℝ) < (Real.sqrt Real.pi)⁻¹ := by
      simpa [one_div] using one_div_lt_one_div_of_lt (Real.sqrt_pos.2 Real.pi_pos) hsqrtpi
    have hsub : 2 < 20 * (Real.sqrt Real.pi)⁻¹ - 20 / Real.sqrt 2 * (Real.sqrt Real.pi)⁻¹ := by
      nlinarith [Real.sqrt_pos.2 Real.pi_pos]
    rw [abs_of_pos (by linarith)]; exact hsqrt_rhs.trans hsub

/-! ### 3. Two-Sided Bandit Q-Learning, Theorem A.2, Erratum 2, and Proposition 2.1 -/

/-- Number of plays of arm `i` during steps `0, ..., t - 1` under schedule `arm`. -/
def armVisitCount {k : ℕ} (arm : ℕ → Fin k) (i : Fin k) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s ↦ arm s = i)).card

/-- At time `0`, every arm has `0` prior visits. -/
@[simp] lemma armVisitCount_zero {k : ℕ} (arm : ℕ → Fin k) (i : Fin k) :
    armVisitCount arm i 0 = 0 := by simp [armVisitCount]

/-- One-step recurrence for `armVisitCount`. -/
lemma armVisitCount_succ {k : ℕ} (arm : ℕ → Fin k) (i : Fin k) (t : ℕ) :
    armVisitCount arm i (t + 1) =
      if arm t = i then armVisitCount arm i t + 1 else armVisitCount arm i t := by
  rw [armVisitCount, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; rfl
  · rfl

/-- `armVisitCount` is monotone in time. -/
lemma armVisitCount_mono {k : ℕ} (arm : ℕ → Fin k) (i : Fin k) :
    Monotone (armVisitCount arm i) := fun _ _ hab ↦
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

/-- Deterministic cyclic schedule over `Fin k`: `t ↦ t mod k`. -/
def cyclicArm (k : ℕ) [NeZero k] (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt t (Nat.pos_of_ne_zero (NeZero.ne k))⟩

/-- Definitional unfolding of `cyclicArm`. -/
lemma cyclicArm_def (k : ℕ) [NeZero k] (t : ℕ) :
    cyclicArm k t = ⟨t % k, Nat.mod_lt t (Nat.pos_of_ne_zero (NeZero.ne k))⟩ := by rw [cyclicArm]

/-- After `N * k` steps of `cyclicArm k`, every arm has been visited `N` times. -/
lemma armVisitCount_cyclicArm_mul (k : ℕ) [NeZero k] (i : Fin k) (N : ℕ) :
    armVisitCount (cyclicArm k) i (N * k) = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
    rw [armVisitCount, Nat.succ_mul N k]
    have hpart : (Finset.range (N * k + k)).filter (fun s ↦ cyclicArm k s = i) =
        (Finset.range (N * k)).filter (fun s ↦ cyclicArm k s = i) ∪ {N * k + i.1} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
        cyclicArm_def, Fin.ext_iff]
      refine ⟨fun ⟨hs, h⟩ ↦ if hlt : s < N * k then Or.inl ⟨hlt, h⟩ else Or.inr ?_, ?_⟩
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rintro (⟨hlt, h⟩ | rfl)
        · exact ⟨by omega, h⟩
        · exact ⟨by omega, by simp [Nat.add_mod, Nat.mod_eq_of_lt i.isLt]⟩
    rw [hpart, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 (by simp)),
      Finset.card_singleton]
    exact congrArg (· + 1) ih

/-- Every arm has at least `1` visit under `cyclicArm k` once `t ≥ k`. -/
lemma armVisitCount_cyclicArm_ge_one (k : ℕ) [NeZero k] (i : Fin k) {t : ℕ} (ht : k ≤ t) :
    1 ≤ armVisitCount (cyclicArm k) i t :=
  (armVisitCount_cyclicArm_mul k i 1).symm.trans_le
    (armVisitCount_mono (cyclicArm k) i (by simpa using ht))

/-- Greedy arm at `sSide` maximizing `i ↦ Q (sSide, armAction i)`. -/
def greedySideArm {k₁ k₂ k : ℕ} [NeZero k] (sSide : BanditState)
    (armAction : Fin k → BanditAction k₁ k₂) (Q : BanditState × BanditAction k₁ k₂ → ℝ) :
    Fin k :=
  Classical.choose (Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin k))
    fun i ↦ Q (sSide, armAction i))

private lemma sideArm_greedySideArm_eq_sup' {k₁ k₂ k : ℕ} [NeZero k] (sSide : BanditState)
    (armAction : Fin k → BanditAction k₁ k₂) (Q : BanditState × BanditAction k₁ k₂ → ℝ) :
    Q (sSide, armAction (greedySideArm sSide armAction Q)) =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ Q (sSide, armAction i) :=
  (Classical.choose_spec (Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin k))
    fun i ↦ Q (sSide, armAction i))).2.symm

/-- Tabular Q-learning step at `(sSide, aArm)` with step size `1 / (c + 1)`. -/
def sideArmStep {k₁ k₂ : ℕ} (γ : ℝ) (rootAction : BanditAction k₁ k₂) (sSide : BanditState)
    (aArm : BanditAction k₁ k₂) (Q : BanditState × BanditAction k₁ k₂ → ℝ) (c : ℕ) (r : ℝ)
    (sa : BanditState × BanditAction k₁ k₂) : ℝ :=
  if sa = (sSide, aArm) then
    qLearningUpdate (((c : ℝ) + 1)⁻¹) γ r Q sa .terminal rootAction
  else Q sa

/-- Tabular Q-learning step at `(.s0, rootAction)` with step size `1 / (t + 1)`. -/
def sideRootStep {k₁ k₂ k : ℕ} [NeZero k] (γ : ℝ) (rootAction : BanditAction k₁ k₂)
    (sSide : BanditState) (armAction : Fin k → BanditAction k₁ k₂)
    (Q : BanditState × BanditAction k₁ k₂ → ℝ) (t : ℕ)
    (sa : BanditState × BanditAction k₁ k₂) : ℝ :=
  if sa = (.s0, rootAction) then
    qLearningUpdate (((t : ℝ) + 1)⁻¹) γ 0 Q sa sSide (armAction (greedySideArm sSide armAction Q))
  else Q sa

/-- Episodic backward-update Q-learning table from `Q₀ = 0` with burn-in `T₀`. -/
def episodicSideBanditQTable {k₁ k₂ k : ℕ} [NeZero k] (γ : ℝ)
    (rootAction : BanditAction k₁ k₂) (sSide : BanditState)
    (armAction : Fin k → BanditAction k₁ k₂) (arm : ℕ → Fin k) (X : Fin k → ℕ → ℝ) (T₀ : ℕ) :
    ℕ → BanditState × BanditAction k₁ k₂ → ℝ
  | 0 => 0
  | t + 1 =>
    let Qpost := sideArmStep γ rootAction sSide (armAction (arm t))
      (episodicSideBanditQTable γ rootAction sSide armAction arm X T₀ t)
      (armVisitCount arm (arm t) t) (X (arm t) (armVisitCount arm (arm t) t))
    if t < T₀ then Qpost else sideRootStep γ rootAction sSide armAction Qpost (t - T₀)

/-- Cyclic target-matrix Q-learning estimator `\hat Q^{cyc,tar}` (`main.tex:949, 972`). -/
def cyclicTargetBanditLeftQ {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (γ : ℝ) (N : ℕ)
    (X : Fin k₁ → ℕ → ℝ) : BanditState × BanditAction k₁ k₂ → ℝ :=
  sideRootStep γ (.left, 0, 0) .s1 (fun i ↦ (.left, i, 0))
    (episodicSideBanditQTable γ (.left, 0, 0) .s1 (fun i ↦ (.left, i, 0)) (cyclicArm k₁) X
      (N * k₁) (N * k₁)) 0

/-- Episodic backward-update Q-learning on `(s0, "left")`. -/
def episodicBanditLeftQ {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (γ : ℝ)
    (arm : ℕ → Fin k₁) (X : Fin k₁ → ℕ → ℝ) (T₀ T : ℕ) :
    BanditState × BanditAction k₁ k₂ → ℝ :=
  episodicSideBanditQTable γ (.left, 0, 0) .s1 (fun i ↦ (.left, i, 0)) arm X T₀ T

/-- Episodic backward-update Q-learning on `(s0, "right")`. -/
def episodicBanditRightQ {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (γ : ℝ)
    (arm : ℕ → Fin k₂) (X : Fin k₂ → ℕ → ℝ) (T₀ T : ℕ) :
    BanditState × BanditAction k₁ k₂ → ℝ :=
  episodicSideBanditQTable γ (.right, 0, 0) .s2 (fun j ↦ (.right, 0, j)) arm X T₀ T

private lemma episodicSideBanditQTable_terminal {k₁ k₂ k : ℕ} [NeZero k] (γ : ℝ)
    (rAct : BanditAction k₁ k₂) {sSide : BanditState} (hs : sSide ≠ .terminal)
    (aAct : Fin k → BanditAction k₁ k₂) (arm : ℕ → Fin k) (X : Fin k → ℕ → ℝ) (T₀ t : ℕ)
    (a : BanditAction k₁ k₂) :
    episodicSideBanditQTable γ rAct sSide aAct arm X T₀ t (.terminal, a) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [episodicSideBanditQTable]
    have hpost : sideArmStep γ rAct sSide (aAct (arm t)) (episodicSideBanditQTable γ rAct sSide
        aAct arm X T₀ t) (armVisitCount arm (arm t) t) (X (arm t) (armVisitCount arm (arm t) t))
        (.terminal, a) = 0 := by simp [sideArmStep, hs.symm, ih]
    split_ifs <;> simp [sideRootStep, hpost]

private lemma sideArmStep_arm_eq {k₁ k₂ k : ℕ} (γ : ℝ) (rAct : BanditAction k₁ k₂)
    (sSide : BanditState) (aAct : Fin k → BanditAction k₁ k₂) (ha : Function.Injective aAct)
    (arm : ℕ → Fin k) (X : Fin k → ℕ → ℝ) (Q : BanditState × BanditAction k₁ k₂ → ℝ) (t : ℕ)
    (hQ_term : Q (.terminal, rAct) = 0) (i : Fin k)
    (hQi : Q (sSide, aAct i) = saSeq (X i) (armVisitCount arm i t)) :
    sideArmStep γ rAct sSide (aAct (arm t)) Q (armVisitCount arm (arm t) t)
        (X (arm t) (armVisitCount arm (arm t) t)) (sSide, aAct i) =
      saSeq (X i) (armVisitCount arm i (t + 1)) := by
  simp only [sideArmStep, Prod.mk.injEq, true_and, armVisitCount_succ]
  by_cases hti : arm t = i
  · subst hti; simp [qLearningUpdate_def, hQ_term, hQi]
  · have hne : aAct i ≠ aAct (arm t) := fun h ↦ hti (ha h.symm)
    simp [hti, hne, hQi]

private lemma episodicSideBanditQTable_arm_eq {k₁ k₂ k : ℕ} [NeZero k] (γ : ℝ)
    (rAct : BanditAction k₁ k₂) {sSide : BanditState} (hs0 : sSide ≠ .s0)
    (hterm : sSide ≠ .terminal) (aAct : Fin k → BanditAction k₁ k₂) (ha : Function.Injective aAct)
    (arm : ℕ → Fin k) (X : Fin k → ℕ → ℝ) (T₀ t : ℕ) (i : Fin k) :
    episodicSideBanditQTable γ rAct sSide aAct arm X T₀ t (sSide, aAct i) =
      saSeq (X i) (armVisitCount arm i t) := by
  induction t with
  | zero => simp [episodicSideBanditQTable]
  | succ t ih =>
    dsimp only [episodicSideBanditQTable]
    have hpost := sideArmStep_arm_eq γ rAct sSide aAct ha arm X _ t
      (episodicSideBanditQTable_terminal γ rAct hterm aAct arm X T₀ t rAct) i ih
    split_ifs
    · exact hpost
    · simp only [sideRootStep, Prod.mk.injEq, hs0, false_and, ↓reduceIte]; exact hpost

private lemma episodicSideBanditQTable_s0_before {k₁ k₂ k : ℕ} [NeZero k] (γ : ℝ)
    (rAct : BanditAction k₁ k₂) {sSide : BanditState} (hs0 : sSide ≠ .s0)
    (aAct : Fin k → BanditAction k₁ k₂) (arm : ℕ → Fin k) (X : Fin k → ℕ → ℝ) (T₀ : ℕ)
    {t : ℕ} (ht : t ≤ T₀) :
    episodicSideBanditQTable γ rAct sSide aAct arm X T₀ t (.s0, rAct) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hlt : t < T₀ := ht
    simp only [episodicSideBanditQTable, hlt, ↓reduceIte, sideArmStep, Prod.mk.injEq, hs0.symm,
      false_and]
    exact ih hlt.le

/-- Closed form of `cyclicTargetBanditLeftQ` at `(.s0, (.left, 0, 0))`. -/
lemma cyclicTargetBanditLeftQ_s0_eq {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (γ : ℝ) (N : ℕ)
    (X : Fin k₁ → ℕ → ℝ) :
    cyclicTargetBanditLeftQ (k₁ := k₁) (k₂ := k₂) γ N X (.s0, (.left, 0, 0)) =
      γ * Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin k₁ ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, X i j.1 := by
  set Q := episodicSideBanditQTable (k₁ := k₁) (k₂ := k₂) γ (.left, 0, 0) .s1
    (fun i ↦ (.left, i, 0)) (cyclicArm k₁) X (N * k₁) (N * k₁)
  have h0 : Q (.s0, (.left, 0, 0)) = 0 :=
    episodicSideBanditQTable_s0_before γ (.left, 0, 0) (by decide) _ _ _ _ le_rfl
  change sideRootStep γ (.left, 0, 0) .s1 (fun i ↦ (.left, i, 0)) Q 0 (.s0, (.left, 0, 0)) = _
  simp only [sideRootStep, ↓reduceIte, qLearningUpdate_def, h0]
  rw [sideArm_greedySideArm_eq_sup' .s1 (fun i ↦ (.left, i, 0)) Q]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k₁ ↦ Q (.s1, (.left, i, 0))) =
      Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin k₁ ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, X i j.1 := by
    refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
    dsimp only [Q]
    rw [show ((.left, i, 0) : BanditAction k₁ k₂) = (fun j : Fin k₁ ↦ (.left, j, 0)) i from rfl,
      episodicSideBanditQTable_arm_eq γ (.left, 0, 0) (by decide) (by decide)
        (fun j ↦ (.left, j, 0)) (fun _ _ h ↦ by cases h; rfl),
      armVisitCount_cyclicArm_mul, saSeq_eq_inv_mul_sum]
  rw [hsup]; norm_num

private lemma episodicSideBanditQTable_s0_eq {k₁ k₂ k : ℕ} [NeZero k] (γ : ℝ)
    (rAct : BanditAction k₁ k₂) {sSide : BanditState} (hs0 : sSide ≠ .s0)
    (hterm : sSide ≠ .terminal) (aAct : Fin k → BanditAction k₁ k₂) (ha : Function.Injective aAct)
    (arm : ℕ → Fin k) (X : Fin k → ℕ → ℝ) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    episodicSideBanditQTable γ rAct sSide aAct arm X T₀ T (.s0, rAct) =
      ((T - T₀ : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T₀ T, γ *
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦
          (armVisitCount arm i (t + 1) : ℝ)⁻¹ *
            ∑ j : Fin (armVisitCount arm i (t + 1)), X i j.1 := by
  obtain ⟨n, rfl⟩ := exists_add_of_le hT; clear hT; rw [Nat.add_sub_cancel_left T₀ n]
  let f : ℕ → ℝ := fun s ↦ γ * Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦
    (armVisitCount arm i (s + 1) : ℝ)⁻¹ * ∑ j : Fin (armVisitCount arm i (s + 1)), X i j.1
  have hsum : ∀ m : ℕ, ∑ s ∈ Finset.Ico T₀ (T₀ + m), f s = ∑ j : Fin m, f (T₀ + j.1) := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ihm, Fin.sum_univ_castSucc]; simp [f]
  have hsa : episodicSideBanditQTable γ rAct sSide aAct arm X T₀ (T₀ + n) (.s0, rAct) =
      saSeq (fun j ↦ f (T₀ + j)) n := by
    induction n with
    | zero => simpa using episodicSideBanditQTable_s0_before γ rAct hs0 aAct arm X T₀ le_rfl
    | succ n ih =>
      have hge : ¬ T₀ + n < T₀ := by omega
      let Qpost := sideArmStep γ rAct sSide (aAct (arm (T₀ + n)))
        (episodicSideBanditQTable γ rAct sSide aAct arm X T₀ (T₀ + n))
        (armVisitCount arm (arm (T₀ + n)) (T₀ + n))
        (X (arm (T₀ + n)) (armVisitCount arm (arm (T₀ + n)) (T₀ + n)))
      have hpost_s0 : Qpost (.s0, rAct) =
          episodicSideBanditQTable γ rAct sSide aAct arm X T₀ (T₀ + n) (.s0, rAct) := by
        simp [Qpost, sideArmStep, hs0.symm]
      have hsup_eq :
          (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦ Qpost (sSide, aAct i)) =
          Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦
            (armVisitCount arm i (T₀ + n + 1) : ℝ)⁻¹ *
              ∑ j : Fin (armVisitCount arm i (T₀ + n + 1)), X i j.1 := by
        refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
        have harm := sideArmStep_arm_eq γ rAct sSide aAct ha arm X _ (T₀ + n)
          (episodicSideBanditQTable_terminal γ rAct hterm aAct arm X T₀ (T₀ + n) rAct) i
          (episodicSideBanditQTable_arm_eq γ rAct hs0 hterm aAct ha arm X T₀ (T₀ + n) i)
        simpa [Qpost, saSeq_eq_inv_mul_sum] using harm
      rw [← add_assoc]
      change (if T₀ + n < T₀ then Qpost else sideRootStep γ rAct sSide aAct Qpost
        (T₀ + n - T₀)) (.s0, rAct) = _
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hge h)), Nat.add_sub_cancel_left,
        sideRootStep, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), qLearningUpdate_def,
        hpost_s0, zero_add, sideArm_greedySideArm_eq_sup' sSide aAct Qpost, hsup_eq, ih,
        saSeq_succ]
  rw [hsa, saSeq_eq_inv_mul_sum, hsum n]

/-- Closed-form average expression for `episodicBanditLeftQ` at `(.s0, (.left, 0, 0))`. -/
lemma episodicBanditLeftQ_s0_eq {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (γ : ℝ)
    (arm : ℕ → Fin k₁) (X : Fin k₁ → ℕ → ℝ) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    episodicBanditLeftQ (k₁ := k₁) (k₂ := k₂) γ arm X T₀ T (.s0, (.left, 0, 0)) =
      ((T - T₀ : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T₀ T, γ *
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin k₁ ↦
          (armVisitCount arm i (t + 1) : ℝ)⁻¹ *
            ∑ j : Fin (armVisitCount arm i (t + 1)), X i j.1 :=
  episodicSideBanditQTable_s0_eq γ (.left, 0, 0) (by decide) (by decide)
    (fun i ↦ (.left, i, 0)) (fun _ _ h ↦ by cases h; rfl) arm X hT

/-- Closed-form average expression for `episodicBanditRightQ` at `(.s0, (.right, 0, 0))`. -/
lemma episodicBanditRightQ_s0_eq {k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂] (γ : ℝ)
    (arm : ℕ → Fin k₂) (X : Fin k₂ → ℕ → ℝ) {T₀ T : ℕ} (hT : T₀ ≤ T) :
    episodicBanditRightQ (k₁ := k₁) (k₂ := k₂) γ arm X T₀ T (.s0, (.right, 0, 0)) =
      ((T - T₀ : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ico T₀ T, γ *
        Finset.univ.sup' Finset.univ_nonempty fun j : Fin k₂ ↦
          (armVisitCount arm j (t + 1) : ℝ)⁻¹ *
            ∑ l : Fin (armVisitCount arm j (t + 1)), X j l.1 :=
  episodicSideBanditQTable_s0_eq γ (.right, 0, 0) (by decide) (by decide)
    (fun j ↦ (.right, 0, j)) (fun _ _ h ↦ by cases h; rfl) arm X hT

private lemma cyclic_sup_bounds {k N : ℕ} [NeZero k] (hN : 0 < N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin k → ℕ → Ω → ℝ} {μ σ : ℝ} (hσ : 0 ≤ σ)
    (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    μ + (Real.sqrt (Real.pi * Real.log 2))⁻¹ * (σ / Real.sqrt N) * Real.sqrt (Real.log k) ≤
        ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦
          (N : ℝ)⁻¹ * ∑ j : Fin N, X i j.1 ω) ∂P ∧
      ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦
          (N : ℝ)⁻¹ * ∑ j : Fin N, X i j.1 ω) ∂P ≤
        μ + (σ / Real.sqrt N) * Real.sqrt (2 * Real.log k) := by
  have hlawZ : ∀ i : Fin k, HasLaw (fun ω ↦ (N : ℝ)⁻¹ * ∑ j : Fin N, X i j.1 ω)
      (gaussianReal μ ⟨(σ / Real.sqrt N) ^ 2, sq_nonneg _⟩) P := fun i ↦ by
    have h := hasLaw_sampleMean_fin_gaussianReal hσ hind hX hN i
    rwa [← nnreal_div_sqrt_sq σ N] at h
  simpa [Fintype.card_fin] using integral_sup'_iIndepFun_gaussianReal_bounds
    (div_nonneg hσ (Real.sqrt_nonneg N))
    (iIndepFun_sampleMean_fin hind (fun i j ↦ (hX i j).aemeasurable) fun _ ↦ N) hlawZ

/-- **Theorem A.2, cyclic target-matrix lower bound (`main.tex:968-974`)**. -/
theorem cyclicTargetBanditLeftQ_overestimation_ge {k₁ k₂ N : ℕ} [NeZero k₁] [NeZero k₂]
    (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin k₁ → ℕ → Ω → ℝ} (μ₁ σ₁ μ₂ σ₂ γ : ℝ) (hσ₁ : 0 ≤ σ₁)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P) :
    (γ / Real.sqrt (Real.pi * Real.log 2)) * (σ₁ * Real.sqrt (Real.log k₁) / Real.sqrt N) ≤
      ∫ ω, cyclicTargetBanditLeftQ (k₁ := k₁) (k₂ := k₂) γ N (fun i j ↦ X i j ω)
          (.s0, (.left, 0, 0)) ∂P -
        qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
          (.s0, (.left, 0, 0)) := by
  simp_rw [cyclicTargetBanditLeftQ_s0_eq, integral_const_mul, qStar_twoSidedBanditKernel_s0_left]
  linarith [mul_le_mul_of_nonneg_left (cyclic_sup_bounds hN hσ₁ hind hX).1 hγ₀,
    show (γ / Real.sqrt (Real.pi * Real.log 2)) *
        (σ₁ * Real.sqrt (Real.log k₁) / Real.sqrt N) =
        γ * ((Real.sqrt (Real.pi * Real.log 2))⁻¹ * (σ₁ / Real.sqrt N) * Real.sqrt (Real.log k₁))
      by ring]

/-- **Theorem A.2, cyclic target-matrix upper bound (`main.tex:970`)**. -/
theorem cyclicTargetBanditLeftQ_overestimation_le {k₁ k₂ N : ℕ} [NeZero k₁] [NeZero k₂]
    (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin k₁ → ℕ → Ω → ℝ} (μ₁ σ₁ μ₂ σ₂ γ : ℝ) (hσ₁ : 0 ≤ σ₁)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P) :
    ∫ ω, cyclicTargetBanditLeftQ (k₁ := k₁) (k₂ := k₂) γ N (fun i j ↦ X i j ω)
        (.s0, (.left, 0, 0)) ∂P -
      qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
        (.s0, (.left, 0, 0)) ≤
      γ * σ₁ * Real.sqrt (2 * Real.log k₁ / N) := by
  simp_rw [cyclicTargetBanditLeftQ_s0_eq, integral_const_mul, qStar_twoSidedBanditKernel_s0_left]
  have hk1 : (1 : ℝ) ≤ k₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k₁)
  rw [Real.sqrt_div (mul_nonneg zero_le_two (Real.log_nonneg hk1)) N]
  linarith [mul_le_mul_of_nonneg_left (cyclic_sup_bounds hN hσ₁ hind hX).2 hγ₀,
    show γ * σ₁ * (Real.sqrt (2 * Real.log k₁) / Real.sqrt N) =
        γ * ((σ₁ / Real.sqrt N) * Real.sqrt (2 * Real.log k₁)) by ring]

private lemma sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
    (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))

/-- **Erratum 2 counterexample (`main.tex:932-939`)**: starting from `Q₀ = 0` (`T₀ = 0`) without a
visited-arms warm-up, early unvisited arms retain `0` and pull `𝔼[Q_{N k₁}]` strictly below the
Theorem A.2 bound (`k₁ = 2, k₂ = 1, N = 1, μ₁ = 10, σ₁ = 1, γ = 1/2`). -/
theorem not_thm_a2_from_zero_unvisited :
    ∃ (k₁ k₂ N : ℕ) (_ : NeZero k₁) (_ : NeZero k₂) (_ : 0 < N)
      (μ₁ σ₁ μ₂ σ₂ γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
      (arm : ℕ → Fin k₁) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : Fin k₁ → ℕ → Ω → ℝ),
      0 < σ₁ ∧ (∀ i, armVisitCount arm i (N * k₁) = N) ∧
      (∀ i j, i ≠ j →
        (2 : ℝ) / N ≤ 1 / armVisitCount arm i (N * k₁) + 1 / armVisitCount arm j (N * k₁)) ∧
      iIndepFun (Function.uncurry X) P ∧
      (∀ i j, HasLaw (X i j) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P) ∧
      ∫ ω, episodicBanditLeftQ (k₁ := k₁) (k₂ := k₂) γ arm (fun i j ↦ X i j ω) 0 (N * k₁)
          (.s0, (.left, 0, 0)) ∂P -
        qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
          (.s0, (.left, 0, 0)) <
        (γ / Real.sqrt (Real.pi * Real.log 2)) *
          (σ₁ * Real.sqrt (Real.log k₁) / Real.sqrt N) := by
  let P : Measure (Fin 2 × ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 10 1
  let X : Fin 2 → ℕ → (Fin 2 × ℕ → ℝ) → ℝ := fun i j ω ↦ ω (i, j)
  obtain ⟨hind, hX0⟩ := infinitePi_gaussianReal_spec (I := Fin 2) 10 1
  have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  have hX : ∀ i j, HasLaw (X i j) (gaussianReal 10 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) P := fun i j ↦ by
    rw [hv1]; exact hX0 i j
  refine ⟨2, 1, 1, inferInstance, inferInstance, Nat.one_pos, 10, 1, 0, 1, 1 / 2,
    by norm_num, by norm_num, cyclicArm 2, Fin 2 × ℕ → ℝ, inferInstance, P, X,
    by norm_num, fun i ↦ armVisitCount_cyclicArm_mul 2 i 1, ?_, hind, hX, ?_⟩
  · intro i j _
    rw [armVisitCount_cyclicArm_mul 2 i 1, armVisitCount_cyclicArm_mul 2 j 1]; norm_num
  · have hc00 : armVisitCount (cyclicArm 2) 0 1 = 1 := by
      simp only [armVisitCount, cyclicArm]; decide
    have hc10 : armVisitCount (cyclicArm 2) 1 1 = 0 := by
      simp only [armVisitCount, cyclicArm]; decide
    have hc01 : armVisitCount (cyclicArm 2) 0 2 = 1 := armVisitCount_cyclicArm_mul 2 0 1
    have hc11 : armVisitCount (cyclicArm 2) 1 2 = 1 := armVisitCount_cyclicArm_mul 2 1 1
    have havg1 : ∀ {n : ℕ}, n = 1 → ∀ g : ℕ → ℝ, (n : ℝ)⁻¹ * ∑ j : Fin n, g j.1 = g 0 := by
      rintro _ rfl g; simp
    have havg0 : ∀ {n : ℕ}, n = 0 → ∀ g : ℕ → ℝ, (n : ℝ)⁻¹ * ∑ j : Fin n, g j.1 = 0 := by
      rintro _ rfl g; simp
    have hq : ∀ ω, episodicBanditLeftQ (k₁ := 2) (k₂ := 1) (1 / 2) (cyclicArm 2)
        (fun i j ↦ X i j ω) 0 (1 * 2) (.s0, (.left, 0, 0)) =
        (2 : ℝ)⁻¹ * ((1 / 2 : ℝ) * max (X 0 0 ω) 0 +
          (1 / 2 : ℝ) * (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ X i 0 ω)) := by
      intro ω
      rw [episodicBanditLeftQ_s0_eq _ _ _ (Nat.zero_le _),
        show Finset.Ico 0 (1 * 2) = {0, 1} by decide, Finset.sum_pair (by decide), Nat.sub_zero]
      have ht0 : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
          (armVisitCount (cyclicArm 2) i 1 : ℝ)⁻¹ *
            ∑ j : Fin (armVisitCount (cyclicArm 2) i 1), X i j.1 ω) = max (X 0 0 ω) 0 := by
        rw [sup'_fin_two, havg1 hc00 (fun j ↦ X 0 j ω), havg0 hc10 (fun j ↦ X 1 j ω)]
      have ht1 : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
          (armVisitCount (cyclicArm 2) i 2 : ℝ)⁻¹ *
            ∑ j : Fin (armVisitCount (cyclicArm 2) i 2), X i j.1 ω) =
          Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ X i 0 ω :=
        congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ by
          fin_cases i <;> [exact havg1 hc01 (fun j ↦ X 0 j ω);
            exact havg1 hc11 (fun j ↦ X 1 j ω)])
      norm_num [ht0, ht1]
    simp_rw [hq]
    have hintX0 : Integrable (X 0 0) P :=
      (hX0 0 0).integrable ((memLp_id_gaussianReal 1).integrable le_rfl)
    have hint1 : Integrable (fun ω ↦ max (X 0 0 ω) 0) P := hintX0.sup (integrable_const 0)
    have hint2 : Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
        X i 0 ω) P := integrable_sup'_of_hasLaw_gaussianReal (fun i ↦ hX0 i 0)
    rw [integral_const_mul, integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
    have hE2 : ∫ ω, (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ X i 0 ω) ∂P =
        10 + (Real.sqrt Real.pi)⁻¹ := by
      have hE := integral_sup'_iIndepFun_gaussianReal_eq (μ := 10) (σ := 1) (by norm_num)
        (hind.precomp (g := fun i : Fin 2 ↦ (i, 0)) fun _ _ h ↦ (Prod.mk.inj h).1)
        fun i ↦ hX i 0
      rw [integral_sup'_fin_two_pi_gaussianReal] at hE; simpa [X] using hE
    have hE1 : ∫ ω, max (X 0 0 ω) 0 ∂P ≤ 10 + 1 / 40 := by
      have hsq_mem : MemLp (fun x : ℝ ↦ x - 10) 2 (gaussianReal 10 1) :=
        (memLp_id_gaussianReal (μ := 10) (v := 1) 2).sub (memLp_const 10)
      have hint_sq : Integrable (fun ω ↦ (X 0 0 ω - 10) ^ 2) P :=
        (hX0 0 0).integrable_comp hsq_mem.integrable_sq
      have hint_rhs : Integrable (fun ω ↦ X 0 0 ω + (X 0 0 ω - 10) ^ 2 / 40) P :=
        hintX0.add (hint_sq.div_const 40)
      have hmono := integral_mono hint1 hint_rhs fun ω ↦
        max_le (by linarith [sq_nonneg (X 0 0 ω - 10)]) (by nlinarith [sq_nonneg (X 0 0 ω + 10)])
      have hI0 : ∫ ω, X 0 0 ω ∂P = 10 := by rw [(hX0 0 0).integral_eq, integral_id_gaussianReal]
      have hIsq : ∫ ω, (X 0 0 ω - 10) ^ 2 ∂P = 1 := by
        have hv := variance_fun_id_gaussianReal (μ := 10) (v := 1)
        rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
        have hcomp : ∫ ω, (X 0 0 ω - 10) ^ 2 ∂P = ∫ x, (x - 10) ^ 2 ∂gaussianReal 10 1 :=
          (hX0 0 0).integral_comp
            ((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable
        exact hcomp.trans (by simpa using hv)
      rw [integral_add hintX0 (hint_sq.div_const 40), integral_div, hI0, hIsq] at hmono
      linarith
    rw [hE2, qStar_twoSidedBanditKernel_s0_left]
    have hrhs_eq : ((1 / 2 : ℝ) / Real.sqrt (Real.pi * Real.log 2)) *
        (1 * Real.sqrt (Real.log ((2 : ℕ) : ℝ)) / Real.sqrt (1 : ℕ)) =
        (1 / 2 : ℝ) * (Real.sqrt Real.pi)⁻¹ := by
      have hne : Real.sqrt (Real.log 2) ≠ 0 :=
        (Real.sqrt_pos.2 (Real.log_pos (by norm_num))).ne'
      rw [Nat.cast_one, Real.sqrt_one, div_one, one_mul, Real.sqrt_mul Real.pi_pos.le,
        Nat.cast_ofNat]
      field_simp [hne]
    rw [hrhs_eq]
    have hsqrtpi : Real.sqrt Real.pi < 40 :=
      lt_trans (Real.sqrt_lt_sqrt Real.pi_pos.le Real.pi_lt_four) (by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num)
    have hinv : (40 : ℝ)⁻¹ < (Real.sqrt Real.pi)⁻¹ := by
      simpa [one_div] using one_div_lt_one_div_of_lt (Real.sqrt_pos.2 Real.pi_pos) hsqrtpi
    linarith

private lemma thm_a2_repaired_side {k₁ k₂ k N : ℕ} [NeZero k] (hN : 0 < N) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Fin k → ℕ → Ω → ℝ} {μ σ γ : ℝ} (hσ : 0 ≤ σ)
    (hγ₀ : 0 ≤ γ) (rAct : BanditAction k₁ k₂) {sSide : BanditState} (hs0 : sSide ≠ .s0)
    (hterm : sSide ≠ .terminal) (aAct : Fin k → BanditAction k₁ k₂) (ha : Function.Injective aAct)
    (arm : ℕ → Fin k) {T₀ T : ℕ} (hT : T₀ < T)
    (hvis : ∀ t ∈ Finset.Ico T₀ T, ∀ i : Fin k, 0 < armVisitCount arm i (t + 1))
    (hexpl : ∀ t ∈ Finset.Ico T₀ T, ∀ i j : Fin k, i ≠ j →
      (2 : ℝ) / N ≤ 1 / armVisitCount arm i (t + 1) + 1 / armVisitCount arm j (t + 1))
    (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    γ * μ + (γ / Real.sqrt (Real.pi * Real.log 2)) * (σ * Real.sqrt (Real.log k) / Real.sqrt N) ≤
      ∫ ω, episodicSideBanditQTable γ rAct sSide aAct arm (fun i j ↦ X i j ω) T₀ T
        (.s0, rAct) ∂P := by
  simp_rw [episodicSideBanditQTable_s0_eq γ rAct hs0 hterm aAct ha arm _ hT.le]
  let S : ℕ → Ω → ℝ := fun t ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i : Fin k ↦
    (armVisitCount arm i (t + 1) : ℝ)⁻¹ * ∑ j : Fin (armVisitCount arm i (t + 1)), X i j.1 ω
  have hint_t : ∀ t ∈ Finset.Ico T₀ T, Integrable (fun ω ↦ γ * S t ω) P := fun t ht ↦
    (integrable_sup'_of_hasLaw_gaussianReal (μ := fun _ ↦ μ)
      (v := fun i ↦ ⟨σ ^ 2 / (armVisitCount arm i (t + 1) : ℕ), by positivity⟩)
      fun i ↦ hasLaw_sampleMean_fin_gaussianReal hσ hind hX (hvis t ht i) i).const_mul γ
  rw [integral_const_mul, integral_finsetSum _ hint_t]
  have hsum_ge : ∑ _t ∈ Finset.Ico T₀ T, γ * (μ + (Real.sqrt (Real.pi * Real.log 2))⁻¹ *
        (σ / Real.sqrt N) * Real.sqrt (Real.log k)) ≤
      ∑ t ∈ Finset.Ico T₀ T, ∫ ω, γ * S t ω ∂P :=
    Finset.sum_le_sum fun t ht ↦ by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((cyclic_sup_bounds hN hσ hind hX).1.trans
        (lemma_a1_comparison hσ hind hX (hvis t ht) hN (hexpl t ht))) hγ₀
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum_ge
  have hpos_len : (0 : ℝ) < ((T - T₀ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hT
  have hmul_inv := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 hpos_len.le)
  have hcancel : ((T - T₀ : ℕ) : ℝ)⁻¹ * (((T - T₀ : ℕ) : ℝ) * (γ * (μ +
      (Real.sqrt (Real.pi * Real.log 2))⁻¹ * (σ / Real.sqrt N) * Real.sqrt (Real.log k)))) =
      γ * (μ + (Real.sqrt (Real.pi * Real.log 2))⁻¹ * (σ / Real.sqrt N) *
        Real.sqrt (Real.log k)) := by field_simp [hpos_len.ne']
  rw [hcancel] at hmul_inv
  linarith [show γ * μ + (γ / Real.sqrt (Real.pi * Real.log 2)) *
      (σ * Real.sqrt (Real.log k) / Real.sqrt N) =
      γ * (μ + (Real.sqrt (Real.pi * Real.log 2))⁻¹ * (σ / Real.sqrt N) *
        Real.sqrt (Real.log k)) by ring]

/-- **Theorem A.2, repaired episodic Q-learning lower bound**:
for any schedule `arm` where on `[T₀, T)` every arm is visited and `2/N ≤ 1/n_i(t) + 1/n_j(t)`. -/
theorem thm_a2_repaired_episodicQ {k₁ k₂ N : ℕ} [NeZero k₁] [NeZero k₂] (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin k₁ → ℕ → Ω → ℝ}
    (μ₁ σ₁ μ₂ σ₂ γ : ℝ) (hσ₁ : 0 ≤ σ₁) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (arm : ℕ → Fin k₁) {T₀ T : ℕ} (hT : T₀ < T)
    (hvis : ∀ t ∈ Finset.Ico T₀ T, ∀ i : Fin k₁, 0 < armVisitCount arm i (t + 1))
    (hexpl : ∀ t ∈ Finset.Ico T₀ T, ∀ i j : Fin k₁, i ≠ j →
      (2 : ℝ) / N ≤ 1 / armVisitCount arm i (t + 1) + 1 / armVisitCount arm j (t + 1))
    (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P) :
    qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
        (.s0, (.left, 0, 0)) +
      (γ / Real.sqrt (Real.pi * Real.log 2)) * (σ₁ * Real.sqrt (Real.log k₁) / Real.sqrt N) ≤
      ∫ ω, episodicBanditLeftQ (k₁ := k₁) (k₂ := k₂) γ arm (fun i j ↦ X i j ω) T₀ T
        (.s0, (.left, 0, 0)) ∂P := by
  rw [qStar_twoSidedBanditKernel_s0_left]
  exact thm_a2_repaired_side hN hσ₁ hγ₀ (.left, 0, 0) (by decide) (by decide)
    (fun i ↦ (.left, i, 0)) (fun _ _ h ↦ by cases h; rfl) arm hT hvis hexpl hind hX

/-- Non-vacuous cyclic instantiation of `thm_a2_repaired_episodicQ` over `[k₁ - 1, N * k₁)`. -/
theorem thm_a2_cyclic_postBurnIn {k₁ k₂ N : ℕ} [NeZero k₁] [NeZero k₂] (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Fin k₁ → ℕ → Ω → ℝ}
    (μ₁ σ₁ μ₂ σ₂ γ : ℝ) (hσ₁ : 0 ≤ σ₁) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hind : iIndepFun (Function.uncurry X) P)
    (hX : ∀ i j, HasLaw (X i j) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P) :
    qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
        (.s0, (.left, 0, 0)) +
      (γ / Real.sqrt (Real.pi * Real.log 2)) * (σ₁ * Real.sqrt (Real.log k₁) / Real.sqrt N) ≤
      ∫ ω, episodicBanditLeftQ (k₁ := k₁) (k₂ := k₂) γ (cyclicArm k₁) (fun i j ↦ X i j ω)
        (k₁ - 1) (N * k₁) (.s0, (.left, 0, 0)) ∂P := by
  have hk₁ : 0 < k₁ := Nat.pos_of_ne_zero (NeZero.ne k₁)
  have hT : k₁ - 1 < N * k₁ :=
    (Nat.sub_lt hk₁ Nat.one_pos).trans_le (by simpa using Nat.mul_le_mul_right k₁ hN)
  refine thm_a2_repaired_episodicQ hN μ₁ σ₁ μ₂ σ₂ γ hσ₁ hγ₀ hγ₁ (cyclicArm k₁) hT
    (fun t ht i ↦ armVisitCount_cyclicArm_ge_one k₁ i (by
      simp only [Finset.mem_Ico] at ht; omega))
    (fun t ht i j _ ↦ ?_) hind hX
  simp only [Finset.mem_Ico] at ht
  have hbd : ∀ a : Fin k₁, (1 : ℝ) / N ≤ 1 / armVisitCount (cyclicArm k₁) a (t + 1) := fun a ↦ by
    have hge : 1 ≤ armVisitCount (cyclicArm k₁) a (t + 1) :=
      armVisitCount_cyclicArm_ge_one k₁ a (by omega)
    have ht_le : t + 1 ≤ N * k₁ := by omega
    have hle : armVisitCount (cyclicArm k₁) a (t + 1) ≤ N :=
      (armVisitCount_mono (cyclicArm k₁) a ht_le).trans_eq (armVisitCount_cyclicArm_mul k₁ a N)
    exact one_div_le_one_div_of_le (by exact_mod_cast hge) (by exact_mod_cast hle)
  have h2N : (2 : ℝ) / N = 1 / N + 1 / N := by ring
  linarith [hbd i, hbd j]

/-- **Proposition 2.1 (`\label{prop2}`, `main.tex:305-307`)**: overestimation lower bounds for
episodic Q-learning on both `(.s0, (.left, 0, 0))` and `(.s0, (.right, 0, 0))`. -/
theorem prop_2_1_left_and_right {k₁ k₂ N₁ N₂ : ℕ} [NeZero k₁] [NeZero k₂]
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Fin k₁ → ℕ → Ω₁ → ℝ} {X₂ : Fin k₂ → ℕ → Ω₂ → ℝ}
    (μ₁ σ₁ μ₂ σ₂ γ : ℝ) (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (arm₁ : ℕ → Fin k₁) {T₀₁ T₁ : ℕ} (hT₁ : T₀₁ < T₁)
    (hvis₁ : ∀ t ∈ Finset.Ico T₀₁ T₁, ∀ i : Fin k₁, 0 < armVisitCount arm₁ i (t + 1))
    (hexpl₁ : ∀ t ∈ Finset.Ico T₀₁ T₁, ∀ i j : Fin k₁, i ≠ j →
      (2 : ℝ) / N₁ ≤ 1 / armVisitCount arm₁ i (t + 1) + 1 / armVisitCount arm₁ j (t + 1))
    (hind₁ : iIndepFun (Function.uncurry X₁) P₁)
    (hX₁ : ∀ i j, HasLaw (X₁ i j) (gaussianReal μ₁ ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P₁)
    (arm₂ : ℕ → Fin k₂) {T₀₂ T₂ : ℕ} (hT₂ : T₀₂ < T₂)
    (hvis₂ : ∀ t ∈ Finset.Ico T₀₂ T₂, ∀ j : Fin k₂, 0 < armVisitCount arm₂ j (t + 1))
    (hexpl₂ : ∀ t ∈ Finset.Ico T₀₂ T₂, ∀ i j : Fin k₂, i ≠ j →
      (2 : ℝ) / N₂ ≤ 1 / armVisitCount arm₂ i (t + 1) + 1 / armVisitCount arm₂ j (t + 1))
    (hind₂ : iIndepFun (Function.uncurry X₂) P₂)
    (hX₂ : ∀ i j, HasLaw (X₂ i j) (gaussianReal μ₂ ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P₂) :
    (γ / Real.sqrt (Real.pi * Real.log 2)) * (σ₁ * Real.sqrt (Real.log k₁) / Real.sqrt N₁) ≤
        ∫ ω, episodicBanditLeftQ (k₁ := k₁) (k₂ := k₂) γ arm₁ (fun i j ↦ X₁ i j ω) T₀₁ T₁
            (.s0, (.left, 0, 0)) ∂P₁ -
          qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
            (.s0, (.left, 0, 0)) ∧
      (γ / Real.sqrt (Real.pi * Real.log 2)) * (σ₂ * Real.sqrt (Real.log k₂) / Real.sqrt N₂) ≤
        ∫ ω, episodicBanditRightQ (k₁ := k₁) (k₂ := k₂) γ arm₂ (fun i j ↦ X₂ i j ω) T₀₂ T₂
            (.s0, (.right, 0, 0)) ∂P₂ -
          qStar (twoSidedBanditKernel (k₁ := k₁) (k₂ := k₂) μ₁ σ₁ μ₂ σ₂) hγ₀ hγ₁
            (.s0, (.right, 0, 0)) := by
  refine ⟨?_, ?_⟩
  · have hL := thm_a2_repaired_episodicQ (k₂ := k₂) hN₁ μ₁ σ₁ μ₂ σ₂ γ hσ₁ hγ₀ hγ₁ arm₁ hT₁
      hvis₁ hexpl₁ hind₁ hX₁
    linarith
  · have hR := thm_a2_repaired_side (k₁ := k₁) (k₂ := k₂) (sSide := .s2) hN₂ hσ₂ hγ₀
      (.right, 0, 0) (by decide) (by decide) (fun j ↦ (.right, 0, j))
      (fun _ _ h ↦ by cases h; rfl) arm₂ hT₂ hvis₂ hexpl₂ hind₂ hX₂
    change γ * μ₂ + _ ≤ ∫ ω, episodicBanditRightQ (k₁ := k₁) (k₂ := k₂) γ arm₂
      (fun i j ↦ X₂ i j ω) T₀₂ T₂ (.s0, (.right, 0, 0)) ∂P₂ at hR
    rw [qStar_twoSidedBanditKernel_s0_right]
    linarith

end Papers.arxiv_2506_19478
