module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Ground state energies of
   multipartite $p$-spin models -- partially lifted RDT view", arXiv:2509.05916,
   https://arxiv.org/abs/2509.05916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05916.Defs
public import Mathlib.Topology.Bases

import PaperLib.Probability.GaussianCorrelation.GordonComparison
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Separable Slepian Comparison, Gaussian Product Factorizations, and Small-Temperature Limit

Analytic and probabilistic infrastructure for `Papers.arxiv_2509_05916`:

1. Integrability and exponential-moment positivity for suprema of coordinatewise bounded
   continuous linear Gaussian processes indexed by a nonempty separable topological space `T`.
2. Extension of `ProbabilityTheory.slepian_integral_exp_mul_sup'_linear_pi_gaussianReal` from
   finite index sets to arbitrary nonempty separable spaces `T` via dense-sequence approximation
   and dominated convergence.
3. Jensen's inequality `∫ Φ ≤ c⁻¹ log ∫ exp (c * Φ)` and the `c → 0+` CGF derivative limit
   `Tendsto (fun c ↦ c⁻¹ * log ∫ exp (c * Φ)) (𝓝[>] 0) (𝓝 (∫ Φ))` under `stdGaussianOn ι`.
4. Measure-preserving factorizations of `stdGaussianOn` over `Option ι`, `Fin p × ι`, and
   dependent sigma products `(j : κ) × ν j`.

## Main declarations

* `Papers.arxiv_2509_05916.integrable_exp_mul_abs_gaussianReal`,
  `Papers.arxiv_2509_05916.integrable_prod_exp_mul_abs_stdGaussianOn`: dominating exponential
  integrability for standard normal vectors.
* `Papers.arxiv_2509_05916.bddAbove_range_linear_pi`,
  `Papers.arxiv_2509_05916.abs_iSup_linear_pi_le`,
  `Papers.arxiv_2509_05916.measurable_iSup_linear_pi`,
  `Papers.arxiv_2509_05916.integrable_iSup_linear_pi`,
  `Papers.arxiv_2509_05916.integrable_exp_mul_iSup_linear_pi`,
  `Papers.arxiv_2509_05916.integral_exp_mul_iSup_linear_pi_pos`: boundedness, measurability,
  integrability, and positivity for continuous separable Gaussian suprema.
* `Papers.arxiv_2509_05916.slepian_integral_exp_mul_iSup_linear_pi`: separable Slepian
  exponential-moment comparison theorem.
* `Papers.arxiv_2509_05916.integral_le_inv_mul_log_integral_exp`,
  `Papers.arxiv_2509_05916.tendsto_inv_mul_log_integral_exp_nhdsGT_zero`: Jensen lower bound
  and `c → 0+` log-MGF derivative limit.
* `Papers.arxiv_2509_05916.iSup_add_const`,
  `Papers.arxiv_2509_05916.integral_stdGaussianOn_option_exp_mul_add`,
  `Papers.arxiv_2509_05916.integral_stdGaussianOn_sigma_prod`,
  `Papers.arxiv_2509_05916.integral_stdGaussianOn_prod_fin_prod`: supremum shift and
  Gaussian product-law factorizations.

## Source correspondence

* Supports the Slepian exponential comparison steps `(eq:mr6)`–`(eq:mr8)` and
  `(eq:mr14)`–`(eq:mr15)` in `Theorem 1`, the product factorization
  `(eq:cor1eq1)` and small-temperature limit `(eq:cor1eq2)`, `(eq:mr17)`–`(eq:mr18)` in
  `Corollary 1`, `Remark 2`, and `Corollary 2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2509_05916

/-! ### Dominating Integrability for Standard Normal Vectors -/

/-- `x ↦ exp (K * |x|)` is integrable under `gaussianReal 0 1` for every real `K`. -/
theorem integrable_exp_mul_abs_gaussianReal (K : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (K * |x|)) (gaussianReal 0 1) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (K * x) + Real.exp ((-K) * x))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal K).add (integrable_exp_mul_gaussianReal (-K))
  refine hint.mono' ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- `g ↦ ∏ a, exp (K * |g a|)` is integrable under `stdGaussianOn ι` for every real `K`. -/
theorem integrable_prod_exp_mul_abs_stdGaussianOn {ι : Type*} [Fintype ι] (K : ℝ) :
    Integrable (fun g : ι → ℝ ↦ ∏ a : ι, Real.exp (K * |g a|)) (stdGaussianOn ι) := by
  rw [stdGaussianOn_def]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_abs_gaussianReal K

/-! ### Boundedness, Dense-Sequence Approximation, and Separable Slepian -/

private lemma abs_sum_mul_le {ι : Type*} [Fintype ι] (v g : ι → ℝ) {M : ℝ}
    (hM : ∀ a, |v a| ≤ M) :
    |∑ a : ι, v a * g a| ≤ M * ∑ a : ι, |g a| := by
  calc
    |∑ a : ι, v a * g a| ≤ ∑ a : ι, |v a * g a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : ι, |v a| * |g a| := by simp_rw [abs_mul]
    _ ≤ ∑ a : ι, M * |g a| :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hM a) (abs_nonneg _)
    _ = M * ∑ a : ι, |g a| := by rw [← Finset.mul_sum]

/-- Uniform linear-form bound `|∑ a, A t a * g a| ≤ M * ∑ a, |g a|` and `BddAbove` for
the range over `t : T`. -/
theorem bddAbove_range_linear_pi {T ι : Type*} [Fintype ι] (A : T → ι → ℝ)
    {M : ℝ} (hM_A : ∀ t a, |A t a| ≤ M) (g : ι → ℝ) :
    BddAbove (Set.range fun t : T ↦ ∑ a : ι, A t a * g a) := by
  refine ⟨M * ∑ a : ι, |g a|, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (abs_sum_mul_le (A t) g (hM_A t))).2

/-- Pointwise bound `|⨆ t : T, ∑ a, A t a * g a| ≤ M * ∑ a, |g a|` for nonempty `T`. -/
theorem abs_iSup_linear_pi_le {T ι : Type*} [Nonempty T] [Fintype ι] (A : T → ι → ℝ)
    {M : ℝ} (hM_A : ∀ t a, |A t a| ≤ M) (g : ι → ℝ) :
    |⨆ t : T, ∑ a : ι, A t a * g a| ≤ M * ∑ a : ι, |g a| := by
  have hbdd := bddAbove_range_linear_pi A hM_A g
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · obtain ⟨t₀⟩ := ‹Nonempty T›
    calc
      -(M * ∑ a : ι, |g a|) ≤ ∑ a : ι, A t₀ a * g a :=
        (abs_le.mp (abs_sum_mul_le (A t₀) g (hM_A t₀))).1
      _ ≤ ⨆ t : T, ∑ a : ι, A t a * g a := le_ciSup hbdd t₀
  · refine ciSup_le fun t ↦ (abs_le.mp (abs_sum_mul_le (A t) g (hM_A t))).2

private lemma exp_mul_le_prod_exp_abs {ι : Type*} [Fintype ι] {c M x : ℝ}
    (g : ι → ℝ) (hx : |x| ≤ M * ∑ a : ι, |g a|) :
    Real.exp (c * x) ≤ ∏ a : ι, Real.exp (|c| * M * |g a|) := by
  have hcx : c * x ≤ |c| * |x| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hle : c * x ≤ ∑ a : ι, |c| * M * |g a| := by
    calc
      c * x ≤ |c| * |x| := hcx
      _ ≤ |c| * (M * ∑ a : ι, |g a|) := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
      _ = ∑ a : ι, |c| * M * |g a| := by rw [← mul_assoc, Finset.mul_sum]
  simpa only [Real.exp_sum] using Real.exp_le_exp.mpr hle

private lemma tendsto_sup'_dense_seq {T ι : Type*} [TopologicalSpace T] [Nonempty T] [Fintype ι]
    (A : T → ι → ℝ) (hA_cont : ∀ a, Continuous fun t ↦ A t a)
    {M : ℝ} (hM_A : ∀ t a, |A t a| ≤ M) {d : ℕ → T} (hd : DenseRange d) (g : ι → ℝ) :
    Tendsto
      (fun N : ℕ ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ ∑ a : ι, A (d i) a * g a)
      atTop (𝓝 (⨆ t : T, ∑ a : ι, A t a * g a)) := by
  let φ : T → ℝ := fun t ↦ ∑ a : ι, A t a * g a
  let S := ⨆ t : T, φ t
  have hφ_cont : Continuous φ :=
    continuous_finsetSum Finset.univ fun a _ ↦ (hA_cont a).mul continuous_const
  have hbdd : BddAbove (Set.range φ) := bddAbove_range_linear_pi A hM_A g
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup (f := φ) (by linarith : S - ε < S)
  have hopen : IsOpen (φ ⁻¹' Set.Ioi (S - ε)) := isOpen_Ioi.preimage hφ_cont
  obtain ⟨k, hk⟩ := hd.exists_mem_open hopen ⟨t, ht⟩
  refine ⟨k, fun N hN ↦ ?_⟩
  let F := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ φ (d i)
  have hle : F ≤ S := Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ le_ciSup hbdd (d i)
  have hlt : S - ε < F := by
    let idx : Fin (N + 1) := ⟨k, by omega⟩
    have hmem : φ (d idx) ∈ Set.Ioi (S - ε) := hk
    exact lt_of_lt_of_le hmem (Finset.le_sup' (fun i : Fin (N + 1) ↦ φ (d i)) (Finset.mem_univ idx))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

/-- Measurability of `g ↦ ⨆ t : T, ∑ a, A t a * g a` for continuous bounded `A` on a
separable nonempty space `T`. -/
theorem measurable_iSup_linear_pi {T ι : Type*} [TopologicalSpace T] [SeparableSpace T]
    [Nonempty T] [Fintype ι] (A : T → ι → ℝ) (hA_cont : ∀ a, Continuous fun t ↦ A t a)
    {M : ℝ} (hM_A : ∀ t a, |A t a| ≤ M) :
    Measurable fun g : ι → ℝ ↦ ⨆ t : T, ∑ a : ι, A t a * g a := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq T
  refine measurable_of_tendsto_metrizable (fun N : ℕ ↦ ?_) (tendsto_pi_nhds.mpr fun g ↦
    tendsto_sup'_dense_seq A hA_cont hM_A hd g)
  have hcontN : Continuous fun g : ι → ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ ∑ a : ι, A (d i) a * g a := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_
    exact continuous_finsetSum Finset.univ fun a _ ↦ continuous_const.mul (continuous_apply a)
  exact hcontN.measurable

/-- Integrability of `g ↦ ⨆ t : T, ∑ a, A t a * g a` under `stdGaussianOn ι`. -/
theorem integrable_iSup_linear_pi {T ι : Type*} [TopologicalSpace T] [SeparableSpace T]
    [Nonempty T] [Fintype ι] (A : T → ι → ℝ) (hA_cont : ∀ a, Continuous fun t ↦ A t a)
    {M : ℝ} (hM_A : ∀ t a, |A t a| ≤ M) :
    Integrable (fun g : ι → ℝ ↦ ⨆ t : T, ∑ a : ι, A t a * g a) (stdGaussianOn ι) := by
  have hbound : Integrable (fun g : ι → ℝ ↦ M * ∑ a : ι, |g a|) (stdGaussianOn ι) := by
    refine (integrable_finsetSum Finset.univ fun a _ ↦ ?_).const_mul M
    have hev :=
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp_of_integrable
        ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).abs
    simpa only [stdGaussianOn_def, Function.comp_def, id_eq] using hev
  refine hbound.mono' (measurable_iSup_linear_pi A hA_cont hM_A).aestronglyMeasurable
    (ae_of_all _ fun g ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_iSup_linear_pi_le A hM_A g

/-- Integrability of `g ↦ exp (c * ⨆ t : T, ∑ a, A t a * g a)` under `stdGaussianOn ι`. -/
theorem integrable_exp_mul_iSup_linear_pi {T ι : Type*} [TopologicalSpace T] [SeparableSpace T]
    [Nonempty T] [Fintype ι] (A : T → ι → ℝ) (hA_cont : ∀ a, Continuous fun t ↦ A t a)
    {M : ℝ} (hM_A : ∀ t a, |A t a| ≤ M) (c : ℝ) :
    Integrable (fun g : ι → ℝ ↦ Real.exp (c * ⨆ t : T, ∑ a : ι, A t a * g a))
      (stdGaussianOn ι) := by
  refine (integrable_prod_exp_mul_abs_stdGaussianOn (|c| * M)).mono' ?_ (ae_of_all _ fun g ↦ ?_)
  · exact (continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (measurable_iSup_linear_pi A hA_cont hM_A) |>.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact exp_mul_le_prod_exp_abs g (abs_iSup_linear_pi_le A hM_A g)

/-- Positivity of `∫ g, exp (c * ⨆ t : T, ∑ a, A t a * g a) ∂stdGaussianOn ι`. -/
theorem integral_exp_mul_iSup_linear_pi_pos {T ι : Type*} [TopologicalSpace T] [SeparableSpace T]
    [Nonempty T] [Fintype ι] (A : T → ι → ℝ) (hA_cont : ∀ a, Continuous fun t ↦ A t a)
    {M : ℝ} (hM_A : ∀ t a, |A t a| ≤ M) (c : ℝ) :
    0 < ∫ g : ι → ℝ, Real.exp (c * ⨆ t : T, ∑ a : ι, A t a * g a) ∂stdGaussianOn ι := by
  have hint := integrable_exp_mul_iSup_linear_pi A hA_cont hM_A c
  have hjen := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _)
    ((integrable_iSup_linear_pi A hA_cont hM_A).const_mul c) hint
  exact lt_of_lt_of_le (Real.exp_pos _) hjen

/-- **Separable Slepian exponential-moment comparison.** For nonempty separable topological spaces
`T`, finite coordinate indices `ι₁` and `ι₂`, and continuous coordinatewise bounded linear
coefficients `A : T → ι₁ → ℝ` and `B : T → ι₂ → ℝ` satisfying `∑ a, (A t a)^2 = ∑ b, (B t b)^2`
and `∑ a, A s a * A t a ≤ ∑ b, B s b * B t b` (`s ≠ t`), for all `0 ≤ c`,
`∫ h, exp (c * ⨆ t, ∑ b, B t b * h b) ∂stdGaussianOn ι₂ ≤
  ∫ g, exp (c * ⨆ t, ∑ a, A t a * g a) ∂stdGaussianOn ι₁`. -/
theorem slepian_integral_exp_mul_iSup_linear_pi
    {T ι₁ ι₂ : Type*} [TopologicalSpace T] [SeparableSpace T] [Nonempty T]
    [Fintype ι₁] [Fintype ι₂]
    (A : T → ι₁ → ℝ) (B : T → ι₂ → ℝ)
    (hA_cont : ∀ a, Continuous fun t ↦ A t a)
    (hB_cont : ∀ b, Continuous fun t ↦ B t b)
    {M : ℝ} (hM_A : ∀ t a, |A t a| ≤ M) (hM_B : ∀ t b, |B t b| ≤ M)
    (hdiag : ∀ t : T, ∑ a : ι₁, (A t a) ^ 2 = ∑ b : ι₂, (B t b) ^ 2)
    (hoff : ∀ s t : T, s ≠ t → ∑ a : ι₁, A s a * A t a ≤ ∑ b : ι₂, B s b * B t b)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ h, Real.exp (c * ⨆ t : T, ∑ b : ι₂, B t b * h b) ∂stdGaussianOn ι₂ ≤
      ∫ g, Real.exp (c * ⨆ t : T, ∑ a : ι₁, A t a * g a) ∂stdGaussianOn ι₁ := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq T
  let FA : ℕ → (ι₁ → ℝ) → ℝ := fun N g ↦
    Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ ∑ a, A (d i) a * g a)
  let FB : ℕ → (ι₂ → ℝ) → ℝ := fun N h ↦
    Real.exp (c * Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦ ∑ b, B (d i) b * h b)
  have hFA_meas (N : ℕ) : AEStronglyMeasurable (FA N) (stdGaussianOn ι₁) := by
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_exp.comp (continuous_const.mul
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_))
    exact continuous_finsetSum Finset.univ fun a _ ↦ continuous_const.mul (continuous_apply a)
  have hFB_meas (N : ℕ) : AEStronglyMeasurable (FB N) (stdGaussianOn ι₂) := by
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_exp.comp (continuous_const.mul
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_))
    exact continuous_finsetSum Finset.univ fun b _ ↦ continuous_const.mul (continuous_apply b)
  have hFA_bound (N : ℕ) (g : ι₁ → ℝ) :
      ‖FA N g‖ ≤ ∏ a : ι₁, Real.exp (|c| * M * |g a|) := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine exp_mul_le_prod_exp_abs g ?_
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · refine le_trans (abs_le.mp (abs_sum_mul_le (A (d 0)) g (hM_A (d 0)))).1 ?_
      exact Finset.le_sup' (fun i : Fin (N + 1) ↦ ∑ a, A (d i) a * g a)
        (Finset.mem_univ (0 : Fin (N + 1)))
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        (abs_le.mp (abs_sum_mul_le (A (d i)) g (hM_A (d i)))).2
  have hFB_bound (N : ℕ) (h : ι₂ → ℝ) :
      ‖FB N h‖ ≤ ∏ b : ι₂, Real.exp (|c| * M * |h b|) := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine exp_mul_le_prod_exp_abs h ?_
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · refine le_trans (abs_le.mp (abs_sum_mul_le (B (d 0)) h (hM_B (d 0)))).1 ?_
      exact Finset.le_sup' (fun i : Fin (N + 1) ↦ ∑ b, B (d i) b * h b)
        (Finset.mem_univ (0 : Fin (N + 1)))
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        (abs_le.mp (abs_sum_mul_le (B (d i)) h (hM_B (d i)))).2
  have htendA : Tendsto (fun N ↦ ∫ g, FA N g ∂stdGaussianOn ι₁) atTop
      (𝓝 (∫ g, Real.exp (c * ⨆ t : T, ∑ a : ι₁, A t a * g a) ∂stdGaussianOn ι₁)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun g ↦ ∏ a : ι₁, Real.exp (|c| * M * |g a|)) hFA_meas
      (integrable_prod_exp_mul_abs_stdGaussianOn (|c| * M))
      (fun N ↦ ae_of_all _ (hFA_bound N)) (ae_of_all _ fun g ↦ ?_)
    exact (Real.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.mul (tendsto_sup'_dense_seq A hA_cont hM_A hd g)))
  have htendB : Tendsto (fun N ↦ ∫ h, FB N h ∂stdGaussianOn ι₂) atTop
      (𝓝 (∫ h, Real.exp (c * ⨆ t : T, ∑ b : ι₂, B t b * h b) ∂stdGaussianOn ι₂)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun h ↦ ∏ b : ι₂, Real.exp (|c| * M * |h b|)) hFB_meas
      (integrable_prod_exp_mul_abs_stdGaussianOn (|c| * M))
      (fun N ↦ ae_of_all _ (hFB_bound N)) (ae_of_all _ fun h ↦ ?_)
    exact (Real.continuous_exp.tendsto _).comp
      ((tendsto_const_nhds.mul (tendsto_sup'_dense_seq B hB_cont hM_B hd h)))
  have hN_le (N : ℕ) : ∫ h, FB N h ∂stdGaussianOn ι₂ ≤ ∫ g, FA N g ∂stdGaussianOn ι₁ := by
    simp only [FB, FA, stdGaussianOn_def]
    refine slepian_integral_exp_mul_sup'_linear_pi_gaussianReal
      (fun i : Fin (N + 1) ↦ A (d i)) (fun i : Fin (N + 1) ↦ B (d i))
      (fun i ↦ hdiag (d i)) (fun i j _ ↦ ?_) hc
    by_cases hd_eq : d i = d j
    · rw [hd_eq]
      have hd_sq := hdiag (d j)
      simpa only [sq] using hd_sq.le
    · exact hoff (d i) (d j) hd_eq
  exact le_of_tendsto_of_tendsto' htendB htendA hN_le

/-! ### Jensen Inequality and Small-Temperature Limit (`c → 0+`) -/

/-- Jensen lower bound `∫ Φ ∂μ ≤ c⁻¹ * log ∫ exp (c * Φ) ∂μ` for `0 < c` on any probability
measure `μ`. -/
theorem integral_le_inv_mul_log_integral_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Φ : Ω → ℝ}
    (hΦ_int : Integrable Φ μ) {c : ℝ} (hc : 0 < c)
    (hexp_int : Integrable (fun ω ↦ Real.exp (c * Φ ω)) μ) :
    ∫ ω, Φ ω ∂μ ≤ c⁻¹ * Real.log (∫ ω, Real.exp (c * Φ ω) ∂μ) := by
  have hjen := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) (hΦ_int.const_mul c) hexp_int
  have hlog : c * ∫ ω, Φ ω ∂μ ≤ Real.log (∫ ω, Real.exp (c * Φ ω) ∂μ) := by
    calc
      c * ∫ ω, Φ ω ∂μ = ∫ ω, c * Φ ω ∂μ := (integral_const_mul c Φ).symm
      _ = Real.log (Real.exp (∫ ω, c * Φ ω ∂μ)) := (Real.log_exp _).symm
      _ ≤ Real.log (∫ ω, Real.exp (c * Φ ω) ∂μ) :=
        Real.log_le_log (Real.exp_pos _) hjen
  calc
    ∫ ω, Φ ω ∂μ = c⁻¹ * (c * ∫ ω, Φ ω ∂μ) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * Real.log (∫ ω, Real.exp (c * Φ ω) ∂μ) :=
      mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hc.le)

/-- Small-temperature limit `Tendsto (fun c ↦ c⁻¹ * log ∫ exp (c * Φ) ∂stdGaussianOn ι)
(𝓝[>] 0) (𝓝 (∫ Φ ∂stdGaussianOn ι))` for any measurable `Φ` dominated by `M * ∑ a, |g a|`. -/
theorem tendsto_inv_mul_log_integral_exp_nhdsGT_zero
    {ι : Type*} [Fintype ι] {Φ : (ι → ℝ) → ℝ} (hΦ_meas : Measurable Φ)
    {M : ℝ} (hΦ_bound : ∀ g : ι → ℝ, |Φ g| ≤ M * ∑ a : ι, |g a|) :
    Tendsto (fun c : ℝ ↦ c⁻¹ * Real.log (∫ g, Real.exp (c * Φ g) ∂stdGaussianOn ι))
      (𝓝[>] 0) (𝓝 (∫ g, Φ g ∂stdGaussianOn ι)) := by
  let μ := stdGaussianOn ι
  let F : ℝ → (ι → ℝ) → ℝ := fun c g ↦ Real.exp (c * Φ g)
  let F' : ℝ → (ι → ℝ) → ℝ := fun c g ↦ Φ g * Real.exp (c * Φ g)
  let bound : (ι → ℝ) → ℝ := fun g ↦ ∏ a : ι, Real.exp (2 * M * |g a|)
  have hF_meas : ∀ᶠ c in 𝓝 (0 : ℝ), AEStronglyMeasurable (F c) μ :=
    Eventually.of_forall fun c ↦
      ((continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        hΦ_meas).aestronglyMeasurable
  have hF_int : Integrable (F 0) μ := by
    simp only [F, zero_mul, Real.exp_zero]
    exact integrable_const (1 : ℝ)
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    simpa only [F', zero_mul, Real.exp_zero, mul_one] using hΦ_meas.aestronglyMeasurable
  have h_bound : ∀ᵐ g ∂μ, ∀ c ∈ Metric.ball (0 : ℝ) 1, ‖F' c g‖ ≤ bound g := by
    refine ae_of_all _ fun g c hc ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hc
    have hle1 : |Φ g| ≤ Real.exp (|Φ g|) := by linarith [Real.add_one_le_exp (|Φ g|)]
    have hle2 : c * Φ g ≤ |Φ g| := by
      calc
        c * Φ g ≤ |c * Φ g| := le_abs_self _
        _ = |c| * |Φ g| := abs_mul _ _
        _ ≤ 1 * |Φ g| := mul_le_mul_of_nonneg_right hc.le (abs_nonneg _)
        _ = |Φ g| := one_mul _
    have hle3 : Real.exp (2 * |Φ g|) ≤ bound g := by
      calc
        Real.exp (2 * |Φ g|) ≤ Real.exp (2 * (M * ∑ a : ι, |g a|)) :=
          Real.exp_le_exp.mpr (by linarith [hΦ_bound g])
        _ = ∏ a : ι, Real.exp (2 * M * |g a|) := by
          rw [← Real.exp_sum, ← Finset.mul_sum, mul_assoc]
    calc
      ‖F' c g‖ = |Φ g| * Real.exp (c * Φ g) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (|Φ g|) * Real.exp (|Φ g|) :=
        mul_le_mul hle1 (Real.exp_le_exp.mpr hle2) (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * |Φ g|) := by rw [← Real.exp_add]; ring_nf
      _ ≤ bound g := hle3
  have hbound_int : Integrable bound μ := integrable_prod_exp_mul_abs_stdGaussianOn (2 * M)
  have h_diff : ∀ᵐ g ∂μ, ∀ c ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun t ↦ F t g) (F' c g) c := by
    refine ae_of_all _ fun g c _ ↦ ?_
    have hd := ((hasDerivAt_id c).mul_const (Φ g)).exp
    simpa only [F, F', id_eq, one_mul, mul_comm (Real.exp _)] using hd
  have hG := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hG0 : (∫ g, F 0 g ∂μ) = 1 := by simp [F, μ]
  have hlog := hG.log (by rw [hG0]; exact one_ne_zero)
  simp only [F', zero_mul, Real.exp_zero, mul_one, hG0, div_one] at hlog
  have hsl := hasDerivAt_iff_tendsto_slope.mp hlog
  have hsl' : Tendsto (fun c : ℝ ↦ c⁻¹ * Real.log (∫ g, Real.exp (c * Φ g) ∂μ))
      (𝓝[≠] 0) (𝓝 (∫ g, Φ g ∂μ)) := by
    refine hsl.congr' (Eventually.of_forall fun c ↦ ?_)
    rw [slope_def_field]
    simp only [F, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, measureReal_def,
      measure_univ, ENNReal.toReal_one, mul_one, Real.log_one, sub_zero, div_eq_inv_mul]
  exact hsl'.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)

/-! ### Gaussian Product-Law Factorizations -/

/-- Shifts inside `⨆ t : T, (f t + b)` factor out when `T` is nonempty and `f` is bounded above. -/
theorem iSup_add_const {T : Type*} [Nonempty T] (f : T → ℝ) (hf : BddAbove (Set.range f))
    (b : ℝ) :
    (⨆ t : T, f t + b) = (⨆ t : T, f t) + b := by
  have hbdd : BddAbove (Set.range fun t : T ↦ f t + b) := by
    refine ⟨(⨆ t, f t) + b, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact by linarith [le_ciSup hf t]
  have h1 : (⨆ t : T, f t + b) ≤ (⨆ t : T, f t) + b :=
    ciSup_le fun t ↦ by linarith [le_ciSup hf t]
  have h2 : (⨆ t : T, f t) ≤ (⨆ t : T, f t + b) - b :=
    ciSup_le fun t ↦ by linarith [le_ciSup hbdd t]
  linarith

/-- Product law over `Option ι` splits off the `none` standard normal variable as an independent
exponential factor `exp ((c * s)^2 / 2)`. -/
theorem integral_stdGaussianOn_option_exp_mul_add {ι : Type*} [Fintype ι]
    (Φ : (ι → ℝ) → ℝ) (c s : ℝ) :
    ∫ z : Option ι → ℝ, Real.exp (c * (Φ (fun a ↦ z (some a)) + s * z none))
        ∂stdGaussianOn (Option ι) =
      (∫ A : ι → ℝ, Real.exp (c * Φ A) ∂stdGaussianOn ι) * Real.exp ((c * s) ^ 2 / 2) := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option ι ↦ ℝ)
  have hmp : MeasurePreserving e.symm
      ((stdGaussianOn ι).prod (gaussianReal 0 1)) (stdGaussianOn (Option ι)) := by
    rw [stdGaussianOn_def, stdGaussianOn_def]
    refine ⟨e.symm.measurable, ?_⟩
    exact Measure.pi_map_piOptionEquivProd (fun _ : Option ι ↦ gaussianReal 0 1)
  rw [← hmp.integral_comp']
  have heq : (fun p : (ι → ℝ) × ℝ ↦
      Real.exp (c * (Φ (fun a ↦ (e.symm p) (some a)) + s * (e.symm p) none))) =
      fun p : (ι → ℝ) × ℝ ↦ Real.exp (c * Φ p.1) * Real.exp ((c * s) * p.2) := by
    ext ⟨A, g⟩
    have hnone : e.symm (A, g) none = g := rfl
    have hsome (a : ι) : e.symm (A, g) (some a) = A a := rfl
    simp only [hnone, hsome, mul_add, Real.exp_add, mul_assoc]
  rw [heq, integral_prod_mul (fun A ↦ Real.exp (c * Φ A)) (fun g ↦ Real.exp ((c * s) * g))]
  congr 1
  simpa only [mgf, pow_two] using
    congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) (c * s) |>.trans (by
      simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, pow_two])

/-- Dependent sigma currying for expectations of products over `stdGaussianOn ((j : κ) × ν j)`. -/
theorem integral_stdGaussianOn_sigma_prod {κ : Type*} {ν : κ → Type*}
    [Fintype κ] [∀ j, Fintype (ν j)] (f : (j : κ) → (ν j → ℝ) → ℝ) :
    ∫ g : ((j : κ) × ν j) → ℝ, (∏ j : κ, f j (fun k ↦ g ⟨j, k⟩))
        ∂stdGaussianOn ((j : κ) × ν j) =
      ∏ j : κ, ∫ x : ν j → ℝ, f j x ∂stdGaussianOn (ν j) := by
  have hmp := TauCeti.measurePreserving_piCurry (fun (j : κ) (_ : ν j) ↦ gaussianReal 0 1)
  have h1 := hmp.integral_comp' (g := fun G : (j : κ) → ν j → ℝ ↦ ∏ j : κ, f j (G j))
  have h2 := integral_fintype_prod_eq_prod f
    (μ := fun j : κ ↦ Measure.pi fun _ : ν j ↦ gaussianReal 0 1)
  have h3 : (∫ x : ((j : κ) × ν j) → ℝ,
      (fun G : (j : κ) → ν j → ℝ ↦ ∏ j : κ, f j (G j))
        (MeasurableEquiv.piCurry (fun _ _ ↦ ℝ) x) ∂Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ g : ((j : κ) × ν j) → ℝ, ∏ j : κ, f j (fun k ↦ g ⟨j, k⟩)
        ∂Measure.pi fun _ ↦ gaussianReal 0 1 := by rfl
  rw [stdGaussianOn_def]
  simp_rw [stdGaussianOn_def]
  exact h3.symm.trans (h1.trans h2)

/-- Factorization of product integrands over `stdGaussianOn (Fin p × ι)`. -/
theorem integral_stdGaussianOn_prod_fin_prod {p : ℕ} {ι : Type*} [Fintype ι]
    (f : Fin p → (ι → ℝ) → ℝ) :
    ∫ g : (Fin p × ι) → ℝ, (∏ j : Fin p, f j (fun i ↦ g (j, i)))
        ∂stdGaussianOn (Fin p × ι) =
      ∏ j : Fin p, ∫ x : ι → ℝ, f j x ∂stdGaussianOn ι := by
  let e : ((j : Fin p) × ι) ≃ (Fin p × ι) := Equiv.sigmaEquivProd (Fin p) ι
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin p × ι ↦ gaussianReal 0 1) e
  rw [stdGaussianOn_def, ← hmp.integral_comp']
  have heq : (fun g : ((j : Fin p) × ι) → ℝ ↦
      ∏ j : Fin p, f j (fun i ↦ MeasurableEquiv.piCongrLeft
        (fun _ : Fin p × ι ↦ ℝ) e g (j, i))) =
      fun g : ((j : Fin p) × ι) → ℝ ↦ ∏ j : Fin p, f j (fun i ↦ g ⟨j, i⟩) := by
    ext g
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rfl
  rw [heq]
  simpa only [stdGaussianOn_def] using integral_stdGaussianOn_sigma_prod f

end Papers.arxiv_2509_05916
