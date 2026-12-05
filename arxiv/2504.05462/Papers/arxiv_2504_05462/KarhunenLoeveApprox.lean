module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, "Quantum
   Mechanics and Neural Networks", arXiv:2504.05462 (v1), https://arxiv.org/abs/2504.05462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05462.KarhunenLoeve

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Countable-Parameter NN-QM, Quantum Universal Approximation, and KKL Optimality

Formalization of Section 2.3 (eq. 2.14, countable-parameter and truncated KKL neural network
architectures, quantum universal approximation, and KKL optimality) of Christian Ferko and James
Halverson, *"Quantum Mechanics and Neural Networks"* (`arXiv:2504.05462v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Countable-Parameter & Truncated NN-QM Architectures (Section 2.3, eq. 2.14)**:
  `kklTruncatedNN`, `isNNQM_kklTruncatedNN`, `measurable_tsum_mul_const`, `kklCountableNN`, and
  `kklCountableNN_ae_eq_of_summable`.
- **Quantum Universal Approximation (Section 2.3, line 427)**:
  uniform-in-$t$ $L^2$ convergence on $[a, b]$ (`kklTruncatedNN_tendstoUniformlyOn_L2`),
  convergence of 1-point and 2-point Schwinger functions (`schwinger_one_kklTruncatedNN`,
  `kklTruncatedNN_tendsto_schwinger_one`, `kklTruncatedNN_tendsto_schwinger_two`,
  `kklTruncatedNN_tendstoUniformlyOn_schwinger_two`), and weak / bounded-Lipschitz and
  characteristic-function convergence of all finite-dimensional distributions on $[a, b]$
  (`kklTruncatedNN_tendsto_boundedLipschitz`, `kklTruncatedNN_tendsto_charFun`).
- **KKL Optimality (Section 2.3, line 427)**:
  captured-variance optimality (`kkl_captured_variance_le`) and integrated mean-square error
  optimality (`kkl_mean_square_error_le`, `kkl_mean_square_error_le_of_mean_zero`).

## Source correspondence

- `main.tex` (`arXiv:2504.05462v1`):
  - Section 2.3, lines 404–428:
    eq. (2.14) `\label{general_QM_NN}` (`kklTruncatedNN`, `isNNQM_kklTruncatedNN`,
    `kklCountableNN`, `kklCountableNN_ae_eq_of_summable`), quantum universal approximation
    (`kklTruncatedNN_tendstoUniformlyOn_L2`, `kklTruncatedNN_tendsto_schwinger_one`,
    `kklTruncatedNN_tendsto_schwinger_two`, `kklTruncatedNN_tendsto_boundedLipschitz`,
    `kklTruncatedNN_tendsto_charFun`), and KKL optimality (`kkl_captured_variance_le`,
    `kkl_mean_square_error_le`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix intervalIntegral

namespace Papers.arxiv_2504_05462

/-! ### Private analytic and Hilbert-space helpers -/

section Helpers
private lemma inner_toLp_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hωf hωg
  rw [hωf, hωg, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_toLp_sub_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂P := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with ω hsub hωf hωg
  rw [hsub, Pi.sub_apply, hωf, hωg, RCLike.inner_apply, conj_trivial, sq]

private noncomputable def mqmLp {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) (t : ℝ) : Lp ℝ 2 P :=
  (hX.memLp t).toLp (X t)

private lemma continuous_mqmLp {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) : Continuous (mqmLp hX) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t : ℝ ↦ ‖mqmLp hX t - mqmLp hX s‖ ^ 2) (𝓝 s) (𝓝 0) := by
    have heq : (fun t : ℝ ↦ ‖mqmLp hX t - mqmLp hX s‖ ^ 2) =
        fun t ↦ ∫ ω, (X t ω - X s ω) ^ 2 ∂P := by
      funext t; exact norm_toLp_sub_sq_eq_integral (hX.memLp t) (hX.memLp s)
    rw [heq]; exact hX.isMeanSquareContinuous s
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private lemma inner_mqmLp {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) (t s : ℝ) :
    ⟪mqmLp hX t, mqmLp hX s⟫_ℝ = ∫ ω, X t ω * X s ω ∂P :=
  inner_toLp_eq_integral (hX.memLp t) (hX.memLp s)

private lemma mqm_proj_norm_sq {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) (a b : ℝ) (v : ℝ → ℝ) (hv : Continuous v) :
    ‖∫ t in a..b, v t • mqmLp hX t‖ ^ 2 =
      ∫ s in a..b, ∫ t in a..b, v s * (∫ ω, X s ω * X t ω ∂P) * v t := by
  let F : ℝ → Lp ℝ 2 P := mqmLp hX
  let V : Lp ℝ 2 P := ∫ t in a..b, v t • F t
  have hV_inner (u : Lp ℝ 2 P) : ⟪u, V⟫_ℝ = ∫ t in a..b, v t * ⟪u, F t⟫_ℝ := by
    have hcomm := (innerSL ℝ u).intervalIntegral_comp_comm
      ((hv.smul (continuous_mqmLp hX)).intervalIntegrable (μ := volume) a b)
    simpa [V, innerSL_apply_apply, inner_smul_right] using hcomm.symm
  have h_inner_s (s : ℝ) :
      (∫ t in a..b, v s * (∫ ω, X s ω * X t ω ∂P) * v t) = v s * ⟪F s, V⟫_ℝ := by
    rw [hV_inner (F s)]
    have h_integrand (t : ℝ) :
        v s * (∫ ω, X s ω * X t ω ∂P) * v t = v s * (v t * ⟪F s, F t⟫_ℝ) := by
      rw [inner_mqmLp hX s t]; ring
    simp_rw [h_integrand]
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [h_inner_s]
  have h_comm : (∫ s in a..b, v s * ⟪F s, V⟫_ℝ) = ⟪V, V⟫_ℝ := by
    rw [hV_inner V]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [real_inner_comm]
  rw [h_comm, real_inner_self_eq_norm_sq]

private lemma l2_sum_coeFn_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : Type*} (s : Finset ι) (u : ι → Lp ℝ 2 P) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ s, (u i : Ω → ℝ) =ᵐ[P] g i) :
    ((∑ i ∈ s, u i : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ i ∈ s, g i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 P
  | @insert a s ha ih =>
    have hg_a : (u a : Ω → ℝ) =ᵐ[P] g a := hg a (Finset.mem_insert_self a s)
    have hg_s : ∀ i ∈ s, (u i : Ω → ℝ) =ᵐ[P] g i :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), hg_a, ih hg_s] with ω hadd ha_eq hs_eq
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, ha_eq, hs_eq]

private lemma abs_integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    |∫ ω, f ω ∂P| ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const (1 : ℝ)
  have hinner : |⟪h1.toLp (fun _ ↦ 1), hf.toLp f⟫_ℝ| ≤ ‖h1.toLp (fun _ ↦ 1)‖ * ‖hf.toLp f‖ :=
    abs_real_inner_le_norm _ _
  rw [inner_toLp_eq_integral h1 hf] at hinner
  have h1_eq : (∫ ω, (1 : ℝ) * f ω ∂P) = ∫ ω, f ω ∂P := by simp
  rw [h1_eq] at hinner
  have hn1 : ‖h1.toLp (fun _ ↦ 1)‖ = 1 := by
    have hsq : ‖h1.toLp (fun _ ↦ 1)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral h1 h1]; simp
    nlinarith [norm_nonneg (h1.toLp (fun _ : Ω ↦ (1 : ℝ)))]
  have hnf : ‖hf.toLp f‖ = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
    rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq,
      inner_toLp_eq_integral hf hf]
    simp [sq]
  rw [hn1, one_mul, hnf] at hinner
  exact hinner

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, |f ω| ∂P) ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  have habs_lp : MemLp (fun ω ↦ |f ω|) 2 P := hf.abs
  have h0 : 0 ≤ ∫ ω, |f ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  calc (∫ ω, |f ω| ∂P)
      = |∫ ω, |f ω| ∂P| := (abs_of_nonneg h0).symm
    _ ≤ Real.sqrt (∫ ω, |f ω| ^ 2 ∂P) := abs_integral_le_sqrt_integral_sq habs_lp
    _ = Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by simp [sq_abs]

private lemma weighted_sum_le_head_sum {lam w : ℕ → ℝ} {N : ℕ}
    (hlam_nn : ∀ k, 0 ≤ lam k) (hlam_anti : Antitone lam)
    (hw_nn : ∀ k, 0 ≤ w k) (hw_le_one : ∀ k, w k ≤ 1)
    (hw_sum : ∀ M : ℕ, ∑ k ∈ Finset.range M, w k ≤ (N : ℝ))
    {L : ℝ} (hL : HasSum (fun k ↦ lam k * w k) L) :
    L ≤ ∑ k ∈ Finset.range N, lam k := by
  refine le_of_tendsto hL.tendsto_sum_nat ?_
  filter_upwards [eventually_ge_atTop N] with M hNM
  have hsplit : ∑ k ∈ Finset.range M, lam k * w k =
      (∑ k ∈ Finset.range N, lam k * w k) + ∑ k ∈ Finset.Ico N M, lam k * w k := by
    rw [← Finset.sum_range_add_sum_Ico _ hNM]
  have hw_split : ∑ k ∈ Finset.range M, w k =
      (∑ k ∈ Finset.range N, w k) + ∑ k ∈ Finset.Ico N M, w k := by
    rw [← Finset.sum_range_add_sum_Ico _ hNM]
  have hhead : ∑ k ∈ Finset.range N, lam N * (1 - w k) ≤
      ∑ k ∈ Finset.range N, lam k * (1 - w k) :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (hlam_anti (Finset.mem_range.1 hk).le) (sub_nonneg.2 (hw_le_one k))
  have htail : ∑ k ∈ Finset.Ico N M, lam k * w k ≤ ∑ k ∈ Finset.Ico N M, lam N * w k :=
    Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (hlam_anti (Finset.mem_Ico.1 hk).1) (hw_nn k)
  have hconst_head : (∑ k ∈ Finset.range N, lam N * (1 - w k)) =
      lam N * ((N : ℝ) - ∑ k ∈ Finset.range N, w k) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hconst_tail : (∑ k ∈ Finset.Ico N M, lam N * w k) = lam N * ∑ k ∈ Finset.Ico N M, w k := by
    rw [← Finset.mul_sum]
  have hhead_expand : (∑ k ∈ Finset.range N, lam k * (1 - w k)) =
      (∑ k ∈ Finset.range N, lam k) - ∑ k ∈ Finset.range N, lam k * w k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrem_nn : 0 ≤ lam N * ((N : ℝ) - ∑ k ∈ Finset.range M, w k) :=
    mul_nonneg (hlam_nn N) (sub_nonneg.2 (hw_sum M))
  have h_alg : lam N * ((N : ℝ) - ∑ k ∈ Finset.range N, w k) -
      lam N * ∑ k ∈ Finset.Ico N M, w k = lam N * ((N : ℝ) - ∑ k ∈ Finset.range M, w k) := by
    rw [hw_split]; ring
  linarith

private lemma bessel_interval_bound {a b : ℝ} (hab : a < b)
    {u : ℝ → ℝ} (hu : Continuous u)
    {M : ℕ} {φ : Fin M → ℝ → ℝ} (hφ_cont : ∀ j, Continuous (φ j))
    (hφ_orth : ∀ i j, ∫ t in a..b, φ i t * φ j t = if i = j then 1 else 0) :
    ∑ j : Fin M, (∫ t in a..b, u t * φ j t) ^ 2 ≤ ∫ t in a..b, u t * u t := by
  let α : Fin M → ℝ := fun j ↦ ∫ t in a..b, u t * φ j t
  have h_nn : 0 ≤ ∫ t in a..b, (u t - ∑ j : Fin M, α j * φ j t) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ ↦ sq_nonneg _
  have hint_uu : IntervalIntegrable (fun t : ℝ ↦ u t * u t) volume a b :=
    (hu.mul hu).intervalIntegrable (μ := volume) a b
  have hint_cross : IntervalIntegrable
      (fun t : ℝ ↦ 2 * ∑ j : Fin M, α j * (u t * φ j t)) volume a b :=
    (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (hu.mul (hφ_cont j)))).intervalIntegrable (μ := volume) a b
  have hint_quad : IntervalIntegrable
      (fun t : ℝ ↦ ∑ i : Fin M, ∑ j : Fin M, (α i * α j) * (φ i t * φ j t)) volume a b :=
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((hφ_cont i).mul (hφ_cont j))).intervalIntegrable (μ := volume) a b
  have h_expand : (fun t : ℝ ↦ (u t - ∑ j : Fin M, α j * φ j t) ^ 2) =
      fun t : ℝ ↦ (u t * u t - 2 * ∑ j : Fin M, α j * (u t * φ j t)) +
        ∑ i : Fin M, ∑ j : Fin M, (α i * α j) * (φ i t * φ j t) := by
    funext t
    have hprod : (∑ i : Fin M, α i * φ i t) * (∑ j : Fin M, α j * φ j t) =
        ∑ i : Fin M, ∑ j : Fin M, (α i * α j) * (φ i t * φ j t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum1 : (∑ j : Fin M, u t * (α j * φ j t)) = ∑ j : Fin M, α j * (u t * φ j t) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hsum1' : (∑ i : Fin M, (α i * φ i t) * u t) = ∑ j : Fin M, α j * (u t * φ j t) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [sq, sub_mul, mul_sub, mul_sub, Finset.mul_sum, Finset.sum_mul, hprod, hsum1, hsum1']
    ring
  rw [h_expand, intervalIntegral.integral_add (hint_uu.sub hint_cross) hint_quad,
    intervalIntegral.integral_sub hint_uu hint_cross, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun j t ↦ α j * (u t * φ j t)) (fun j _ ↦
      (continuous_const.mul (hu.mul (hφ_cont j))).intervalIntegrable (μ := volume) a b),
    intervalIntegral.integral_finsetSum
      (f := fun i t ↦ ∑ j : Fin M, (α i * α j) * (φ i t * φ j t)) (fun i _ ↦
        (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((hφ_cont i).mul (hφ_cont j))).intervalIntegrable (μ := volume) a b)]
    at h_nn
  have h_cross_eq : (∑ j : Fin M, ∫ t in a..b, α j * (u t * φ j t)) = ∑ j : Fin M, (α j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; dsimp [α]; ring
  have h_quad_eq : (∑ i : Fin M, ∫ t in a..b, ∑ j : Fin M, (α i * α j) * (φ i t * φ j t)) =
      ∑ j : Fin M, (α j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := fun j t ↦ (α i * α j) * (φ i t * φ j t))
      (fun j _ ↦ (continuous_const.mul ((hφ_cont i).mul (hφ_cont j))).intervalIntegrable
        (μ := volume) a b),
      Finset.sum_eq_single i]
    · rw [intervalIntegral.integral_const_mul, hφ_orth i i, ite_eq_left rfl]; ring
    · intro j _ hji
      rw [intervalIntegral.integral_const_mul, hφ_orth i j, ite_eq_right (Ne.symm hji), mul_zero]
    · intro hi; exfalso; exact hi (Finset.mem_univ i)
  rw [h_cross_eq, h_quad_eq] at h_nn
  linarith

end Helpers

/-! ### Countable-Parameter NN-QM, Truncated KKL Architecture, and Universal Approximation -/

section QuantumUniversalApproximation

/-- The $N$-parameter truncated KKL neural network
$\phi_\theta^{(N)}(t) = \langle X(t) \rangle + \sum_{k=0}^{N-1} \theta_k e_k(t)$ on parameter
space $\Theta = \mathrm{Fin}\, N \to \mathbb{R}$ (eq. 2.14, line 427). -/
@[expose] noncomputable def kklTruncatedNN {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ) :
    NeuralNetwork (Fin N → ℝ) where
  paramMeasure := P.map (fun ω (k : Fin N) ↦ kklCoefficients hX hab k.1 ω)
  isProbabilityMeasure := by
    have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    infer_instance
  arch := fun ϑ t ↦
    (∫ ω, X t ω ∂P) + ∑ k : Fin N, ϑ k * kklEigenfunctions hX hab k.1 t
  measurable_arch := fun t ↦
    measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_pi_apply k).mul measurable_const)

/-- Architecture unfolding for `kklTruncatedNN`. -/
@[simp, grind =] theorem kklTruncatedNN_arch {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ)
    (ϑ : Fin N → ℝ) (t : ℝ) :
    (kklTruncatedNN hX hab N).arch ϑ t =
      (∫ ω, X t ω ∂P) + ∑ k : Fin N, ϑ k * kklEigenfunctions hX hab k.1 t := rfl

/-- Process unfolding for `kklTruncatedNN`. -/
@[simp, grind =] theorem kklTruncatedNN_process {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ)
    (t : ℝ) (ϑ : Fin N → ℝ) :
    (kklTruncatedNN hX hab N).process t ϑ =
      (∫ ω, X t ω ∂P) + ∑ k : Fin N, ϑ k * kklEigenfunctions hX hab k.1 t := rfl

/-- Parameter measure unfolding for `kklTruncatedNN`. -/
theorem kklTruncatedNN_paramMeasure {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ) :
    (kklTruncatedNN hX hab N).paramMeasure =
      P.map (fun ω (k : Fin N) ↦ kklCoefficients hX hab k.1 ω) := rfl

private noncomputable def kklTruncatedSample {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ)
    (t : ℝ) (ω : Ω) : ℝ :=
  (∫ ω', X t ω' ∂P) +
    ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t

private lemma kklTruncatedNN_hasSameFiniteDimLaws {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ) :
    HasSameFiniteDimLaws (kklTruncatedSample hX hab N) P
      (kklTruncatedNN hX hab N).process (kklTruncatedNN hX hab N).paramMeasure := by
  intro n t
  rw [kklTruncatedNN_paramMeasure,
    Measure.map_map (Measurable.of_eval fun i ↦ (kklTruncatedNN hX hab N).measurable_process (t i))
      (Measurable.of_eval fun k : Fin N ↦ kklCoefficients_measurable hX hab k.1)]
  congr 1 with ω i
  simp only [Function.comp_apply, kklTruncatedNN_process, kklTruncatedSample]
  rw [(Fin.sum_univ_eq_sum_range
    (fun k ↦ kklCoefficients hX hab k ω * kklEigenfunctions hX hab k (t i)) N).symm]

private lemma isMQM_kklTruncatedSample {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ) :
    IsMQM (kklTruncatedSample hX hab N) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μ : ℝ → ℝ := fun t ↦ ∫ ω', X t ω' ∂P
  let e := kklEigenfunctions hX hab
  let θ := kklCoefficients hX hab
  have hμ_cont : Continuous μ := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hX.isMeanSquareContinuous s).sqrt) (fun _ ↦ abs_nonneg _) fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show μ t - μ s = ∫ ω, (X t ω - X s ω) ∂P from
      (integral_sub (hX.integrable t) (hX.integrable s)).symm]
    exact abs_integral_le_sqrt_integral_sq ((hX.memLp t).sub (hX.memLp s))
  refine ⟨hX.isProbabilityMeasure, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_⟩
  · exact measurable_const.add (Finset.measurable_sum (Finset.range N) fun k _ ↦
      (kklCoefficients_measurable hX hab k).mul measurable_const)
  · exact (memLp_const (μ := P) (μ t)).add (memLp_finsetSum (Finset.range N) fun k _ ↦
      (kklCoefficients_memLp hX hab k).mul_const (e k t))
  · let g : ℝ → Lp ℝ 2 P := fun t ↦
      (memLp_const (μ := P) (μ t)).toLp (fun _ ↦ μ t) +
        ∑ k ∈ Finset.range N, e k t • (kklCoefficients_memLp hX hab k).toLp (θ k)
    have hμ_lp_cont : Continuous
        (fun t : ℝ ↦ ((memLp_const (p := 2) (μ := P) (μ t)).toLp (fun _ ↦ μ t) : Lp ℝ 2 P)) := by
      rw [continuous_iff_continuousAt]
      intro u
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun t : ℝ ↦ ‖(memLp_const (p := 2) (μ := P) (μ t)).toLp (fun _ ↦ μ t) -
          (memLp_const (p := 2) (μ := P) (μ u)).toLp (fun _ ↦ μ u)‖ ^ 2) (𝓝 u) (𝓝 0) := by
        have heq : (fun t : ℝ ↦ ‖(memLp_const (p := 2) (μ := P) (μ t)).toLp (fun _ ↦ μ t) -
            (memLp_const (p := 2) (μ := P) (μ u)).toLp (fun _ ↦ μ u)‖ ^ 2) =
            fun t ↦ (μ t - μ u) ^ 2 := by
          funext t
          rw [norm_toLp_sub_sq_eq_integral (memLp_const (p := 2) (μ := P) (μ t))
            (memLp_const (p := 2) (μ := P) (μ u)), integral_const, probReal_univ, one_smul]
        rw [heq, show (0 : ℝ) = (μ u - μ u) ^ 2 by ring]
        exact ((hμ_cont.sub continuous_const).pow 2).tendsto u
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hg_cont : Continuous g :=
      hμ_lp_cont.add (continuous_finsetSum (Finset.range N) fun k _ ↦
        (kklEigenfunctions_continuous hX hab k).smul continuous_const)
    have hnorm_lim : Tendsto (fun t : ℝ ↦ ‖g t - g s‖ ^ 2) (𝓝 s) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hg_cont.tendsto s)).pow 2
    have hg_ae (t : ℝ) : ((g t : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] kklTruncatedSample hX hab N t := by
      have hsum_ae := l2_sum_coeFn_ae (Finset.range N)
        (fun k ↦ e k t • (kklCoefficients_memLp hX hab k).toLp (θ k))
        (fun k ω ↦ θ k ω * e k t)
        (fun k _ ↦ by
          filter_upwards [Lp.coeFn_smul (e k t) ((kklCoefficients_memLp hX hab k).toLp (θ k)),
            (kklCoefficients_memLp hX hab k).coeFn_toLp] with ω hsm hcoe
          rw [hsm, Pi.smul_apply, smul_eq_mul, hcoe, mul_comm])
      filter_upwards [Lp.coeFn_add ((memLp_const (μ := P) (μ t)).toLp (fun _ ↦ μ t))
        (∑ k ∈ Finset.range N, e k t • (kklCoefficients_memLp hX hab k).toLp (θ k)),
        (memLp_const (μ := P) (μ t)).coeFn_toLp, hsum_ae] with ω hadd hμω hsω
      rw [hadd, Pi.add_apply, hμω, hsω]; rfl
    have h_eq : (fun t : ℝ ↦ ∫ ω,
        (kklTruncatedSample hX hab N t ω - kklTruncatedSample hX hab N s ω) ^ 2 ∂P) =
        fun t ↦ ‖g t - g s‖ ^ 2 := by
      funext t
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (g t) (g s), hg_ae t, hg_ae s] with ω hsub htω hsω
      rw [hsub, Pi.sub_apply, htω, hsω, RCLike.inner_apply, conj_trivial, sq]
    rwa [h_eq]

/-- For every truncation order $N \in \mathbb{N}$, the truncated KKL neural network
`kklTruncatedNN hX hab N` is a neural network quantum mechanical model (`IsNNQM`, Section 2.3). -/
theorem isNNQM_kklTruncatedNN {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ) :
    IsNNQM (kklTruncatedNN hX hab N) :=
  (isMQM_kklTruncatedSample hX hab N).isNNQM_of_hasSameFiniteDimLaws
    (kklTruncatedNN hX hab N) (kklTruncatedNN_hasSameFiniteDimLaws hX hab N)

/-- Measurability of countable linear combinations
$\vartheta \mapsto \sum_{k=0}^{\infty} \vartheta_k c_k$ on $\mathbb{N} \to \mathbb{R}$. -/
theorem measurable_tsum_mul_const (c : ℕ → ℝ) :
    Measurable (fun ϑ : ℕ → ℝ ↦ ∑' k : ℕ, ϑ k * c k) := by
  let s : ℕ → (ℕ → ℝ) → ℝ := fun N ϑ ↦ ∑ k ∈ Finset.range N, ϑ k * c k
  have hs_meas : ∀ N : ℕ, Measurable (s N) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun k _ ↦ (measurable_pi_apply k).mul measurable_const
  let S : Set (ℕ → ℝ) := {ϑ : ℕ → ℝ | Summable (fun k : ℕ ↦ ϑ k * c k)}
  have hS_eq : S = ⋃ M : ℕ, ⋂ F : Finset ℕ,
      {ϑ : ℕ → ℝ | ∑ k ∈ F, |ϑ k * c k| ≤ (M : ℝ)} := by
    ext ϑ
    simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hsum
      obtain ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, |ϑ k * c k|)
      exact ⟨M, fun F ↦ (hsum.abs.sum_le_tsum F (fun _ _ ↦ abs_nonneg _)).trans hM⟩
    · rintro ⟨M, hM⟩
      exact (summable_of_sum_le (fun _ ↦ abs_nonneg _) hM).of_abs
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun F ↦ ?_
    have hF_meas : Measurable (fun ϑ : ℕ → ℝ ↦ ∑ k ∈ F, |ϑ k * c k|) :=
      Finset.measurable_sum F fun k _ ↦
        continuous_abs.measurable.comp ((measurable_pi_apply k).mul measurable_const)
    exact measurableSet_le hF_meas measurable_const
  have h_eq : (fun ϑ : ℕ → ℝ ↦ ∑' k : ℕ, ϑ k * c k) =
      S.indicator (fun ϑ ↦ liminf (fun N ↦ s N ϑ) atTop) := by
    funext ϑ
    by_cases hϑ : ϑ ∈ S
    · rw [Set.indicator_of_mem hϑ]
      exact (Tendsto.liminf_eq hϑ.hasSum.tendsto_sum_nat).symm
    · rw [Set.indicator_of_notMem hϑ]
      exact tsum_eq_zero_of_not_summable hϑ
  rw [h_eq]
  exact (Measurable.liminf hs_meas).indicator hS_meas

/-- The countable-parameter KKL neural network
$\phi_\theta(t) = \langle X(t) \rangle + \sum_{k=0}^{\infty} \theta_k e_k(t)$ on parameter
space $\Theta = \mathbb{N} \to \mathbb{R}$ (eq. 2.14). -/
@[expose] noncomputable def kklCountableNN {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    NeuralNetwork (ℕ → ℝ) where
  paramMeasure := P.map (fun ω (k : ℕ) ↦ kklCoefficients hX hab k ω)
  isProbabilityMeasure := by
    have : IsProbabilityMeasure P := hX.isProbabilityMeasure
    infer_instance
  arch := fun ϑ t ↦
    (∫ ω, X t ω ∂P) + ∑' k : ℕ, ϑ k * kklEigenfunctions hX hab k t
  measurable_arch := fun t ↦
    measurable_const.add (measurable_tsum_mul_const fun k ↦ kklEigenfunctions hX hab k t)

/-- Architecture unfolding for `kklCountableNN`. -/
@[simp, grind =] theorem kklCountableNN_arch {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b)
    (ϑ : ℕ → ℝ) (t : ℝ) :
    (kklCountableNN hX hab).arch ϑ t =
      (∫ ω, X t ω ∂P) + ∑' k : ℕ, ϑ k * kklEigenfunctions hX hab k t := rfl

/-- Parameter measure unfolding for `kklCountableNN`. -/
theorem kklCountableNN_paramMeasure {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    (kklCountableNN hX hab).paramMeasure =
      P.map (fun ω (k : ℕ) ↦ kklCoefficients hX hab k ω) := rfl

/-- Almost-everywhere exact realization by `kklCountableNN` at $t \in [a, b]$ whenever the KKL
series is $L^1(P)$-summable ($\sum_{k=0}^{\infty} \sqrt{\lambda_k} |e_k(t)| < \infty$). -/
theorem kklCountableNN_ae_eq_of_summable {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (hsum : Summable (fun k : ℕ ↦
      Real.sqrt (kklEigenvalues hX hab k) * |kklEigenfunctions hX hab k t|)) :
    (fun ω ↦ (kklCountableNN hX hab).process t (fun k ↦ kklCoefficients hX hab k ω)) =ᵐ[P]
      X t := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let hXc := hX.isMQM_centerProcess
  let e := kklEigenfunctions hX hab
  let θ := kklCoefficients hX hab
  let lam := kklEigenvalues hX hab
  let u : ℕ → Lp ℝ 2 P := fun k ↦ e k t • (kklCoefficients_memLp hX hab k).toLp (θ k)
  have hu_norm (k : ℕ) : ‖u k‖ ≤ Real.sqrt (lam k) * |e k t| := by
    have hsq : ‖(kklCoefficients_memLp hX hab k).toLp (θ k)‖ ^ 2 = lam k := by
      rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_integral (kklCoefficients_memLp hX hab k)
        (kklCoefficients_memLp hX hab k)]
      simpa using kklCoefficients_uncorrelated hX hab k k
    have hn : ‖(kklCoefficients_memLp hX hab k).toLp (θ k)‖ = Real.sqrt (lam k) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [norm_smul, Real.norm_eq_abs, hn, mul_comm]
  have hu_summable_norm : Summable (fun k : ℕ ↦ ‖u k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_norm hsum
  have h_mqm_ae : (mqmLp hXc t : Ω → ℝ) =ᵐ[P] centerProcess X P t := (hXc.memLp t).coeFn_toLp
  have hu_tendsto_center :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, u k) atTop (𝓝 (mqmLp hXc t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun N ↦ ‖(∑ k ∈ Finset.range N, u k) - mqmLp hXc t‖ ^ 2) atTop (𝓝 0) := by
      have heq : (fun N ↦ ‖(∑ k ∈ Finset.range N, u k) - mqmLp hXc t‖ ^ 2) =
          fun N ↦ ∫ ω, (centerProcess X P t ω -
            ∑ k ∈ Finset.range N, θ k ω * e k t) ^ 2 ∂P := by
        funext N
        have hsum_ae := l2_sum_coeFn_ae (Finset.range N) u (fun k ω ↦ θ k ω * e k t)
          (fun k _ ↦ by
            filter_upwards [Lp.coeFn_smul (e k t) ((kklCoefficients_memLp hX hab k).toLp (θ k)),
              (kklCoefficients_memLp hX hab k).coeFn_toLp] with ω hsm hcoe
            rw [hsm, Pi.smul_apply, smul_eq_mul, hcoe, mul_comm])
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (∑ k ∈ Finset.range N, u k) (mqmLp hXc t),
          hsum_ae, h_mqm_ae] with ω hsub hsω hcω
        rw [hsub, Pi.sub_apply, hsω, hcω, RCLike.inner_apply, conj_trivial]
        ring
      rw [heq, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
        ((Metric.tendstoUniformlyOn_iff.1 (kkl_tendstoUniformlyOn hX hab)) ε hε)
      exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN t ht⟩
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  have htsum_eq : (∑' k, u k) = mqmLp hXc t :=
    tendsto_nhds_unique hu_summable_norm.of_norm.tendsto_sum_tsum_nat hu_tendsto_center
  have h_enorm_ne_top : (∑' k : ℕ, ‖u k‖ₑ) ≠ ⊤ :=
    tsum_eNorm_ne_top_iff_summable_norm.2 hu_summable_norm
  have h_term_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, (u k : Ω → ℝ) ω = θ k ω * e k t := by
    rw [ae_all_iff]
    intro k
    filter_upwards [Lp.coeFn_smul (e k t) ((kklCoefficients_memLp hX hab k).toLp (θ k)),
      (kklCoefficients_memLp hX hab k).coeFn_toLp] with ω hsm hcoe
    rw [hsm, Pi.smul_apply, smul_eq_mul, hcoe, mul_comm]
  filter_upwards [Lp.coeFn_tsum h_enorm_ne_top, h_mqm_ae, h_term_ae]
    with ω htsum_ω hc_ω hterm_ω
  have h1 : (∑' k : ℕ, (u k : Ω → ℝ) ω) = centerProcess X P t ω := by
    rw [← htsum_ω, htsum_eq, hc_ω]
  have h2 : (∑' k : ℕ, θ k ω * e k t) = ∑' k : ℕ, (u k : Ω → ℝ) ω :=
    tsum_congr fun k ↦ (hterm_ω k).symm
  rw [NeuralNetwork.process_apply, kklCountableNN_arch, h2, h1, centerProcess_apply]
  ring

/-- **Quantum Universal Approximation Theorem (uniform $L^2$ convergence on $[a, b]$, line 427)**:
the $N$-parameter truncated KKL neural network `kklTruncatedNN hX hab N` converges in $L^2(P)$
to $X(t)$ uniformly for all $t \in [a, b]$ as $N \to \infty$. -/
theorem kklTruncatedNN_tendstoUniformlyOn_L2 {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    TendstoUniformlyOn
      (fun N t ↦ ∫ ω,
        (X t ω - (kklTruncatedNN hX hab N).process t
          (fun k : Fin N ↦ kklCoefficients hX hab k.1 ω)) ^ 2 ∂P)
      0 atTop (Set.Icc a b) := by
  have heq : (fun N t ↦ ∫ ω,
      (X t ω - (kklTruncatedNN hX hab N).process t
        (fun k : Fin N ↦ kklCoefficients hX hab k.1 ω)) ^ 2 ∂P) =
      fun N t ↦ ∫ ω,
        (centerProcess X P t ω -
          ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t) ^ 2
        ∂P := by
    funext N t
    congr 1 with ω
    rw [kklTruncatedNN_process, centerProcess_apply,
      Fin.sum_univ_eq_sum_range (fun k ↦ kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t)
        N]
    ring
  rw [heq]
  exact kkl_tendstoUniformlyOn hX hab

/-- Exact 1-point Schwinger function identity for `kklTruncatedNN`: for every truncation order
$N \in \mathbb{N}$ and every $t \in \mathbb{R}$,
$G^{(1)}_{\mathrm{NN}}(t) = G^{(1)}_X(t)$. -/
theorem schwinger_one_kklTruncatedNN {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ) (t : ℝ) :
    schwinger (kklTruncatedNN hX hab N).process (kklTruncatedNN hX hab N).paramMeasure ![t] =
      schwinger X P ![t] := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [(kklTruncatedNN_hasSameFiniteDimLaws hX hab N).symm.schwinger_eq
    (kklTruncatedNN hX hab N).measurable_process
    (isMQM_kklTruncatedSample hX hab N).measurable ![t]]
  simp only [schwinger_one, Matrix.cons_val_zero, kklTruncatedSample]
  have hint_sum : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t)
      P :=
    integrable_finsetSum (Finset.range N) fun k _ ↦
      ((kklCoefficients_memLp hX hab k).integrable one_le_two).mul_const _
  rw [integral_add (f := fun _ ↦ ∫ ω', X t ω' ∂P)
      (g := fun ω ↦ ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t)
      (integrable_const _) hint_sum,
    integral_const, probReal_univ, one_smul,
    integral_finsetSum
      (f := fun k ω ↦ kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t) _
      fun k _ ↦ ((kklCoefficients_memLp hX hab k).integrable one_le_two).mul_const _]
  have hzero : (∑ k ∈ Finset.range N,
      ∫ ω, kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t ∂P) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_mul_const, kklCoefficients_mean_zero hX hab k, zero_mul]
  rw [hzero, add_zero]

/-- Convergence of the 1-point Schwinger function of `kklTruncatedNN hX hab N` to
`schwinger X P ![t]` as $N \to \infty$. -/
theorem kklTruncatedNN_tendsto_schwinger_one {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (t : ℝ) :
    Tendsto
      (fun N ↦ schwinger (kklTruncatedNN hX hab N).process
        (kklTruncatedNN hX hab N).paramMeasure ![t])
      atTop (𝓝 (schwinger X P ![t])) := by
  simp_rw [schwinger_one_kklTruncatedNN hX hab]
  exact tendsto_const_nhds

/-- Exact 2-point Schwinger function formula for `kklTruncatedNN`:
$G^{(2)}_{\mathrm{NN}}(t, s) = \langle X(t) \rangle \langle X(s) \rangle +
\sum_{k=0}^{N-1} \lambda_k e_k(t) e_k(s)$. -/
theorem schwinger_two_kklTruncatedNN {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ) (t s : ℝ) :
    schwinger (kklTruncatedNN hX hab N).process (kklTruncatedNN hX hab N).paramMeasure ![t, s] =
      (∫ ω, X t ω ∂P) * (∫ ω, X s ω ∂P) +
        ∑ k ∈ Finset.range N,
          kklEigenvalues hX hab k * kklEigenfunctions hX hab k t *
            kklEigenfunctions hX hab k s := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [(kklTruncatedNN_hasSameFiniteDimLaws hX hab N).symm.schwinger_eq
    (kklTruncatedNN hX hab N).measurable_process
    (isMQM_kklTruncatedSample hX hab N).measurable ![t, s], schwinger_two_eq]
  let e := kklEigenfunctions hX hab
  let θ := kklCoefficients hX hab
  let Z : ℝ → Ω → ℝ := fun u ω ↦ ∑ k ∈ Finset.range N, θ k ω * e k u
  have hZ_lp (u : ℝ) : MemLp (Z u) 2 P :=
    memLp_finsetSum (Finset.range N) fun k _ ↦ (kklCoefficients_memLp hX hab k).mul_const (e k u)
  have hZ_int (u : ℝ) : Integrable (Z u) P := (hZ_lp u).integrable one_le_two
  have hZ_mean (u : ℝ) : (∫ ω, Z u ω ∂P) = 0 := by
    rw [integral_finsetSum (f := fun k ω ↦ θ k ω * e k u) _ fun k _ ↦
      ((kklCoefficients_memLp hX hab k).integrable one_le_two).mul_const _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_mul_const, kklCoefficients_mean_zero hX hab k, zero_mul]
  let μt : ℝ := ∫ ω, X t ω ∂P
  let μs : ℝ := ∫ ω, X s ω ∂P
  have h_int_eq : (∫ ω, kklTruncatedSample hX hab N t ω * kklTruncatedSample hX hab N s ω ∂P) =
      ∫ ω, ((μt * μs + μt * Z s ω) + (μs * Z t ω + Z t ω * Z s ω)) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [kklTruncatedSample, Z, μt, μs]; ring)
  rw [h_int_eq,
    integral_add (f := fun ω ↦ μt * μs + μt * Z s ω) (g := fun ω ↦ μs * Z t ω + Z t ω * Z s ω)
      ((integrable_const _).add ((hZ_int s).const_mul μt))
      (((hZ_int t).const_mul μs).add ((hZ_lp t).integrable_mul (hZ_lp s))),
    integral_add (f := fun _ ↦ μt * μs) (g := fun ω ↦ μt * Z s ω)
      (integrable_const _) ((hZ_int s).const_mul μt),
    integral_add (f := fun ω ↦ μs * Z t ω) (g := fun ω ↦ Z t ω * Z s ω)
      ((hZ_int t).const_mul μs) ((hZ_lp t).integrable_mul (hZ_lp s)),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    hZ_mean s, hZ_mean t]
  simp only [mul_zero, add_zero, zero_add]
  congr 1
  have hZZ : (∫ ω, Z t ω * Z s ω ∂P) =
      ∫ ω, (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (e j t * e k s) * (θ j ω * θ k ω)) ∂P :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Z]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [θ, e]; ring)
  rw [hZZ, integral_finsetSum
    (f := fun j ω ↦ ∑ k ∈ Finset.range N, (e j t * e k s) * (θ j ω * θ k ω)) _ fun j _ ↦
      integrable_finsetSum (Finset.range N) fun k _ ↦
        ((kklCoefficients_memLp hX hab j).integrable_mul
          (kklCoefficients_memLp hX hab k)).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum (f := fun k ω ↦ (e j t * e k s) * (θ j ω * θ k ω)) _ fun k _ ↦
    ((kklCoefficients_memLp hX hab j).integrable_mul
      (kklCoefficients_memLp hX hab k)).const_mul _,
    Finset.sum_eq_single j]
  · rw [integral_const_mul, kklCoefficients_uncorrelated hX hab j j, ite_eq_left rfl]; ring
  · intro k _ hkj
    rw [integral_const_mul, kklCoefficients_uncorrelated hX hab j k, ite_eq_right (Ne.symm hkj),
      mul_zero]
  · intro hj; exfalso; exact hj ‹_›

private lemma schwinger_two_sub_eq {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) (N : ℕ) (t s : ℝ) :
    schwinger (kklTruncatedNN hX hab N).process (kklTruncatedNN hX hab N).paramMeasure ![t, s] -
      schwinger X P ![t, s] =
      (∑ k ∈ Finset.range N,
        kklEigenvalues hX hab k * kklEigenfunctions hX hab k t * kklEigenfunctions hX hab k s) -
      ∫ ω, centerProcess X P t ω * centerProcess X P s ω ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let μt : ℝ := ∫ ω, X t ω ∂P
  let μs : ℝ := ∫ ω, X s ω ∂P
  have hcov_split : schwinger X P ![t, s] =
      μt * μs + ∫ ω, centerProcess X P t ω * centerProcess X P s ω ∂P := by
    rw [schwinger_two_eq]
    have hX_split : (∫ ω, X t ω * X s ω ∂P) =
        ∫ ω, ((μt * μs + μt * centerProcess X P s ω) +
          (μs * centerProcess X P t ω + centerProcess X P t ω * centerProcess X P s ω)) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        simp only [centerProcess_apply, μt, μs]; ring)
    rw [hX_split,
      integral_add (f := fun ω ↦ μt * μs + μt * centerProcess X P s ω)
        (g := fun ω ↦ μs * centerProcess X P t ω + centerProcess X P t ω * centerProcess X P s ω)
        ((integrable_const _).add ((hX.isMQM_centerProcess.integrable s).const_mul μt))
        (((hX.isMQM_centerProcess.integrable t).const_mul μs).add
          (hX.isMQM_centerProcess.integrable_mul t s)),
      integral_add (f := fun _ ↦ μt * μs) (g := fun ω ↦ μt * centerProcess X P s ω)
        (integrable_const _) ((hX.isMQM_centerProcess.integrable s).const_mul μt),
      integral_add (f := fun ω ↦ μs * centerProcess X P t ω)
        (g := fun ω ↦ centerProcess X P t ω * centerProcess X P s ω)
        ((hX.isMQM_centerProcess.integrable t).const_mul μs)
        (hX.isMQM_centerProcess.integrable_mul t s),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      hX.integral_centerProcess_eq_zero s, hX.integral_centerProcess_eq_zero t]
    simp
  linarith [schwinger_two_kklTruncatedNN hX hab N t s]

/-- Uniform convergence on $[a, b] \times [a, b]$ of the 2-point Schwinger function of
`kklTruncatedNN hX hab N` to `schwinger X P ![t, s]` as $N \to \infty$ (line 427). -/
theorem kklTruncatedNN_tendstoUniformlyOn_schwinger_two {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) :
    TendstoUniformlyOn
      (fun N (p : ℝ × ℝ) ↦ schwinger (kklTruncatedNN hX hab N).process
        (kklTruncatedNN hX hab N).paramMeasure ![p.1, p.2])
      (fun p : ℝ × ℝ ↦ schwinger X P ![p.1, p.2])
      atTop (Set.Icc a b ×ˢ Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 (kkl_tendstoUniformlyOn_twoPoint hX hab)) ε hε]
    with N hN p hp
  rw [Real.dist_eq, abs_sub_comm, schwinger_two_sub_eq hX hab N p.1 p.2]
  have h2 := hN p hp
  rw [Real.dist_eq, abs_sub_comm] at h2
  exact h2

/-- Pointwise convergence of the 2-point Schwinger function of `kklTruncatedNN hX hab N` to
`schwinger X P ![t, s]` for all $t, s \in [a, b]$. -/
theorem kklTruncatedNN_tendsto_schwinger_two {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b)
    {t s : ℝ} (ht : t ∈ Set.Icc a b) (hs : s ∈ Set.Icc a b) :
    Tendsto
      (fun N ↦ schwinger (kklTruncatedNN hX hab N).process
        (kklTruncatedNN hX hab N).paramMeasure ![t, s])
      atTop (𝓝 (schwinger X P ![t, s])) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 (kklTruncatedNN_tendstoUniformlyOn_schwinger_two hX hab))
      ε hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_comm]
  exact hN₀ N hN (t, s) ⟨ht, hs⟩

/-- **Weak / bounded-Lipschitz convergence of all finite-dimensional distributions on $[a, b]$**
(line 427): for any $n \in \mathbb{N}$, times $t_0, \ldots, t_{n-1} \in [a, b]$, and bounded
Lipschitz observable $F : \mathbb{R}^n \to \mathbb{R}$,
$\int d\theta\, P_N(\theta)\, F(\phi_\theta^{(N)}(t_0), \ldots, \phi_\theta^{(N)}(t_{n-1}))
\to \int d\mathbb{P}\, F(X(t_0), \ldots, X(t_{n-1}))$ as $N \to \infty$. -/
theorem kklTruncatedNN_tendsto_boundedLipschitz {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b)
    {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Set.Icc a b)
    {F : (Fin n → ℝ) → ℝ} {M L : ℝ} (hF_bdd : ∀ x, |F x| ≤ M)
    (hF_lip : ∀ x y, |F x - F y| ≤ L * ∑ i : Fin n, |x i - y i|) :
    Tendsto
      (fun N ↦ ∫ ϑ, F (fun i ↦ (kklTruncatedNN hX hab N).process (t i) ϑ)
        ∂(kklTruncatedNN hX hab N).paramMeasure)
      atTop (𝓝 (∫ ω, F (fun i ↦ X (t i) ω) ∂P)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let L' : ℝ := max L 0
  have hL'_nn : 0 ≤ L' := le_max_right L 0
  have hF_lip' (x y : Fin n → ℝ) : |F x - F y| ≤ L' * ∑ i : Fin n, |x i - y i| := by
    refine (hF_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) ?_)
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hF_cont : Continuous F := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let C : ℝ := L' * (n : ℝ) + 1
    have hC_pos : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    have hsum_le : (∑ i : Fin n, |y i - x i|) ≤ (n : ℝ) * dist y x := by
      calc (∑ i : Fin n, |y i - x i|)
          ≤ ∑ _ : Fin n, dist y x := Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.dist_eq] using dist_le_pi_dist y x i
        _ = (n : ℝ) * dist y x := by simp
    calc |F y - F x|
        ≤ L' * ∑ i : Fin n, |y i - x i| := hF_lip' y x
      _ ≤ L' * ((n : ℝ) * dist y x) := mul_le_mul_of_nonneg_left hsum_le hL'_nn
      _ = (L' * (n : ℝ)) * dist y x := by ring
      _ ≤ (L' * (n : ℝ)) * (ε / C) := mul_le_mul_of_nonneg_left hy.le (by positivity)
      _ < C * (ε / C) := mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hC_pos)
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hF_meas : Measurable F := hF_cont.measurable
  have hX_vec_meas : Measurable (fun ω (i : Fin n) ↦ X (t i) ω) :=
    Measurable.of_eval fun i ↦ hX.measurable (t i)
  have hFX_int : Integrable (fun ω ↦ F (fun i ↦ X (t i) ω)) P :=
    Integrable.of_bound (hF_meas.comp hX_vec_meas).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bdd _)
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_abs_tendsto_zero]
  have h_bound_lim : Tendsto
      (fun N ↦ L' * ∑ i : Fin n, Real.sqrt (∫ ω,
        (kklTruncatedSample hX hab N (t i) ω - X (t i) ω) ^ 2 ∂P))
      atTop (𝓝 0) := by
    have h_each : ∀ i : Fin n, Tendsto
        (fun N ↦ Real.sqrt (∫ ω, (kklTruncatedSample hX hab N (t i) ω - X (t i) ω) ^ 2 ∂P))
        atTop (𝓝 0) := by
      intro i
      have hsq : Tendsto
          (fun N ↦ ∫ ω, (kklTruncatedSample hX hab N (t i) ω - X (t i) ω) ^ 2 ∂P)
          atTop (𝓝 0) := by
        have heq : (fun N ↦ ∫ ω, (kklTruncatedSample hX hab N (t i) ω - X (t i) ω) ^ 2 ∂P) =
            fun N ↦ ∫ ω, (centerProcess X P (t i) ω -
              ∑ k ∈ Finset.range N,
                kklCoefficients hX hab k ω * kklEigenfunctions hX hab k (t i)) ^ 2 ∂P := by
          funext N
          congr 1 with ω
          simp only [kklTruncatedSample, centerProcess_apply]
          ring
        rw [heq, Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
          ((Metric.tendstoUniformlyOn_iff.1 (kkl_tendstoUniformlyOn hX hab)) ε hε)
        exact ⟨N₀, fun N hN ↦ by simpa [Real.dist_eq] using hN₀ N hN (t i) (ht i)⟩
      simpa using hsq.sqrt
    simpa using (tendsto_finsetSum Finset.univ fun i _ ↦ h_each i).const_mul L'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_bound_lim
    (fun _ ↦ abs_nonneg _) fun N ↦ ?_
  dsimp only [Function.comp_apply]
  have h_law := (kklTruncatedNN_hasSameFiniteDimLaws hX hab N).symm.integral_comp
    (kklTruncatedNN hX hab N).measurable_process
    (isMQM_kklTruncatedSample hX hab N).measurable t hF_meas
  rw [h_law]
  have hXN_vec_meas : Measurable (fun ω (i : Fin n) ↦ kklTruncatedSample hX hab N (t i) ω) :=
    Measurable.of_eval fun i ↦ (isMQM_kklTruncatedSample hX hab N).measurable (t i)
  have hFXN_int : Integrable (fun ω ↦ F (fun i ↦ kklTruncatedSample hX hab N (t i) ω)) P :=
    Integrable.of_bound (hF_meas.comp hXN_vec_meas).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bdd _)
  rw [← integral_sub hFXN_int hFX_int]
  have hint_lip : Integrable
      (fun ω ↦ L' * ∑ i : Fin n, |kklTruncatedSample hX hab N (t i) ω - X (t i) ω|) P := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul L'
    exact (((isMQM_kklTruncatedSample hX hab N).memLp (t i)).sub
      (hX.memLp (t i))).integrable one_le_two |>.abs
  calc |∫ ω, (F (fun i ↦ kklTruncatedSample hX hab N (t i) ω) -
        F (fun i ↦ X (t i) ω)) ∂P|
      ≤ ∫ ω, |F (fun i ↦ kklTruncatedSample hX hab N (t i) ω) -
          F (fun i ↦ X (t i) ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (L' * ∑ i : Fin n, |kklTruncatedSample hX hab N (t i) ω - X (t i) ω|) ∂P :=
        integral_mono (hFXN_int.sub hFX_int).abs hint_lip fun ω ↦ hF_lip' _ _
    _ = L' * ∑ i : Fin n, ∫ ω, |kklTruncatedSample hX hab N (t i) ω - X (t i) ω| ∂P := by
        rw [integral_const_mul, integral_finsetSum
          (f := fun i ω ↦ |kklTruncatedSample hX hab N (t i) ω - X (t i) ω|) _ fun i _ ↦
            (((isMQM_kklTruncatedSample hX hab N).memLp (t i)).sub
              (hX.memLp (t i))).integrable one_le_two |>.abs]
    _ ≤ L' * ∑ i : Fin n, Real.sqrt (∫ ω,
          (kklTruncatedSample hX hab N (t i) ω - X (t i) ω) ^ 2 ∂P) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hL'_nn
        exact integral_abs_le_sqrt_integral_sq
          (((isMQM_kklTruncatedSample hX hab N).memLp (t i)).sub (hX.memLp (t i)))

private lemma integral_exp_charFun_split {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {n : ℕ} (u : Fin n → ℝ) (g : α → Fin n → ℝ)
    (hg : ∀ i, Measurable (fun a ↦ g a i)) :
    (∫ a, Complex.exp (Complex.I * ↑(∑ i : Fin n, u i * g a i)) ∂μ) =
      ↑(∫ a, Real.cos (∑ i : Fin n, u i * g a i) ∂μ) +
        Complex.I * ↑(∫ a, Real.sin (∑ i : Fin n, u i * g a i) ∂μ) := by
  have hre_meas : Measurable (fun a ↦ Real.cos (∑ i : Fin n, u i * g a i)) :=
    Real.continuous_cos.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hg i))
  have him_meas : Measurable (fun a ↦ Real.sin (∑ i : Fin n, u i * g a i)) :=
    Real.continuous_sin.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (hg i))
  have hre_int : Integrable (fun a ↦ Real.cos (∑ i : Fin n, u i * g a i)) μ :=
    Integrable.of_bound hre_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have him_int : Integrable (fun a ↦ Real.sin (∑ i : Fin n, u i * g a i)) μ :=
    Integrable.of_bound him_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun a ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have h_int_eq : (∫ a, Complex.exp (Complex.I * ↑(∑ i : Fin n, u i * g a i)) ∂μ) =
      ∫ a, (Complex.ofRealCLM (Real.cos (∑ i : Fin n, u i * g a i)) +
        Complex.I • Complex.ofRealCLM (Real.sin (∑ i : Fin n, u i * g a i))) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by
      dsimp only
      rw [mul_comm, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin, smul_eq_mul, mul_comm])
  rw [h_int_eq,
    integral_add (f := fun a ↦ Complex.ofRealCLM (Real.cos (∑ i : Fin n, u i * g a i)))
      (g := fun a ↦ Complex.I • Complex.ofRealCLM (Real.sin (∑ i : Fin n, u i * g a i)))
      (Complex.ofRealCLM.integrable_comp hre_int)
      ((Complex.ofRealCLM.integrable_comp him_int).smul Complex.I),
    Complex.ofRealCLM.integral_comp_comm hre_int,
    integral_smul, Complex.ofRealCLM.integral_comp_comm him_int]
  simp [smul_eq_mul]

/-- **Characteristic-function convergence of finite-dimensional distributions on $[a, b]$**:
for any $n \in \mathbb{N}$, times $t_0, \ldots, t_{n-1} \in [a, b]$, and frequencies
$u \in \mathbb{R}^n$, the joint characteristic function of `kklTruncatedNN hX hab N` converges to
that of `X`. -/
theorem kklTruncatedNN_tendsto_charFun {Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b)
    {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, t i ∈ Set.Icc a b) (u : Fin n → ℝ) :
    Tendsto
      (fun N ↦ ∫ ϑ, Complex.exp (Complex.I * ↑(∑ i : Fin n, u i *
        (kklTruncatedNN hX hab N).process (t i) ϑ)) ∂(kklTruncatedNN hX hab N).paramMeasure)
      atTop (𝓝 (∫ ω, Complex.exp (Complex.I * ↑(∑ i : Fin n, u i * X (t i) ω)) ∂P)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let F_re : (Fin n → ℝ) → ℝ := fun x ↦ Real.cos (∑ i : Fin n, u i * x i)
  let F_im : (Fin n → ℝ) → ℝ := fun x ↦ Real.sin (∑ i : Fin n, u i * x i)
  let L : ℝ := ∑ j : Fin n, |u j|
  have h_arg_lip (x y : Fin n → ℝ) :
      |(∑ i : Fin n, u i * x i) - (∑ i : Fin n, u i * y i)| ≤
        L * ∑ i : Fin n, |x i - y i| := by
    have hdiff : (∑ i : Fin n, u i * x i) - (∑ i : Fin n, u i * y i) =
        ∑ i : Fin n, u i * (x i - y i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiff]
    calc |∑ i : Fin n, u i * (x i - y i)|
        ≤ ∑ i : Fin n, |u i * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |u i| * |x i - y i| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin n, L * |x i - y i| := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact Finset.single_le_sum (f := fun j : Fin n ↦ |u j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      _ = L * ∑ i : Fin n, |x i - y i| := by rw [← Finset.mul_sum]
  have h_re_lim := kklTruncatedNN_tendsto_boundedLipschitz hX hab t ht (F := F_re) (M := 1) (L := L)
    (fun _ ↦ Real.abs_cos_le_one _)
    (fun x y ↦ (Real.abs_cos_sub_cos_le _ _).trans (h_arg_lip x y))
  have h_im_lim := kklTruncatedNN_tendsto_boundedLipschitz hX hab t ht (F := F_im) (M := 1) (L := L)
    (fun _ ↦ Real.abs_sin_le_one _)
    (fun x y ↦ (Real.abs_sin_sub_sin_le _ _).trans (h_arg_lip x y))
  have h_nn_eq (N : ℕ) :
      (∫ ϑ, Complex.exp (Complex.I * ↑(∑ i : Fin n, u i *
        (kklTruncatedNN hX hab N).process (t i) ϑ)) ∂(kklTruncatedNN hX hab N).paramMeasure) =
        ↑(∫ ϑ, F_re (fun i ↦ (kklTruncatedNN hX hab N).process (t i) ϑ)
          ∂(kklTruncatedNN hX hab N).paramMeasure) +
          Complex.I * ↑(∫ ϑ, F_im (fun i ↦ (kklTruncatedNN hX hab N).process (t i) ϑ)
            ∂(kklTruncatedNN hX hab N).paramMeasure) :=
    integral_exp_charFun_split (kklTruncatedNN hX hab N).paramMeasure u
      (fun ϑ i ↦ (kklTruncatedNN hX hab N).process (t i) ϑ)
      (fun i ↦ (kklTruncatedNN hX hab N).measurable_process (t i))
  simp_rw [h_nn_eq]
  rw [integral_exp_charFun_split P u (fun ω i ↦ X (t i) ω) (fun i ↦ hX.measurable (t i))]
  exact (Complex.continuous_ofReal.tendsto _ |>.comp h_re_lim).add
    (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp h_im_lim))

/-- **KKL Captured-Variance Optimality** (Section 2.3, line 427): for any $N$-element
continuous orthonormal family $v_0, \ldots, v_{N-1}$ on $[a, b]$, the total covariance variance
captured by $(v_j)_{j < N}$ is at most the sum of the first $N$ KKL eigenvalues:
$\sum_{j=0}^{N-1} \int_a^b \int_a^b v_j(s) K_c(s, t) v_j(t)\, dt\, ds \le
\sum_{k=0}^{N-1} \lambda_k$. -/
theorem kkl_captured_variance_le {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) {N : ℕ}
    {v : Fin N → ℝ → ℝ} (hv_cont : ∀ j, Continuous (v j))
    (hv_orth : ∀ i j, ∫ t in a..b, v i t * v j t = if i = j then 1 else 0) :
    ∑ j : Fin N, ∫ s in a..b, ∫ t in a..b,
      v j s * (∫ ω, centerProcess X P s ω * centerProcess X P t ω ∂P) * v j t ≤
      ∑ k ∈ Finset.range N, kklEigenvalues hX hab k := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let hXc := hX.isMQM_centerProcess
  let F : ℝ → Lp ℝ 2 P := mqmLp hXc
  have hF_cont : Continuous F := continuous_mqmLp hXc
  let K_c : ℝ → ℝ → ℝ := fun s t ↦ ∫ ω, centerProcess X P s ω * centerProcess X P t ω ∂P
  have hF_inner (s t : ℝ) : ⟪F s, F t⟫_ℝ = K_c s t := inner_mqmLp hXc s t
  let lam := kklEigenvalues hX hab
  let e := kklEigenfunctions hX hab
  let α : Fin N → ℕ → ℝ := fun j k ↦ ∫ t in a..b, v j t * e k t
  let V : Fin N → Lp ℝ 2 P := fun j ↦ ∫ t in a..b, v j t • F t
  have hV_inner (j : Fin N) (u : Lp ℝ 2 P) : ⟪u, V j⟫_ℝ = ∫ t in a..b, v j t * ⟪u, F t⟫_ℝ := by
    have hcomm := (innerSL ℝ u).intervalIntegral_comp_comm
      (((hv_cont j).smul hF_cont).intervalIntegrable (μ := volume) a b)
    simpa [V, innerSL_apply_apply, inner_smul_right] using hcomm.symm
  have h_hasSum_j (j : Fin N) :
      HasSum (fun k : ℕ ↦ lam k * (α j k) ^ 2)
        (∫ s in a..b, ∫ t in a..b, v j s * K_c s t * v j t) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg
      (fun k ↦ mul_nonneg (kklEigenvalues_nonneg hX hab k) (sq_nonneg _)) _, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv_cont j).continuousOn
    let C : ℝ := max C₀ 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hv_bdd : ∀ t ∈ Set.Icc a b, |v j t| ≤ C := fun t ht ↦
      (Real.norm_eq_abs _ ▸ hC₀ t ht).trans (le_max_left _ _)
    let denom : ℝ := C ^ 2 * (b - a) ^ 2 + 1
    have hdenom_pos : 0 < denom := by positivity
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.1 (kkl_tendstoUniformlyOn_twoPoint hX hab))
        (ε / denom) (div_pos hε hdenom_pos))
    refine ⟨M₀, fun M hM ↦ ?_⟩
    have h_t (s : ℝ) :
        (∫ t in a..b, v j s * (∑ k ∈ Finset.range M, lam k * e k s * e k t) * v j t) =
          ∑ k ∈ Finset.range M, (lam k * α j k) * (v j s * e k s) := by
      have hrew : (fun t : ℝ ↦ v j s * (∑ k ∈ Finset.range M, lam k * e k s * e k t) * v j t) =
          fun t : ℝ ↦ ∑ k ∈ Finset.range M, (lam k * v j s * e k s) * (v j t * e k t) := by
        funext t; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hrew, intervalIntegral.integral_finsetSum
        (f := fun k t ↦ (lam k * v j s * e k s) * (v j t * e k t))
        (fun k _ ↦ (continuous_const.mul ((hv_cont j).mul
          (kklEigenfunctions_continuous hX hab k))).intervalIntegrable (μ := volume) a b)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; dsimp [α]; ring
    have h_fin_eq : (∑ k ∈ Finset.range M, lam k * (α j k) ^ 2) =
        ∫ s in a..b, ∫ t in a..b,
          v j s * (∑ k ∈ Finset.range M, lam k * e k s * e k t) * v j t := by
      simp_rw [h_t]
      rw [intervalIntegral.integral_finsetSum
        (f := fun k s ↦ (lam k * α j k) * (v j s * e k s))
        (fun k _ ↦ (continuous_const.mul ((hv_cont j).mul
          (kklEigenfunctions_continuous hX hab k))).intervalIntegrable (μ := volume) a b)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; dsimp [α]; ring
    rw [h_fin_eq, Real.dist_eq]
    have h_inner_s (s : ℝ) :
        (∫ t in a..b, v j s * K_c s t * v j t) = ∫ t in a..b, v j s * (v j t * ⟪F s, F t⟫_ℝ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hF_inner s t]; ring
    simp_rw [h_inner_s]
    let g_M : ℝ → ℝ := fun s ↦
      ∫ t in a..b, v j s * (∑ k ∈ Finset.range M, lam k * e k s * e k t) * v j t
    let g_lim : ℝ → ℝ := fun s ↦ ∫ t in a..b, v j s * (v j t * ⟪F s, F t⟫_ℝ)
    have hg_M_cont : Continuous g_M := by
      have heq_g : g_M = fun s ↦ ∑ k ∈ Finset.range M, (lam k * α j k) * (v j s * e k s) := by
        funext s; exact h_t s
      rw [heq_g]
      exact continuous_finsetSum (Finset.range M) fun k _ ↦
        continuous_const.mul ((hv_cont j).mul (kklEigenfunctions_continuous hX hab k))
    have hg_lim_cont : Continuous g_lim := by
      have heq_l : g_lim = fun s ↦ v j s * ⟪F s, V j⟫_ℝ := by
        funext s; dsimp only [g_lim]
        rw [intervalIntegral.integral_const_mul, hV_inner j (F s)]
      rw [heq_l]
      exact (hv_cont j).mul (hF_cont.inner continuous_const)
    change ‖(∫ s in a..b, g_M s) - ∫ s in a..b, g_lim s‖ < ε
    rw [← intervalIntegral.integral_sub (hg_M_cont.intervalIntegrable (μ := volume) a b)
      (hg_lim_cont.intervalIntegrable (μ := volume) a b)]
    have h_outer_bound : ∀ s ∈ Set.uIoc a b,
        ‖g_M s - g_lim s‖ ≤ C ^ 2 * (ε / denom) * (b - a) := by
      intro s hs
      have hs_icc : s ∈ Set.Icc a b := Set.Ioc_subset_Icc_self (Set.uIoc_of_le hab.le ▸ hs)
      have h_int_t1 : IntervalIntegrable
          (fun t : ℝ ↦ v j s * (∑ k ∈ Finset.range M, lam k * e k s * e k t) * v j t) volume a b :=
        ((continuous_const.mul (continuous_finsetSum (Finset.range M) fun k _ ↦
          continuous_const.mul (kklEigenfunctions_continuous hX hab k))).mul
          (hv_cont j)).intervalIntegrable (μ := volume) a b
      have h_int_t2 : IntervalIntegrable
          (fun t : ℝ ↦ v j s * (v j t * ⟪F s, F t⟫_ℝ)) volume a b :=
        (continuous_const.mul ((hv_cont j).mul (continuous_const.inner hF_cont))).intervalIntegrable
          (μ := volume) a b
      dsimp only [g_M, g_lim]
      rw [← intervalIntegral.integral_sub h_int_t1 h_int_t2]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C ^ 2 * (ε / denom))
        fun t ht ↦ ?_).trans_eq ?_
      · have ht_icc : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self (Set.uIoc_of_le hab.le ▸ ht)
        rw [Real.norm_eq_abs, hF_inner s t]
        have hrew : v j s * (∑ k ∈ Finset.range M, lam k * e k s * e k t) * v j t -
            v j s * (v j t * K_c s t) =
            (v j s * v j t) * ((∑ k ∈ Finset.range M, lam k * e k s * e k t) - K_c s t) := by ring
        rw [hrew, abs_mul, abs_mul]
        have hK_err : |(∑ k ∈ Finset.range M, lam k * e k s * e k t) - K_c s t| ≤ ε / denom := by
          rw [abs_sub_comm]
          simpa [Real.dist_eq, K_c] using (hM₀ M hM (s, t) ⟨hs_icc, ht_icc⟩).le
        calc (|v j s| * |v j t|) * |(∑ k ∈ Finset.range M, lam k * e k s * e k t) - K_c s t|
            ≤ (C * C) * (ε / denom) := by
              gcongr
              · exact hv_bdd s hs_icc
              · exact hv_bdd t ht_icc
          _ = C ^ 2 * (ε / denom) := by ring
      · rw [abs_of_nonneg (sub_nonneg.2 hab.le)]
    calc ‖∫ s in a..b, (g_M s - g_lim s)‖
        ≤ (C ^ 2 * (ε / denom) * (b - a)) * ‖b - a‖ :=
          intervalIntegral.norm_integral_le_of_norm_le_const h_outer_bound
      _ = (C ^ 2 * (b - a) ^ 2) * (ε / denom) := by
          rw [Real.norm_of_nonneg (sub_nonneg.2 hab.le)]; ring
      _ < denom * (ε / denom) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε hdenom_pos)
      _ = ε := mul_div_cancel₀ ε hdenom_pos.ne'
  let w : ℕ → ℝ := fun k ↦ ∑ j : Fin N, (α j k) ^ 2
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_le_one : ∀ k : ℕ, w k ≤ 1 := by
    intro k
    have hb := bessel_interval_bound hab (kklEigenfunctions_continuous hX hab k) hv_cont hv_orth
    have hnorm : (∫ t in a..b, e k t * e k t) = 1 := by
      simpa using kklEigenfunctions_orthonormal hX hab k k
    have hα_symm : (∑ j : Fin N, (∫ t in a..b, e k t * v j t) ^ 2) = w k := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [α]
      rw [intervalIntegral.integral_congr fun t _ ↦ mul_comm (e k t) (v j t)]
    linarith
  have hw_sum : ∀ M : ℕ, ∑ k ∈ Finset.range M, w k ≤ (N : ℝ) := by
    intro M
    rw [Finset.sum_comm]
    have hN_eq : (N : ℝ) = ∑ _ : Fin N, (1 : ℝ) := by simp
    rw [hN_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let φ : Fin M → ℝ → ℝ := fun k ↦ e k.1
    have hb := bessel_interval_bound hab (hv_cont j)
      (fun k : Fin M ↦ kklEigenfunctions_continuous hX hab k.1)
      (fun k₁ k₂ ↦ by
        have ho := kklEigenfunctions_orthonormal hX hab k₁.1 k₂.1
        by_cases h12 : k₁ = k₂
        · subst h12; simpa [φ] using ho
        · have hne : k₁.1 ≠ k₂.1 := fun heq ↦ h12 (Fin.ext heq)
          simpa [φ, h12, hne] using ho)
    have hnorm : (∫ t in a..b, v j t * v j t) = 1 := by simpa using hv_orth j j
    have hsum_eq : (∑ k : Fin M, (∫ t in a..b, v j t * φ k t) ^ 2) =
        ∑ k ∈ Finset.range M, (α j k) ^ 2 := by
      simpa [φ, α] using Fin.sum_univ_eq_sum_range (fun k ↦ (α j k) ^ 2) M
    linarith
  have h_hasSum_tot : HasSum (fun k : ℕ ↦ lam k * w k)
      (∑ j : Fin N, ∫ s in a..b, ∫ t in a..b, v j s * K_c s t * v j t) := by
    have heq : (fun k : ℕ ↦ lam k * w k) = fun k ↦ ∑ j : Fin N, lam k * (α j k) ^ 2 := by
      funext k; simp only [w, Finset.mul_sum]
    rw [heq]
    exact hasSum_sum fun j _ ↦ h_hasSum_j j
  exact weighted_sum_le_head_sum (kklEigenvalues_nonneg hX hab) (kklEigenvalues_antitone hX hab)
    hw_nn hw_le_one hw_sum h_hasSum_tot

/-- **KKL Integrated Mean-Square Error Optimality** (Section 2.3, line 427): among all
$N$-element continuous orthonormal families $v_0, \ldots, v_{N-1}$ on $[a, b]$ and all
square-integrable random coefficient vectors $(\eta_0, \ldots, \eta_{N-1})$, the truncated KKL
expansion minimizes the integrated mean-square error
$\int_a^b \mathbb{E}[|X(t) - (\langle X(t) \rangle + \sum_{j=0}^{N-1} \eta_j v_j(t))|^2]\, dt$. -/
theorem kkl_mean_square_error_le {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) {a b : ℝ} (hab : a < b) {N : ℕ}
    {v : Fin N → ℝ → ℝ} (hv_cont : ∀ j, Continuous (v j))
    (hv_orth : ∀ i j, ∫ t in a..b, v i t * v j t = if i = j then 1 else 0)
    {η : Fin N → Ω → ℝ} (hη_lp : ∀ j, MemLp (η j) 2 P) :
    (∫ t in a..b, ∫ ω,
      (X t ω - ((∫ ω', X t ω' ∂P) +
        ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t)) ^ 2 ∂P) ≤
      ∫ t in a..b, ∫ ω,
        (X t ω - ((∫ ω', X t ω' ∂P) + ∑ j : Fin N, η j ω * v j t)) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let hXc := hX.isMQM_centerProcess
  let F : ℝ → Lp ℝ 2 P := mqmLp hXc
  have hF_cont : Continuous F := continuous_mqmLp hXc
  let lam := kklEigenvalues hX hab
  let e := kklEigenfunctions hX hab
  let V : Fin N → Lp ℝ 2 P := fun j ↦ ∫ t in a..b, v j t • F t
  let H : Fin N → Lp ℝ 2 P := fun j ↦ (hη_lp j).toLp (η j)
  have hV_inner (j : Fin N) (u : Lp ℝ 2 P) : ⟪u, V j⟫_ℝ = ∫ t in a..b, v j t * ⟪u, F t⟫_ℝ := by
    have hcomm := (innerSL ℝ u).intervalIntegral_comp_comm
      (((hv_cont j).smul hF_cont).intervalIntegrable (μ := volume) a b)
    simpa [V, innerSL_apply_apply, inner_smul_right] using hcomm.symm
  have h_rhs_pt (t : ℝ) :
      (∫ ω, (X t ω - ((∫ ω', X t ω' ∂P) + ∑ j : Fin N, η j ω * v j t)) ^ 2 ∂P) =
        ‖F t‖ ^ 2 - 2 * ∑ j : Fin N, v j t * ⟪F t, H j⟫_ℝ +
          ∑ i : Fin N, ∑ j : Fin N, (v i t * v j t) * ⟪H i, H j⟫_ℝ := by
    let S_lp : Lp ℝ 2 P := ∑ j : Fin N, v j t • H j
    have hS_ae : (S_lp : Ω → ℝ) =ᵐ[P] fun ω ↦ ∑ j : Fin N, η j ω * v j t := by
      refine l2_sum_coeFn_ae Finset.univ (fun j ↦ v j t • H j) (fun j ω ↦ η j ω * v j t) ?_
      intro j _
      filter_upwards [Lp.coeFn_smul (v j t) (H j), (hη_lp j).coeFn_toLp] with ω hsm hcoe
      rw [hsm, Pi.smul_apply, smul_eq_mul, hcoe, mul_comm]
    have hFt_ae : (F t : Ω → ℝ) =ᵐ[P] centerProcess X P t := (hXc.memLp t).coeFn_toLp
    have hdiff_ae : ((F t - S_lp : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ X t ω - ((∫ ω', X t ω' ∂P) + ∑ j : Fin N, η j ω * v j t) := by
      filter_upwards [Lp.coeFn_sub (F t) S_lp, hFt_ae, hS_ae] with ω hsub hCω hSω
      rw [hsub, Pi.sub_apply, hCω, centerProcess_apply, hSω]; ring
    have h_int_eq : (∫ ω,
        (X t ω - ((∫ ω', X t ω' ∂P) + ∑ j : Fin N, η j ω * v j t)) ^ 2 ∂P) =
        ‖F t - S_lp‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hdiff_ae] with ω hω
      rw [hω, RCLike.inner_apply, conj_trivial, sq]
    rw [h_int_eq, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hFS : ⟪F t, S_lp⟫_ℝ = ∑ j : Fin N, v j t * ⟪F t, H j⟫_ℝ := by
      simp only [S_lp, inner_sum, inner_smul_right]
    have hSS : ⟪S_lp, S_lp⟫_ℝ =
        ∑ i : Fin N, ∑ j : Fin N, (v i t * v j t) * ⟪H i, H j⟫_ℝ := by
      simp only [S_lp, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm]; ring
    rw [hFS, hSS]
  simp_rw [h_rhs_pt]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖F t‖ ^ 2) volume a b :=
    (hF_cont.norm.pow 2).intervalIntegrable (μ := volume) a b
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ 2 * ∑ j : Fin N, v j t * ⟪F t, H j⟫_ℝ) volume a b :=
    (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      (hv_cont j).mul (hF_cont.inner continuous_const))).intervalIntegrable (μ := volume) a b
  have hint3 : IntervalIntegrable
      (fun t : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N, (v i t * v j t) * ⟪H i, H j⟫_ℝ) volume a b :=
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      ((hv_cont i).mul (hv_cont j)).mul continuous_const).intervalIntegrable (μ := volume) a b
  rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun j t ↦ v j t * ⟪F t, H j⟫_ℝ) (fun j _ ↦
      ((hv_cont j).mul (hF_cont.inner continuous_const)).intervalIntegrable (μ := volume) a b),
    intervalIntegral.integral_finsetSum
      (f := fun i t ↦ ∑ j : Fin N, (v i t * v j t) * ⟪H i, H j⟫_ℝ) (fun i _ ↦
        (continuous_finsetSum Finset.univ fun j _ ↦
          ((hv_cont i).mul (hv_cont j)).mul continuous_const).intervalIntegrable (μ := volume) a b)]
  have h_cross_eq :
      (∑ j : Fin N, ∫ t in a..b, v j t * ⟪F t, H j⟫_ℝ) = ∑ j : Fin N, ⟪V j, H j⟫_ℝ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm, hV_inner j (H j)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [real_inner_comm]
  have h_quad_eq :
      (∑ i : Fin N, ∫ t in a..b, ∑ j : Fin N, (v i t * v j t) * ⟪H i, H j⟫_ℝ) =
        ∑ j : Fin N, ‖H j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum
      (f := fun j t ↦ (v i t * v j t) * ⟪H i, H j⟫_ℝ) (fun j _ ↦
        (((hv_cont i).mul (hv_cont j)).mul continuous_const).intervalIntegrable (μ := volume) a b),
      Finset.sum_eq_single i]
    · rw [intervalIntegral.integral_mul_const, hv_orth i i, ite_eq_left rfl, one_mul,
        real_inner_self_eq_norm_sq]
    · intro j _ hji
      rw [intervalIntegral.integral_mul_const, hv_orth i j, ite_eq_right (Ne.symm hji), zero_mul]
    · intro hi; exfalso; exact hi (Finset.mem_univ i)
  rw [h_cross_eq, h_quad_eq]
  have h_lhs_pt : ∀ t ∈ Set.uIcc a b,
      (∫ ω, (X t ω - ((∫ ω', X t ω' ∂P) +
        ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * e k t)) ^ 2 ∂P) =
        ‖F t‖ ^ 2 - ∑ k ∈ Finset.range N, lam k * (e k t * e k t) := by
    intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    have hrew : (fun ω ↦ (X t ω - ((∫ ω', X t ω' ∂P) +
        ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * e k t)) ^ 2) =
        fun ω ↦ (centerProcess X P t ω -
          ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * e k t) ^ 2 := by
      funext ω; simp only [centerProcess_apply]; ring
    rw [hrew, kkl_L2_error_eq hX hab N ⟨t, ht⟩, ← inner_mqmLp hXc t t, real_inner_self_eq_norm_sq]
    exact congrArg (‖F t‖ ^ 2 - ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [intervalIntegral.integral_congr h_lhs_pt]
  have hint_e : IntervalIntegrable
      (fun t : ℝ ↦ ∑ k ∈ Finset.range N, lam k * (e k t * e k t)) volume a b :=
    (continuous_finsetSum (Finset.range N) fun k _ ↦
      continuous_const.mul ((kklEigenfunctions_continuous hX hab k).mul
        (kklEigenfunctions_continuous hX hab k))).intervalIntegrable (μ := volume) a b
  rw [intervalIntegral.integral_sub hint1 hint_e,
    intervalIntegral.integral_finsetSum (f := fun k t ↦ lam k * (e k t * e k t)) (fun k _ ↦
      (continuous_const.mul ((kklEigenfunctions_continuous hX hab k).mul
        (kklEigenfunctions_continuous hX hab k))).intervalIntegrable (μ := volume) a b)]
  have h_e_sum : (∑ k ∈ Finset.range N, ∫ t in a..b, lam k * (e k t * e k t)) =
      ∑ k ∈ Finset.range N, lam k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, kklEigenfunctions_orthonormal hX hab k k,
      ite_eq_left rfl, mul_one]
  rw [h_e_sum]
  have h_complete_sq : (-2 * ∑ j : Fin N, ⟪V j, H j⟫_ℝ + ∑ j : Fin N, ‖H j‖ ^ 2) =
      -(∑ j : Fin N, ‖V j‖ ^ 2) + ∑ j : Fin N, ‖H j - V j‖ ^ 2 := by
    have hterm (j : Fin N) : ‖H j - V j‖ ^ 2 = ‖H j‖ ^ 2 - 2 * ⟪V j, H j⟫_ℝ + ‖V j‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have h_nonneg_sq : 0 ≤ ∑ j : Fin N, ‖H j - V j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h_cap := kkl_captured_variance_le hX hab hv_cont hv_orth
  have hV_sum : (∑ j : Fin N, ‖V j‖ ^ 2) =
      ∑ j : Fin N, ∫ s in a..b, ∫ t in a..b,
        v j s * (∫ ω, centerProcess X P s ω * centerProcess X P t ω ∂P) * v j t :=
    Finset.sum_congr rfl fun j _ ↦ mqm_proj_norm_sq hXc a b (v j) (hv_cont j)
  linarith

/-- Specialization of `kkl_mean_square_error_le` to zero-mean `IsMQM` processes. -/
theorem kkl_mean_square_error_le_of_mean_zero {Ω : Type*} [MeasurableSpace Ω] {X : ℝ → Ω → ℝ}
    {P : Measure Ω} (hX : IsMQM X P) (hX_mean : ∀ t : ℝ, (∫ ω, X t ω ∂P) = 0)
    {a b : ℝ} (hab : a < b) {N : ℕ}
    {v : Fin N → ℝ → ℝ} (hv_cont : ∀ j, Continuous (v j))
    (hv_orth : ∀ i j, ∫ t in a..b, v i t * v j t = if i = j then 1 else 0)
    {η : Fin N → Ω → ℝ} (hη_lp : ∀ j, MemLp (η j) 2 P) :
    (∫ t in a..b, ∫ ω,
      (X t ω - ∑ k ∈ Finset.range N, kklCoefficients hX hab k ω * kklEigenfunctions hX hab k t) ^ 2
      ∂P) ≤
      ∫ t in a..b, ∫ ω, (X t ω - ∑ j : Fin N, η j ω * v j t) ^ 2 ∂P := by
  simpa [hX_mean] using kkl_mean_square_error_le hX hab hv_cont hv_orth hη_lp

end QuantumUniversalApproximation

end Papers.arxiv_2504_05462
