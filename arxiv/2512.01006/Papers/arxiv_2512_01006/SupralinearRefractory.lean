module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, "The Coupling Strength Is a Scale
Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy",
arXiv:2512.01006 (v1), https://arxiv.org/abs/2512.01006. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2512_01006/README.md.
-/

public import Papers.arxiv_2512_01006.RefractoryPeriod

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Supralinear Coupling Limits and Weak-Coupling Counterexample for Refractory Reservoirs

This module establishes the asymptotic coupling behavior of threshold power-law recurrent neural
networks with absolute refractory period $\tau$ in the supralinear regime $k > 1$, building on
`Papers.arxiv_2512_01006.RefractoryPeriod` and adapting Wilten Nicola, *The Coupling Strength Is
a Scale Parameter in Threshold Power-Law Reservoirs and Does Not Influence Training Accuracy*
(`arXiv:2512.01006v1`). For the complementary sublinear weak-coupling limit ($0 < k < 1$), see
`Papers.arxiv_2512_01006.RefractoryLimits`.

In the supralinear regime $k > 1$ with $\tau > 0$, one has $k / (k - 1) > 0$, so under the
coupling rescaling $\bm{y} = g_\tau^{1/(k-1)} \bm{z}$ the effective saturation coefficient
$\tau g_\tau^{-k/(k-1)}$ diverges to $+\infty$ as $g_\tau \to 0^+$. Consequently, rescaled
trajectories with initial state $\bm{y}_0$ converge uniformly on `[0, T]` to passive linear decay
$e^{-t} \bm{y}_0$ as $g_\tau \to 0^+$, whereas uniform convergence to the unrefractory reservoir
$\dot{\bm{y}} = -\bm{y} + \bm{\omega} f_k(\bm{y})$ holds in the strong-coupling limit
$g_\tau \to +\infty$.

## Main declarations

- `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_zero_supralinear_passive_decay`: for
  $k > 1$ and $\tau > 0$, rescaled trajectories $g_\tau^{1/(k-1)} \bm{z}(t)$ with initial state
  $\bm{y}_0$ converge uniformly on `[0, T]` to passive decay $e^{-t} \bm{y}_0$ as $g_\tau \to 0^+$.
- `Papers.arxiv_2512_01006.ωSupralinearCounter`,
  `Papers.arxiv_2512_01006.ωSupralinearCounter_def`,
  `Papers.arxiv_2512_01006.ySupralinearCounter`,
  `Papers.arxiv_2512_01006.supralinear_refractory_weak_coupling_counterexample`,
  `Papers.arxiv_2512_01006.not_forall_tendsto_rescaledRefractory_zero`: concrete $N = 2$,
  $k = 2$, $\tau = 1$ network with zero empirical weight mean and unit empirical weight variance
  where the unrefractory network has a nonzero equilibrium solution $\bm{y}^*$ while the rescaled
  refractory solutions fail to converge to $\bm{y}^*$ at every $t > 0$ as $g \to 0^+$ and the
  refractory vector field has no nonzero equilibrium for $0 < g < 2$, together with the direct
  negated universal refutation of unrestricted weak-coupling convergence.
- `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_atTop_supralinear`: for $k > 1$ and
  $\tau \ge 0$, rescaled refractory trajectories converge uniformly on `[0, T]` to the unrefractory
  solution in the strong-coupling limit $g_\tau \to +\infty$.

## Source correspondence

- Supralinear weak-coupling passive decay, counterexample, and strong-coupling limit
  (`openwork.tex`, lines 139–143, 174; Figure 2B–D, lines 231–232):
  `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_zero_supralinear_passive_decay`,
  `Papers.arxiv_2512_01006.supralinear_refractory_weak_coupling_counterexample`,
  `Papers.arxiv_2512_01006.not_forall_tendsto_rescaledRefractory_zero`, and
  `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_atTop_supralinear` (see also
  `Papers.arxiv_2512_01006.RefractoryLimits` for the sublinear regime $0 < k < 1$).

## Formalization Notes

In `openwork.tex` (lines 139–143 and 174 of `arXiv:2512.01006v1`), the weak-coupling convergence of
the refractory network $\dot{\bm{z}} = -\bm{z} + g_\tau \bm{\omega} f_\tau(\bm{z})$ under the
rescaling $\bm{y} = g_\tau^{1/(k-1)} \bm{z}$ as $g_\tau \to 0^+$ to solutions of the unrefractory
network $\dot{\bm{y}} = -\bm{y} + \bm{\omega} f(\bm{y})$ is stated without restricting the non-ReLU
exponent $k > 0$ to the sublinear range $0 < k < 1$ (the numerical simulations in Figure 2 use
$k = 1/2$). In the exact rescaled coordinate system
$$\dot{y}_i = -y_i + \sum_{j=1}^N \omega_{ij}
  \frac{f_k(y_j)}{\tau g_\tau^{-k/(k-1)} f_k(y_j) + 1},$$
in the supralinear regime $k > 1$ with $\tau > 0$ one has $k / (k - 1) > 0$, so
$\tau g_\tau^{-k/(k-1)} \to +\infty$ as $g_\tau \to 0^+$ and all rescaled trajectories with
initial state $\bm{y}_0$ converge uniformly on `[0, T]` to the passive linear decay
$e^{-t} \bm{y}_0$ rather than to nontrivial solutions of
$\dot{\bm{y}} = -\bm{y} + \bm{\omega} f_k(\bm{y})$; in this supralinear regime, uniform convergence
to $\dot{\bm{y}} = -\bm{y} + \bm{\omega} f_k(\bm{y})$ holds instead in the strong-coupling limit
$g_\tau \to +\infty$.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Real Set
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2512_01006

/-! ## Quantitative Perturbation and Exit-Time Grönwall Helpers -/

private lemma refractoryTransfer_le_thresholdPowerLaw {τ : ℝ} (hτ : 0 ≤ τ) (k z : ℝ) :
    refractoryTransfer k τ z ≤ thresholdPowerLaw k z := by
  rw [refractoryTransfer_def]
  have hf : 0 ≤ thresholdPowerLaw k z := thresholdPowerLaw_nonneg k z
  exact div_le_self hf (by nlinarith)

private lemma thresholdPowerLaw_sub_refractoryTransfer_le {τ : ℝ} (hτ : 0 ≤ τ) (k z : ℝ) :
    0 ≤ thresholdPowerLaw k z - refractoryTransfer k τ z ∧
      thresholdPowerLaw k z - refractoryTransfer k τ z ≤ τ * (thresholdPowerLaw k z) ^ 2 := by
  refine ⟨sub_nonneg.mpr (refractoryTransfer_le_thresholdPowerLaw hτ k z), ?_⟩
  have hf : 0 ≤ thresholdPowerLaw k z := thresholdPowerLaw_nonneg k z
  have hden : 0 < τ * thresholdPowerLaw k z + 1 := refractoryDenom_pos hτ k z
  have heq : thresholdPowerLaw k z - refractoryTransfer k τ z =
      (τ * (thresholdPowerLaw k z) ^ 2) / (τ * thresholdPowerLaw k z + 1) := by
    rw [refractoryTransfer_def, sub_div' hden.ne']
    ring
  rw [heq]
  exact div_le_self (by positivity) (by nlinarith)

private lemma rescaledRefractoryVecField_eq_refractory {k g : ℝ} (hg : 0 < g) (hk : k ≠ 1)
    (τ : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    rescaledRefractoryVecField k τ g ω y =
      refractoryReservoirVecField k (τ * g ^ (-(k / (k - 1)))) 1 ω y := by
  ext i
  rw [rescaledRefractoryVecField_apply_of_pos hg hk, refractoryReservoirVecField_apply, one_mul]
  rfl

private lemma abs_apply_le_norm {N : ℕ} (x : Fin N → ℝ) (j : Fin N) : |x j| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x j

private lemma abs_sum_mul_le_matrix_sum {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    {ψ : Fin N → ℝ} {B : ℝ} (hB : 0 ≤ B) (hψ : ∀ j : Fin N, |ψ j| ≤ B) :
    |∑ j : Fin N, ω i j * ψ j| ≤ (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * B := by
  calc |∑ j : Fin N, ω i j * ψ j|
    _ ≤ ∑ j : Fin N, |ω i j * ψ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, |ω i j| * B := Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hψ j) (abs_nonneg _)
    _ = (∑ j : Fin N, |ω i j|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * B :=
      mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin N, |ω i' j|)
          (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)) hB

private lemma lipschitzOnWith_vecField_of_lipschitzOnWith {φ : ℝ → ℝ} {Kf : NNReal}
    {I : Set ℝ} (hφ : LipschitzOnWith Kf φ I) (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    {U : Set (Fin N → ℝ)} (hUI : ∀ x ∈ U, ∀ j : Fin N, x j ∈ I) :
    ∃ L : NNReal,
      LipschitzOnWith L (fun x : Fin N → ℝ ↦ -x + g • (ω *ᵥ fun j ↦ φ (x j))) U := by
  let C : ℝ := 1 + |g| * (Kf : ℝ) * ∑ i : Fin N, ∑ j : Fin N, |ω i j|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨⟨C, hC⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(-x + g • (ω *ᵥ fun j ↦ φ (x j))) - (-y + g • (ω *ᵥ fun j ↦ φ (y j)))‖ ≤ C * ‖x - y‖
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg (x - y)))).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  change |(-x i + g * ∑ j, ω i j * φ (x j)) - (-y i + g * ∑ j, ω i j * φ (y j))| ≤ C * ‖x - y‖
  have hsum_diff : (∑ j, ω i j * φ (x j)) - (∑ j, ω i j * φ (y j)) =
      ∑ j, ω i j * (φ (x j) - φ (y j)) :=
    (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm)
  have hsub : (-x i + g * ∑ j, ω i j * φ (x j)) - (-y i + g * ∑ j, ω i j * φ (y j)) =
      -(x i - y i) + g * ∑ j, ω i j * (φ (x j) - φ (y j)) := by
    have hg_diff : g * (∑ j, ω i j * φ (x j)) - g * (∑ j, ω i j * φ (y j)) =
        g * ∑ j, ω i j * (φ (x j) - φ (y j)) := by
      rw [← mul_sub, hsum_diff]
    linarith
  rw [hsub]
  have hxi : |x i - y i| ≤ ‖x - y‖ := abs_apply_le_norm (x - y) i
  have hsum : |∑ j : Fin N, ω i j * (φ (x j) - φ (y j))| ≤
      (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * ((Kf : ℝ) * ‖x - y‖) :=
    abs_sum_mul_le_matrix_sum ω i (by positivity) fun j ↦ by
      have hfl := hφ.dist_le_mul (x j) (hUI x hx j) (y j) (hUI y hy j)
      rw [Real.dist_eq, Real.dist_eq] at hfl
      exact hfl.trans (mul_le_mul_of_nonneg_left (abs_apply_le_norm (x - y) j) Kf.2)
  calc |-(x i - y i) + g * ∑ j, ω i j * (φ (x j) - φ (y j))|
    _ ≤ |-(x i - y i)| + |g * ∑ j, ω i j * (φ (x j) - φ (y j))| := abs_add_le _ _
    _ = |x i - y i| + |g| * |∑ j, ω i j * (φ (x j) - φ (y j))| := by rw [abs_neg, abs_mul]
    _ ≤ ‖x - y‖ + |g| * ((∑ i', ∑ j, |ω i' j|) * ((Kf : ℝ) * ‖x - y‖)) := by gcongr
    _ = C * ‖x - y‖ := by dsimp [C]; ring

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (hd : HasDerivWithinAt f v (Icc a b) t) :
    HasDerivWithinAt f v (Ici t) t :=
  hd.mono_of_mem_nhdsWithin <|
    mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, fun _ hs ↦ ⟨ht.1.trans hs.2, hs.1.le⟩⟩

private lemma tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun g : ℝ ↦ g ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousWithinAt (fun g : ℝ ↦ g ^ p) (Ici 0) 0 :=
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp.le) 0 self_mem_Ici
  simpa only [zero_rpow hp.ne'] using hc.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

private lemma tendsto_gronwallBound_of_tendsto_zero {ι : Type*} {l : Filter ι} (K T : ℝ)
    {η : ι → ℝ} (hη : Tendsto η l (𝓝 0)) :
    Tendsto (fun a ↦ gronwallBound 0 K (η a) T) l (𝓝 0) := by
  simpa only [Function.comp_def, gronwallBound_ε0_δ0] using
    ((gronwallBound_continuous_ε 0 K T).tendsto 0).comp hη

private lemma norm_refractory_sub_reservoirVecField_le_of_closedBall {k τ' R : ℝ}
    (hk : 0 ≤ k) (hτ' : 0 ≤ τ') {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    {y : Fin N → ℝ} (hy : y ∈ closedBall (0 : Fin N → ℝ) R) :
    ‖refractoryReservoirVecField k τ' 1 ω y - reservoirVecField k 1 ω y‖ ≤
      τ' * ((∑ i : Fin N, ∑ j : Fin N, |ω i j|) * (thresholdPowerLaw k R) ^ 2) := by
  have hrhs : 0 ≤ τ' * ((∑ i : Fin N, ∑ j : Fin N, |ω i j|) * (thresholdPowerLaw k R) ^ 2) := by
    positivity
  refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  change |refractoryReservoirVecField k τ' 1 ω y i - reservoirVecField k 1 ω y i| ≤
    τ' * ((∑ i, ∑ j, |ω i j|) * (thresholdPowerLaw k R) ^ 2)
  rw [refractoryReservoirVecField_apply, reservoirVecField_apply, one_mul, one_mul]
  have hsum_diff : (∑ j, ω i j * thresholdPowerLaw k (y j)) -
      (∑ j, ω i j * refractoryTransfer k τ' (y j)) =
      ∑ j, ω i j * (thresholdPowerLaw k (y j) - refractoryTransfer k τ' (y j)) :=
    (Finset.sum_sub_distrib _ _).symm.trans (Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm)
  have hsub : (-y i + ∑ j, ω i j * refractoryTransfer k τ' (y j)) -
      (-y i + ∑ j, ω i j * thresholdPowerLaw k (y j)) =
      -(∑ j, ω i j * (thresholdPowerLaw k (y j) - refractoryTransfer k τ' (y j))) := by
    linarith
  rw [hsub, abs_neg]
  have hy_norm : ‖y‖ ≤ R := mem_closedBall_zero_iff.mp hy
  refine (abs_sum_mul_le_matrix_sum (B := τ' * (thresholdPowerLaw k R) ^ 2) ω i
    (by positivity) fun j ↦ ?_).trans_eq (by ring)
  have hdiff := thresholdPowerLaw_sub_refractoryTransfer_le hτ' k (y j)
  rw [abs_of_nonneg hdiff.1]
  have hyj : y j ≤ R := (le_abs_self (y j)).trans ((abs_apply_le_norm y j).trans hy_norm)
  have hf_le : thresholdPowerLaw k (y j) ≤ thresholdPowerLaw k R :=
    monotone_thresholdPowerLaw hk hyj
  have hf_nn : 0 ≤ thresholdPowerLaw k (y j) := thresholdPowerLaw_nonneg k (y j)
  exact hdiff.2.trans (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hf_le) hτ')

private lemma dist_le_gronwallBound_of_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v vg : E → E} {y yg : ℝ → E} {U : Set E} {K : NNReal} {T δ₀ η : ℝ}
    (hδ₀ : 0 < δ₀) (hη : 0 ≤ η)
    (htube : ∀ t ∈ Icc 0 T, ∀ x, dist x (y t) ≤ δ₀ → x ∈ U)
    (hlip : LipschitzOnWith K v U)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (v (y t)) (Ici t) t)
    (hyg_cont : ContinuousOn yg (Icc 0 T))
    (hyg_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt yg (vg (yg t)) (Ici t) t)
    (hyg0 : yg 0 = y 0)
    (herr : ∀ x ∈ U, dist (vg x) (v x) ≤ η)
    (hsmall : gronwallBound 0 K η T < δ₀) :
    ∀ t ∈ Icc 0 T, dist (yg t) (y t) ≤ gronwallBound 0 K η T := by
  have hy_mem : ∀ t ∈ Icc 0 T, y t ∈ U := fun t ht ↦ htube t ht (y t) (by simp [hδ₀.le])
  have hgb_mono : Monotone (gronwallBound 0 K η) := gronwallBound_mono le_rfl hη K.2
  let S : Set ℝ := Icc 0 T ∩ (fun t ↦ dist (yg t) (y t)) ⁻¹' Ici δ₀
  have hS_empty : S = ∅ := by
    by_contra hne_iff
    have hS_ne : S.Nonempty := nonempty_iff_ne_empty.mpr hne_iff
    have hd_cont : ContinuousOn (fun t ↦ dist (yg t) (y t)) (Icc 0 T) :=
      continuous_dist.comp_continuousOn (hyg_cont.prodMk hy_cont)
    have hS_closed : IsClosed S :=
      hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_Icc : t₁ ∈ Icc 0 T := ht₁_mem.1
    have ht₁_ge : δ₀ ≤ dist (yg t₁) (y t₁) := ht₁_mem.2
    have hyg_U : ∀ t ∈ Ico 0 t₁, yg t ∈ U := by
      intro t ht
      have ht_Icc : t ∈ Icc 0 T := ⟨ht.1, ht.2.le.trans ht₁_Icc.2⟩
      have ht_notS : t ∉ S := notMem_of_lt_csInf ht.2 hS_bdd
      have hlt : dist (yg t) (y t) < δ₀ := by
        by_contra hge
        exact ht_notS ⟨ht_Icc, not_lt.mp hge⟩
      exact htube t ht_Icc (yg t) hlt.le
    have hdist_le := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ ↦ v) (s := fun _ ↦ U) (K := K) (a := 0) (b := t₁)
      (f := yg) (f' := fun t ↦ vg (yg t)) (εf := η)
      (g := y) (g' := fun t ↦ v (y t)) (εg := 0) (δ := 0)
      (fun _ _ ↦ hlip)
      (hyg_cont.mono (Icc_subset_Icc_right ht₁_Icc.2))
      (fun t ht ↦ hyg_deriv t ⟨ht.1, ht.2.trans_le ht₁_Icc.2⟩)
      (fun t ht ↦ herr (yg t) (hyg_U t ht))
      hyg_U
      (hy_cont.mono (Icc_subset_Icc_right ht₁_Icc.2))
      (fun t ht ↦ hy_deriv t ⟨ht.1, ht.2.trans_le ht₁_Icc.2⟩)
      (fun _ _ ↦ by simp)
      (fun t ht ↦ hy_mem t ⟨ht.1, ht.2.le.trans ht₁_Icc.2⟩)
      (by simp [hyg0])
      t₁ ⟨ht₁_Icc.1, le_rfl⟩
    rw [add_zero, sub_zero] at hdist_le
    have hle_T : gronwallBound 0 K η t₁ ≤ gronwallBound 0 K η T := hgb_mono ht₁_Icc.2
    linarith
  have hyg_U_all : ∀ t ∈ Ico 0 T, yg t ∈ U := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    have ht_notS : t ∉ S := by simp [hS_empty]
    have hlt : dist (yg t) (y t) < δ₀ := by
      by_contra hge
      exact ht_notS ⟨ht_Icc, not_lt.mp hge⟩
    exact htube t ht_Icc (yg t) hlt.le
  intro t ht
  have hdist_le := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun _ ↦ v) (s := fun _ ↦ U) (K := K) (a := 0) (b := T)
    (f := yg) (f' := fun s ↦ vg (yg s)) (εf := η)
    (g := y) (g' := fun s ↦ v (y s)) (εg := 0) (δ := 0)
    (fun _ _ ↦ hlip) hyg_cont hyg_deriv
    (fun s hs ↦ herr (yg s) (hyg_U_all s hs)) hyg_U_all
    hy_cont hy_deriv (fun _ _ ↦ by simp)
    (fun s hs ↦ hy_mem s (Ico_subset_Icc_self hs))
    (by simp [hyg0]) t ht
  rw [add_zero, sub_zero] at hdist_le
  exact hdist_le.trans (hgb_mono ht.2)

/-! ## Supralinear Regime (`1 < k`): Passive Weak-Coupling Decay, Counterexample, and `g → +∞` -/

/-- In the supralinear regime $k > 1$ with strictly positive refractory period $\tau > 0$, as
$g \to 0^+$ the rescaled refractory trajectories $t \mapsto g^{1/(k-1)} \bm{z}_g(t)$ with rescaled
initial state $\bm{y}_0$ converge uniformly on `[0, T]` to the passive linear decay
$t \mapsto e^{-t} \bm{y}_0$. -/
theorem tendstoUniformlyOn_refractory_zero_supralinear_passive_decay {k τ : ℝ} (hk : 1 < k)
    (hτ : 0 < τ) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    (y₀ : Fin N → ℝ) {z : ℝ → ℝ → Fin N → ℝ}
    (hsol : ∀ g > 0, IsRefractoryReservoirSolOn k τ g ω (z g) (Set.Icc 0 T))
    (hz₀ : ∀ g > 0, g ^ (1 / (k - 1)) • z g 0 = y₀) :
    TendstoUniformlyOn (fun g t ↦ g ^ (1 / (k - 1)) • z g t)
      (fun t ↦ Real.exp (-t) • y₀) (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc 0 T) := by
  let p : ℝ := k / (k - 1)
  have hp : 0 < p := div_pos (zero_lt_one.trans hk) (sub_pos.mpr hk)
  let W : ℝ := (∑ i : Fin N, ∑ j : Fin N, |ω i j|) * (1 / τ)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let εg : ℝ → ℝ := fun g ↦ g ^ p * W
  have hlim : Tendsto (fun g ↦ (Real.exp T * T) * εg g) (𝓝[>] 0) (𝓝 0) := by
    have hε0 : Tendsto εg (𝓝[>] 0) (𝓝 0) := by
      simpa only [εg, zero_mul] using (tendsto_rpow_nhdsGT_zero hp).mul_const W
    simpa only [mul_zero] using hε0.const_mul (Real.exp T * T)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with g hg hg_lt t ht
  let yg : ℝ → Fin N → ℝ := fun s ↦ g ^ (1 / (k - 1)) • z g s
  have hyg_sol : IsIntegralCurveOn yg (fun _ ↦ rescaledRefractoryVecField k τ g ω) (Icc 0 T) :=
    (isRefractoryReservoirSolOn_iff_rescaled hg hk.ne' τ ω (z g) (Icc 0 T)).mp (hsol g hg)
  let ug : ℝ → Fin N → ℝ := fun s ↦ Real.exp s • yg s
  let ug' : ℝ → Fin N → ℝ := fun s ↦
    Real.exp s • (g ^ p • (ω *ᵥ refractoryFiringRateVec k τ (g ^ (-(1 / (k - 1))) • yg s)))
  have hug_deriv : ∀ s ∈ Icc 0 T, HasDerivWithinAt ug (ug' s) (Icc 0 T) s := fun s hs ↦ by
    refine (((Real.hasDerivAt_exp s).hasDerivWithinAt).smul (hyg_sol s hs)).congr_deriv ?_
    dsimp [ug']
    rw [rescaledRefractoryVecField_def, smul_add, smul_neg]
    abel
  have hug'_le : ∀ s ∈ Icc 0 T, ‖ug' s‖ ≤ Real.exp T * εg g := fun s hs ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le, norm_smul,
      Real.norm_of_nonneg (rpow_nonneg hg.le p)]
    have hw_le : ‖ω *ᵥ refractoryFiringRateVec k τ (g ^ (-(1 / (k - 1))) • yg s)‖ ≤ W := by
      refine (pi_norm_le_iff_of_nonneg hW).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs]
      simp only [Matrix.mulVec, dotProduct, refractoryFiringRateVec_apply]
      exact abs_sum_mul_le_matrix_sum ω i (by positivity) fun j ↦ by
        rw [abs_of_nonneg (refractoryTransfer_nonneg hτ.le k _)]
        exact (refractoryTransfer_lt_inv_tau hτ k _).le
    have hexp_le : Real.exp s ≤ Real.exp T := Real.exp_le_exp.mpr hs.2
    have hεg_nn : 0 ≤ εg g := mul_nonneg (rpow_nonneg hg.le p) hW
    calc Real.exp s * (g ^ p * ‖ω *ᵥ refractoryFiringRateVec k τ
          (g ^ (-(1 / (k - 1))) • yg s)‖)
      _ ≤ Real.exp s * (g ^ p * W) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw_le (rpow_nonneg hg.le p)) (Real.exp_pos s).le
      _ ≤ Real.exp T * εg g := mul_le_mul_of_nonneg_right hexp_le hεg_nn
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hug_deriv hug'_le
    (convex_Icc 0 T) ⟨le_rfl, hT⟩ ht
  have ht_norm : ‖t - 0‖ ≤ T := by
    rw [sub_zero, Real.norm_of_nonneg ht.1]; exact ht.2
  have hug0 : ug 0 = y₀ := by dsimp [ug, yg]; rw [Real.exp_zero, one_smul, hz₀ g hg]
  have hdiff_eq : yg t - Real.exp (-t) • y₀ = Real.exp (-t) • (ug t - ug 0) := by
    rw [hug0, smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  have hexp_neg_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
  have hC_nn : 0 ≤ Real.exp T * εg g :=
    mul_nonneg (Real.exp_pos T).le (mul_nonneg (rpow_nonneg hg.le p) hW)
  rw [dist_comm, dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (Real.exp_pos (-t)).le]
  calc Real.exp (-t) * ‖ug t - ug 0‖
    _ ≤ 1 * ‖ug t - ug 0‖ := mul_le_mul_of_nonneg_right hexp_neg_le (norm_nonneg _)
    _ = ‖ug t - ug 0‖ := one_mul _
    _ ≤ (Real.exp T * εg g) * ‖t - 0‖ := hmvt
    _ ≤ (Real.exp T * εg g) * T := mul_le_mul_of_nonneg_left ht_norm hC_nn
    _ = (Real.exp T * T) * εg g := by ring
    _ < ε := hg_lt

/-- Concrete $2 \times 2$ recurrent weight matrix
$\bm{\omega} = \begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix}$ with zero empirical mean and unit
empirical variance, witnessing the failure of weak-coupling convergence in the supralinear regime
($k = 2$, $\tau = 1$). -/
def ωSupralinearCounter : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1], ![-1, -1]]

/-- Defining formula for `Papers.arxiv_2512_01006.ωSupralinearCounter`. -/
theorem ωSupralinearCounter_def :
    ωSupralinearCounter = Matrix.of ![![(1 : ℝ), 1], ![-1, -1]] :=
  rfl

@[simp, grind =]
theorem ωSupralinearCounter_zero_apply (j : Fin 2) :
    ωSupralinearCounter 0 j = 1 := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem ωSupralinearCounter_one_apply (j : Fin 2) :
    ωSupralinearCounter 1 j = -1 := by
  fin_cases j <;> rfl

/-- Nonzero unrefractory equilibrium state $\bm{y}^* = (1, -1)^T \in \mathbb{R}^2$ for
`Papers.arxiv_2512_01006.ωSupralinearCounter` at supralinear exponent $k = 2$. -/
def ySupralinearCounter : Fin 2 → ℝ :=
  ![(1 : ℝ), -1]

/-- Defining formula for `Papers.arxiv_2512_01006.ySupralinearCounter`. -/
theorem ySupralinearCounter_def :
    ySupralinearCounter = ![(1 : ℝ), -1] :=
  rfl

@[simp, grind =]
theorem ySupralinearCounter_zero : ySupralinearCounter 0 = 1 := rfl

@[simp, grind =]
theorem ySupralinearCounter_one : ySupralinearCounter 1 = -1 := rfl

/-- Explicit two-neuron supralinear ($k = 2$, $\tau = 1$) counterexample to weak-coupling
($g \to 0^+$) convergence toward the unrefractory threshold power-law reservoir:
1. `Papers.arxiv_2512_01006.ωSupralinearCounter` has empirical mean $0$ and empirical variance
   $1$, and `Papers.arxiv_2512_01006.ySupralinearCounter` is nonzero;
2. the constant curve $t \mapsto \bm{y}^*$ is a global solution of the unrefractory reservoir ODE
   $\dot{\bm{y}} = -\bm{y} + \bm{\omega} f_2(\bm{y})$;
3. for every $g > 0$, the refractory network
   $\dot{\bm{z}} = -\bm{z} + g\,\bm{\omega} f_{2,1}(\bm{z})$
   admits a unique global solution on $\mathbb{R}$ starting at $g^{-1} \bm{y}^*$;
4. for any family `z g` of these global refractory solutions ($g > 0$), at every time $t > 0$ the
   rescaled state $g\,\bm{z}_g(t)$ converges to $e^{-t} \bm{y}^* \ne \bm{y}^*$ and hence fails to
   converge to $\bm{y}^*$ as $g \to 0^+$, while for every $0 < g < 2$ the origin $\bm{z} = 0$ is
   the unique equilibrium of
   `Papers.arxiv_2512_01006.refractoryReservoirVecField 2 1 g ωSupralinearCounter`. -/
theorem supralinear_refractory_weak_coupling_counterexample :
    (∑ i : Fin 2, ∑ j : Fin 2, ωSupralinearCounter i j = 0) ∧
    ((1 / 4 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2, (ωSupralinearCounter i j) ^ 2 = 1) ∧
    ySupralinearCounter ≠ 0 ∧
    IsReservoirSol 2 1 ωSupralinearCounter (fun _ ↦ ySupralinearCounter) ∧
    (∀ g > 0, ∃! z : ℝ → Fin 2 → ℝ,
      z 0 = g⁻¹ • ySupralinearCounter ∧ IsRefractoryReservoirSol 2 1 g ωSupralinearCounter z) ∧
    (∀ z : ℝ → ℝ → Fin 2 → ℝ,
      (∀ g > 0, z g 0 = g⁻¹ • ySupralinearCounter ∧
        IsRefractoryReservoirSol 2 1 g ωSupralinearCounter (z g)) →
      ∀ t > 0,
        Tendsto (fun g ↦ g • z g t) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Real.exp (-t) • ySupralinearCounter)) ∧
        ¬ Tendsto (fun g ↦ g • z g t) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ySupralinearCounter)) ∧
    (∀ g, 0 < g → g < 2 → ∀ zEq : Fin 2 → ℝ,
      refractoryReservoirVecField 2 1 g ωSupralinearCounter zEq = 0 ↔ zEq = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
    norm_num
  · intro h0
    have h1 : ySupralinearCounter 0 = 0 := congrFun h0 0
    norm_num at h1
  · rw [isReservoirSol_iff]
    intro t
    have heq : reservoirVecField 2 1 ωSupralinearCounter ySupralinearCounter = 0 := by
      ext i
      rw [reservoirVecField_apply, Pi.zero_apply, Fin.sum_univ_two, ySupralinearCounter_zero,
        ySupralinearCounter_one, thresholdPowerLaw_of_pos zero_lt_one,
        thresholdPowerLaw_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0), one_rpow]
      fin_cases i <;> simp
    rw [heq]
    exact hasDerivAt_const t ySupralinearCounter
  · intro g _
    exact existsUnique_isRefractoryReservoirSol (by norm_num) zero_lt_one g ωSupralinearCounter
      (g⁻¹ • ySupralinearCounter)
  · intro z hz t ht
    have hexp1 : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
    have hz_on : ∀ g > 0,
        IsRefractoryReservoirSolOn 2 1 g ωSupralinearCounter (z g) (Icc 0 t) :=
      fun g hg ↦ (hz g hg).2.isRefractoryReservoirSolOn (Icc 0 t)
    have hz0 : ∀ g > 0, g ^ (1 / ((2 : ℝ) - 1)) • z g 0 = ySupralinearCounter := by
      intro g hg
      rw [hexp1, rpow_one, (hz g hg).1, smul_inv_smul₀ hg.ne']
    have hunif := tendstoUniformlyOn_refractory_zero_supralinear_passive_decay
      (by norm_num : (1 : ℝ) < 2) zero_lt_one ht.le ωSupralinearCounter ySupralinearCounter
      hz_on hz0
    have hpt := hunif.tendsto_at (right_mem_Icc.mpr ht.le)
    have htend : Tendsto (fun g ↦ g • z g t) (𝓝[>] 0)
        (𝓝 (Real.exp (-t) • ySupralinearCounter)) := by
      refine hpt.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with g _
      rw [hexp1, rpow_one]
    refine ⟨htend, fun hbad ↦ ?_⟩
    have heq := tendsto_nhds_unique htend hbad
    have h0 := congrFun heq 0
    simp only [Pi.smul_apply, smul_eq_mul, ySupralinearCounter_zero, mul_one] at h0
    have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    linarith
  · intro g hg0 hg2 zEq
    constructor
    · intro hzero
      let S : ℝ := refractoryTransfer 2 1 (zEq 0) + refractoryTransfer 2 1 (zEq 1)
      have hS_nn : 0 ≤ S :=
        add_nonneg (refractoryTransfer_nonneg zero_le_one 2 _)
          (refractoryTransfer_nonneg zero_le_one 2 _)
      have hz0_eq : zEq 0 = g * S := by
        have h := congrFun hzero 0
        rw [refractoryReservoirVecField_apply, Pi.zero_apply, Fin.sum_univ_two,
          ωSupralinearCounter_zero_apply, ωSupralinearCounter_zero_apply, one_mul, one_mul] at h
        dsimp [S]; linarith
      have hz1_eq : zEq 1 = -(g * S) := by
        have h := congrFun hzero 1
        rw [refractoryReservoirVecField_apply, Pi.zero_apply, Fin.sum_univ_two,
          ωSupralinearCounter_one_apply, ωSupralinearCounter_one_apply] at h
        dsimp [S]; linarith
      have hz1_nonpos : zEq 1 ≤ 0 := by
        rw [hz1_eq]
        have : 0 ≤ g * S := mul_nonneg hg0.le hS_nn
        linarith
      have hf1 : refractoryTransfer 2 1 (zEq 1) = 0 := refractoryTransfer_of_nonpos hz1_nonpos
      have hS_simp : S = refractoryTransfer 2 1 (zEq 0) := by dsimp [S]; rw [hf1, add_zero]
      have hz0_nn : 0 ≤ zEq 0 := by rw [hz0_eq]; positivity
      have hz0_zero : zEq 0 = 0 := by
        rcases hz0_nn.eq_or_lt with h0 | hx_pos
        · exact h0.symm
        · exfalso
          let x : ℝ := zEq 0
          have hx_eq : x = g * (x ^ 2 / (x ^ 2 + 1)) := by
            have hpow : thresholdPowerLaw 2 x = x ^ 2 := by
              rw [thresholdPowerLaw_of_pos hx_pos]; exact rpow_two x
            calc x = g * S := hz0_eq
              _ = g * refractoryTransfer 2 1 x := by rw [hS_simp]
              _ = g * (x ^ 2 / (x ^ 2 + 1)) := by rw [refractoryTransfer_def, hpow, one_mul]
          have hden_pos : 0 < x ^ 2 + 1 := by positivity
          have hpoly : x * (x ^ 2 + 1) = g * x ^ 2 := by
            have h := congrArg (· * (x ^ 2 + 1)) hx_eq
            rwa [mul_div_assoc', div_mul_cancel₀ _ hden_pos.ne'] at h
          have hquad : x ^ 2 - g * x + 1 = 0 := by
            have hmul : x * (x ^ 2 - g * x + 1) = 0 := by linarith
            exact (mul_eq_zero.mp hmul).resolve_left hx_pos.ne'
          have hsq : x ^ 2 - g * x + 1 = (x - g / 2) ^ 2 + (1 - g ^ 2 / 4) := by ring
          have hg_sq : g ^ 2 < 4 := by nlinarith
          nlinarith [sq_nonneg (x - g / 2)]
      have hS_zero : S = 0 := by rw [hS_simp, hz0_zero, refractoryTransfer_of_nonpos le_rfl]
      have hz1_zero : zEq 1 = 0 := by rw [hz1_eq, hS_zero, mul_zero, neg_zero]
      ext i; fin_cases i
      · exact hz0_zero
      · exact hz1_zero
    · rintro rfl
      exact refractoryReservoirVecField_zero 2 1 g ωSupralinearCounter

/-- Direct refutation of unrestricted weak-coupling ($g \to 0^+$) convergence for refractory
threshold power-law reservoirs: without restricting the non-ReLU exponent $k > 0$ to the sublinear
regime $0 < k < 1$, it is false that for every $k > 0$ ($k \ne 1$), $\tau > 0$, recurrent weight
matrix $\bm{\omega}$, global unrefractory solution $\bm{y}$, and family $\bm{z}_g$ of global
refractory solutions with matched rescaled initial condition $g^{1/(k-1)} \bm{z}_g(0) = \bm{y}(0)$,
the rescaled states $g^{1/(k-1)} \bm{z}_g(t)$ converge to $\bm{y}(t)$ as $g \to 0^+$ for all
$t \ge 0$. -/
theorem not_forall_tendsto_rescaledRefractory_zero :
    ¬ (∀ (k τ : ℝ), 0 < k → k ≠ 1 → 0 < τ → ∀ {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
      (y : ℝ → Fin N → ℝ) (z : ℝ → ℝ → Fin N → ℝ),
      IsReservoirSol k 1 ω y →
      (∀ g > 0, IsRefractoryReservoirSol k τ g ω (z g) ∧
        g ^ (1 / (k - 1)) • z g 0 = y 0) →
      ∀ t ≥ 0, Filter.Tendsto (fun g ↦ g ^ (1 / (k - 1)) • z g t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (y t))) := by
  intro hclaim
  obtain ⟨_, _, _, hy_sol, hexists, hcounter, _⟩ :=
    supralinear_refractory_weak_coupling_counterexample
  classical
  let z : ℝ → ℝ → Fin 2 → ℝ := fun g ↦
    if hg : 0 < g then (hexists g hg).exists.choose else 0
  have hz_spec : ∀ g > 0,
      z g 0 = g⁻¹ • ySupralinearCounter ∧
        IsRefractoryReservoirSol 2 1 g ωSupralinearCounter (z g) := fun g hg ↦ by
    have hzeq : z g = (hexists g hg).exists.choose := by simp only [z, hg, ↓reduceDIte]
    rw [hzeq]
    exact (hexists g hg).exists.choose_spec
  have hexp1 : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
  have hlim := hclaim 2 1 (by norm_num) (by norm_num) zero_lt_one ωSupralinearCounter
    (fun _ ↦ ySupralinearCounter) z hy_sol
    (fun g hg ↦ ⟨(hz_spec g hg).2, by
      rw [hexp1, rpow_one, (hz_spec g hg).1, smul_inv_smul₀ hg.ne']⟩)
    1 zero_le_one
  have hlim' : Tendsto (fun g ↦ g • z g 1) (𝓝[>] 0) (𝓝 ySupralinearCounter) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with g _
    rw [hexp1, rpow_one]
  exact (hcounter z hz_spec 1 zero_lt_one).2 hlim'

/-- Strong-coupling convergence in the supralinear regime ($k > 1$, $\tau \ge 0$, $T \ge 0$): if
`y` solves the unrefractory reservoir ODE `Papers.arxiv_2512_01006.IsReservoirSolOn k 1 ω y` on
`Set.Icc 0 T` and `z g` solves
`Papers.arxiv_2512_01006.IsRefractoryReservoirSolOn k τ g ω (z g) (Set.Icc 0 T)` with
`g ^ (1 / (k - 1)) • z g 0 = y 0` for every $g > 0$, then the rescaled trajectories
`t ↦ g ^ (1 / (k - 1)) • z g t` converge uniformly to `y` on `[0, T]` as $g \to +\infty$. -/
theorem tendstoUniformlyOn_refractory_atTop_supralinear {k τ : ℝ} (hk : 1 < k) (hτ : 0 ≤ τ)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    {y : ℝ → Fin N → ℝ} {z : ℝ → ℝ → Fin N → ℝ}
    (hy : IsReservoirSolOn k 1 ω y (Set.Icc 0 T))
    (hz : ∀ g > 0, IsRefractoryReservoirSolOn k τ g ω (z g) (Set.Icc 0 T))
    (hz₀ : ∀ g > 0, g ^ (1 / (k - 1)) • z g 0 = y 0) :
    TendstoUniformlyOn (fun g t ↦ g ^ (1 / (k - 1)) • z g t) y Filter.atTop (Set.Icc 0 T) := by
  obtain ⟨t_max, -, ht_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩
    (continuous_norm.comp_continuousOn hy.continuousOn)
  let R : ℝ := ‖y t_max‖ + 1
  let U : Set (Fin N → ℝ) := closedBall (0 : Fin N → ℝ) R
  have htube : ∀ t ∈ Icc 0 T, ∀ x : Fin N → ℝ, dist x (y t) ≤ 1 → x ∈ U := fun t ht x hdist ↦ by
    rw [dist_eq_norm] at hdist
    have hyt : ‖y t‖ ≤ ‖y t_max‖ := ht_max ht
    have htri : ‖x‖ ≤ ‖x - y t‖ + ‖y t‖ := norm_le_norm_sub_add x (y t)
    rw [mem_closedBall_zero_iff]; dsimp [R]; linarith
  obtain ⟨Kf, hKf⟩ := exists_lipschitzOnWith_thresholdPowerLaw_closedBall hk.le R
  obtain ⟨Kvec, hlip_U⟩ := lipschitzOnWith_vecField_of_lipschitzOnWith hKf 1 ω (U := U)
    (fun x hx j ↦ mem_closedBall_zero_iff.mpr
      ((norm_le_pi_norm x j).trans (mem_closedBall_zero_iff.mp hx)))
  have hlip_res : LipschitzOnWith Kvec (reservoirVecField k 1 ω) U := by
    have hfeq : (fun x ↦ -x + (1 : ℝ) • (ω *ᵥ fun j ↦ thresholdPowerLaw k (x j))) =
        reservoirVecField k 1 ω :=
      funext fun x ↦ by rw [reservoirVecField_def, firingRateVec_def]
    rwa [hfeq] at hlip_U
  let C : ℝ := (∑ i : Fin N, ∑ j : Fin N, |ω i j|) * (thresholdPowerLaw k R) ^ 2
  let q : ℝ := k / (k - 1)
  have hq : 0 < q := div_pos (zero_lt_one.trans hk) (sub_pos.mpr hk)
  let η : ℝ → ℝ := fun g ↦ (τ * g ^ (-q)) * C
  have hη0 : Tendsto η atTop (𝓝 0) := by
    simpa only [η, mul_zero, zero_mul] using
      ((tendsto_rpow_neg_atTop hq).const_mul τ).mul_const C
  have hη_lim := tendsto_gronwallBound_of_tendsto_zero Kvec T hη0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hη_lim.eventually (gt_mem_nhds (lt_min zero_lt_one hε))] with g hg hg_lt t ht
  have hyg_sol : IsIntegralCurveOn (fun s ↦ g ^ (1 / (k - 1)) • z g s)
      (fun _ ↦ rescaledRefractoryVecField k τ g ω) (Icc 0 T) :=
    (isRefractoryReservoirSolOn_iff_rescaled hg hk.ne' τ ω (z g) (Icc 0 T)).mp (hz g hg)
  have hη_nn : 0 ≤ η g :=
    mul_nonneg (mul_nonneg hτ (rpow_nonneg hg.le (-q))) (by dsimp [C]; positivity)
  have herr_U : ∀ x ∈ U,
      dist (rescaledRefractoryVecField k τ g ω x) (reservoirVecField k 1 ω x) ≤ η g := by
    intro x hx
    rw [dist_eq_norm, rescaledRefractoryVecField_eq_refractory hg hk.ne']
    exact norm_refractory_sub_reservoirVecField_le_of_closedBall (zero_le_one.trans hk.le)
      (mul_nonneg hτ (rpow_nonneg hg.le (-q))) ω hx
  have hd := dist_le_gronwallBound_of_tube zero_lt_one hη_nn htube hlip_res hy.continuousOn
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (isReservoirSolOn_iff.mp hy s
      (Ico_subset_Icc_self hs)))
    hyg_sol.continuousOn
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (hyg_sol s (Ico_subset_Icc_self hs)))
    (hz₀ g hg) herr_U (hg_lt.trans_le (min_le_left _ _)) t ht
  rw [dist_comm]
  exact hd.trans_lt (hg_lt.trans_le (min_le_right _ _))

end Papers.arxiv_2512_01006
