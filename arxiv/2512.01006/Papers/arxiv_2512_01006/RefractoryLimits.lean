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
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Sublinear Weak-Coupling Limit for Refractory Threshold Power-Law Reservoirs

This module establishes the weak-coupling ($g_\tau \to 0^+$) asymptotic limit for threshold
power-law recurrent neural networks with absolute refractory period $\tau$ in the sublinear regime
$0 < k < 1$, building on `Papers.arxiv_2512_01006.RefractoryPeriod` and adapting Wilten Nicola,
*The Coupling Strength Is a Scale Parameter in Threshold Power-Law Reservoirs and Does Not
Influence Training Accuracy* (`arXiv:2512.01006v1`). For the complementary supralinear regime
($k > 1$: passive decay as $g_\tau \to 0^+$, the explicit two-neuron counterexample, and
strong-coupling convergence as $g_\tau \to +\infty$), see
`Papers.arxiv_2512_01006.SupralinearRefractory`.

Under the coupling rescaling $\bm{y} = g_\tau^{1/(k-1)} \bm{z}$ ($g_\tau > 0$, $0 < k < 1$), the
effective saturation coefficient $\tau g_\tau^{-k/(k-1)}$ vanishes as $g_\tau \to 0^+$, yielding
compact uniform convergence of the vector field, equilibrium convergence, Arzelà–Ascoli
subsequential trajectory convergence, and full-family uniform convergence on strictly
positive-orthant trajectories to the unrefractory reservoir $\dot{\bm{y}} = -\bm{y} + \bm{\omega}
f(\bm{y})$.

## Main declarations

- **Sublinear weak-coupling convergence ($0 < k < 1$, $\tau \ge 0$, $g_\tau \to 0^+$)**:
  - `Papers.arxiv_2512_01006.tendstoUniformlyOn_rescaledRefractoryVecField_zero`: uniform
    convergence of the rescaled refractory vector field to
    `Papers.arxiv_2512_01006.reservoirVecField k 1 ω` on compact subsets of $\mathbb{R}^N$.
  - `Papers.arxiv_2512_01006.isReservoirEquilibrium_of_tendsto_refractory_zero`: rescaled limits
    of refractory equilibria are unrefractory equilibria.
  - `Papers.arxiv_2512_01006.isReservoirSolOn_of_tendstoUniformlyOn_refractory_zero`: any uniform
    limit on `[0, T]` of rescaled refractory trajectories solves
    `Papers.arxiv_2512_01006.IsReservoirSolOn k 1 ω`.
  - `Papers.arxiv_2512_01006.exists_subseq_tendstoUniformlyOn_refractory_zero`: Arzelà–Ascoli
    subsequential uniform convergence of rescaled refractory trajectories on `[0, T]` to an
    unrefractory solution.
  - `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_zero_of_pos_orthant`: full-family
    uniform convergence on `[0, T]` as $g_\tau \to 0^+$ around any strictly positive-orthant
    unrefractory trajectory.

## Source correspondence

- Rescaled weak-coupling limit (`openwork.tex`, lines 139–143, 174; Figure 2B–D, lines 231–232):
  `Papers.arxiv_2512_01006.tendstoUniformlyOn_rescaledRefractoryVecField_zero`,
  `Papers.arxiv_2512_01006.isReservoirEquilibrium_of_tendsto_refractory_zero`,
  `Papers.arxiv_2512_01006.isReservoirSolOn_of_tendstoUniformlyOn_refractory_zero`,
  `Papers.arxiv_2512_01006.exists_subseq_tendstoUniformlyOn_refractory_zero`, and
  `Papers.arxiv_2512_01006.tendstoUniformlyOn_refractory_zero_of_pos_orthant` (see also
  `Papers.arxiv_2512_01006.SupralinearRefractory` for the supralinear regime $k > 1$).

## Formalization Notes

In `openwork.tex` (lines 139–143 and 174 of `arXiv:2512.01006v1`), the weak-coupling convergence of
the refractory network $\dot{\bm{z}} = -\bm{z} + g_\tau \bm{\omega} f_\tau(\bm{z})$ under the
rescaling $\bm{y} = g_\tau^{1/(k-1)} \bm{z}$ as $g_\tau \to 0^+$ to solutions of the unrefractory
network $\dot{\bm{y}} = -\bm{y} + \bm{\omega} f(\bm{y})$ is stated without restricting the non-ReLU
exponent $k > 0$ to the sublinear range $0 < k < 1$ (the numerical simulations in Figure 2 use
$k = 1/2$). In the exact rescaled coordinate system
$$\dot{y}_i = -y_i + \sum_{j=1}^N \omega_{ij}
  \frac{f_k(y_j)}{\tau g_\tau^{-k/(k-1)} f_k(y_j) + 1},$$
the effective saturation coefficient $\tau g_\tau^{-k/(k-1)}$ vanishes as $g_\tau \to 0^+$ when
$0 < k < 1$ (since $-k / (k - 1) > 0$). For the supralinear regime $k > 1$, see
`Papers.arxiv_2512_01006.SupralinearRefractory`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric ODE Real Set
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

private lemma rescaledRefractoryVecField_smul_of_pos {k g : ℝ} (hg : 0 < g) (hk : k ≠ 1)
    (τ : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    rescaledRefractoryVecField k τ g ω (g ^ (1 / (k - 1)) • z) =
      g ^ (1 / (k - 1)) • refractoryReservoirVecField k τ g ω z := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hinv : g ^ (-(1 / (k - 1))) • (g ^ (1 / (k - 1)) • z) = z := by
    rw [smul_smul, ← rpow_add hg, neg_add_cancel, rpow_zero, one_smul]
  have hexp : g ^ (1 / (k - 1)) * g = g ^ (k / (k - 1)) := by
    calc g ^ (1 / (k - 1)) * g = g ^ (1 / (k - 1)) * g ^ (1 : ℝ) := by rw [rpow_one]
      _ = g ^ (1 / (k - 1) + 1) := (rpow_add hg _ _).symm
      _ = g ^ (k / (k - 1)) := by congr 1; field_simp; ring
  rw [rescaledRefractoryVecField_def, refractoryReservoirVecField_def, hinv, smul_add, smul_neg,
    smul_smul, hexp]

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

private lemma norm_refractoryReservoirVecField_le {k τ : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1)
    (hτ : 0 ≤ τ) (g : ℝ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) (z : Fin N → ℝ) :
    ‖refractoryReservoirVecField k τ g ω z‖ ≤
      (1 + |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j|) * ‖z‖ +
        |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j| := by
  let W : ℝ := |g| * ∑ i : Fin N, ∑ j : Fin N, |ω i j|
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hrhs : 0 ≤ (1 + W) * ‖z‖ + W := by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, refractoryReservoirVecField_apply]
  have hzi : |z i| ≤ ‖z‖ := abs_apply_le_norm z i
  have hsum : |∑ j : Fin N, ω i j * refractoryTransfer k τ (z j)| ≤
      (∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * (1 + ‖z‖) :=
    abs_sum_mul_le_matrix_sum ω i (by positivity) fun j ↦ by
      rw [abs_of_nonneg (refractoryTransfer_nonneg hτ k (z j))]
      have hzj : |z j| ≤ ‖z‖ := abs_apply_le_norm z j
      exact ((refractoryTransfer_le_thresholdPowerLaw hτ k (z j)).trans
        (thresholdPowerLaw_le_one_add_abs hk₀ hk₁ (z j))).trans (by linarith)
  calc |-z i + g * ∑ j : Fin N, ω i j * refractoryTransfer k τ (z j)|
    _ ≤ |-z i| + |g * ∑ j : Fin N, ω i j * refractoryTransfer k τ (z j)| := abs_add_le _ _
    _ = |z i| + |g| * |∑ j : Fin N, ω i j * refractoryTransfer k τ (z j)| := by
      rw [abs_neg, abs_mul]
    _ ≤ ‖z‖ + |g| * ((∑ i' : Fin N, ∑ j : Fin N, |ω i' j|) * (1 + ‖z‖)) := by gcongr
    _ = (1 + W) * ‖z‖ + W := by dsimp [W]; ring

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

private lemma tendstoUniformlyOn_comp_tendsto {α β ι ι' : Type*} [PseudoMetricSpace β]
    {F : ι → α → β} {f : α → β} {l : Filter ι} {l' : Filter ι'} {s : Set α}
    (h : TendstoUniformlyOn F f l s) {g : ι' → ι} (hg : Tendsto g l' l) :
    TendstoUniformlyOn (fun n x ↦ F (g n) x) f l' s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  exact fun ε hε ↦ hg.eventually (h ε hε)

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

/-! ## Sublinear Weak-Coupling Convergence (`0 < k < 1`, `g → 0⁺`) -/

/-- In the sublinear regime $0 < k < 1$ with $\tau \ge 0$,
`Papers.arxiv_2512_01006.rescaledRefractoryVecField k τ g ω` converges uniformly on every compact
subset $K \subset \mathbb{R}^N$ to the unrefractory vector field
`Papers.arxiv_2512_01006.reservoirVecField k 1 ω` as $g \to 0^+$. -/
theorem tendstoUniformlyOn_rescaledRefractoryVecField_zero {k τ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hτ : 0 ≤ τ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) {K : Set (Fin N → ℝ)}
    (hK : IsCompact K) :
    TendstoUniformlyOn (fun g y ↦ rescaledRefractoryVecField k τ g ω y)
      (reservoirVecField k 1 ω) (nhdsWithin 0 (Set.Ioi 0)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : Fin N → ℝ)
  let R : ℝ := max R₀ 0
  have hKR : K ⊆ closedBall (0 : Fin N → ℝ) R :=
    hKR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let C : ℝ := (∑ i : Fin N, ∑ j : Fin N, |ω i j|) * (thresholdPowerLaw k R) ^ 2
  let p : ℝ := -(k / (k - 1))
  have hp : 0 < p := neg_pos.mpr (div_neg_of_pos_of_neg hk₀ (sub_neg.mpr hk₁))
  have hgp : Tendsto (fun g : ℝ ↦ (τ * g ^ p) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((tendsto_rpow_nhdsGT_zero hp).const_mul τ).mul_const C
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, hgp.eventually (gt_mem_nhds hε)] with g hg hg_lt y hy
  rw [dist_comm, dist_eq_norm, rescaledRefractoryVecField_eq_refractory hg hk₁.ne]
  have hτ' : 0 ≤ τ * g ^ p := mul_nonneg hτ (rpow_nonneg hg.le p)
  exact (norm_refractory_sub_reservoirVecField_le_of_closedBall hk₀.le hτ' ω (hKR hy)).trans_lt
    hg_lt

/-- Equilibrium convergence in the sublinear weak-coupling limit ($0 < k < 1$, $\tau \ge 0$): if
`zseq n` is an equilibrium of `Papers.arxiv_2512_01006.refractoryReservoirVecField k τ (gseq n) ω`
with `0 < gseq n`, `gseq n → 0`, and `(gseq n) ^ (1 / (k - 1)) • zseq n → yStar`, then `yStar` is an
equilibrium of `Papers.arxiv_2512_01006.reservoirVecField k 1 ω`. -/
theorem isReservoirEquilibrium_of_tendsto_refractory_zero {k τ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hτ : 0 ≤ τ) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ) {gseq : ℕ → ℝ}
    {zseq : ℕ → Fin N → ℝ} {yStar : Fin N → ℝ} (hg_pos : ∀ n, 0 < gseq n)
    (hg_lim : Tendsto gseq atTop (nhds 0))
    (heq : ∀ n, refractoryReservoirVecField k τ (gseq n) ω (zseq n) = 0)
    (hy_lim : Tendsto (fun n ↦ (gseq n) ^ (1 / (k - 1)) • zseq n) atTop (nhds yStar)) :
    reservoirVecField k 1 ω yStar = 0 := by
  let yseq : ℕ → Fin N → ℝ := fun n ↦ (gseq n) ^ (1 / (k - 1)) • zseq n
  have hg_nhds : Tendsto gseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg_lim, Eventually.of_forall hg_pos⟩
  have hunif := tendstoUniformlyOn_comp_tendsto
    (tendstoUniformlyOn_rescaledRefractoryVecField_zero hk₀ hk₁ hτ ω
      (isCompact_closedBall yStar 1)) hg_nhds
  have hy_mem : ∀ᶠ n in atTop, yseq n ∈ closedBall yStar 1 :=
    hy_lim.eventually (closedBall_mem_nhds yStar zero_lt_one)
  have hres_zero : ∀ n, rescaledRefractoryVecField k τ (gseq n) ω (yseq n) = 0 := fun n ↦ by
    rw [rescaledRefractoryVecField_smul_of_pos (hg_pos n) hk₁.ne, heq n, smul_zero]
  have hdiff_zero : Tendsto (fun n ↦ reservoirVecField k 1 ω (yseq n) -
      rescaledRefractoryVecField k τ (gseq n) ω (yseq n)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    intro ε hε
    filter_upwards [hunif ε hε, hy_mem] with n hn hyn
    simpa [dist_eq_norm] using hn (yseq n) hyn
  have hv_lim : Tendsto (fun n ↦ reservoirVecField k 1 ω (yseq n)) atTop
      (𝓝 (reservoirVecField k 1 ω yStar)) :=
    ((continuous_reservoirVecField hk₀ 1 ω).tendsto yStar).comp hy_lim
  have hzero_lim : Tendsto (fun n ↦ reservoirVecField k 1 ω (yseq n)) atTop (𝓝 0) := by
    simpa [hres_zero] using hdiff_zero
  exact tendsto_nhds_unique hv_lim hzero_lim

/-- Uniform-limit trajectory theorem in the sublinear weak-coupling limit ($0 < k < 1$,
$\tau \ge 0$, $T \ge 0$): if `zseq n` solves `Papers.arxiv_2512_01006.IsRefractoryReservoirSolOn`
for couplings `0 < gseq n` with `gseq n → 0` and the rescaled trajectories
`t ↦ (gseq n) ^ (1 / (k - 1)) • zseq n t` converge uniformly on `[0, T]` to `y`, then `y` solves
the unrefractory reservoir ODE `Papers.arxiv_2512_01006.IsReservoirSolOn k 1 ω y (Set.Icc 0 T)`.
-/
theorem isReservoirSolOn_of_tendstoUniformlyOn_refractory_zero {k τ : ℝ} (hk₀ : 0 < k)
    (hk₁ : k < 1) (hτ : 0 ≤ τ) {T : ℝ} (hT : 0 ≤ T) {N : ℕ}
    (ω : Matrix (Fin N) (Fin N) ℝ) {gseq : ℕ → ℝ} {zseq : ℕ → ℝ → Fin N → ℝ}
    {y : ℝ → Fin N → ℝ} (hg_pos : ∀ n, 0 < gseq n)
    (hg_lim : Tendsto gseq atTop (nhds 0))
    (hsol : ∀ n, IsRefractoryReservoirSolOn k τ (gseq n) ω (zseq n) (Set.Icc 0 T))
    (hunif : TendstoUniformlyOn (fun n t ↦ (gseq n) ^ (1 / (k - 1)) • zseq n t)
      y atTop (Set.Icc 0 T)) :
    IsReservoirSolOn k 1 ω y (Set.Icc 0 T) := by
  let yseq : ℕ → ℝ → Fin N → ℝ := fun n t ↦ (gseq n) ^ (1 / (k - 1)) • zseq n t
  have hyseq_sol : ∀ n, IsIntegralCurveOn (yseq n)
      (fun _ ↦ rescaledRefractoryVecField k τ (gseq n) ω) (Icc 0 T) :=
    fun n ↦ (isRefractoryReservoirSolOn_iff_rescaled (hg_pos n) hk₁.ne τ ω (zseq n)
      (Icc 0 T)).mp (hsol n)
  have hyseq_cont : ∀ n, ContinuousOn (yseq n) (Icc 0 T) := fun n ↦ (hyseq_sol n).continuousOn
  have hy_cont : ContinuousOn y (Icc 0 T) := hunif.continuousOn (Frequently.of_forall hyseq_cont)
  obtain ⟨R₀, hyR₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hy_cont).isBounded.subset_closedBall (0 : Fin N → ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hy_norm_le : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ max R₀ 0 := fun t ht ↦
    (mem_closedBall_zero_iff.mp (hyR₀ (mem_image_of_mem y ht))).trans (le_max_left _ _)
  have hy_mem : ∀ t ∈ Icc 0 T, y t ∈ closedBall (0 : Fin N → ℝ) R := fun t ht ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 := hy_norm_le t ht
    dsimp [R]; linarith
  have hyseq_mem : ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, yseq n t ∈ closedBall (0 : Fin N → ℝ) R := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) 1 zero_lt_one] with n hn t ht
    have h1 := hy_norm_le t ht
    have h2 : dist (y t) (yseq n t) < 1 := hn t ht
    rw [dist_comm, dist_eq_norm] at h2
    rw [mem_closedBall_zero_iff]
    have htri : ‖yseq n t‖ ≤ ‖yseq n t - y t‖ + ‖y t‖ := norm_le_norm_sub_add (yseq n t) (y t)
    dsimp [R]; linarith
  let Kset : Set (Fin N → ℝ) := closedBall 0 R
  have hKset : IsCompact Kset := isCompact_closedBall 0 R
  have hg_nhds : Tendsto gseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hg_lim, Eventually.of_forall hg_pos⟩
  have hv_unif_K := tendstoUniformlyOn_comp_tendsto
    (tendstoUniformlyOn_rescaledRefractoryVecField_zero hk₀ hk₁ hτ ω hKset) hg_nhds
  have hv_uc := hKset.uniformContinuousOn_of_continuous
    (continuous_reservoirVecField hk₀ 1 ω).continuousOn
  have hv_unif_Icc : TendstoUniformlyOn
      (fun n s ↦ rescaledRefractoryVecField k τ (gseq n) ω (yseq n s))
      (fun s ↦ reservoirVecField k 1 ω (y s)) atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp hv_uc (ε / 2) (half_pos hε)
    filter_upwards [hyseq_mem, (Metric.tendstoUniformlyOn_iff.mp hunif) δ hδ,
      (Metric.tendstoUniformlyOn_iff.mp hv_unif_K) (ε / 2) (half_pos hε)] with n hmem hdist hv s hs
    have hd1 := huc_δ (y s) (hy_mem s hs) (yseq n s) (hmem s hs) (hdist s hs)
    have hd2 := hv (yseq n s) (hmem s hs)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hd1 hd2).trans_eq (add_halves ε))
  have ht0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hres_cont : ∀ n, Continuous (rescaledRefractoryVecField k τ (gseq n) ω) := fun n ↦ by
    have hτ' : 0 ≤ τ * (gseq n) ^ (-(k / (k - 1))) :=
      mul_nonneg hτ (rpow_nonneg (hg_pos n).le _)
    rw [funext (rescaledRefractoryVecField_eq_refractory (hg_pos n) hk₁.ne τ ω)]
    exact continuous_refractoryReservoirVecField hk₀ hτ' 1 ω
  have hy_picard : ∀ t ∈ Icc 0 T,
      y t = picard (fun _ ↦ reservoirVecField k 1 ω) 0 (y 0) y t := by
    intro t ht
    have huIcc_sub : uIcc 0 t ⊆ Icc 0 T := uIcc_subset_Icc ht0_mem ht
    have hyn_pic : ∀ n, picard (fun _ ↦ rescaledRefractoryVecField k τ (gseq n) ω)
        0 (yseq n 0) (yseq n) t = yseq n t := fun n ↦
      picard_eq_of_hasDerivAt (u := univ)
        ((hres_cont n).comp continuous_snd).continuousOn
        (fun s hs ↦ ((hyseq_sol n).mono huIcc_sub) s hs) (mapsTo_univ _ _)
    have hint_lim : Tendsto
        (fun n ↦ ∫ s in (0 : ℝ)..t, rescaledRefractoryVecField k τ (gseq n) ω (yseq n s))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, reservoirVecField k 1 ω (y s))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
      intro ε hε
      let ε' : ℝ := ε / (T + 1)
      have hε' : 0 < ε' := div_pos hε (by linarith)
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hv_unif_Icc) ε' hε'] with n hn
      have hint_n : IntervalIntegrable
          (fun s ↦ rescaledRefractoryVecField k τ (gseq n) ω (yseq n s)) volume 0 t :=
        ((hres_cont n).comp_continuousOn ((hyseq_cont n).mono huIcc_sub)).intervalIntegrable
      have hint_y : IntervalIntegrable (fun s ↦ reservoirVecField k 1 ω (y s)) volume 0 t :=
        ((continuous_reservoirVecField hk₀ 1 ω).comp_continuousOn
          (hy_cont.mono huIcc_sub)).intervalIntegrable
      rw [dist_zero_right, norm_norm, ← intervalIntegral.integral_sub hint_n hint_y]
      have hle : ‖∫ s in (0 : ℝ)..t, (rescaledRefractoryVecField k τ (gseq n) ω (yseq n s) -
          reservoirVecField k 1 ω (y s))‖ ≤ ε' * |t - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_Icc : s ∈ Icc 0 T := huIcc_sub (uIoc_subset_uIcc hs)
        have hns := (hn s hs_Icc).le
        rwa [dist_comm, dist_eq_norm] at hns
      have habs : |t - 0| ≤ T := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
      calc ‖∫ s in (0 : ℝ)..t, (rescaledRefractoryVecField k τ (gseq n) ω (yseq n s) -
            reservoirVecField k 1 ω (y s))‖
        _ ≤ ε' * |t - 0| := hle
        _ ≤ ε' * T := mul_le_mul_of_nonneg_left habs hε'.le
        _ < ε' * (T + 1) := by gcongr; linarith
        _ = ε := div_mul_cancel₀ ε (by linarith)
    have hpic_lim : Tendsto
        (fun n ↦ picard (fun _ ↦ rescaledRefractoryVecField k τ (gseq n) ω) 0 (yseq n 0)
          (yseq n) t)
        atTop (𝓝 (picard (fun _ ↦ reservoirVecField k 1 ω) 0 (y 0) y t)) :=
      (hunif.tendsto_at ht0_mem).add hint_lim
    exact tendsto_nhds_unique (hunif.tendsto_at ht) (hpic_lim.congr hyn_pic)
  rw [isReservoirSolOn_iff]
  intro t ht
  exact (hasDerivWithinAt_picard_Icc (f := fun _ ↦ reservoirVecField k 1 ω) (u := univ) ht0_mem
    ((continuous_reservoirVecField hk₀ 1 ω).comp continuous_snd).continuousOn hy_cont
    (fun _ _ ↦ mem_univ _) (y 0) ht).congr hy_picard (hy_picard t ht)

/-- Arzelà–Ascoli subsequential uniform convergence in the sublinear weak-coupling limit
($0 < k < 1$, $\tau \ge 0$, $T \ge 0$): for any sequence of positive couplings `gseq n → 0` and
refractory reservoir trajectories `zseq n` on `[0, T]` whose rescaled initial states
`(gseq n) ^ (1 / (k - 1)) • zseq n 0` converge to `y₀`, there exist a strictly increasing
subsequence `φ : ℕ → ℕ` and an unrefractory solution `y` on `[0, T]` with `y 0 = y₀` such that
`t ↦ (gseq (φ n)) ^ (1 / (k - 1)) • zseq (φ n) t` converges uniformly to `y` on `[0, T]`. -/
theorem exists_subseq_tendstoUniformlyOn_refractory_zero {k τ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hτ : 0 ≤ τ) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    {gseq : ℕ → ℝ} {zseq : ℕ → ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hg_pos : ∀ n, 0 < gseq n) (hg_lim : Tendsto gseq atTop (nhds 0))
    (hsol : ∀ n, IsRefractoryReservoirSolOn k τ (gseq n) ω (zseq n) (Set.Icc 0 T))
    (hy₀ : Tendsto (fun n ↦ (gseq n) ^ (1 / (k - 1)) • zseq n 0) atTop (nhds y₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℝ → Fin N → ℝ,
      y 0 = y₀ ∧ IsReservoirSolOn k 1 ω y (Set.Icc 0 T) ∧
        TendstoUniformlyOn (fun n t ↦ (gseq (φ n)) ^ (1 / (k - 1)) • zseq (φ n) t)
          y atTop (Set.Icc 0 T) := by
  let yseq : ℕ → ℝ → Fin N → ℝ := fun n t ↦ (gseq n) ^ (1 / (k - 1)) • zseq n t
  obtain ⟨M₀', hM₀'⟩ :=
    (Metric.isBounded_range_of_tendsto _ hy₀).subset_closedBall (0 : Fin N → ℝ)
  let M₀ : ℝ := max M₀' 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right _ _
  have hy0_le : ∀ n, ‖yseq n 0‖ ≤ M₀ := fun n ↦
    (mem_closedBall_zero_iff.mp (hM₀' (mem_range_self n))).trans (le_max_left _ _)
  let W : ℝ := ∑ i : Fin N, ∑ j : Fin N, |ω i j|
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let K : ℝ := 1 + W
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let R : ℝ := gronwallBound M₀ K W T
  have hgb_mono : Monotone (gronwallBound M₀ K W) := gronwallBound_mono hM₀_nonneg hW hK
  have hyseq_sol : ∀ n, IsIntegralCurveOn (yseq n)
      (fun _ ↦ rescaledRefractoryVecField k τ (gseq n) ω) (Icc 0 T) :=
    fun n ↦ (isRefractoryReservoirSolOn_iff_rescaled (hg_pos n) hk₁.ne τ ω (zseq n)
      (Icc 0 T)).mp (hsol n)
  have hvec_le : ∀ n x, ‖rescaledRefractoryVecField k τ (gseq n) ω x‖ ≤ K * ‖x‖ + W := by
    intro n x
    have hτ' : 0 ≤ τ * (gseq n) ^ (-(k / (k - 1))) :=
      mul_nonneg hτ (rpow_nonneg (hg_pos n).le _)
    rw [rescaledRefractoryVecField_eq_refractory (hg_pos n) hk₁.ne]
    simpa [K, W] using norm_refractoryReservoirVecField_le hk₀.le hk₁.le hτ' 1 ω x
  have hyseq_bound : ∀ n, ∀ t ∈ Icc 0 T, ‖yseq n t‖ ≤ R := by
    intro n t ht
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (hyseq_sol n).continuousOn
      (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (hyseq_sol n s (Ico_subset_Icc_self hs)))
      (hy0_le n) (fun s _ ↦ hvec_le n (yseq n s)) t ht
    rw [sub_zero] at hgr
    exact hgr.trans (hgb_mono ht.2)
  let L : ℝ := K * R + W
  have hL : 0 ≤ L := by
    have hR_nn : 0 ≤ R := hM₀_nonneg.trans (by simpa [gronwallBound_x0] using hgb_mono hT)
    dsimp [L]; positivity
  let Lnn : NNReal := ⟨L, hL⟩
  have hyseq_lip : ∀ n, LipschitzOnWith Lnn (yseq n) (Icc 0 T) := fun n ↦
    Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc 0 T)
      (fun t ht ↦ hyseq_sol n t ht) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hvec_le n (yseq n t)).trans
          (add_le_add (mul_le_mul_of_nonneg_left (hyseq_bound n t ht) hK) le_rfl)
  let G : ℕ → C(Icc (0 : ℝ) T, Fin N → ℝ) :=
    fun n ↦ ⟨(Icc 0 T).domRestrict (yseq n), (hyseq_sol n).continuousOn.domRestrict⟩
  have hG_lip : ∀ n, LipschitzWith Lnn (G n) :=
    fun n ↦ lipschitzOnWith_iff_restrict.mp (hyseq_lip n)
  have hG_equi : Equicontinuous fun n ↦ ⇑(G n) :=
    (LipschitzWith.uniformEquicontinuous (fun n ↦ ⇑(G n)) Lnn hG_lip).equicontinuous
  have hG_ball : ∀ t : Icc (0 : ℝ) T,
      ∃ Q : Set (Fin N → ℝ), IsCompact Q ∧ ∀ n, G n t ∈ Q :=
    fun t ↦ ⟨closedBall 0 R, isCompact_closedBall 0 R,
      fun n ↦ mem_closedBall_zero_iff.mpr (hyseq_bound n t.1 t.2)⟩
  obtain ⟨g, -, φ, hφ, hg_lim_C⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG_equi hG_ball).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hunif_sub := ContinuousMap.tendsto_iff_tendstoUniformly.mp hg_lim_C
  let y : ℝ → Fin N → ℝ := fun t ↦ g (projIcc 0 T hT t)
  have hunif_Icc : TendstoUniformlyOn (fun n t ↦ yseq (φ n) t) y atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    rw [Metric.tendstoUniformly_iff] at hunif_sub
    intro ε hε
    filter_upwards [hunif_sub ε hε] with n hn t ht
    have hnt : dist (g ⟨t, ht⟩) (yseq (φ n) t) < ε := hn ⟨t, ht⟩
    simpa only [y, projIcc_of_mem hT ht] using hnt
  have hy0_eq : y 0 = y₀ :=
    tendsto_nhds_unique (hunif_Icc.tendsto_at ⟨le_rfl, hT⟩) (hy₀.comp hφ.tendsto_atTop)
  have hy_sol : IsReservoirSolOn k 1 ω y (Icc 0 T) :=
    isReservoirSolOn_of_tendstoUniformlyOn_refractory_zero hk₀ hk₁ hτ hT ω
      (fun n ↦ hg_pos (φ n)) (hg_lim.comp hφ.tendsto_atTop) (fun n ↦ hsol (φ n)) hunif_Icc
  exact ⟨φ, hφ, y, hy0_eq, hy_sol, hunif_Icc⟩

/-- Full-family weak-coupling convergence on strictly positive-orthant solutions in the sublinear
regime ($0 < k < 1$, $\tau \ge 0$, $T \ge 0$): if `y` solves
`Papers.arxiv_2512_01006.IsReservoirSolOn k 1 ω y` on `[0, T]` with `0 < y t j` for all
`t ∈ [0, T]` and `j : Fin N`, and `z g` solves
`Papers.arxiv_2512_01006.IsRefractoryReservoirSolOn k τ g ω (z g) (Set.Icc 0 T)` with
`g ^ (1 / (k - 1)) • z g 0 = y 0` for every `g > 0`, then `t ↦ g ^ (1 / (k - 1)) • z g t`
converges uniformly to `y` on `[0, T]` as $g \to 0^+$. -/
theorem tendstoUniformlyOn_refractory_zero_of_pos_orthant {k τ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hτ : 0 ≤ τ) {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (ω : Matrix (Fin N) (Fin N) ℝ)
    {y : ℝ → Fin N → ℝ} {z : ℝ → ℝ → Fin N → ℝ}
    (hy : IsReservoirSolOn k 1 ω y (Set.Icc 0 T))
    (hy_pos : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin N, 0 < y t j)
    (hz : ∀ g > 0, IsRefractoryReservoirSolOn k τ g ω (z g) (Set.Icc 0 T))
    (hz₀ : ∀ g > 0, g ^ (1 / (k - 1)) • z g 0 = y 0) :
    TendstoUniformlyOn (fun g t ↦ g ^ (1 / (k - 1)) • z g t) y
      (nhdsWithin 0 (Set.Ioi 0)) (Set.Icc 0 T) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Eventually.of_forall fun g t _ ↦ ?_
    rw [Subsingleton.elim (y t) (g ^ (1 / (k - 1)) • z g t), dist_self]
    exact hε
  have hIcc_ne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN_pos⟩⟩
  choose tj htj_mem htj_min using fun j : Fin N ↦
    isCompact_Icc.exists_isMinOn hIcc_ne ((continuous_apply j).comp_continuousOn hy.continuousOn)
  let m : ℝ := Finset.univ.inf' huniv_ne (fun j ↦ y (tj j) j)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ hy_pos (tj j) (htj_mem j) j
  have hy_ge_m : ∀ t ∈ Icc 0 T, ∀ j : Fin N, m ≤ y t j := fun t ht j ↦
    (Finset.inf'_le (fun i ↦ y (tj i) i) (Finset.mem_univ j)).trans (htj_min j ht)
  obtain ⟨R₀, hyR₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hy.continuousOn).isBounded.subset_closedBall
      (0 : Fin N → ℝ)
  let M : ℝ := max R₀ m
  have hy_le_M : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ M := fun t ht ↦
    (mem_closedBall_zero_iff.mp (hyR₀ (mem_image_of_mem y ht))).trans (le_max_left _ _)
  let δ₀ : ℝ := m / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hm_pos
  let b : ℝ := M + δ₀
  let U : Set (Fin N → ℝ) := {x | ∀ j : Fin N, x j ∈ Icc δ₀ b}
  have htube : ∀ t ∈ Icc 0 T, ∀ x : Fin N → ℝ, dist x (y t) ≤ δ₀ → x ∈ U := by
    intro t ht x hdist j
    rw [dist_eq_norm] at hdist
    have hxj_diff : |x j - y t j| ≤ δ₀ := (abs_apply_le_norm (x - y t) j).trans hdist
    have hytj_ge : m ≤ y t j := hy_ge_m t ht j
    have hytj_le : y t j ≤ M :=
      (le_abs_self _).trans ((abs_apply_le_norm (y t) j).trans (hy_le_M t ht))
    rw [abs_sub_le_iff] at hxj_diff
    exact ⟨by dsimp [δ₀] at *; linarith, by dsimp [b]; linarith⟩
  have hU_ball : U ⊆ closedBall (0 : Fin N → ℝ) b := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    have hb_nonneg : 0 ≤ b := by dsimp [b, M]; linarith [le_max_right R₀ m]
    refine (pi_norm_le_iff_of_nonneg hb_nonneg).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_of_pos (hδ₀_pos.trans_le (hx j).1)]
    exact (hx j).2
  obtain ⟨Kf, hKf⟩ := exists_lipschitzOnWith_thresholdPowerLaw_Icc_pos hδ₀_pos b k
  obtain ⟨Kvec, hlip_U⟩ := lipschitzOnWith_vecField_of_lipschitzOnWith (U := U) hKf 1 ω
    (fun _ hx j ↦ hx j)
  have hlip_res : LipschitzOnWith Kvec (reservoirVecField k 1 ω) U := by
    have hfeq : (fun x ↦ -x + (1 : ℝ) • (ω *ᵥ fun j ↦ thresholdPowerLaw k (x j))) =
        reservoirVecField k 1 ω :=
      funext fun x ↦ by rw [reservoirVecField_def, firingRateVec_def]
    rwa [hfeq] at hlip_U
  let C : ℝ := (∑ i : Fin N, ∑ j : Fin N, |ω i j|) * (thresholdPowerLaw k b) ^ 2
  let p : ℝ := -(k / (k - 1))
  have hp : 0 < p := neg_pos.mpr (div_neg_of_pos_of_neg hk₀ (sub_neg.mpr hk₁))
  let η : ℝ → ℝ := fun g ↦ (τ * g ^ p) * C
  have hη0 : Tendsto η (𝓝[>] 0) (𝓝 0) := by
    simpa only [η, mul_zero, zero_mul] using
      ((tendsto_rpow_nhdsGT_zero hp).const_mul τ).mul_const C
  have hη_lim := tendsto_gronwallBound_of_tendsto_zero Kvec T hη0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    hη_lim.eventually (gt_mem_nhds (lt_min hδ₀_pos hε))] with g hg hg_lt t ht
  have hyg_sol : IsIntegralCurveOn (fun s ↦ g ^ (1 / (k - 1)) • z g s)
      (fun _ ↦ rescaledRefractoryVecField k τ g ω) (Icc 0 T) :=
    (isRefractoryReservoirSolOn_iff_rescaled hg hk₁.ne τ ω (z g) (Icc 0 T)).mp (hz g hg)
  have hη_nn : 0 ≤ η g :=
    mul_nonneg (mul_nonneg hτ (rpow_nonneg hg.le p)) (by dsimp [C]; positivity)
  have herr_U : ∀ x ∈ U,
      dist (rescaledRefractoryVecField k τ g ω x) (reservoirVecField k 1 ω x) ≤ η g := by
    intro x hx
    rw [dist_eq_norm, rescaledRefractoryVecField_eq_refractory hg hk₁.ne]
    exact norm_refractory_sub_reservoirVecField_le_of_closedBall hk₀.le
      (mul_nonneg hτ (rpow_nonneg hg.le p)) ω (hU_ball hx)
  have hd := dist_le_gronwallBound_of_tube hδ₀_pos hη_nn htube hlip_res hy.continuousOn
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (isReservoirSolOn_iff.mp hy s
      (Ico_subset_Icc_self hs)))
    hyg_sol.continuousOn
    (fun s hs ↦ hasDerivWithinAt_Ici_of_Icc hs (hyg_sol s (Ico_subset_Icc_self hs)))
    (hz₀ g hg) herr_U (hg_lt.trans_le (min_le_left _ _)) t ht
  rw [dist_comm]
  exact hd.trans_lt (hg_lt.trans_le (min_le_right _ _))

end Papers.arxiv_2512_01006
