module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Laplace Mermoud, "Attraction of the
   core and the cohesion flow", arXiv:2507.02918, https://arxiv.org/abs/2507.02918v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2507_02918.LyapunovAttractor

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.Gradient


/-!
# Locally Lipschitz Converse Lyapunov Construction and Convolution Mollification

This module builds the first two stages of the converse Lyapunov construction (Appendix C of
`arXiv:2507.02918v1`, "Attraction of the core and the cohesion flow" by Dylan Laplace Mermoud):

- **Exponential distance bounds and uniform attraction on compact balls**: along the flow $\Phi$ of
  a globally Lipschitz vector field $f$ on a finite-dimensional real Hilbert space $H$ with a
  compact invariant global attractor $M$, distances to $M$ satisfy
  $e^{-K|t|} \rho(x) \leq \rho(\Phi(t, x))$ and every compact ball enters arbitrarily small
  neighborhoods of $M$ in uniform finite time.
- **Locally Lipschitz Lyapunov function**: truncated flow-time integrals
  $W_k(x) = \int_0^\infty \psi_k(\rho(\Phi(t, x)))\,dt$ weighted by Cantor-diagonal coefficients
  yield a continuous, locally Lipschitz, uniformly unbounded Lyapunov function $W$ decreasing
  linearly along trajectories outside $M$ (`exists_locallyLipschitz_lyapunov`).
- **Local convolution mollification**: convolving $W$ against a normalized `ContDiffBump` kernel
  produces smooth local approximations with controlled value error and strictly negative Lie
  derivative on balls away from $M$ (`mollify_decay_bound`).

## Main declarations

- `exists_locallyLipschitz_lyapunov`: constructs the continuous, locally Lipschitz, uniformly
  unbounded Lyapunov function $W$ with uniform linear decrease along trajectories outside $M$.
- `mollify_decay_bound`: bounds the approximation error and Lie derivative of the normalized
  `ContDiffBump` convolution $b_{\mathrm{norm}} \star W$ on compact balls in $M^c$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.02918v1`):
- Appendix C: `\label{th: characterization-global-attractor}`
  (necessity direction $\Rightarrow$, locally Lipschitz construction and convolution estimates).

## Formalization Notes

None.
-/

open Filter Finset Metric MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace Gradient NNReal ContDiff Convolution

namespace Papers.arxiv_2507_02918

section LocallyLipschitzConstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exp_neg_mul_infDist_le {f : H → H} {K : ℝ≥0} (hf : LipschitzWith K f)
    {M : Set H} (hM_ne : M.Nonempty)
    (hM_inv : IsInvariant (TauCeti.flowOfLipschitz f hf) M) (x : H) (t : ℝ) :
    Real.exp (-((K : ℝ) * |t|)) * Metric.infDist x M ≤
      Metric.infDist (TauCeti.flowOfLipschitz f hf t x) M := by
  set Φ := TauCeti.flowOfLipschitz f hf
  refine (Metric.le_infDist hM_ne).mpr fun m hm ↦ ?_
  have hm' : Φ (-t) m ∈ M := hM_inv (-t) hm
  have hinf : Metric.infDist x M ≤ dist x (Φ (-t) m) := Metric.infDist_le_dist_of_mem hm'
  have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hf (-t)).dist_le_mul (Φ t x) m
  rw [Φ.map_neg_apply_map t x, abs_neg] at hlip
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le] at hlip
  have hpos : 0 < Real.exp ((K : ℝ) * |t|) := Real.exp_pos _
  calc
    Real.exp (-((K : ℝ) * |t|)) * Metric.infDist x M
        ≤ Real.exp (-((K : ℝ) * |t|)) * (Real.exp ((K : ℝ) * |t|) * dist (Φ t x) m) := by
          gcongr
          exact hinf.trans hlip
    _ = dist (Φ t x) m := by
          rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ hpos.ne', one_mul]

private lemma exists_time_forall_closedBall_infDist_lt [FiniteDimensional ℝ H]
    {f : H → H} {K : ℝ≥0} (hf : LipschitzWith K f) {M : Set H}
    (hM_attr : IsGlobalAttractor (TauCeti.flowOfLipschitz f hf) M)
    {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ T ≥ 0, ∀ x ∈ Metric.closedBall (0 : H) R, ∀ t ≥ T,
      Metric.infDist (TauCeti.flowOfLipschitz f hf t x) M < ε := by
  set Φ := TauCeti.flowOfLipschitz f hf
  have hM_ne : M.Nonempty := hM_attr.1.1
  obtain ⟨δ, hδ_pos, hδ_stab⟩ := hM_attr.1.2.2.2.1 ε hε
  have hhit : ∀ x ∈ Metric.closedBall (0 : H) R,
      ∃ t > 0, Φ t x ∈ Metric.thickening δ M := by
    intro x _
    have hx_realm : x ∈ realmOfAttraction Φ M := by
      rw [hM_attr.2]
      exact Set.mem_univ x
    rw [mem_realmOfAttraction_iff] at hx_realm
    obtain ⟨p, hp_ω⟩ := hx_realm.1
    have hp_M : p ∈ M := hx_realm.2 hp_ω
    have hp_thick : p ∈ Metric.thickening δ M := Metric.self_subset_thickening hδ_pos M hp_M
    have hp_clust : MapClusterPt p atTop (fun t ↦ Φ t x) := by
      have hset := omegaLimitSet_eq_setOf_mapClusterPt Φ x
      rw [hset] at hp_ω
      exact hp_ω
    have hfreq : ∃ᶠ t in atTop, Φ t x ∈ Metric.thickening δ M :=
      hp_clust.frequently (Metric.isOpen_thickening.mem_nhds hp_thick)
    obtain ⟨t, ht_mem, ht_pos⟩ := (hfreq.and_eventually (eventually_gt_atTop 0)).exists
    exact ⟨t, ht_pos, ht_mem⟩
  obtain ⟨T₀, hT₀⟩ := Flow.exists_forall_exists_mem_Ioo_apply_mem Φ
    (isCompact_closedBall (0 : H) R) Metric.isOpen_thickening hhit
  refine ⟨max T₀ 0, le_max_right T₀ 0, fun x hx t ht ↦ ?_⟩
  obtain ⟨σ, hσ, hσ_mem⟩ := hT₀ x hx
  have hsub_nonneg : 0 ≤ t - σ := by linarith [hσ.2, le_max_left T₀ 0]
  have horb : Φ t x ∈ Flow.forwardOrbit Φ (Φ σ x) := by
    rw [Flow.forwardOrbit_eq_range_nonneg]
    refine ⟨⟨t - σ, hsub_nonneg⟩, ?_⟩
    simp only [← Φ.map_add, sub_add_cancel]
  exact (Metric.mem_thickening_iff_infDist_lt hM_ne).mp (hδ_stab (Φ σ x) hσ_mem horb)

private noncomputable def ramp (k : ℕ) (r : ℝ) : ℝ :=
  max 0 (min 1 ((2 : ℝ) ^ (k + 1) * r - 1))

private lemma ramp_nonneg (k : ℕ) (r : ℝ) : 0 ≤ ramp k r :=
  le_max_left _ _

private lemma ramp_le_one (k : ℕ) (r : ℝ) : ramp k r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma ramp_eq_zero_of_le {k : ℕ} {r : ℝ} (hr : r ≤ (2 : ℝ)⁻¹ ^ (k + 1)) :
    ramp k r = 0 := by
  rw [ramp, max_eq_left_iff, min_le_iff]
  right
  have hpow : (2 : ℝ) ^ (k + 1) * r ≤ 1 := by
    calc
      (2 : ℝ) ^ (k + 1) * r ≤ (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by gcongr
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  linarith

private lemma ramp_eq_one_of_le {k : ℕ} {r : ℝ} (hr : (2 : ℝ)⁻¹ ^ k ≤ r) :
    ramp k r = 1 := by
  have hpow : 1 ≤ (2 : ℝ) ^ k * r := by
    calc
      (1 : ℝ) = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      _ ≤ (2 : ℝ) ^ k * r := by gcongr
  have h2 : 2 ≤ (2 : ℝ) ^ (k + 1) * r := by
    rw [pow_succ']
    linarith
  rw [ramp, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma lipschitzWith_ramp (k : ℕ) :
    LipschitzWith ((2 : ℝ≥0) ^ (k + 1)) (ramp k) := by
  have h1 : LipschitzWith ((2 : ℝ≥0) ^ (k + 1)) (fun r : ℝ ↦ (2 : ℝ) ^ (k + 1) * r - 1) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by positivity
      calc
        |((2 : ℝ) ^ (k + 1) * x - 1) - ((2 : ℝ) ^ (k + 1) * y - 1)|
            = |(2 : ℝ) ^ (k + 1) * (x - y)| := by ring_nf
        _ = ((2 : ℝ) ^ (k + 1)) * |x - y| := by rw [abs_mul, abs_of_nonneg hpos]
        _ ≤ ↑((2 : ℝ≥0) ^ (k + 1)) * |x - y| := by exact_mod_cast le_rfl
  exact (h1.const_min 1).const_max 0

/-- Constructs a continuous, locally Lipschitz, uniformly unbounded Lyapunov function `W` for a
globally Lipschitz vector field `f` at a compact invariant global attractor `M`, decreasing linearly
along trajectories on small balls away from `M`. -/
public theorem exists_locallyLipschitz_lyapunov [FiniteDimensional ℝ H]
    {f : H → H} {K : ℝ≥0} (hf : LipschitzWith K f)
    {M : Set H} (hM_attr : IsGlobalAttractor (TauCeti.flowOfLipschitz f hf) M) :
    ∃ (W : H → ℝ) (c_seq : ℕ → ℝ) (k_min : H → ℕ) (s₀ : ℝ),
      0 < s₀ ∧
      Continuous W ∧
      (∀ x₀ : H, ∀ R : ℝ, ∃ L : ℝ, 1 ≤ L ∧
        ∀ y ∈ Metric.closedBall x₀ R, ∀ z ∈ Metric.closedBall x₀ R,
          |W y - W z| ≤ L * dist y z) ∧
      (∀ y ∈ M, W y = 0) ∧
      (∀ x ∉ M, 0 < W x) ∧
      (∀ α > 0, ∃ R > 0, ∀ x : H, R ≤ ‖x‖ → α ≤ W x) ∧
      (∀ k : ℕ, 0 < c_seq k) ∧
      (∀ x ∉ M, (2 : ℝ)⁻¹ ^ (k_min x) < (1 / 4) * Metric.infDist x M ∧
        (∀ k : ℕ, k < k_min x → (1 / 4) * Metric.infDist x M ≤ (2 : ℝ)⁻¹ ^ k)) ∧
      (∀ x ∉ M, ∀ w ∈ Metric.closedBall x ((1 / 4) * Metric.infDist x M),
        ∀ s ∈ Set.Icc (0 : ℝ) s₀,
          W (TauCeti.flowOfLipschitz f hf s w) ≤ W w - c_seq (k_min x) * s) := by
  classical
  set Φ := TauCeti.flowOfLipschitz f hf
  have hM_ne : M.Nonempty := hM_attr.1.1
  have hM_comp : IsCompact M := hM_attr.1.2.1
  have hM_inv : IsInvariant Φ M := hM_attr.1.2.2.1
  have hT_ex : ∀ k m : ℕ, ∃ T ≥ 0, ∀ x ∈ Metric.closedBall (0 : H) (m : ℝ), ∀ t ≥ T,
      Metric.infDist (Φ t x) M < (2 : ℝ)⁻¹ ^ (k + 1) := fun k m ↦
    exists_time_forall_closedBall_infDist_lt hf hM_attr (by positivity) (m : ℝ)
  choose T_km hT_nonneg hT_spec using hT_ex
  let m₀ : H → ℕ := fun x ↦ Nat.ceil ‖x‖
  have hm₀_mem : ∀ x : H, x ∈ Metric.closedBall (0 : H) (m₀ x : ℝ) := fun x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Nat.le_ceil ‖x‖
  let integrand : ℕ → H → ℝ → ℝ := fun k x t ↦ ramp k (Metric.infDist (Φ t x) M)
  have hint_cont : ∀ k x, Continuous (integrand k x) := fun k x ↦
    (lipschitzWith_ramp k).continuous.comp
      ((Metric.continuous_infDist_pt M).comp (Φ.continuous continuous_id continuous_const))
  have hint_zero : ∀ k (m : ℕ) (x : H), x ∈ Metric.closedBall (0 : H) (m : ℝ) →
      ∀ t ≥ T_km k m, integrand k x t = 0 := fun k m x hx t ht ↦
    ramp_eq_zero_of_le (hT_spec k m x hx t ht).le
  have hint_indep : ∀ k (x : H) (T₁ T₂ : ℝ),
      (∀ t ≥ T₁, integrand k x t = 0) → T₁ ≤ T₂ →
      (∫ t in (0 : ℝ)..T₁, integrand k x t) = ∫ t in (0 : ℝ)..T₂, integrand k x t := by
    intro k x T₁ T₂ hzero hT₁₂
    have h0 : (∫ t in T₁..T₂, integrand k x t) = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ hzero t (Set.uIcc_of_le hT₁₂ ▸ ht).1]
      exact intervalIntegral.integral_zero
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hint_cont k x).intervalIntegrable 0 T₁ (μ := volume))
      ((hint_cont k x).intervalIntegrable T₁ T₂ (μ := volume))
    linarith
  let W_k : ℕ → H → ℝ := fun k x ↦ ∫ t in (0 : ℝ)..(T_km k (m₀ x)), integrand k x t
  have hW_k_eq_of_ge : ∀ k (x : H) (T : ℝ),
      (∀ t ≥ T, integrand k x t = 0) → T_km k (m₀ x) ≤ T →
      W_k k x = ∫ t in (0 : ℝ)..T, integrand k x t := fun k x T _ hle ↦
    hint_indep k x (T_km k (m₀ x)) T (hint_zero k (m₀ x) x (hm₀_mem x)) hle
  have hW_k_eq_on_ball : ∀ k (m : ℕ) (x : H), x ∈ Metric.closedBall (0 : H) (m : ℝ) →
      W_k k x = ∫ t in (0 : ℝ)..(T_km k m), integrand k x t := by
    intro k m x hx
    let T_max : ℝ := max (T_km k (m₀ x)) (T_km k m)
    have h1 := hint_indep k x (T_km k (m₀ x)) T_max
      (hint_zero k (m₀ x) x (hm₀_mem x)) (le_max_left _ _)
    have h2 := hint_indep k x (T_km k m) T_max (hint_zero k m x hx) (le_max_right _ _)
    exact h1.trans h2.symm
  have hW_k_nonneg : ∀ k x, 0 ≤ W_k k x := fun k x ↦
    intervalIntegral.integral_nonneg (hT_nonneg k (m₀ x)) fun t _ ↦ ramp_nonneg k _
  have hW_k_le_on_ball : ∀ k (m : ℕ) (x : H), x ∈ Metric.closedBall (0 : H) (m : ℝ) →
      W_k k x ≤ T_km k m := by
    intro k m x hx
    rw [hW_k_eq_on_ball k m x hx]
    calc
      ∫ t in (0 : ℝ)..(T_km k m), integrand k x t
          ≤ ∫ _t in (0 : ℝ)..(T_km k m), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (hT_nonneg k m)
              ((hint_cont k x).intervalIntegrable 0 (T_km k m))
              (continuous_const.intervalIntegrable 0 (T_km k m)) fun t _ ↦ ramp_le_one k _
      _ = T_km k m := by simp
  let L_km : ℕ → ℕ → ℝ := fun k m ↦
    T_km k m * (2 : ℝ) ^ (k + 1) * Real.exp ((K : ℝ) * T_km k m)
  have hL_km_nonneg : ∀ k m, 0 ≤ L_km k m := fun k m ↦ by
    have hT := hT_nonneg k m
    positivity
  have hW_k_lip_on_ball : ∀ k (m : ℕ) (x y : H),
      x ∈ Metric.closedBall (0 : H) (m : ℝ) → y ∈ Metric.closedBall (0 : H) (m : ℝ) →
      |W_k k x - W_k k y| ≤ L_km k m * dist x y := by
    intro k m x y hx hy
    rw [hW_k_eq_on_ball k m x hx, hW_k_eq_on_ball k m y hy,
      ← intervalIntegral.integral_sub ((hint_cont k x).intervalIntegrable 0 (T_km k m))
        ((hint_cont k y).intervalIntegrable 0 (T_km k m))]
    have hbound : ∀ t ∈ Set.Icc (0 : ℝ) (T_km k m),
        ‖integrand k x t - integrand k y t‖ ≤
          ((2 : ℝ) ^ (k + 1) * Real.exp ((K : ℝ) * T_km k m)) * dist x y := by
      intro t ht
      rw [Real.norm_eq_abs]
      have hramp := (lipschitzWith_ramp k).dist_le_mul
        (Metric.infDist (Φ t x) M) (Metric.infDist (Φ t y) M)
      have hinf := (Metric.lipschitz_infDist_pt M).dist_le_mul (Φ t x) (Φ t y)
      have hflow := (TauCeti.lipschitzWith_flowOfLipschitz hf t).dist_le_mul x y
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, abs_of_nonneg ht.1] at hflow
      have hexp : Real.exp ((K : ℝ) * t) ≤ Real.exp ((K : ℝ) * T_km k m) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg)
      calc
        |integrand k x t - integrand k y t|
            ≤ (2 : ℝ) ^ (k + 1) * |Metric.infDist (Φ t x) M - Metric.infDist (Φ t y) M| := by
              simpa [integrand, Real.dist_eq] using hramp
        _ ≤ (2 : ℝ) ^ (k + 1) * dist (Φ t x) (Φ t y) := by
              gcongr
              simpa [Real.dist_eq] using hinf
        _ ≤ (2 : ℝ) ^ (k + 1) * (Real.exp ((K : ℝ) * t) * dist x y) := by gcongr
        _ ≤ ((2 : ℝ) ^ (k + 1) * Real.exp ((K : ℝ) * T_km k m)) * dist x y := by
              rw [← mul_assoc]
              gcongr
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := T_km k m)
      (C := ((2 : ℝ) ^ (k + 1) * Real.exp ((K : ℝ) * T_km k m)) * dist x y)
      fun t ht ↦ hbound t (Set.uIcc_of_le (hT_nonneg k m) ▸ Set.uIoc_subset_uIcc ht)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (hT_nonneg k m)] at hint_le
    calc
      |∫ t in (0 : ℝ)..(T_km k m), integrand k x t - integrand k y t|
          ≤ ((2 : ℝ) ^ (k + 1) * Real.exp ((K : ℝ) * T_km k m)) * dist x y * T_km k m := hint_le
      _ = L_km k m * dist x y := by ring
  let B_k : ℕ → ℝ := fun k ↦ 1 + ∑ m ∈ Finset.range (k + 1), (T_km k m + L_km k m)
  have hB_k_ge : ∀ k, 1 ≤ B_k k := fun k ↦ by
    have hsum : 0 ≤ ∑ m ∈ Finset.range (k + 1), (T_km k m + L_km k m) :=
      Finset.sum_nonneg fun m _ ↦ add_nonneg (hT_nonneg k m) (hL_km_nonneg k m)
    linarith
  have hT_le_B : ∀ k m : ℕ, m ≤ k → T_km k m ≤ B_k k := fun k m hmk ↦ by
    have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)
    have hle := Finset.single_le_sum (f := fun j ↦ T_km k j + L_km k j)
      (fun j _ ↦ add_nonneg (hT_nonneg k j) (hL_km_nonneg k j)) hmem
    linarith [hL_km_nonneg k m]
  have hL_le_B : ∀ k m : ℕ, m ≤ k → L_km k m ≤ B_k k := fun k m hmk ↦ by
    have hmem : m ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)
    have hle := Finset.single_le_sum (f := fun j ↦ T_km k j + L_km k j)
      (fun j _ ↦ add_nonneg (hT_nonneg k j) (hL_km_nonneg k j)) hmem
    linarith [hT_nonneg k m]
  let c_seq : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ k / B_k k
  have hc_pos : ∀ k, 0 < c_seq k := fun k ↦
    div_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hB_k_ge k))
  have hc_T_le : ∀ k m : ℕ, m ≤ k → c_seq k * T_km k m ≤ (2 : ℝ)⁻¹ ^ k := fun k m hmk ↦ by
    have hB_pos : 0 < B_k k := lt_of_lt_of_le zero_lt_one (hB_k_ge k)
    calc
      c_seq k * T_km k m = (2 : ℝ)⁻¹ ^ k * (T_km k m / B_k k) := by ring
      _ ≤ (2 : ℝ)⁻¹ ^ k * 1 := by
            gcongr
            exact (div_le_one hB_pos).mpr (hT_le_B k m hmk)
      _ = (2 : ℝ)⁻¹ ^ k := mul_one _
  have hc_L_le : ∀ k m : ℕ, m ≤ k → c_seq k * L_km k m ≤ (2 : ℝ)⁻¹ ^ k := fun k m hmk ↦ by
    have hB_pos : 0 < B_k k := lt_of_lt_of_le zero_lt_one (hB_k_ge k)
    calc
      c_seq k * L_km k m = (2 : ℝ)⁻¹ ^ k * (L_km k m / B_k k) := by ring
      _ ≤ (2 : ℝ)⁻¹ ^ k * 1 := by
            gcongr
            exact (div_le_one hB_pos).mpr (hL_le_B k m hmk)
      _ = (2 : ℝ)⁻¹ ^ k := mul_one _
  let W : H → ℝ := fun x ↦ ∑' k : ℕ, c_seq k * W_k k x
  have hgeom : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hW_summable : ∀ x : H, Summable (fun k : ℕ ↦ c_seq k * W_k k x) := fun x ↦ by
    rw [← summable_nat_add_iff (m₀ x)]
    refine (hgeom.comp_injective (add_left_injective (m₀ x))).of_nonneg_of_le
      (fun k ↦ mul_nonneg (hc_pos _).le (hW_k_nonneg _ x)) fun k ↦ ?_
    calc
      c_seq (k + m₀ x) * W_k (k + m₀ x) x ≤ c_seq (k + m₀ x) * T_km (k + m₀ x) (m₀ x) :=
        mul_le_mul_of_nonneg_left (hW_k_le_on_ball _ (m₀ x) x (hm₀_mem x)) (hc_pos _).le
      _ ≤ (2 : ℝ)⁻¹ ^ (k + m₀ x) := hc_T_le _ (m₀ x) (Nat.le_add_left _ _)
  have hW_lip_ball : ∀ m : ℕ, ∃ L : ℝ, 1 ≤ L ∧
      ∀ y ∈ Metric.closedBall (0 : H) (m : ℝ), ∀ z ∈ Metric.closedBall (0 : H) (m : ℝ),
        |W y - W z| ≤ L * dist y z := by
    intro m
    let L : ℝ := 1 + ∑ k ∈ Finset.range m, c_seq k * L_km k m + ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k
    have hL_ge : 1 ≤ L := by
      have h1 : 0 ≤ ∑ k ∈ Finset.range m, c_seq k * L_km k m :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_pos k).le (hL_km_nonneg k m)
      have h2 : 0 ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k := tsum_nonneg fun _ ↦ by positivity
      dsimp [L]
      linarith
    refine ⟨L, hL_ge, fun y hy z hz ↦ ?_⟩
    have hsub : W y - W z = ∑' k : ℕ, (c_seq k * W_k k y - c_seq k * W_k k z) :=
      ((hW_summable y).tsum_sub (hW_summable z)).symm
    let bound : ℕ → ℝ := fun k ↦ if k < m then c_seq k * L_km k m else (2 : ℝ)⁻¹ ^ k
    have hbound_nonneg : ∀ k : ℕ, 0 ≤ bound k := fun k ↦ by
      dsimp [bound]
      split_ifs
      · exact mul_nonneg (hc_pos k).le (hL_km_nonneg k m)
      · positivity
    have hbound_k : ∀ k : ℕ, |c_seq k * W_k k y - c_seq k * W_k k z| ≤ bound k * dist y z := by
      intro k
      have hwk := hW_k_lip_on_ball k m y z hy hz
      have hterm : |c_seq k * W_k k y - c_seq k * W_k k z| ≤ (c_seq k * L_km k m) * dist y z := by
        rw [← mul_sub, abs_mul, abs_of_pos (hc_pos k)]
        calc
          c_seq k * |W_k k y - W_k k z| ≤ c_seq k * (L_km k m * dist y z) :=
            mul_le_mul_of_nonneg_left hwk (hc_pos k).le
          _ = (c_seq k * L_km k m) * dist y z := by ring
      dsimp [bound]
      split_ifs with hkm
      · exact hterm
      · exact hterm.trans (mul_le_mul_of_nonneg_right (hc_L_le k m (not_lt.mp hkm)) dist_nonneg)
    have hbound_sum : Summable bound := by
      rw [← summable_nat_add_iff m]
      refine (hgeom.comp_injective (add_left_injective m)).of_nonneg_of_le
        (fun k ↦ hbound_nonneg (k + m)) fun k ↦ ?_
      simp [bound, show ¬ (k + m < m) by omega]
    have hsum_dom : Summable (fun k : ℕ ↦ bound k * dist y z) := hbound_sum.mul_right _
    have htsum_abs : |W y - W z| ≤ ∑' k : ℕ, bound k * dist y z := by
      rw [hsub, ← Real.norm_eq_abs]
      have hnorm_sum : Summable (fun k : ℕ ↦ ‖c_seq k * W_k k y - c_seq k * W_k k z‖) := by
        refine hsum_dom.of_nonneg_of_le (fun k ↦ norm_nonneg _) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        exact hbound_k k
      refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum (fun k ↦ ?_) hsum_dom)
      rw [Real.norm_eq_abs]
      exact hbound_k k
    have htsum_split : (∑' k : ℕ, bound k) ≤ L := by
      rw [← hbound_sum.sum_add_tsum_nat_add m]
      have hfin_eq : (∑ k ∈ Finset.range m, bound k) =
          ∑ k ∈ Finset.range m, c_seq k * L_km k m := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        dsimp [bound]
        split_ifs with h
        · rfl
        · exact absurd (Finset.mem_range.mp hk) h
      have htail_eq : (∑' k : ℕ, bound (k + m)) = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + m) := by
        refine tsum_congr fun k ↦ ?_
        dsimp [bound]
        split_ifs with h
        · omega
        · rfl
      have htail_le : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + m)) ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ k := by
        have hsplit_g := hgeom.sum_add_tsum_nat_add m
        have hpos_g : 0 ≤ ∑ k ∈ Finset.range m, (2 : ℝ)⁻¹ ^ k :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      dsimp [L]
      linarith
    calc
      |W y - W z| ≤ ∑' k : ℕ, bound k * dist y z := htsum_abs
      _ = (∑' k : ℕ, bound k) * dist y z := tsum_mul_right
      _ ≤ L * dist y z := mul_le_mul_of_nonneg_right htsum_split dist_nonneg
  have hW_lip_any : ∀ x₀ : H, ∀ R : ℝ, ∃ L : ℝ, 1 ≤ L ∧
      ∀ y ∈ Metric.closedBall x₀ R, ∀ z ∈ Metric.closedBall x₀ R,
        |W y - W z| ≤ L * dist y z := by
    intro x₀ R
    let m : ℕ := Nat.ceil (‖x₀‖ + max R 0)
    obtain ⟨L, hL_ge, hL⟩ := hW_lip_ball m
    refine ⟨L, hL_ge, fun y hy z hz ↦ hL y ?_ z ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      calc
        ‖y‖ = ‖(y - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ R + ‖x₀‖ := add_le_add_left hy _
        _ ≤ max R 0 + ‖x₀‖ := add_le_add_left (le_max_left R 0) _
        _ = ‖x₀‖ + max R 0 := add_comm _ _
        _ ≤ (m : ℝ) := Nat.le_ceil _
    · rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      calc
        ‖z‖ = ‖(z - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ R + ‖x₀‖ := add_le_add_left hz _
        _ ≤ max R 0 + ‖x₀‖ := add_le_add_left (le_max_left R 0) _
        _ = ‖x₀‖ + max R 0 := add_comm _ _
        _ ≤ (m : ℝ) := Nat.le_ceil _
  have hW_cont : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨L, _, hL⟩ := hW_lip_any x₀ 1
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / L), lt_min zero_lt_one (by positivity), fun x hx ↦ ?_⟩
    rw [Real.dist_eq]
    have hx1 : x ∈ Metric.closedBall x₀ 1 :=
      Metric.mem_closedBall.mpr (hx.le.trans (min_le_left _ _))
    have hx0 : x₀ ∈ Metric.closedBall x₀ 1 := Metric.mem_closedBall_self zero_le_one
    calc
      |W x - W x₀| ≤ L * dist x x₀ := hL x hx1 x₀ hx0
      _ < L * (ε / L) := mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hW_zero : ∀ y ∈ M, W y = 0 := fun y hy ↦ by
    have hWk0 : ∀ k, W_k k y = 0 := fun k ↦ by
      dsimp only [W_k]
      have h0 : ∀ t ∈ Set.uIcc 0 (T_km k (m₀ y)), integrand k y t = 0 := fun t _ ↦ by
        simp only [integrand, Metric.infDist_zero_of_mem (hM_inv t hy)]
        exact ramp_eq_zero_of_le (by positivity)
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
    simp [W, hWk0]
  have hW_unb : ∀ α > 0, ∃ R > 0, ∀ x : H, R ≤ ‖x‖ → α ≤ W x := by
    intro α hα
    obtain ⟨R_M, hM_ball⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : H)).mp hM_comp.isBounded
    let T : ℝ := α / c_seq 0
    have hT_pos : 0 < T := div_pos hα (hc_pos 0)
    let R : ℝ := max R_M 0 + 2 * Real.exp ((K : ℝ) * T)
    have hR_pos : 0 < R := by positivity
    refine ⟨R, hR_pos, fun x hx ↦ ?_⟩
    obtain ⟨y, hyM, hyd⟩ := hM_comp.exists_infDist_eq_dist hM_ne x
    have hy_norm : ‖y‖ ≤ max R_M 0 := by
      have hmy := hM_ball hyM
      rw [Metric.mem_closedBall, dist_zero_right] at hmy
      exact hmy.trans (le_max_left _ _)
    have hinf_ge : 2 * Real.exp ((K : ℝ) * T) ≤ Metric.infDist x M := by
      have htri : ‖x‖ ≤ ‖y‖ + dist x y := by
        simpa [dist_zero_right, add_comm] using dist_triangle x y 0
      rw [← hyd] at htri
      linarith
    have hramp1 : ∀ t ∈ Set.Icc (0 : ℝ) T, integrand 0 x t = 1 := fun t ht ↦ by
      refine ramp_eq_one_of_le ?_
      have hexp := exp_neg_mul_infDist_le hf hM_ne hM_inv x t
      rw [abs_of_nonneg ht.1] at hexp
      have hexp_le : Real.exp (-((K : ℝ) * T)) ≤ Real.exp (-((K : ℝ) * t)) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg))
      have hpos : 0 < Real.exp ((K : ℝ) * T) := Real.exp_pos _
      calc
        (2 : ℝ)⁻¹ ^ 0 = 1 := pow_zero _
        _ ≤ 2 := by norm_num
        _ = Real.exp (-((K : ℝ) * T)) * (2 * Real.exp ((K : ℝ) * T)) := by
              rw [Real.exp_neg]
              field_simp
        _ ≤ Real.exp (-((K : ℝ) * t)) * Metric.infDist x M := by gcongr
        _ ≤ Metric.infDist (Φ t x) M := hexp
    let T_big : ℝ := max (T_km 0 (m₀ x)) T
    have hW0_ge : T ≤ W_k 0 x := by
      rw [hW_k_eq_of_ge 0 x T_big
        (fun t ht ↦ hint_zero 0 (m₀ x) x (hm₀_mem x) t ((le_max_left _ _).trans ht))
        (le_max_left _ _)]
      have hsub1 := intervalIntegral.integral_add_adjacent_intervals
        ((hint_cont 0 x).intervalIntegrable 0 T (μ := volume))
        ((hint_cont 0 x).intervalIntegrable T T_big (μ := volume))
      have hnonneg2 : 0 ≤ ∫ t in T..T_big, integrand 0 x t :=
        intervalIntegral.integral_nonneg (le_max_right _ _) fun t _ ↦ ramp_nonneg 0 _
      have heq1 : (∫ t in (0 : ℝ)..T, integrand 0 x t) = T := by
        rw [intervalIntegral.integral_congr (fun t ht ↦ hramp1 t (Set.uIcc_of_le hT_pos.le ▸ ht))]
        simp
      linarith
    have hc0_le : c_seq 0 * W_k 0 x ≤ W x :=
      (hW_summable x).le_tsum 0 fun k _ ↦ mul_nonneg (hc_pos k).le (hW_k_nonneg k x)
    calc
      α = c_seq 0 * T := (mul_div_cancel₀ α (hc_pos 0).ne').symm
      _ ≤ c_seq 0 * W_k 0 x := mul_le_mul_of_nonneg_left hW0_ge (hc_pos 0).le
      _ ≤ W x := hc0_le
  have hk_ex : ∀ x ∉ M, ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k < (1 / 4) * Metric.infDist x M := by
    intro x hx
    obtain ⟨y, hyM, hyd⟩ := hM_comp.exists_infDist_eq_dist hM_ne x
    have hpos : 0 < (1 / 4 : ℝ) * Metric.infDist x M := by
      rw [hyd]
      have hne : x ≠ y := fun hxy ↦ hx (hxy ▸ hyM)
      exact mul_pos (by norm_num) (dist_pos.mpr hne)
    exact exists_pow_lt_of_lt_one hpos (by norm_num)
  let k_min : H → ℕ := fun x ↦ if hx : x ∉ M then Nat.find (hk_ex x hx) else 0
  have hk_min_spec : ∀ x ∉ M, (2 : ℝ)⁻¹ ^ (k_min x) < (1 / 4) * Metric.infDist x M := by
    intro x hx
    simp only [k_min, hx]
    exact Nat.find_spec (hk_ex x hx)
  have hk_min_min : ∀ x ∉ M, ∀ k : ℕ, k < k_min x →
      (1 / 4) * Metric.infDist x M ≤ (2 : ℝ)⁻¹ ^ k := by
    intro x hx k hk
    simp only [k_min, hx] at hk
    exact not_lt.mp (Nat.find_min (hk_ex x hx) hk)
  let s₀ : ℝ := Real.log 2 / ((K : ℝ) + 1)
  have hs₀_pos : 0 < s₀ := div_pos (Real.log_pos one_lt_two) (by positivity)
  have hdecay : ∀ x ∉ M, ∀ w ∈ Metric.closedBall x ((1 / 4) * Metric.infDist x M),
      ∀ s ∈ Set.Icc (0 : ℝ) s₀, W (Φ s w) ≤ W w - c_seq (k_min x) * s := by
    intro x hx w hw s hs
    have hinf_w : (3 / 4 : ℝ) * Metric.infDist x M ≤ Metric.infDist w M := by
      have hlip := (Metric.lipschitz_infDist_pt M).dist_le_mul x w
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm] at hlip
      have hw' : dist w x ≤ (1 / 4) * Metric.infDist x M := Metric.mem_closedBall.mp hw
      linarith [le_abs_self (Metric.infDist x M - Metric.infDist w M)]
    have hramp_u : ∀ u ∈ Set.Icc (0 : ℝ) s,
        integrand (k_min x) w u = 1 := by
      intro u hu
      refine ramp_eq_one_of_le ?_
      have hexp := exp_neg_mul_infDist_le hf hM_ne hM_inv w u
      rw [abs_of_nonneg hu.1] at hexp
      have hKu : (K : ℝ) * u ≤ Real.log 2 := by
        calc
          (K : ℝ) * u ≤ (K : ℝ) * s₀ := mul_le_mul_of_nonneg_left (hu.2.trans hs.2) K.coe_nonneg
          _ ≤ ((K : ℝ) + 1) * (Real.log 2 / ((K : ℝ) + 1)) := by
              gcongr
              linarith [K.coe_nonneg]
          _ = Real.log 2 := mul_div_cancel₀ _ (by positivity)
      have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-((K : ℝ) * u)) := by
        rw [Real.exp_neg, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
        exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hKu)
      have hinf_x_nonneg : 0 ≤ Metric.infDist x M := Metric.infDist_nonneg
      calc
        (2 : ℝ)⁻¹ ^ (k_min x) ≤ (1 / 4) * Metric.infDist x M := (hk_min_spec x hx).le
        _ ≤ (1 / 2) * ((3 / 4) * Metric.infDist x M) := by linarith
        _ ≤ Real.exp (-((K : ℝ) * u)) * Metric.infDist w M := by gcongr
        _ ≤ Metric.infDist (Φ u w) M := hexp
    let T_big : ℝ := max (T_km (k_min x) (m₀ w)) (T_km (k_min x) (m₀ (Φ s w)) + s)
    have hW_w : W_k (k_min x) w = ∫ u in (0 : ℝ)..T_big, integrand (k_min x) w u :=
      hW_k_eq_of_ge (k_min x) w T_big
        (fun u hu ↦ hint_zero (k_min x) (m₀ w) w (hm₀_mem w) u ((le_max_left _ _).trans hu))
        (le_max_left _ _)
    have hzero_sw : ∀ u ≥ T_big - s, integrand (k_min x) (Φ s w) u = 0 := fun u hu ↦
      hint_zero (k_min x) (m₀ (Φ s w)) (Φ s w) (hm₀_mem (Φ s w)) u
        (by linarith [le_max_right (T_km (k_min x) (m₀ w)) (T_km (k_min x) (m₀ (Φ s w)) + s)])
    have hle_sw : T_km (k_min x) (m₀ (Φ s w)) ≤ T_big - s := by
      linarith [le_max_right (T_km (k_min x) (m₀ w)) (T_km (k_min x) (m₀ (Φ s w)) + s)]
    have hW_sw : W_k (k_min x) (Φ s w) =
        ∫ u in (0 : ℝ)..(T_big - s), integrand (k_min x) (Φ s w) u :=
      hW_k_eq_of_ge (k_min x) (Φ s w) (T_big - s) hzero_sw hle_sw
    have hshift : (∫ u in (0 : ℝ)..(T_big - s), integrand (k_min x) (Φ s w) u) =
        ∫ u in s..T_big, integrand (k_min x) w u := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun u ↦ integrand (k_min x) w u) s (a := 0) (b := T_big - s)
      simp only [zero_add, sub_add_cancel] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp [integrand, ← Φ.map_add, add_comm]
    have hsplit : (∫ u in (0 : ℝ)..T_big, integrand (k_min x) w u) =
        (∫ u in (0 : ℝ)..s, integrand (k_min x) w u) +
          ∫ u in s..T_big, integrand (k_min x) w u :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hint_cont (k_min x) w).intervalIntegrable 0 s (μ := volume))
        ((hint_cont (k_min x) w).intervalIntegrable s T_big (μ := volume))).symm
    have hs_int : (∫ u in (0 : ℝ)..s, integrand (k_min x) w u) = s := by
      rw [intervalIntegral.integral_congr (fun u hu ↦ hramp_u u (Set.uIcc_of_le hs.1 ▸ hu))]
      simp
    have hk₀_eq : W_k (k_min x) (Φ s w) = W_k (k_min x) w - s := by linarith
    have hk_le : ∀ k : ℕ, W_k k (Φ s w) ≤ W_k k w := fun k ↦ by
      let Tk : ℝ := max (T_km k (m₀ w)) (T_km k (m₀ (Φ s w)) + s)
      have h1 := hW_k_eq_of_ge k w Tk
        (fun u hu ↦ hint_zero k (m₀ w) w (hm₀_mem w) u ((le_max_left _ _).trans hu))
        (le_max_left _ _)
      have h2 := hW_k_eq_of_ge k (Φ s w) (Tk - s)
        (fun u hu ↦ hint_zero k (m₀ (Φ s w)) (Φ s w) (hm₀_mem (Φ s w)) u
          (by linarith [le_max_right (T_km k (m₀ w)) (T_km k (m₀ (Φ s w)) + s)]))
        (by linarith [le_max_right (T_km k (m₀ w)) (T_km k (m₀ (Φ s w)) + s)])
      have hsh : (∫ u in (0 : ℝ)..(Tk - s), integrand k (Φ s w) u) =
          ∫ u in s..Tk, integrand k w u := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun u ↦ integrand k w u) s (a := 0) (b := Tk - s)
        simp only [zero_add, sub_add_cancel] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        simp [integrand, ← Φ.map_add, add_comm]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hint_cont k w).intervalIntegrable 0 s (μ := volume))
        ((hint_cont k w).intervalIntegrable s Tk (μ := volume))
      have hnonneg_s : 0 ≤ ∫ u in (0 : ℝ)..s, integrand k w u :=
        intervalIntegral.integral_nonneg hs.1 fun u _ ↦ ramp_nonneg k _
      calc
        W_k k (Φ s w) = ∫ u in s..Tk, integrand k w u := h2.trans hsh
        _ ≤ (∫ u in (0 : ℝ)..s, integrand k w u) + ∫ u in s..Tk, integrand k w u :=
              le_add_of_nonneg_left hnonneg_s
        _ = W_k k w := hsp.trans h1.symm
    have hdiff_le : ∀ k : ℕ, c_seq k * W_k k (Φ s w) ≤
        c_seq k * W_k k w - (if k = k_min x then c_seq (k_min x) * s else 0) := fun k ↦ by
      split_ifs with hk
      · rw [hk, hk₀_eq]
        ring_nf
        rfl
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (hk_le k) (hc_pos k).le
    have hdom_sub : Summable (fun k : ℕ ↦
        c_seq k * W_k k w - (if k = k_min x then c_seq (k_min x) * s else 0)) :=
      (hW_summable w).sub (summable_of_ne_finset_zero (s := {k_min x}) fun k hk ↦ by
        simp [Finset.mem_singleton.not.mp hk])
    have htsum := (hW_summable (Φ s w)).tsum_le_tsum hdiff_le hdom_sub
    have hfin_s : Summable (fun k : ℕ ↦ if k = k_min x then c_seq (k_min x) * s else 0) :=
      summable_of_ne_finset_zero (s := {k_min x}) fun k hk ↦ by
        simp [Finset.mem_singleton.not.mp hk]
    rw [(hW_summable w).tsum_sub hfin_s, tsum_ite_eq] at htsum
    exact htsum
  have hW_pos : ∀ x ∉ M, 0 < W x := fun x hx ↦ by
    have hdec := hdecay x hx x
      (Metric.mem_closedBall_self (mul_nonneg (by norm_num) Metric.infDist_nonneg))
      s₀ ⟨hs₀_pos.le, le_rfl⟩
    have hnonneg : 0 ≤ W (Φ s₀ x) :=
      tsum_nonneg fun k ↦ mul_nonneg (hc_pos k).le (hW_k_nonneg k (Φ s₀ x))
    have hmul_pos : 0 < c_seq (k_min x) * s₀ := mul_pos (hc_pos (k_min x)) hs₀_pos
    linarith
  exact ⟨W, c_seq, k_min, s₀, hs₀_pos, hW_cont, hW_lip_any, hW_zero, hW_pos, hW_unb,
    hc_pos, fun x hx ↦ ⟨hk_min_spec x hx, hk_min_min x hx⟩, hdecay⟩

/-- Mollifies a continuous function `W` by a normalized `ContDiffBump` kernel on
`closedBall x₀ (2 * R₀)`, controlling both the value approximation error and the Lie derivative
along `f`. -/
public lemma mollify_decay_bound [FiniteDimensional ℝ H]
    [MeasurableSpace H] [BorelSpace H]
    {f : H → H} {K : ℝ≥0} (hf : LipschitzWith K f)
    {W : H → ℝ} (hW_cont : Continuous W)
    {x₀ : H} {R₀ L c₀ s₀ : ℝ} (hR₀ : 0 < R₀) (hs₀ : 0 < s₀) (hL_nonneg : 0 ≤ L)
    (hW_lip : ∀ y ∈ Metric.closedBall x₀ (4 * R₀), ∀ z ∈ Metric.closedBall x₀ (4 * R₀),
      |W y - W z| ≤ L * dist y z)
    (hW_dec : ∀ w ∈ Metric.closedBall x₀ (4 * R₀), ∀ s ∈ Set.Icc (0 : ℝ) s₀,
      W (TauCeti.flowOfLipschitz f hf s w) ≤ W w - c₀ * s)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ R₀) :
    let b : ContDiffBump (0 : H) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
    let g : H → ℝ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
    ContDiff ℝ ∞ g ∧
      (∀ z ∈ Metric.closedBall x₀ (2 * R₀), |g z - W z| ≤ L * r) ∧
      (∀ z ∈ Metric.closedBall x₀ (2 * R₀), ⟪∇ g z, f z⟫_ℝ ≤ L * (K : ℝ) * r - c₀) := by
  set Φ := TauCeti.flowOfLipschitz f hf
  let b : ContDiffBump (0 : H) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let g : H → ℝ := b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
  have hg_smooth : ContDiff ℝ ∞ g :=
    b.hasCompactSupport_normed.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
      b.contDiff_normed hW_cont.locallyIntegrable
  have hg_approx : ∀ z ∈ Metric.closedBall x₀ (2 * R₀), |g z - W z| ≤ L * r := by
    intro z hz
    have hball_sub : Metric.ball z b.rOut ⊆ Metric.closedBall x₀ (4 * R₀) := fun w hw ↦ by
      rw [Metric.mem_closedBall]
      rw [Metric.mem_ball] at hw
      rw [Metric.mem_closedBall] at hz
      have hbr : b.rOut = r := rfl
      linarith [dist_triangle w z x₀]
    have hdist : dist (g z) (W z) ≤ L * r :=
      b.dist_normed_convolution_le hW_cont.aestronglyMeasurable fun w hw ↦ by
        rw [Real.dist_eq]
        have hw_lt : dist w z < r := by simpa [b] using Metric.mem_ball.mp hw
        have hsub : z ∈ Metric.closedBall x₀ (4 * R₀) :=
          Metric.closedBall_subset_closedBall (by linarith) hz
        exact (hW_lip w (hball_sub hw) z hsub).trans
          (mul_le_mul_of_nonneg_left hw_lt.le hL_nonneg)
    simpa [g, Real.dist_eq, b] using hdist
  have hg_deriv : ∀ z ∈ Metric.closedBall x₀ (2 * R₀),
      ⟪∇ g z, f z⟫_ℝ ≤ L * (K : ℝ) * r - c₀ := by
    intro z hz
    have hderiv0 : HasDerivAt (fun s : ℝ ↦ g (Φ s z)) ⟪∇ g z, f z⟫_ℝ 0 := by
      simpa [Φ] using
        hasDerivAt_comp_flow_of_contDiff hf (hg_smooth.of_le (WithTop.coe_le_coe.mpr le_top)) z 0
    have htend_lhs : Tendsto (fun s : ℝ ↦ (g (Φ s z) - g z) / s)
        (𝓝[>] 0) (𝓝 ⟪∇ g z, f z⟫_ℝ) := by
      have hs := hderiv0.tendsto_slope.mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)
      refine hs.congr fun s ↦ ?_
      simp [slope, Φ, div_eq_inv_mul]
    have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp ((K : ℝ) * s)) (K : ℝ) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (K : ℝ)).exp
      simpa using h1
    have htend_rhs : Tendsto
        (fun s : ℝ ↦ L * r * ((Real.exp ((K : ℝ) * s) - 1) / s) - c₀)
        (𝓝[>] 0) (𝓝 (L * (K : ℝ) * r - c₀)) := by
      have hs := hexp_deriv.tendsto_slope.mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)
      have hs' : Tendsto (fun s : ℝ ↦ (Real.exp ((K : ℝ) * s) - 1) / s)
          (𝓝[>] 0) (𝓝 (K : ℝ)) := by
        refine hs.congr fun s ↦ ?_
        simp [slope, div_eq_inv_mul]
      have hfull : Tendsto (fun s : ℝ ↦ L * r * ((Real.exp ((K : ℝ) * s) - 1) / s) - c₀)
          (𝓝[>] 0) (𝓝 (L * r * (K : ℝ) - c₀)) :=
        (hs'.const_mul (L * r)).sub_const c₀
      convert hfull using 2
      ring
    have hflow_cont : ContinuousAt (fun s : ℝ ↦ dist (Φ s z) z) 0 :=
      ((Φ.continuous continuous_id continuous_const).dist continuous_const).continuousAt
    have hflow_nhds : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (Φ s z) z < R₀ / 2 := by
      have h0 : dist (Φ 0 z) z < R₀ / 2 := by
        rw [Φ.map_zero_apply, dist_self]
        positivity
      exact (hflow_cont.tendsto.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds h0)
    have hexp_cont : ContinuousAt (fun s : ℝ ↦ (Real.exp ((K : ℝ) * s) - 1) * r) 0 := by
      fun_prop
    have hexp_nhds : ∀ᶠ s in 𝓝[>] (0 : ℝ), (Real.exp ((K : ℝ) * s) - 1) * r < R₀ / 2 := by
      have h0 : (Real.exp ((K : ℝ) * (0 : ℝ)) - 1) * r < R₀ / 2 := by
        simp only [mul_zero, Real.exp_zero, sub_self, zero_mul]
        positivity
      exact (hexp_cont.tendsto.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds h0)
    have hs_mem : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        s ∈ Set.Ioo 0 s₀ ∧ dist (Φ s z) z < R₀ / 2 ∧ (Real.exp ((K : ℝ) * s) - 1) * r < R₀ / 2 :=
      Filter.inter_mem (Ioo_mem_nhdsGT hs₀) (Filter.inter_mem hflow_nhds hexp_nhds)
    have hslope_le : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        (g (Φ s z) - g z) / s ≤ L * r * ((Real.exp ((K : ℝ) * s) - 1) / s) - c₀ := by
      refine hs_mem.mono fun s ⟨⟨hs_pos, hs_lt⟩, hfz_lt, hexp_lt⟩ ↦ ?_
      have hint_sub : g (Φ s z) - g z =
          ∫ t : H, b.normed volume t * (W (Φ s z - t) - W (z - t)) := by
        have hi1 : Integrable (fun t : H ↦ b.normed volume t * W (Φ s z - t)) volume :=
          (b.continuous_normed.mul
            (hW_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            b.hasCompactSupport_normed.mul_right
        have hi2 : Integrable (fun t : H ↦ b.normed volume t * W (z - t)) volume :=
          (b.continuous_normed.mul
            (hW_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
            b.hasCompactSupport_normed.mul_right
        calc
          g (Φ s z) - g z
              = (∫ t : H, b.normed volume t * W (Φ s z - t)) -
                  (∫ t : H, b.normed volume t * W (z - t)) := by
                simp only [g, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          _ = ∫ t : H, (b.normed volume t * W (Φ s z - t) -
                  b.normed volume t * W (z - t)) := (integral_sub hi1 hi2).symm
          _ = ∫ t : H, b.normed volume t * (W (Φ s z - t) - W (z - t)) := by
                refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
                ring
      have hpoint : ∀ t : H, b.normed volume t * (W (Φ s z - t) - W (z - t)) ≤
          b.normed volume t * (L * r * (Real.exp ((K : ℝ) * s) - 1) - c₀ * s) := by
        intro t
        by_cases ht : t ∈ Metric.ball (0 : H) b.rOut
        · have ht_norm : ‖t‖ < r := by simpa [b, dist_zero_right] using ht
          have hzt_mem : z - t ∈ Metric.closedBall x₀ (4 * R₀) := by
            rw [Metric.mem_closedBall] at hz ⊢
            calc
              dist (z - t) x₀ ≤ dist (z - t) z + dist z x₀ := dist_triangle _ _ _
              _ = ‖t‖ + dist z x₀ := by simp [dist_eq_norm]
              _ ≤ r + 2 * R₀ := add_le_add ht_norm.le hz
              _ ≤ 4 * R₀ := by linarith
          have hfsz_t_half : dist (Φ s z - t) x₀ ≤ (7 / 2 : ℝ) * R₀ := by
            rw [Metric.mem_closedBall] at hz
            calc
              dist (Φ s z - t) x₀ ≤ dist (Φ s z - t) (Φ s z) +
                  (dist (Φ s z) z + dist z x₀) := by
                linarith [dist_triangle (Φ s z - t) (Φ s z) x₀, dist_triangle (Φ s z) z x₀]
              _ = ‖t‖ + dist (Φ s z) z + dist z x₀ := by
                simp only [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                ring
              _ ≤ R₀ + R₀ / 2 + 2 * R₀ := by linarith [ht_norm.le, hfz_lt.le]
              _ = (7 / 2 : ℝ) * R₀ := by ring
          have hfsz_t_mem : Φ s z - t ∈ Metric.closedBall x₀ (4 * R₀) :=
            Metric.mem_closedBall.mpr (by linarith)
          have hgron : dist (Φ s z - t) (Φ s (z - t)) ≤
              (Real.exp ((K : ℝ) * s) - 1) * ‖t‖ := by
            have hgr := dist_le_of_approx_trajectories_ODE (v := fun _ ↦ f) (K := K)
              (a := 0) (b := s) (f := fun u ↦ Φ u z - t) (f' := fun u ↦ f (Φ u z))
              (εf := (K : ℝ) * ‖t‖) (g := fun u ↦ Φ u (z - t))
              (g' := fun u ↦ f (Φ u (z - t))) (εg := 0) (δ := 0)
              (fun _ ↦ hf)
              ((Φ.continuous continuous_id continuous_const).sub continuous_const).continuousOn
              (fun u _ ↦
                ((TauCeti.hasDerivAt_flowOfLipschitz hf z u).sub_const t).hasDerivWithinAt)
              (fun u _ ↦ by
                have h := hf.dist_le_mul (Φ u z) (Φ u z - t)
                simpa [dist_eq_norm] using h)
              (Φ.continuous continuous_id continuous_const).continuousOn
              (fun u _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hf (z - t) u).hasDerivWithinAt)
              (fun u _ ↦ by simp)
              (by simp [Φ]) s ⟨hs_pos.le, le_rfl⟩
            simp only [sub_zero, add_zero] at hgr
            by_cases hK0 : (K : ℝ) = 0
            · simp only [hK0, zero_mul, Real.exp_zero, sub_self, gronwallBound_K0, zero_add]
                at hgr ⊢
              exact hgr
            · simp only [gronwallBound_of_K_ne_0 hK0, zero_mul, zero_add] at hgr
              have hdiv : (K : ℝ) * ‖t‖ / (K : ℝ) = ‖t‖ := by field_simp
              rwa [hdiv, mul_comm] at hgr
          have hfs_zt_mem : Φ s (z - t) ∈ Metric.closedBall x₀ (4 * R₀) := by
            rw [Metric.mem_closedBall]
            have hgr_le : dist (Φ s z - t) (Φ s (z - t)) ≤ (Real.exp ((K : ℝ) * s) - 1) * r :=
              hgron.trans (mul_le_mul_of_nonneg_left ht_norm.le
                (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg K.coe_nonneg hs_pos.le))))
            linarith
              [dist_triangle (Φ s (z - t)) (Φ s z - t) x₀, dist_comm (Φ s (z - t)) (Φ s z - t)]
          have hW1 : W (Φ s z - t) - W (Φ s (z - t)) ≤
              L * r * (Real.exp ((K : ℝ) * s) - 1) := by
            have hL1 := hW_lip (Φ s z - t) hfsz_t_mem (Φ s (z - t)) hfs_zt_mem
            calc
              W (Φ s z - t) - W (Φ s (z - t))
                  ≤ |W (Φ s z - t) - W (Φ s (z - t))| := le_abs_self _
              _ ≤ L * dist (Φ s z - t) (Φ s (z - t)) := hL1
              _ ≤ L * ((Real.exp ((K : ℝ) * s) - 1) * ‖t‖) :=
                    mul_le_mul_of_nonneg_left hgron hL_nonneg
              _ ≤ L * ((Real.exp ((K : ℝ) * s) - 1) * r) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left ht_norm.le
                        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg K.coe_nonneg hs_pos.le))))
                      hL_nonneg
              _ = L * r * (Real.exp ((K : ℝ) * s) - 1) := by ring
          have hW2 : W (Φ s (z - t)) ≤ W (z - t) - c₀ * s :=
            hW_dec (z - t) hzt_mem s ⟨hs_pos.le, hs_lt.le⟩
          refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed t)
          linarith
        · have hb0 : b.normed volume t = 0 := by
            by_contra hne
            exact ht (b.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
          simp [hb0]
      have hi_lhs : Integrable (fun t : H ↦ b.normed volume t * (W (Φ s z - t) - W (z - t)))
          volume :=
        (b.continuous_normed.mul ((hW_cont.comp (continuous_const.sub continuous_id)).sub
          (hW_cont.comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
          b.hasCompactSupport_normed.mul_right
      have hi_rhs : Integrable (fun t : H ↦
          b.normed volume t * (L * r * (Real.exp ((K : ℝ) * s) - 1) - c₀ * s)) volume :=
        b.integrable_normed.mul_const _
      have hint_le : (∫ t : H, b.normed volume t * (W (Φ s z - t) - W (z - t))) ≤
          L * r * (Real.exp ((K : ℝ) * s) - 1) - c₀ * s := by
        calc
          (∫ t : H, b.normed volume t * (W (Φ s z - t) - W (z - t)))
              ≤ ∫ t : H, b.normed volume t *
                  (L * r * (Real.exp ((K : ℝ) * s) - 1) - c₀ * s) :=
                integral_mono hi_lhs hi_rhs hpoint
          _ = (∫ t : H, b.normed volume t) *
                  (L * r * (Real.exp ((K : ℝ) * s) - 1) - c₀ * s) :=
                integral_mul_const _ _
          _ = L * r * (Real.exp ((K : ℝ) * s) - 1) - c₀ * s := by
                rw [b.integral_normed, one_mul]
      rw [hint_sub, div_le_iff₀ hs_pos]
      calc
        ∫ t : H, b.normed volume t * (W (Φ s z - t) - W (z - t))
            ≤ L * r * (Real.exp ((K : ℝ) * s) - 1) - c₀ * s := hint_le
        _ = (L * r * ((Real.exp ((K : ℝ) * s) - 1) / s) - c₀) * s := by
              field_simp
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hslope_le
  exact ⟨hg_smooth, hg_approx, hg_deriv⟩

end LocallyLipschitzConstruction

end Papers.arxiv_2507_02918

