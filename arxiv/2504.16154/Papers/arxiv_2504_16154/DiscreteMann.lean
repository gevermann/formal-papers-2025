module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of a
   perturbed one dimensional Mann's process", arXiv:2504.16154 (v2),
   https://arxiv.org/abs/2504.16154v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16154.DiscreteOmegaLimit

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence of the Perturbed Discrete Mann Process

This module formalizes the discrete-time fixed-point convergence theorems for Mann's iterative
process and its additive-perturbation generalization on $[0, 1]$.

## Main declarations

- `mannSeq`, `krasnoselskiiAvg_real_apply`, `mannSeq_mem_Icc`: the unperturbed Mann iteration
  $x_{n+1} = \frac{n}{n+1} x_n + \frac{1}{n+1} f(x_n)$ realized as Krasnoselskii averaging with
  weight $\frac{1}{n+1}$, and invariance of $[0, 1]$.
- `mannPerturbed_tendsto_fixedPoint`: convergence of any $[0, 1]$-valued sequence
  $x_{n+1} = (1 - \theta_n) x_n + \theta_n f(x_n) + r_n$ to a fixed point of $f$ when
  $f : [0, 1] \to [0, 1]$ is continuous, $\theta_n \in [0, 1]$ satisfies $\theta_n \to 0$ and
  $\sum_{n=0}^\infty \theta_n = \infty$, and $\sum_{n=0}^\infty r_n$ converges conditionally.
  The redundant ratio assumption $r_n / \theta_n \to 0$ is omitted by estimating crossing blocks
  via Cauchy bounds on the partial sums of $r_n$.
- `mann_tendsto_fixedPoint`: Franks–Marzec convergence of the unperturbed Mann iteration for every
  continuous self-map $f : [0, 1] \to [0, 1]$ and $x_0 \in [0, 1]$.
- `mann_tendsto_unique_fixedPoint_direct` and `mann_tendsto_unique_fixedPoint`: Mann's 1953
  unique-fixed-point convergence theorem proved directly via intermediate-value sign separation,
  plus `mann_tendsto_unique_fixedPoint_of_th02`.
- `mannPerturbed_witness`, `mann_unique_fixedPoint_witness`: concrete non-vacuity witnesses.

## Source correspondence

- `GJM_2026.tex` (`arXiv:2504.16154v2`), Section 1 Theorem 1.1, Theorem 1.2, Theorem 1.3, Section 2
  (proof of Theorem 1.3), and Section 5 Appendix (direct proof of Theorem 1.1).
-/

public section

namespace Papers.arxiv_2504_16154

open Filter Set
open scoped Topology BigOperators

section MannIteration

/-- The unperturbed discrete Mann iterative sequence $x_0 \in \mathbb{R}$,
$x_{n+1} = \frac{n}{n+1} x_n + \frac{1}{n+1} f(x_n)$ for $f : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def mannSeq (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  Nat.rec x₀ fun n prev ↦ (n : ℝ) / (n + 1 : ℝ) * prev + (1 / (n + 1 : ℝ)) * f prev

/-- Definitional equality for `mannSeq`. -/
theorem mannSeq_def (f : ℝ → ℝ) (x₀ : ℝ) :
    mannSeq f x₀ =
      Nat.rec x₀ fun n prev ↦ (n : ℝ) / (n + 1 : ℝ) * prev + (1 / (n + 1 : ℝ)) * f prev := by
  rfl

/-- Initial value of the Mann iteration sequence `mannSeq`. -/
@[simp]
theorem mannSeq_zero (f : ℝ → ℝ) (x₀ : ℝ) : mannSeq f x₀ 0 = x₀ := by rfl

/-- Step recurrence of the Mann iteration sequence `mannSeq`. -/
@[simp]
theorem mannSeq_succ (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    mannSeq f x₀ (n + 1) =
      (n : ℝ) / (n + 1 : ℝ) * mannSeq f x₀ n + (1 / (n + 1 : ℝ)) * f (mannSeq f x₀ n) := by
  rfl

/-- Scalar evaluation formula for `krasnoselskiiAvg` on $\mathbb{R}$. -/
theorem krasnoselskiiAvg_real_apply (t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    krasnoselskiiAvg t f x = (1 - t) * x + t * f x := rfl

/-- Each step of `mannSeq` is the Krasnoselskii average with weight $\frac{1}{n+1}$. -/
theorem mannSeq_succ_eq_krasnoselskiiAvg (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    mannSeq f x₀ (n + 1) = krasnoselskiiAvg (1 / (n + 1 : ℝ)) f (mannSeq f x₀ n) := by
  rw [mannSeq_succ, krasnoselskiiAvg_real_apply]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [hpos.ne']
  ring

/-- If $f$ maps $[0, 1]$ into $[0, 1]$ and $x_0 \in [0, 1]$, then the entire Mann sequence
remains in $[0, 1]$. -/
theorem mannSeq_mem_Icc {f : ℝ → ℝ} (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) : ∀ n, mannSeq f x₀ n ∈ Icc 0 1
  | 0 => hx₀
  | n + 1 => by
      rw [mannSeq_succ_eq_krasnoselskiiAvg]
      have hwt : (1 / (n + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by positivity)⟩
      exact mapsTo_krasnoselskiiAvg (convex_Icc (0 : ℝ) 1) hf_maps hwt
        (mannSeq_mem_Icc hf_maps hx₀ n)

end MannIteration

section PerturbedMannConvergence

private lemma sum_Ico_sub_succ (x : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (x (k + 1) - x k) = x n - x m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma tendsto_zero_of_partial_sums {r : ℕ → ℝ}
    (hr_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, r n) atTop (𝓝 L)) :
    Tendsto r atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hr_conv
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, r n
  have hS := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  rw [sub_self] at hS
  exact hS.congr fun n ↦ by dsimp [S]; rw [Finset.sum_range_succ]; ring

private lemma exists_tail_sum_abs_lt {r : ℕ → ℝ}
    (hr_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, r n) atTop (𝓝 L))
    {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ ⦃M N : ℕ⦄, N₀ ≤ M → M ≤ N → |∑ n ∈ Finset.Ico M N, r n| < η := by
  obtain ⟨L, hL⟩ := hr_conv
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL (η / 2) (half_pos hη)
  refine ⟨N₀, fun M N hNM hMN ↦ ?_⟩
  rw [Finset.sum_Ico_eq_sub _ hMN]
  have hN := hN₀ N (hNM.trans hMN)
  have hM := hN₀ M hNM
  rw [Real.dist_eq] at hN hM
  calc
    |(∑ k ∈ Finset.range N, r k) - ∑ k ∈ Finset.range M, r k|
        = |((∑ k ∈ Finset.range N, r k) - L) - ((∑ k ∈ Finset.range M, r k) - L)| := by ring_nf
    _ ≤ |(∑ k ∈ Finset.range N, r k) - L| + |(∑ k ∈ Finset.range M, r k) - L| := abs_sub _ _
    _ < η / 2 + η / 2 := add_lt_add hN hM
    _ = η := add_halves η

private lemma tendsto_succ_sub_zero {f : ℝ → ℝ} {θ x r : ℕ → ℝ}
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) (hθ_mem : ∀ n, θ n ∈ Icc 0 1)
    (hx_mem : ∀ n, x n ∈ Icc 0 1)
    (hx_rec : ∀ n, x (n + 1) = (1 - θ n) * x n + θ n * f (x n) + r n)
    (hθ_tendsto : Tendsto θ atTop (𝓝 0))
    (hr_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, r n) atTop (𝓝 L)) :
    Tendsto (fun n ↦ x (n + 1) - x n) atTop (𝓝 0) := by
  have hmul : Tendsto (fun n ↦ θ n * (f (x n) - x n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hθ_tendsto
    have hfx := hf_maps (hx_mem n)
    have hx := hx_mem n
    have habs : |f (x n) - x n| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hfx.1, hx.2], by linarith [hfx.2, hx.1]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_mem n).1]
    exact mul_le_of_le_one_right (hθ_mem n).1 habs
  have hsum := hmul.add (tendsto_zero_of_partial_sums hr_conv)
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by rw [hx_rec n]; ring

private lemma reflect_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (fun z ↦ 1 - f (1 - z)) (Icc 0 1) :=
  continuousOn_const.sub (hf.comp (continuousOn_const.sub continuousOn_id) fun _ hz ↦
    ⟨by linarith [hz.2], by linarith [hz.1]⟩)

private lemma reflect_mapsTo {f : ℝ → ℝ} (hf : MapsTo f (Icc 0 1) (Icc 0 1)) :
    MapsTo (fun z ↦ 1 - f (1 - z)) (Icc 0 1) (Icc 0 1) := fun z hz ↦ by
  have hz' : 1 - z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hfz := hf hz'
  exact ⟨by linarith [hfz.2], by linarith [hfz.1]⟩

private lemma reflect_mem_Icc {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc 0 1) (n : ℕ) :
    1 - x n ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [(hx n).2], by linarith [(hx n).1]⟩

private lemma reflect_rec {f : ℝ → ℝ} {θ x r : ℕ → ℝ}
    (hx_rec : ∀ n, x (n + 1) = (1 - θ n) * x n + θ n * f (x n) + r n) (n : ℕ) :
    1 - x (n + 1) = (1 - θ n) * (1 - x n) + θ n * (1 - f (1 - (1 - x n))) + (-r n) := by
  rw [sub_sub_cancel, hx_rec n]; ring

private lemma reflect_sum_conv {r : ℕ → ℝ}
    (hr_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, r n) atTop (𝓝 L)) :
    ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (-r n)) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := hr_conv
  exact ⟨-L, by simpa only [Finset.sum_neg_distrib] using hL.neg⟩

private lemma reflect_seqOmegaLimit {x : ℕ → ℝ} {a b : ℝ} (hω : seqOmegaLimit x = Icc a b) :
    seqOmegaLimit (fun n ↦ 1 - x n) = Icc (1 - b) (1 - a) := by
  ext z
  rw [mem_seqOmegaLimit_iff_exists_subseq]
  have hiff : (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto ((fun n ↦ 1 - x n) ∘ φ) atTop (𝓝 z)) ↔
      1 - z ∈ seqOmegaLimit x := by
    rw [mem_seqOmegaLimit_iff_exists_subseq]
    refine ⟨fun ⟨φ, hφ, hlim⟩ ↦ ⟨φ, hφ, ?_⟩, fun ⟨φ, hφ, hlim⟩ ↦ ⟨φ, hφ, ?_⟩⟩
    · exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim).congr fun k ↦ by dsimp; ring
    · have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
      rw [sub_sub_cancel] at h
      exact h
  rw [hiff, hω, mem_Icc, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma le_of_mem_Ioo_seqOmegaLimit {f : ℝ → ℝ} {θ x r : ℕ → ℝ} {a b w : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hθ_mem : ∀ n, θ n ∈ Icc 0 1) (hx_mem : ∀ n, x n ∈ Icc 0 1)
    (hx_rec : ∀ n, x (n + 1) = (1 - θ n) * x n + θ n * f (x n) + r n)
    (hθ_tendsto : Tendsto θ atTop (𝓝 0))
    (hr_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, r n) atTop (𝓝 L))
    (hω : seqOmegaLimit x = Icc a b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hw : w ∈ Ioo a b) :
    f w ≤ w := by
  classical
  by_contra hlt
  push Not at hlt
  have hw01 : w ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hw.1, hw.2.trans_le hb1⟩
  have hpos_nhds : {z : ℝ | 0 < f z - z} ∈ 𝓝 w :=
    ((hf_cont.continuousAt (Icc_mem_nhds hw01.1 hw01.2)).sub continuousAt_id).eventually
      (Ioi_mem_nhds (sub_pos.mpr hlt))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hpos_nhds (Ioo_mem_nhds hw.1 hw.2))
  let δ : ℝ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  have hIcc_sub : Icc (w - δ) (w + δ) ⊆ {z : ℝ | 0 < f z - z} ∩ Ioo a b := fun z hz ↦ by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [δ] at hz
    constructor <;> linarith [hz.1, hz.2]
  have hw_plus_mem : w + δ ∈ seqOmegaLimit x := by
    rw [hω]; exact Ioo_subset_Icc_self (hIcc_sub (right_mem_Icc.mpr (by linarith))).2
  have hw_minus_mem : w - δ ∈ seqOmegaLimit x := by
    rw [hω]; exact Ioo_subset_Icc_self (hIcc_sub (left_mem_Icc.mpr (by linarith))).2
  have hdiff := tendsto_succ_sub_zero hf_maps hθ_mem hx_mem hx_rec hθ_tendsto hr_conv
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hdiff (δ / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_tail_sum_abs_lt hr_conv (by positivity : 0 < δ / 3)
  obtain ⟨n₁, hn₁_ge, hn₁_lt⟩ :=
    mem_seqOmegaLimit_iff_forall_abs_sub_lt.mp hw_plus_mem (δ / 3) (by positivity) (max N₁ N₂)
  obtain ⟨n₂, hn₂_ge, hn₂_lt⟩ :=
    mem_seqOmegaLimit_iff_forall_abs_sub_lt.mp hw_minus_mem (δ / 3) (by positivity) (n₁ + 1)
  have hx₁_gt : w + 2 * δ / 3 < x n₁ := by linarith [(abs_lt.mp hn₁_lt).1]
  have hx₂_lt : x n₂ < w - 2 * δ / 3 := by linarith [(abs_lt.mp hn₂_lt).2]
  let P_hit : ℕ → Prop := fun j ↦ n₁ ≤ j ∧ x j ≤ w - 2 * δ / 3
  have hex_hit : ∃ j, P_hit j := ⟨n₂, by omega, hx₂_lt.le⟩
  let k : ℕ := Nat.find hex_hit
  have hk_spec : P_hit k := Nat.find_spec hex_hit
  have hk_gt : n₁ < k := by
    rcases eq_or_lt_of_le hk_spec.1 with h_eq | h_lt
    · exfalso; have := h_eq ▸ hk_spec.2; linarith
    · exact h_lt
  have hk_min : ∀ ⦃j⦄, n₁ ≤ j → j < k → w - 2 * δ / 3 < x j := by
    intro j hjn hj_lt; by_contra hle; push Not at hle
    exact Nat.find_min hex_hit hj_lt ⟨hjn, hle⟩
  let A : Finset ℕ := (Finset.Ico n₁ k).filter (fun j ↦ w + 2 * δ / 3 ≤ x j)
  have hA_ne : A.Nonempty :=
    ⟨n₁, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hk_gt⟩, hx₁_gt.le⟩⟩
  let m : ℕ := A.max' hA_ne
  have hm_mem : m ∈ A := Finset.max'_mem A hA_ne
  have hm_ge_n₁ : n₁ ≤ m := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm_mem).1).1
  have hm_lt_k : m < k := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm_mem).1).2
  have hxm_ge : w + 2 * δ / 3 ≤ x m := (Finset.mem_filter.mp hm_mem).2
  have hxm_succ_lt : x (m + 1) < w + 2 * δ / 3 := by
    by_cases hmk : m + 1 = k
    · rw [hmk]; linarith [hk_spec.2]
    · by_contra hge; push Not at hge
      have hm1_mem : m + 1 ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, Nat.lt_of_le_of_ne hm_lt_k hmk⟩, hge⟩
      have := Finset.le_max' A (m + 1) hm1_mem; omega
  have hm_step : |x (m + 1) - x m| < δ / 3 := by
    simpa [Real.dist_eq] using hN₁ m ((le_max_left N₁ N₂).trans (hn₁_ge.trans hm_ge_n₁))
  have hxm_lt : x m < w + δ := by linarith [(abs_lt.mp hm_step).1]
  have hx_in_band : ∀ j ∈ Finset.Ico m k, x j ∈ Icc (w - δ) (w + δ) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    rcases eq_or_lt_of_le hj.1 with rfl | hmj
    · exact ⟨by linarith, hxm_lt.le⟩
    · have hj_gt : w - 2 * δ / 3 < x j := hk_min (hm_ge_n₁.trans hj.1) hj.2
      have hj_lt : x j < w + 2 * δ / 3 := by
        by_contra hge; push Not at hge
        have := Finset.le_max' A j (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨hm_ge_n₁.trans hj.1, hj.2⟩, hge⟩)
        omega
      exact ⟨by linarith, by linarith⟩
  have hstep_ge : ∀ j ∈ Finset.Ico m k, r j ≤ x (j + 1) - x j := fun j hj ↦ by
    have hprod := mul_nonneg (hθ_mem j).1 (hIcc_sub (hx_in_band j hj)).1.le
    rw [hx_rec j]; linarith
  have hsum_le : ∑ j ∈ Finset.Ico m k, r j ≤ x k - x m := by
    calc
      ∑ j ∈ Finset.Ico m k, r j
          ≤ ∑ j ∈ Finset.Ico m k, (x (j + 1) - x j) := Finset.sum_le_sum hstep_ge
      _ = x k - x m := sum_Ico_sub_succ x hm_lt_k.le
  have htail := hN₂ ((le_max_right N₁ N₂).trans (hn₁_ge.trans hm_ge_n₁)) hm_lt_k.le
  linarith [(abs_lt.mp htail).1, hk_spec.2]

private lemma eq_of_mem_Ioo_seqOmegaLimit {f : ℝ → ℝ} {θ x r : ℕ → ℝ} {a b w : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hθ_mem : ∀ n, θ n ∈ Icc 0 1) (hx_mem : ∀ n, x n ∈ Icc 0 1)
    (hx_rec : ∀ n, x (n + 1) = (1 - θ n) * x n + θ n * f (x n) + r n)
    (hθ_tendsto : Tendsto θ atTop (𝓝 0))
    (hr_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, r n) atTop (𝓝 L))
    (hω : seqOmegaLimit x = Icc a b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hw : w ∈ Ioo a b) :
    f w = w := by
  have hle := le_of_mem_Ioo_seqOmegaLimit hf_cont hf_maps hθ_mem hx_mem hx_rec hθ_tendsto
    hr_conv hω ha0 hb1 hw
  have hge : w ≤ f w := by
    have hrefl := le_of_mem_Ioo_seqOmegaLimit (w := 1 - w)
      (reflect_continuousOn hf_cont) (reflect_mapsTo hf_maps) hθ_mem
      (reflect_mem_Icc hx_mem) (reflect_rec hx_rec) hθ_tendsto (reflect_sum_conv hr_conv)
      (reflect_seqOmegaLimit hω) (by linarith) (by linarith)
      ⟨by linarith [hw.2], by linarith [hw.1]⟩
    rw [sub_sub_cancel] at hrefl; linarith
  exact le_antisymm hle hge

private lemma le_of_tendsto_fixedPt_side {f : ℝ → ℝ} {θ x r : ℕ → ℝ} {p : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hθ_mem : ∀ n, θ n ∈ Icc 0 1)
    (hx_mem : ∀ n, x n ∈ Icc 0 1)
    (hx_rec : ∀ n, x (n + 1) = (1 - θ n) * x n + θ n * f (x n) + r n)
    (hθ_div : ¬ ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, θ n) atTop (𝓝 L))
    (hr_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, r n) atTop (𝓝 L))
    (hp : p ∈ Icc 0 1) (hx_lim : Tendsto x atTop (𝓝 p)) : f p ≤ p := by
  by_contra hlt
  push Not at hlt
  let β : ℝ := (f p - p) / 2
  have hβ : 0 < β := by dsimp [β]; linarith
  have hx_within : Tendsto x atTop (𝓝[Icc 0 1] p) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_lim (Eventually.of_forall hx_mem)
  have hfx_lim : Tendsto (fun n ↦ f (x n) - x n) atTop (𝓝 (f p - p)) :=
    ((hf_cont.continuousWithinAt hp).tendsto.comp hx_within).sub hx_lim
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp
    (hfx_lim (Ioi_mem_nhds (show β < f p - p by dsimp [β]; linarith)))
  obtain ⟨p₁, hp₁⟩ := exists_tail_sum_abs_lt hr_conv zero_lt_one
  let P : ℕ := max p₀ p₁
  have htail_bound : ∀ N ≥ P, ∑ n ∈ Finset.Ico P N, θ n ≤ 2 / β := fun N hPN ↦ by
    have hstep : ∀ n ∈ Finset.Ico P N, β * θ n + r n ≤ x (n + 1) - x n := fun n hn ↦ by
      have hfn := (hp₀ n ((le_max_left p₀ p₁).trans (Finset.mem_Ico.mp hn).1)).le
      have hprod := mul_le_mul_of_nonneg_left hfn (hθ_mem n).1
      rw [mul_comm] at hprod; rw [hx_rec n]; linarith
    have hsum : β * (∑ n ∈ Finset.Ico P N, θ n) + ∑ n ∈ Finset.Ico P N, r n ≤ x N - x P := by
      calc
        β * (∑ n ∈ Finset.Ico P N, θ n) + ∑ n ∈ Finset.Ico P N, r n
            = ∑ n ∈ Finset.Ico P N, (β * θ n + r n) := by
                rw [Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ∑ n ∈ Finset.Ico P N, (x (n + 1) - x n) := Finset.sum_le_sum hstep
        _ = x N - x P := sum_Ico_sub_succ x hPN
    have hr_tail := hp₁ (le_max_right p₀ p₁) hPN
    have hx_diff_le : x N - x P ≤ 1 := by linarith [(hx_mem N).2, (hx_mem P).1]
    exact (le_div_iff₀' hβ).mpr (by linarith [(abs_lt.mp hr_tail).1])
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range N, θ n
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun n ↦ by
    dsimp [S]; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hθ_mem n).1
  have hS_bdd : BddAbove (range S) := by
    refine ⟨S P + 2 / β, ?_⟩
    rintro _ ⟨N, rfl⟩
    rcases le_total N P with hNP | hPN
    · exact (hS_mono hNP).trans (le_add_of_nonneg_right (by positivity))
    · dsimp [S]; rw [← Finset.sum_range_add_sum_Ico θ hPN]
      linarith [htail_bound N hPN]
  exact hθ_div ⟨⨆ N, S N, tendsto_atTop_ciSup hS_mono hS_bdd⟩

/-- Convergence theorem for the perturbed discrete Mann process: if $f : [0, 1] \to [0, 1]$ is
continuous, $\theta_n \in [0, 1]$ satisfies $\theta_n \to 0$ and $\sum_{n=0}^\infty \theta_n$
diverges, $\sum_{n=0}^\infty r_n$ converges conditionally, and $x_n \in [0, 1]$ satisfies
$x_{n+1} = (1 - \theta_n) x_n + \theta_n f(x_n) + r_n$, then $x_n$ converges to a fixed point of
$f$ in $[0, 1]$. -/
theorem mannPerturbed_tendsto_fixedPoint
    {f : ℝ → ℝ} {θ x r : ℕ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    (hθ_mem : ∀ n, θ n ∈ Icc 0 1) (hx_mem : ∀ n, x n ∈ Icc 0 1)
    (hx_rec : ∀ n, x (n + 1) = (1 - θ n) * x n + θ n * f (x n) + r n)
    (hθ_tendsto : Tendsto θ atTop (𝓝 0))
    (hθ_div : ¬ ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, θ n) atTop (𝓝 L))
    (hr_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, r n) atTop (𝓝 L)) :
    ∃ p ∈ Icc (0 : ℝ) 1, Function.IsFixedPt f p ∧ Tendsto x atTop (𝓝 p) := by
  have hdiff := tendsto_succ_sub_zero hf_maps hθ_mem hx_mem hx_rec hθ_tendsto hr_conv
  obtain ⟨a, b, ha0, hab, hb1, hω⟩ :=
    exists_Icc_subset_Icc_eq_seqOmegaLimit_of_mem_Icc_of_tendsto_succ_sub hx_mem hdiff
  have ha_eq_b : a = b := by
    by_contra hne
    have hab_lt : a < b := lt_of_le_of_ne hab hne
    let c : ℝ := (a + b) / 2
    let α : ℝ := (b - a) / 8
    have hα : 0 < α := by dsimp [α]; linarith
    have hband_sub : Icc (c - 2 * α) (c + 2 * α) ⊆ Ioo a b := fun z hz ↦
      ⟨by dsimp [c, α] at hz; linarith [hz.1], by dsimp [c, α] at hz; linarith [hz.2]⟩
    obtain ⟨N₀, hN₀⟩ := exists_tail_sum_abs_lt hr_conv hα
    have hc_mem : c ∈ seqOmegaLimit x := by
      rw [hω]; exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    have ha_mem : a ∈ seqOmegaLimit x := by rw [hω]; exact left_mem_Icc.mpr hab
    obtain ⟨m₀, hm₀_ge, hm₀_lt⟩ :=
      mem_seqOmegaLimit_iff_forall_abs_sub_lt.mp hc_mem α hα N₀
    obtain ⟨m₂, hm₂_ge, hm₂_lt⟩ :=
      mem_seqOmegaLimit_iff_forall_abs_sub_lt.mp ha_mem α hα (m₀ + 1)
    have hm₂_out : x m₂ ∉ Icc (c - 2 * α) (c + 2 * α) := fun hmem ↦ by
      have hxm₂_lt : x m₂ < a + α := by linarith [(abs_lt.mp hm₂_lt).2]
      dsimp [c, α] at hmem hxm₂_lt; linarith [hmem.1]
    let P_out : ℕ → Prop := fun k ↦ m₀ ≤ k ∧ x k ∉ Icc (c - 2 * α) (c + 2 * α)
    classical
    have hex_out : ∃ k, P_out k := ⟨m₂, by omega, hm₂_out⟩
    let m₁ : ℕ := Nat.find hex_out
    have hm₁_spec : P_out m₁ := Nat.find_spec hex_out
    have hm₀_in : x m₀ ∈ Icc (c - 2 * α) (c + 2 * α) := by
      have := abs_lt.mp hm₀_lt; exact ⟨by linarith, by linarith⟩
    have hm₀_lt_m₁ : m₀ < m₁ := by
      rcases eq_or_lt_of_le hm₁_spec.1 with h_eq | h_lt
      · exact False.elim (hm₁_spec.2 (h_eq ▸ hm₀_in))
      · exact h_lt
    have hstep_eq : ∀ n ∈ Finset.Ico m₀ m₁, x (n + 1) - x n = r n := fun n hn ↦ by
      rw [Finset.mem_Ico] at hn
      have hn_in : x n ∈ Icc (c - 2 * α) (c + 2 * α) := by
        by_contra hnot; exact Nat.find_min hex_out hn.2 ⟨hn.1, hnot⟩
      have hfix := eq_of_mem_Ioo_seqOmegaLimit hf_cont hf_maps hθ_mem hx_mem hx_rec hθ_tendsto
        hr_conv hω ha0 hb1 (hband_sub hn_in)
      rw [hx_rec n, hfix]; ring
    have hdiff_sum : x m₁ - x m₀ = ∑ n ∈ Finset.Ico m₀ m₁, r n := by
      calc
        x m₁ - x m₀ = ∑ n ∈ Finset.Ico m₀ m₁, (x (n + 1) - x n) :=
          (sum_Ico_sub_succ x hm₀_lt_m₁.le).symm
        _ = ∑ n ∈ Finset.Ico m₀ m₁, r n := Finset.sum_congr rfl hstep_eq
    have htail : |x m₁ - x m₀| < α := hdiff_sum ▸ hN₀ hm₀_ge hm₀_lt_m₁.le
    have hm₁_in : x m₁ ∈ Icc (c - 2 * α) (c + 2 * α) := by
      have h1 := abs_lt.mp htail; have h2 := abs_lt.mp hm₀_lt
      exact ⟨by linarith, by linarith⟩
    exact hm₁_spec.2 hm₁_in
  subst ha_eq_b
  have hx_lim : Tendsto x atTop (𝓝 a) :=
    tendsto_of_seqOmegaLimit_eq_singleton (isBounded_range_of_mem_Icc hx_mem)
      (by simpa [Icc_self] using hω)
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha0, hb1⟩
  have hle := le_of_tendsto_fixedPt_side hf_cont hθ_mem hx_mem hx_rec hθ_div hr_conv ha_mem hx_lim
  have hge : a ≤ f a := by
    have hrefl := le_of_tendsto_fixedPt_side
      (reflect_continuousOn hf_cont) hθ_mem (reflect_mem_Icc hx_mem) (reflect_rec hx_rec)
      hθ_div (reflect_sum_conv hr_conv) ⟨by linarith, by linarith⟩
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hx_lim)
    rw [sub_sub_cancel] at hrefl; linarith
  exact ⟨a, ha_mem, le_antisymm hle hge, hx_lim⟩

/-- Franks–Marzec convergence theorem: for any continuous map $f : [0, 1] \to [0, 1]$ and any
initial point $x_0 \in [0, 1]$, the unperturbed Mann sequence `mannSeq f x₀` converges to a
fixed point of $f$ in $[0, 1]$. -/
theorem mann_tendsto_fixedPoint {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    ∃ p ∈ Icc (0 : ℝ) 1, Function.IsFixedPt f p ∧ Tendsto (mannSeq f x₀) atTop (𝓝 p) := by
  let θ : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hθ_mem : ∀ n, θ n ∈ Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hx_rec : ∀ n,
      mannSeq f x₀ (n + 1) = (1 - θ n) * mannSeq f x₀ n + θ n * f (mannSeq f x₀ n) + 0 :=
    fun n ↦ by rw [mannSeq_succ_eq_krasnoselskiiAvg, krasnoselskiiAvg_real_apply, add_zero]
  have hθ_div : ¬ ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, θ n) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop L hL
  exact mannPerturbed_tendsto_fixedPoint hf_cont hf_maps hθ_mem
    (mannSeq_mem_Icc hf_maps hx₀) hx_rec tendsto_one_div_add_atTop_nhds_zero_nat hθ_div
    ⟨0, by simp⟩

end PerturbedMannConvergence

section UniqueFixedPointAnnex

private lemma not_tendsto_harmonic_upper {x : ℕ → ℝ} (hx_mem : ∀ n, x n ∈ Icc 0 1)
    {n₀ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ m ≥ n₀, x (m + 1) - x m ≤ -(δ / (m + 1 : ℝ))) : False := by
  have hbound : ∀ N ≥ n₀, ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) ≤
      (∑ m ∈ Finset.range n₀, (1 / (m + 1 : ℝ))) + 1 / δ := fun N hN ↦ by
    have hsum_le : ∑ m ∈ Finset.Ico n₀ N, (x (m + 1) - x m) ≤
        -δ * ∑ m ∈ Finset.Ico n₀ N, (1 / (m + 1 : ℝ)) := by
      calc
        ∑ m ∈ Finset.Ico n₀ N, (x (m + 1) - x m)
            ≤ ∑ m ∈ Finset.Ico n₀ N, (-(δ / (m + 1 : ℝ))) :=
              Finset.sum_le_sum fun m hm ↦ hstep m (Finset.mem_Ico.mp hm).1
        _ = -δ * ∑ m ∈ Finset.Ico n₀ N, (1 / (m + 1 : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [sum_Ico_sub_succ x hN] at hsum_le
    have hx_le : x n₀ - x N ≤ 1 := by linarith [(hx_mem n₀).2, (hx_mem N).1]
    have htail_le : ∑ m ∈ Finset.Ico n₀ N, (1 / (m + 1 : ℝ)) ≤ 1 / δ :=
      (le_div_iff₀' hδ).mpr (by linarith)
    rw [← Finset.sum_range_add_sum_Ico (fun m ↦ 1 / (m + 1 : ℝ)) hN]
    linarith
  let M : ℝ := (∑ m ∈ Finset.range n₀, (1 / (m + 1 : ℝ))) + 1 / δ
  have hM_all : ∀ N : ℕ, ∑ m ∈ Finset.range N, (1 / (m + 1 : ℝ)) ≤ M := fun N ↦ by
    rcases le_total N n₀ with hNn₀ | hn₀N
    · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNn₀)
        fun _ _ _ ↦ by positivity).trans (le_add_of_nonneg_right (by positivity))
    · exact hbound N hn₀N
  obtain ⟨N, hN_gt⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop M)).exists
  linarith [hM_all N]

private lemma annex_sign_left {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) {p : ℝ} (hp : p ∈ Icc 0 1)
    (huniq : ∀ q ∈ Icc 0 1, Function.IsFixedPt f q → q = p) :
    ∀ z ∈ Ico (0 : ℝ) p, 0 < f z - z := by
  intro z hz
  let g : ℝ → ℝ := fun t ↦ f t - t
  have hg_cont : ContinuousOn g (Icc 0 1) := hf_cont.sub continuousOn_id
  have hg_ne : ∀ q ∈ Icc (0 : ℝ) 1, q ≠ p → g q ≠ 0 := fun q hq hqp hgq ↦
    hqp (huniq q hq (sub_eq_zero.mp hgq))
  have hz_ne := hg_ne z ⟨hz.1, hz.2.le.trans hp.2⟩ hz.2.ne
  have hg0 : 0 ≤ g 0 := by dsimp [g]; linarith [(hf_maps (left_mem_Icc.mpr zero_le_one)).1]
  have h0_pos : 0 < g 0 := lt_of_le_of_ne hg0
    (hg_ne 0 (left_mem_Icc.mpr zero_le_one) (hz.1.trans_lt hz.2).ne).symm
  by_contra hle; push Not at hle
  have hg0z := hg_cont.mono (Icc_subset_Icc le_rfl (hz.2.le.trans hp.2))
  obtain ⟨q, hq_mem, hqg⟩ :=
    intermediate_value_Icc' hz.1 hg0z ⟨(lt_of_le_of_ne hle hz_ne).le, h0_pos.le⟩
  have hq_eq := huniq q ⟨hq_mem.1, hq_mem.2.trans (hz.2.le.trans hp.2)⟩ (sub_eq_zero.mp hqg)
  linarith [hq_mem.2, hz.2]

private lemma annex_sign_right {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc 0 1))
    (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1)) {p : ℝ} (hp : p ∈ Icc 0 1)
    (huniq : ∀ q ∈ Icc 0 1, Function.IsFixedPt f q → q = p) :
    ∀ z ∈ Ioc p (1 : ℝ), f z - z < 0 := by
  intro z hz
  let g : ℝ → ℝ := fun t ↦ f t - t
  have hg_cont : ContinuousOn g (Icc 0 1) := hf_cont.sub continuousOn_id
  have hg_ne : ∀ q ∈ Icc (0 : ℝ) 1, q ≠ p → g q ≠ 0 := fun q hq hqp hgq ↦
    hqp (huniq q hq (sub_eq_zero.mp hgq))
  have hz_ne := hg_ne z ⟨hp.1.trans hz.1.le, hz.2⟩ hz.1.ne'
  have hg1 : g 1 ≤ 0 := by dsimp [g]; linarith [(hf_maps (right_mem_Icc.mpr zero_le_one)).2]
  have h1_neg : g 1 < 0 := lt_of_le_of_ne hg1
    (hg_ne 1 (right_mem_Icc.mpr zero_le_one) (hz.1.trans_le hz.2).ne')
  by_contra hge; push Not at hge
  have hgz1 := hg_cont.mono (Icc_subset_Icc (hp.1.trans hz.1.le) le_rfl)
  obtain ⟨q, hq_mem, hqg⟩ :=
    intermediate_value_Icc' hz.2 hgz1 ⟨h1_neg.le, (lt_of_le_of_ne hge hz_ne.symm).le⟩
  have hq_eq := huniq q ⟨(hp.1.trans hz.1.le).trans hq_mem.1, hq_mem.2⟩ (sub_eq_zero.mp hqg)
  linarith [hq_mem.1, hz.1]

/-- Mann's 1953 convergence theorem proved directly via intermediate-value sign separation:
if $f : [0, 1] \to [0, 1]$ is continuous and $p \in [0, 1]$ is its unique fixed point in
$[0, 1]$, then `mannSeq f x₀` converges to $p$ for every $x_0 \in [0, 1]$. -/
theorem mann_tendsto_unique_fixedPoint_direct {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {p : ℝ} (hp : p ∈ Icc 0 1) (hfp : Function.IsFixedPt f p)
    (huniq : ∀ q ∈ Icc 0 1, Function.IsFixedPt f q → q = p)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    Tendsto (mannSeq f x₀) atTop (𝓝 p) := by
  let x : ℕ → ℝ := mannSeq f x₀
  let g : ℝ → ℝ := fun z ↦ f z - z
  have hx_mem : ∀ n, x n ∈ Icc (0 : ℝ) 1 := mannSeq_mem_Icc hf_maps hx₀
  have hg_cont : ContinuousOn g (Icc 0 1) := hf_cont.sub continuousOn_id
  have hg_pos := annex_sign_left hf_cont hf_maps hp huniq
  have hg_neg := annex_sign_right hf_cont hf_maps hp huniq
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ (fun z ↦ |z - p|) ⁻¹' Ici ε'
  by_cases hS_ne : S.Nonempty
  · have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_Ici.preimage (continuous_id.sub continuous_const).abs)
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      hS_comp.exists_isMinOn hS_ne (hg_cont.mono Set.inter_subset_left).abs
    let δ : ℝ := |g z₀|
    have hz₀_ne : z₀ ≠ p := fun hzp ↦ by
      have hge := hz₀_mem.2
      simp only [mem_preimage, mem_Ici, hzp, sub_self, abs_zero] at hge
      linarith
    have hδ : 0 < δ := abs_pos.mpr fun hg0 ↦ hz₀_ne (huniq z₀ hz₀_mem.1 (sub_eq_zero.mp hg0))
    have hδ_bound : ∀ z ∈ Icc (0 : ℝ) 1, ε' ≤ |z - p| → δ ≤ |g z| := fun z hz hzp ↦
      hz₀_min ⟨hz, hzp⟩
    have hrec_diff : ∀ n, x (n + 1) - x n = (1 / (n + 1 : ℝ)) * g (x n) := fun n ↦ by
      dsimp [x, g]; rw [mannSeq_succ]; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring
    have hx_step_le : ∀ n, |x (n + 1) - x n| ≤ 1 / (n + 1 : ℝ) := fun n ↦ by
      rw [hrec_diff n, abs_mul, abs_of_nonneg (by positivity)]
      have hfx := hf_maps (hx_mem n); have hx := hx_mem n
      have hgn : |g (x n)| ≤ 1 := by
        dsimp [g]; exact abs_le.mpr ⟨by linarith [hfx.1, hx.2], by linarith [hfx.2, hx.1]⟩
      exact mul_le_of_le_one_right (by positivity) hgn
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt hε'
    have hstep_lt : ∀ n ≥ n₀, |x (n + 1) - x n| < ε' := fun n hn ↦
      (hx_step_le n).trans_lt ((one_div_le_one_div_of_le (by positivity)
        (by gcongr)).trans_lt hn₀)
    have htrap : ∀ n ≥ n₀, x n ∈ Icc (p - ε') (p + ε') → x (n + 1) ∈ Icc (p - ε') (p + ε') :=
      fun n hn hxn ↦ by
        have hst := abs_lt.mp (hstep_lt n hn)
        rcases lt_trichotomy (x n) p with hlt | heq | hgt
        · have hinc : x n ≤ x (n + 1) := by
            have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ))
              (hg_pos (x n) ⟨(hx_mem n).1, hlt⟩).le
            linarith [hrec_diff n]
          exact ⟨hxn.1.trans hinc, by linarith [hst.2]⟩
        · have hgp0 : g (x n) = 0 := by dsimp [g]; rw [heq, hfp.eq, sub_self]
          have heq_succ : x (n + 1) = p := by
            have := hrec_diff n; rw [hgp0, mul_zero, sub_eq_zero] at this; exact this.trans heq
          rw [heq_succ]; exact ⟨by linarith, by linarith⟩
        · have hdec : x (n + 1) ≤ x n := by
            have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ))
              (hg_neg (x n) ⟨hgt, (hx_mem n).2⟩).le
            linarith [hrec_diff n]
          exact ⟨by linarith [hst.1], hdec.trans hxn.2⟩
    have hex_hit : ∃ n₁ ≥ n₀, x n₁ ∈ Icc (p - ε') (p + ε') := by
      by_contra hnone
      push Not at hnone
      rcases lt_or_ge (x n₀) (p - ε') with hlow | hge_low
      · have hstay : ∀ k : ℕ, x (n₀ + k) < p - ε' := fun k ↦ by
          induction k with
          | zero => simpa using hlow
          | succ k ih =>
              have hst := abs_lt.mp (hstep_lt (n₀ + k) (by omega))
              have hnot := hnone (n₀ + k + 1) (by omega)
              rw [mem_Icc, not_and_or, not_le, not_le] at hnot
              rcases hnot with h1 | h2
              · exact h1
              · exfalso; linarith [hst.2]
        refine not_tendsto_harmonic_upper (n₀ := n₀) (reflect_mem_Icc hx_mem) hδ fun m hm ↦ ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        have hk_lt := hstay k
        have hpos := hg_pos (x (n₀ + k)) ⟨(hx_mem _).1, by linarith⟩
        have habs : ε' ≤ |x (n₀ + k) - p| := by rw [abs_of_neg (by linarith)]; linarith
        have hg_ge : δ ≤ g (x (n₀ + k)) := by
          have := hδ_bound (x (n₀ + k)) (hx_mem _) habs
          dsimp [g] at this ⊢
          rwa [abs_of_pos hpos] at this
        have hmul := mul_le_mul_of_nonneg_left hg_ge
          (by positivity : (0 : ℝ) ≤ 1 / ((n₀ + k : ℕ) + 1 : ℝ))
        have heq : (1 / ((n₀ + k : ℕ) + 1 : ℝ)) * δ = δ / ((n₀ + k : ℕ) + 1 : ℝ) := by ring
        linarith [hrec_diff (n₀ + k)]
      · have hhigh : p + ε' < x n₀ := by
          have hnot := hnone n₀ le_rfl
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          exact hnot.resolve_left (not_lt.mpr hge_low)
        have hstay : ∀ k : ℕ, p + ε' < x (n₀ + k) := fun k ↦ by
          induction k with
          | zero => simpa using hhigh
          | succ k ih =>
              have hst := abs_lt.mp (hstep_lt (n₀ + k) (by omega))
              have hnot := hnone (n₀ + k + 1) (by omega)
              rw [mem_Icc, not_and_or, not_le, not_le] at hnot
              rcases hnot with h1 | h2
              · exfalso; linarith [hst.1]
              · exact h2
        refine not_tendsto_harmonic_upper (n₀ := n₀) hx_mem hδ fun m hm ↦ ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        have hk_gt := hstay k
        have hneg := hg_neg (x (n₀ + k)) ⟨by linarith, (hx_mem _).2⟩
        have habs : ε' ≤ |x (n₀ + k) - p| := by rw [abs_of_pos (by linarith)]; linarith
        have hg_le : g (x (n₀ + k)) ≤ -δ := by
          have := hδ_bound (x (n₀ + k)) (hx_mem _) habs
          rw [abs_of_neg hneg] at this; linarith
        have hmul := mul_le_mul_of_nonneg_left hg_le
          (by positivity : (0 : ℝ) ≤ 1 / ((n₀ + k : ℕ) + 1 : ℝ))
        have heq : (1 / ((n₀ + k : ℕ) + 1 : ℝ)) * (-δ) = -(δ / ((n₀ + k : ℕ) + 1 : ℝ)) := by ring
        linarith [hrec_diff (n₀ + k)]
    obtain ⟨n₁, hn₁_ge, hn₁_mem⟩ := hex_hit
    have hstay : ∀ k : ℕ, x (n₁ + k) ∈ Icc (p - ε') (p + ε') := fun k ↦ by
      induction k with
      | zero => simpa using hn₁_mem
      | succ k ih => exact htrap (n₁ + k) (by omega) ih
    refine ⟨n₁, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hmem := hstay k
    dsimp [x, ε'] at hmem
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hmem.1, hmem.2]
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hlt : |x n - p| < ε' := by
      by_contra hge; push Not at hge
      exact hS_ne ⟨x n, hx_mem n, hge⟩
    dsimp [x, ε'] at hlt
    rw [Real.dist_eq]
    linarith

/-- Mann's 1953 convergence theorem: if $f : [0, 1] \to [0, 1]$ is continuous and $p \in [0, 1]$
is its unique fixed point in $[0, 1]$, then `mannSeq f x₀` converges to $p$ for every
$x_0 \in [0, 1]$. -/
theorem mann_tendsto_unique_fixedPoint {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {p : ℝ} (hp : p ∈ Icc 0 1) (hfp : Function.IsFixedPt f p)
    (huniq : ∀ q ∈ Icc 0 1, Function.IsFixedPt f q → q = p)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    Tendsto (mannSeq f x₀) atTop (𝓝 p) :=
  mann_tendsto_unique_fixedPoint_direct hf_cont hf_maps hp hfp huniq hx₀

/-- Corollary deriving Mann's 1953 unique-fixed-point convergence directly from
`mann_tendsto_fixedPoint`, without explicit $p \in [0, 1]$ or $f(p) = p$ hypotheses. -/
theorem mann_tendsto_unique_fixedPoint_of_th02 {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hf_maps : MapsTo f (Icc 0 1) (Icc 0 1))
    {p : ℝ} (huniq : ∀ q ∈ Icc 0 1, Function.IsFixedPt f q → q = p)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 1) :
    Tendsto (mannSeq f x₀) atTop (𝓝 p) := by
  obtain ⟨q, hq, hfq, hlim⟩ := mann_tendsto_fixedPoint hf_cont hf_maps hx₀
  rwa [← huniq q hq hfq]

end UniqueFixedPointAnnex

section NonVacuityWitnesses

/-- Concrete nonlinear multi-fixed-point witness verifying non-vacuity of
`mannPerturbed_tendsto_fixedPoint` with nonzero summable perturbations, taking
$f(z) = \frac{3}{2} z (1 - z)$ (with fixed points $0$ and $\frac{1}{3}$),
$\theta_n = \frac{1}{n + 1}$, and $x_n = \frac{1}{3} + \frac{1}{3(n + 1)} \to \frac{1}{3}$. -/
theorem mannPerturbed_witness :
    let f : ℝ → ℝ := fun z ↦ (3 / 2 : ℝ) * z * (1 - z)
    let θ : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
    let x : ℕ → ℝ := fun n ↦ 1 / 3 + 1 / (3 * (n + 1 : ℝ))
    let r : ℕ → ℝ := fun n ↦ x (n + 1) - ((1 - θ n) * x n + θ n * f (x n))
    ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
      (∀ n, θ n ∈ Icc 0 1) ∧ (∀ n, x n ∈ Icc 0 1) ∧
      (∀ n, x (n + 1) = (1 - θ n) * x n + θ n * f (x n) + r n) ∧
      Tendsto θ atTop (𝓝 0) ∧
      (¬ ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, θ n) atTop (𝓝 L)) ∧
      (∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, r n) atTop (𝓝 L)) ∧
      Function.IsFixedPt f 0 ∧ Function.IsFixedPt f (1 / 3) ∧
      Tendsto x atTop (𝓝 (1 / 3)) := by
  dsimp only
  have hf_cont : ContinuousOn (fun z : ℝ ↦ (3 / 2 : ℝ) * z * (1 - z)) (Icc 0 1) := by fun_prop
  have hf_maps : MapsTo (fun z : ℝ ↦ (3 / 2 : ℝ) * z * (1 - z)) (Icc 0 1) (Icc 0 1) :=
    fun z hz ↦ ⟨mul_nonneg (mul_nonneg (by norm_num) hz.1) (sub_nonneg.mpr hz.2),
      by nlinarith [sq_nonneg (z - 1 / 2)]⟩
  have hθ_mem : ∀ n : ℕ, (1 / (n + 1 : ℝ)) ∈ Icc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hx_mem : ∀ n : ℕ, (1 / 3 + 1 / (3 * (n + 1 : ℝ))) ∈ Icc (0 : ℝ) 1 := fun n ↦ by
    have hle : (1 : ℝ) / (3 * ((n : ℝ) + 1)) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by positivity, by linarith⟩
  have hx_lim : Tendsto (fun n : ℕ ↦ 1 / 3 + 1 / (3 * (n + 1 : ℝ))) atTop (𝓝 (1 / 3 : ℝ)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hcongr : (fun n : ℕ ↦ 1 / 3 + 1 / (3 * ((n : ℝ) + 1))) =
        fun n : ℕ ↦ 1 / 3 + (1 / 3 : ℝ) * (1 / ((n : ℝ) + 1)) := by
      ext n; have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
    rw [hcongr]
    simpa using (tendsto_const_nhds (x := (1 / 3 : ℝ))).add hdiv
  have hθ_div : ¬ ∃ L : ℝ,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ))) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    exact not_tendsto_nhds_of_tendsto_atTop Real.tendsto_sum_range_one_div_nat_succ_atTop L hL
  have hr_conv : ∃ L : ℝ, Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      ((1 / 3 + 1 / (3 * ((n + 1 : ℕ) + 1 : ℝ))) -
        ((1 - 1 / (n + 1 : ℝ)) * (1 / 3 + 1 / (3 * (n + 1 : ℝ))) +
          1 / (n + 1 : ℝ) * ((3 / 2 : ℝ) * (1 / 3 + 1 / (3 * (n + 1 : ℝ))) *
            (1 - (1 / 3 + 1 / (3 * (n + 1 : ℝ)))))))) atTop (𝓝 L) := by
    let x : ℕ → ℝ := fun n ↦ 1 / 3 + 1 / (3 * (n + 1 : ℝ))
    let q : ℕ → ℝ := fun n ↦ (1 / (n + 1 : ℝ)) * ((3 / 2 : ℝ) * x n * (1 - x n) - x n)
    have hq_summable : Summable q := by
      have hp2 : Summable (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
        (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num))
      refine Summable.of_norm_bounded hp2 fun n ↦ ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hxn : x n ∈ Icc (0 : ℝ) 1 := hx_mem n
      have hdiff_id : (3 / 2 : ℝ) * x n * (1 - x n) - x n = -(x n / (2 * ((n : ℝ) + 1))) := by
        dsimp [x]; field_simp [hpos.ne']; ring
      have hq_eq : q n = -(x n / (2 * ((n : ℝ) + 1) ^ 2)) := by
        dsimp [q]; rw [hdiff_id]; field_simp [hpos.ne']
      rw [hq_eq, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg hxn.1 (by positivity))]
      have hle1 : x n / (2 * ((n : ℝ) + 1) ^ 2) ≤ 1 / (2 * ((n : ℝ) + 1) ^ 2) := by
        gcongr; exact hxn.2
      have hle2 : 1 / (2 * ((n : ℝ) + 1) ^ 2) ≤ 1 / ((n : ℝ) + 1) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg ((n : ℝ) + 1)])
      have hcast : ((n + 1 : ℕ) : ℝ) ^ 2 = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
      exact hle1.trans (hle2.trans_eq (by rw [hcast]))
    have hdx_sum : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (x (n + 1) - x n))
        atTop (𝓝 (1 / 3 - x 0)) := by
      have ht : (fun N ↦ ∑ n ∈ Finset.range N, (x (n + 1) - x n)) = fun N ↦ x N - x 0 := funext
        fun N ↦ by simpa [Nat.Ico_zero_eq_range] using sum_Ico_sub_succ x (Nat.zero_le N)
      rw [ht]; exact hx_lim.sub tendsto_const_nhds
    refine ⟨(1 / 3 - x 0) - ∑' n, q n, ?_⟩
    refine (hdx_sum.sub hq_summable.hasSum.tendsto_sum_nat).congr fun N ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp [x, q]; ring
  refine ⟨hf_cont, hf_maps, hθ_mem, hx_mem, fun n ↦ by ring,
    tendsto_one_div_add_atTop_nhds_zero_nat, hθ_div, hr_conv, ?_, ?_, hx_lim⟩
  · change (3 / 2 : ℝ) * 0 * (1 - 0) = 0; norm_num
  · change (3 / 2 : ℝ) * (1 / 3) * (1 - 1 / 3) = 1 / 3; norm_num

/-- Concrete unique-fixed-point witness verifying non-vacuity of `mann_tendsto_unique_fixedPoint`
on $f(z) = \frac{1 - z}{2}$ with unique fixed point $\frac{1}{3}$ and initial point
$x_0 = 1$. -/
theorem mann_unique_fixedPoint_witness :
    Tendsto (mannSeq (fun z : ℝ ↦ (1 - z) / 2) 1) atTop (𝓝 (1 / 3 : ℝ)) := by
  refine mann_tendsto_unique_fixedPoint (by fun_prop) (fun z hz ↦ ⟨by linarith [hz.2],
    by linarith [hz.1]⟩) (by norm_num) ?_ ?_ (by norm_num)
  · change (1 - (1 / 3 : ℝ)) / 2 = 1 / 3; norm_num
  · intro q _ hq; change (1 - q) / 2 = q at hq; linarith

end NonVacuityWitnesses

end Papers.arxiv_2504_16154
