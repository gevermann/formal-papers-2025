module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chakraborty, Angelia Nedić,
   "Randomized Feasibility-Update Algorithms for Stochastic Variational Inequality Problems",
   arXiv:2509.12613 (v3), https://arxiv.org/abs/2509.12613v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12613.KorpelevichCore

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Step-Size Weighted Convergence Rates for the Modified Stochastic Korpelevich Method

Pathwise weighted-summing infrastructure and Section 5.1 convergence rates for Algorithm 1
(Modified Stochastic Korpelevich Method) under step-size weights `γ_k = α_k`.

## Main declarations

- `kor_two_mul_sum_inner_eq`, `kor_path_sum_normal`: weighted inner-product identity and
  pathwise telescoping sum bound for Algorithm 1.
- `lem_Kor_normal_avg`: expected modified dual-gap bound with step-size weights `γ_k = α_k`.
- `thm_Kor1_capped`, `thm_Kor1_decay_of_le`, `thm_Kor1_const_capped`, `thm_Kor1_const_of_le`:
  repaired and literal Theorem `\label{thm_Kor1}` convergence rates for diminishing and constant
  step sizes.
- `rem_sample_root_growth_general`, `rem_sample_root_growth_weighted`, `rem_sample_root_growth`:
  Remark `\label{rem_sample_root_growth}` infeasibility bounds for arbitrary and `⌈k^(1/r)⌉`
  sample-size schedules.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 5.1: `\label{lem_Kor_normal_avg}`, `\label{thm_Kor1}` (lines 1053–1062; the uncapped
  lower bound on `∑ α_k` requires `αbar ≤ √(1 - w₄) / L` for diminishing steps or
  `αbar / √T ≤ √(1 - w₄) / (√2 L)` for constant steps, while `thm_Kor1_capped` and
  `thm_Kor1_const_capped` hold for all `αbar > 0`; in the constant-step bound at line 1060,
  `1 / 2` is absorbed into `1`), and `\label{rem_sample_root_growth}`.
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section KorpelevichPathwiseAndInfeasibility

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Weighted inner-product identity over `Icc 1 T` expressing `∑ 2 γ_k ⟨fx, y_k - x⟩` in terms
of `weightedAvg T γ y`. -/
theorem kor_two_mul_sum_inner_eq {T : ℕ} {γ : ℕ → ℝ} (hγ_sum : ∑ k ∈ Finset.Icc 1 T, γ k ≠ 0)
    (fx : H) (y : ℕ → H) (x : H) :
    ∑ k ∈ Finset.Icc 1 T, 2 * γ k * ⟪fx, y k - x⟫_ℝ =
      2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪fx, weightedAvg T γ y - x⟫_ℝ := by
  have hS : (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪fx, weightedAvg T γ y - x⟫_ℝ =
      ∑ k ∈ Finset.Icc 1 T, γ k * ⟪fx, y k - x⟫_ℝ := by
    rw [weightedAvg_def, inner_sub_right, real_inner_smul_right, inner_sum, mul_sub,
      ← mul_assoc, mul_inv_cancel₀ hγ_sum, one_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right, inner_sub_right, mul_sub]
  have hL : ∑ k ∈ Finset.Icc 1 T, 2 * γ k * ⟪fx, y k - x⟫_ℝ =
      2 * ∑ k ∈ Finset.Icc 1 T, γ k * ⟪fx, y k - x⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private lemma sum_Icc_sub_succ (f : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (f k - f (k + 1)) = f 1 - f (T + 1) := by
  have hIcc : Finset.Icc 1 T = (Finset.range T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hm1, hmT⟩ ↦ ⟨m - 1, by omega, by omega⟩,
      fun ⟨i, hiT, hm⟩ ↦ by subst hm; exact ⟨Nat.succ_pos i, hiT⟩⟩
  rw [hIcc, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
  exact Finset.sum_range_sub' (fun k ↦ f (k + 1)) T

/-- Pathwise telescoping sum bound for Algorithm 1 under step-size weights `γ_k = α_k`. -/
theorem kor_path_sum_normal {α Ξ : Type*} {Y : Set H} {g : α → H → ℝ}
    {subgradSel : α → H → H} (d₀ : H) (β M_g D : ℝ) (F : H → H) (Fhat : H → Ξ → H)
    (M q C_B C_extra : ℝ) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ)
    (ω : ℕ → ℕ → α) {x₀ h₀ x : H} {T : ℕ} (hT : 1 ≤ T)
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a)) (hSne : (feasibleSet Y g).Nonempty)
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D) (hx₀ : x₀ ∈ Y)
    (hh₀ : h₀ ∈ feasibleSet Y g) (hx : x ∈ feasibleSet Y g)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hstep : ∀ k ∈ Finset.Icc 1 T,
      let xIt := korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
      let v := korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
      let u := korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
      let b₁ : ℕ → H := fun j ↦ F (xIt (j - 1)) - Fhat (xIt (j - 1)) (ξ₁ j)
      let b₂ : ℕ → H := fun j ↦ F (u j) - Fhat (u j) (ξ₂ j)
      let h := projErrSeq (feasibleSet Y g) b₂ αseq h₀
      2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
        ‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
          (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
            (max (g (ω k i)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
          (q / (1 - q)) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
          2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
          (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra +
            7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) * (αseq k) ^ 2) :
    let xIt := korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let v := korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let u := korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq ξ₁ ξ₂ ω x₀
    let b₁ : ℕ → H := fun j ↦ F (xIt (j - 1)) - Fhat (xIt (j - 1)) (ξ₁ j)
    let b₂ : ℕ → H := fun j ↦ F (u j) - Fhat (u j) (ξ₂ j)
    let h := projErrSeq (feasibleSet Y g) b₂ αseq h₀
    2 * (∑ k ∈ Finset.Icc 1 T, αseq k) *
        ⟪F x, projectedWeightedAvg (feasibleSet Y g) T αseq xIt - x⟫_ℝ ≤
      2 * D - (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (αseq k / αseq k) *
          ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        (q / (1 - q)) * ∑ k ∈ Finset.Icc 1 T, (αseq k / αseq k) *
          Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * ∑ k ∈ Finset.Icc 1 T, αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
        ∑ k ∈ Finset.Icc 1 T, (αseq k * αseq k) *
          (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra +
            7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) := by
  intro xIt v u b₁ b₂ h
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hα_sum_ne : ∑ k ∈ Finset.Icc 1 T, αseq k ≠ 0 :=
    (Finset.sum_pos hα_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hlhs : ∑ k ∈ Finset.Icc 1 T,
      2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ =
      2 * (∑ k ∈ Finset.Icc 1 T, αseq k) *
        ⟪F x, projectedWeightedAvg (feasibleSet Y g) T αseq xIt - x⟫_ℝ := by
    rw [projectedWeightedAvg_def]
    exact kor_two_mul_sum_inner_eq hα_sum_ne (F x)
      (fun k ↦ Optimization.metricProj (feasibleSet Y g) (xIt k)) x
  let φ : ℕ → ℝ := fun k ↦ ‖v k - x‖ ^ 2 + ‖h k - x‖ ^ 2
  have htele : ∑ k ∈ Finset.Icc 1 T, (φ k - φ (k + 1)) ≤ 2 * D := by
    rw [sum_Icc_sub_succ φ T]
    have hv1 : v 1 ∈ Y := korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq
      ξ₁ ξ₂ ω hx₀ 1
    have hh1 : h 1 ∈ Y := feasibleSet_subset_base Y g
      (projErrSeq_mem hScl hSconv b₂ αseq hh₀ 1)
    have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
    have hbd1 : ‖v 1 - x‖ ^ 2 ≤ D := hdiam _ hv1 _ hxY
    have hbd2 : ‖h 1 - x‖ ^ 2 ≤ D := hdiam _ hh1 _ hxY
    have hnn : 0 ≤ φ (T + 1) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    dsimp [φ] at hnn ⊢; linarith
  have hper : ∀ k ∈ Finset.Icc 1 T,
      2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
        (φ k - φ (k + 1)) -
          (β * (2 - β) / M_g ^ 2) * ((αseq k / αseq k) * ∑ i ∈ Finset.Icc 1 (Nseq k),
            (max (g (ω k i)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2) +
          (q / (1 - q)) * ((αseq k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2) +
          2 * (αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ) +
          (αseq k * αseq k) * (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra +
            7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) := fun k hk ↦ by
    have hk_step := hstep k hk
    have hdiv1 : αseq k / αseq k = 1 := div_self (hα_pos k hk).ne'
    rw [hdiv1, one_mul, one_mul]
    have hsq : αseq k * αseq k = (αseq k) ^ 2 := (sq _).symm
    dsimp [φ]; linarith
  have hsum := Finset.sum_le_sum hper
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith

private lemma korFiltV_le_pred {Ω Ξ α : Type*} [mΞ : MeasurableSpace Ξ] [mα : MeasurableSpace α]
    {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ)
    {ξ₁ ξ₂ : ℕ → Ω → Ξ} {ω : ℕ → ℕ → Ω → α} {Nseq : ℕ → ℕ} {T : ℕ} (hT : 1 ≤ T)
    (hξ₁ : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₁ j))
    (hξ₂ : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₂ j))
    (hω : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i)) :
    ∀ t ∈ Finset.Icc 1 T, korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1) ≤ mΩ := fun t ht ↦ by
  have htb := Finset.mem_Icc.mp ht
  have hT1 : T - 1 + 1 = T := by omega
  have hξ₁' : ∀ j ∈ Finset.Icc 1 (T - 1 + 1), Measurable (ξ₁ j) := by rwa [hT1]
  have hξ₂' : ∀ j ∈ Finset.Icc 1 (T - 1 + 1), Measurable (ξ₂ j) := by rwa [hT1]
  have hω' : ∀ u ∈ Finset.Icc 1 (T - 1), ∀ i ∈ Finset.Icc 1 (Nseq u), Measurable (ω u i) :=
    fun u hu ↦ hω u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
      (Finset.mem_Icc.mp hu).2.trans (by omega)⟩)
  exact korFiltV_le hm₀ hξ₁' hξ₂' hω' (by omega)

section KorpelevichInfeasibility

variable {α Ξ Ω : Type*} [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- General infeasibility bound of **Remark** for any weight
sequence `γ_k ≥ 0` (`∑ γ_k > 0`) and sample-size schedule `N_k ≥ 1`. -/
theorem rem_sample_root_growth_general {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M : ℝ} (hFhat_meas : Measurable (Function.uncurry Fhat))
    (hL : 0 ≤ L) (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y) {T : ℕ} (hT : 1 ≤ T) (αseq γ : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₁ j))
    (hξ₂_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₂ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D *
        (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
          (fun t ↦ (Real.sqrt (1 - q)) ^ Nseq t) := by
  intro B q xIt
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  let v : ℕ → Ω → H := fun t s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
  have hmFilt : ∀ t ∈ Finset.Icc 1 T, korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1) ≤ mΩ :=
    korFiltV_le_pred hm₀ hT hξ₁_meas hξ₂_meas hω_meas
  have hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)] (v t) :=
    fun t ht ↦ by
      have ht1 : t = (t - 1) + 1 := by have := (Finset.mem_Icc.mp ht).1; omega
      have hm := measurable_korpelevichV_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
        d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω hx₀_meas (t - 1)
      have heq : v t = fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) ((t - 1) + 1) := by
        ext s; dsimp [v]; rw [← ht1]
      rwa [heq]
  have hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y := fun t _ s ↦
    korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) t
  have hF_bd : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B := fun x hx ↦
    norm_le_boundedOpConst hL hxRef hdiam hgrowth (feasibleSet_subset_base Y g hx)
  have hres := lem_inf_gap_bd_part1 (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont
    hgconv hsel hMg_pos hbd hSne hdiam hF_bd hT hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω Nseq
    hω_meas hω_indep hc_pos hq_lt hc_reg
  have hx_eq_Icc : ∀ s, ∀ t ∈ Finset.Icc 1 T,
      xIt t s = feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t) :=
    fun s t ht ↦ by
      have ht1 : t = (t - 1) + 1 := by have := (Finset.mem_Icc.mp ht).1; omega
      dsimp [xIt, v]; conv_lhs => rw [ht1, korpelevichX_succ, ← ht1]
  have hcongr_w : ∀ s, weightedAvg T γ (fun t ↦ xIt t s) =
      weightedAvg T γ
        (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [weightedAvg_def, weightedAvg_def]
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq_Icc s t ht]
  have hcongr_p : ∀ s, projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s) =
      projectedWeightedAvg (feasibleSet Y g) T γ
        (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [projectedWeightedAvg_def, projectedWeightedAvg_def, weightedAvg_def, weightedAvg_def]
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq_Icc s t ht]
  simpa only [hcongr_w, hcongr_p] using hres

/-- Weighted infeasibility bound for Algorithm 1 under the polynomial sample-size schedule
`N_t = ⌈t ^ (1 / r)⌉` (`1 ≤ r`) and any nonnegative weight sequence `γ_t` with `∑ γ_t > 0`. -/
theorem rem_sample_root_growth_weighted {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M r : ℝ} (hFhat_meas : Measurable (Function.uncurry Fhat))
    (hL : 0 ≤ L) (hr : 1 ≤ r) (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y) {T : ℕ} (hT : 1 ≤ T) (αseq γ : ℕ → ℝ)
    (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₁ j))
    (hξ₂_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₂ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))),
      Indep (mα.comap (ω t i))
        (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω (fun t ↦ Nat.ceil ((t : ℝ) ^ (1 / r))) (t - 1))
          (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil ((t : ℝ) ^ (1 / r))
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D *
        (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
          (2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r)) := by
  intro Nseq B q xIt
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  let v : ℕ → Ω → H := fun t s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
  have hmFilt : ∀ t ∈ Finset.Icc 1 T, korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1) ≤ mΩ :=
    korFiltV_le_pred hm₀ hT hξ₁_meas hξ₂_meas hω_meas
  have hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)] (v t) :=
    fun t ht ↦ by
      have ht1 : t = (t - 1) + 1 := by have := (Finset.mem_Icc.mp ht).1; omega
      have hm := measurable_korpelevichV_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
        d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ₁ ξ₂ ω hx₀_meas (t - 1)
      have heq : v t = fun s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) ((t - 1) + 1) := by
        ext s; dsimp [v]; rw [← ht1]
      rwa [heq]
  have hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y := fun t _ s ↦
    korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ _ (hx₀_mem s) t
  have hF_bd : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B := fun x hx ↦
    norm_le_boundedOpConst hL hxRef hdiam hgrowth (feasibleSet_subset_base Y g hx)
  have hres := lem_inf_gap_bd_part2 (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hr hg_meas hsel_meas hgcont
    hgconv hsel hMg_pos hbd hSne hdiam hF_bd hT hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω
    hω_meas hω_indep hc_pos hq_lt hc_reg
  have hx_eq_Icc : ∀ s, ∀ t ∈ Finset.Icc 1 T,
      xIt t s = feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t) :=
    fun s t ht ↦ by
      have ht1 : t = (t - 1) + 1 := by have := (Finset.mem_Icc.mp ht).1; omega
      dsimp [xIt, v]; conv_lhs => rw [ht1, korpelevichX_succ, ← ht1]
  have hcongr_w : ∀ s, weightedAvg T γ (fun t ↦ xIt t s) =
      weightedAvg T γ
        (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [weightedAvg_def, weightedAvg_def]
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq_Icc s t ht]
  have hcongr_p : ∀ s, projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s) =
      projectedWeightedAvg (feasibleSet Y g) T γ
        (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [projectedWeightedAvg_def, projectedWeightedAvg_def, weightedAvg_def, weightedAvg_def]
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq_Icc s t ht]
  simpa only [hcongr_w, hcongr_p] using hres

end KorpelevichInfeasibility

end KorpelevichPathwiseAndInfeasibility

section KorpelevichStepRates

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Lemma:** Expected modified dual-gap bound for Algorithm 1
under step-size weights `γ_k = α_k` when `0 < α_k ≤ √(1 - w₄) / (√2 L)`. -/
theorem lem_Kor_normal_avg {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c w₄ : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hw₄₀ : 0 < w₄) (hw₄₁ : w₄ < 1)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 < L) (hM : 0 ≤ M)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
    (hα_ub : ∀ k ∈ Finset.Icc 1 T, αseq k ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
    (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ₁_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₁ k)) (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hξ₂_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₂ k)) (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
    (hFhat_int₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P)
    (hunbiased₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = F x)
    (hvarInt₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - F x‖ ^ 2) P)
    (hvar₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2)
    (hvarInt₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - F x‖ ^ 2) P)
    (hvar₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) :
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / (∑ k ∈ Finset.Icc 1 T, αseq k) +
        ((((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2) *
            ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2) / (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αseq (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)) ∂P := by
  intro B q xIt
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  let ζ : ℝ := q / (1 - q)
  have hζ_pos : 0 < ζ := div_pos hq_pos h1q_pos
  have hCB : 0 ≤ (1 - q) / q + 1 / w₄ := by positivity
  have hζ_inv : 1 / ζ + 1 / w₄ = (1 - q) / q + 1 / w₄ := by
    dsimp [ζ]; rw [one_div_div]
  have hpath : ∀ s : Ω, ∀ x ∈ feasibleSet Y g,
      let u := fun k ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let v := fun k ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let xIt' := fun k ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let b₁ : ℕ → H := fun j ↦ F (xIt' (j - 1)) - Fhat (xIt' (j - 1)) (ξ₁ j s)
      let b₂ : ℕ → H := fun j ↦ F (u j) - Fhat (u j) (ξ₂ j s)
      let h := projErrSeq (feasibleSet Y g) b₂ αseq h₀
      2 * (∑ k ∈ Finset.Icc 1 T, αseq k) *
          ⟪F x, projectedWeightedAvg (feasibleSet Y g) T αseq xIt' - x⟫_ℝ ≤
        2 * D - (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (αseq k / αseq k) *
            ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2 +
          (q / (1 - q)) * ∑ k ∈ Finset.Icc 1 T, (αseq k / αseq k) *
            Metric.infDist (xIt' k) (feasibleSet Y g) ^ 2 +
          2 * ∑ k ∈ Finset.Icc 1 T, αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
          ∑ k ∈ Finset.Icc 1 T, (αseq k * αseq k) *
            (((1 - q) / q + 1 / w₄) * ‖F x‖ ^ 2 + 6 * M ^ 2 + 0 +
              7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) := fun s x hx ↦ by
    simpa only [add_zero] using kor_path_sum_normal d₀ β M_g D F Fhat M q
      ((1 - q) / q + 1 / w₄) 0 αseq Nseq (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s)
      (fun t i ↦ ω t i s) hT hYcl hYconv hgcont hgconv hSne hdiam (hx₀_mem s) hh₀ hx
      hα_pos fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hlem := lem_Kor2 hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne Fhat hL
          hw₄₀ hw₄₁ hζ_pos hmono hgrowth αseq Nseq (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s)
          (fun t i ↦ ω t i s) (h₀ := h₀) (hx₀_mem s) hx hk1 (hα_pos k hk) (hα_ub k hk)
        rw [hζ_inv, korErr₁_def, korErr₂_def] at hlem
        dsimp only at hlem ⊢
        simpa only [add_zero] using hlem
  have hexp := kor_expectation_weighted (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL.le hM hgrowth hxRef hh₀ hT
    αseq αseq Nseq hN_pos hα_pos hα_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas
    hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁
    hvar₁ hvarInt₂ hvar₂ hCB hpath
  have hS_pos : 0 < ∑ k ∈ Finset.Icc 1 T, αseq k :=
    Finset.sum_pos hα_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hS_ne : ∑ k ∈ Finset.Icc 1 T, αseq k ≠ 0 := hS_pos.ne'
  have hinit : 2 * D / (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) =
      D / (∑ k ∈ Finset.Icc 1 T, αseq k) := by
    field_simp [hS_ne]
  have hsq : ∑ k ∈ Finset.Icc 1 T, αseq k * αseq k = ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ (sq (αseq k)).symm
  simpa only [add_zero, hinit, hsq] using hexp

/-- Repaired **Theorem** (diminishing step size, valid for all `αbar > 0`):
expected modified dual-gap rate for Algorithm 1 with
`α_k = min (αbar / √(k + 1)) (√(1 - w₄) / (√2 L))`. -/
theorem thm_Kor1_capped {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c w₄ αbar : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hw₄₀ : 0 < w₄) (hw₄₁ : w₄ < 1) (hαbar : 0 < αbar)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 < L) (hM : 0 ≤ M)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (Nseq : ℕ → ℕ) (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
    (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ₁_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₁ k)) (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hξ₂_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₂ k)) (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
    (hFhat_int₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P)
    (hunbiased₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = F x)
    (hvarInt₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - F x‖ ^ 2) P)
    (hvar₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2)
    (hvarInt₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - F x‖ ^ 2) P)
    (hvar₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) :
    let c_step : ℝ := Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)
    let αseq : ℕ → ℝ := cappedStep αbar c_step
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step) +
        ((((1 - q) / q + 1 / w₄) * (boundedOpConst F L M D xref) ^ 2 +
            6 * M ^ 2 + 13 * σ ^ 2) * (αbar ^ 2 * Real.log ((T : ℝ) + 1))) /
          (2 * min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step)) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αseq (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)) ∂P := by
  intro c_step αseq q xIt
  let B : ℝ := boundedOpConst F L M D xref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have ⟨xStar, hxStar⟩ := hSne
  have hD : 0 ≤ D := by
    simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  have hc_step_pos : 0 < c_step := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hbase := lem_Kor_normal_avg (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hmono hgrowth hxRef hh₀ hT
    αseq Nseq hN_pos (fun k _ ↦ cappedStep_pos hαbar hc_step_pos k)
    (fun k _ ↦ cappedStep_le_cap αbar c_step k) hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas
    hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁
    hvar₁ hvarInt₂ hvar₂
  have hsum_ge : min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step) ≤
      ∑ k ∈ Finset.Icc 1 T, αseq k := sum_cappedStep_ge hαbar c_step hT
  have hsum_sq : ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2 ≤ αbar ^ 2 * Real.log ((T : ℝ) + 1) :=
    sum_cappedStep_sq_le hαbar.le hc_step_pos.le T
  have hmin_pos : 0 < min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step) := by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    exact lt_min (by positivity) (mul_pos hT_pos hc_step_pos)
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
  have h1 : D / (∑ k ∈ Finset.Icc 1 T, αseq k) ≤
      D / min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step) :=
    div_le_div_of_nonneg_left hD hmin_pos hsum_ge
  have h2 : (K * ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2) / (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) ≤
      (K * (αbar ^ 2 * Real.log ((T : ℝ) + 1))) /
        (2 * min (αbar * Real.sqrt T / Real.sqrt 2) (T * c_step)) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsum_sq hK_nn)
      (by positivity) (by linarith)
  dsimp only [B, q, K] at hbase h1 h2 ⊢
  linarith

/-- Literal diminishing-step **Theorem** (first part) when
`αbar ≤ √(1 - w₄) / L`. -/
theorem thm_Kor1_decay_of_le {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c w₄ αbar : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hw₄₀ : 0 < w₄) (hw₄₁ : w₄ < 1) (hαbar : 0 < αbar)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 < L) (hM : 0 ≤ M)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (hα_le : αbar ≤ Real.sqrt (1 - w₄) / L)
    (Nseq : ℕ → ℕ) (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
    (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ₁_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₁ k)) (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hξ₂_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₂ k)) (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
    (hFhat_int₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P)
    (hunbiased₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = F x)
    (hvarInt₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - F x‖ ^ 2) P)
    (hvar₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2)
    (hvarInt₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - F x‖ ^ 2) P)
    (hvar₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) :
    let αseq : ℕ → ℝ := cappedStep αbar (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      Real.sqrt 2 * D / (αbar * Real.sqrt T) +
        ((αbar / Real.sqrt 2) *
            (((1 - q) / q + 1 / w₄) * (boundedOpConst F L M D xref) ^ 2 +
              6 * M ^ 2 + 13 * σ ^ 2) *
          Real.log ((T : ℝ) + 1)) / Real.sqrt T +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αseq (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)) ∂P := by
  intro αseq q xIt
  let B : ℝ := boundedOpConst F L M D xref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have hcap := thm_Kor1_capped (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hαbar hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hmono hgrowth hxRef hh₀ hT
    Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hξ₁_indep hξ₂_indep
    hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁ hvarInt₂ hvar₂
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsqrtT_ge1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT_ge1
  have hsqrtT_pos : 0 < Real.sqrt T := lt_of_lt_of_le zero_lt_one hsqrtT_ge1
  have hT_sqrt : Real.sqrt T ≤ (T : ℝ) := by
    calc Real.sqrt T = 1 * Real.sqrt T := (one_mul _).symm
      _ ≤ Real.sqrt T * Real.sqrt T := mul_le_mul_of_nonneg_right hsqrtT_ge1 hsqrtT_pos.le
      _ = T := Real.mul_self_sqrt (by positivity)
  have hbranch : αbar * Real.sqrt T / Real.sqrt 2 ≤
      (T : ℝ) * (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) := by
    have hdiv := div_le_div_of_nonneg_right hα_le (Real.sqrt_nonneg 2)
    have hr : Real.sqrt (1 - w₄) / L / Real.sqrt 2 =
        Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) := by rw [div_div, mul_comm L]
    rw [hr] at hdiv
    have hmul := mul_le_mul hdiv hT_sqrt hsqrtT_pos.le (by positivity)
    linarith [show αbar / Real.sqrt 2 * Real.sqrt T = αbar * Real.sqrt T / Real.sqrt 2 by ring,
      show Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) * T =
        T * (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)) by ring]
  dsimp only at hcap
  rw [min_eq_left hbranch] at hcap
  have hα_ne : αbar ≠ 0 := hαbar.ne'
  have hsqrtT_ne : Real.sqrt T ≠ 0 := hsqrtT_pos.ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq1 : D / (αbar * Real.sqrt T / Real.sqrt 2) = Real.sqrt 2 * D / (αbar * Real.sqrt T) := by
    field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]
  have heq2 : (((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2) *
        (αbar ^ 2 * Real.log ((T : ℝ) + 1)) / (2 * (αbar * Real.sqrt T / Real.sqrt 2)) =
      (αbar / Real.sqrt 2) * (((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2) *
        Real.log ((T : ℝ) + 1) / Real.sqrt T := by
    field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]
    rw [Real.sq_sqrt (by norm_num)]
  dsimp only [B, q, K] at hcap heq2 ⊢
  rw [heq1, heq2] at hcap
  exact hcap

/-- Repaired constant-step **Theorem** (valid for all `αbar > 0`):
expected modified dual-gap bound for `α_k = min (αbar / √T) (√(1 - w₄) / (√2 L))`. -/
theorem thm_Kor1_const_capped {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c w₄ αbar : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hw₄₀ : 0 < w₄) (hw₄₁ : w₄ < 1) (hαbar : 0 < αbar)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 < L) (hM : 0 ≤ M)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (Nseq : ℕ → ℕ) (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
    (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ₁_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₁ k)) (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hξ₂_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₂ k)) (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
    (hFhat_int₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P)
    (hunbiased₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = F x)
    (hvarInt₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - F x‖ ^ 2) P)
    (hvar₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2)
    (hvarInt₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - F x‖ ^ 2) P)
    (hvar₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) :
    let αval : ℝ := min (αbar / Real.sqrt T) (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    let αseq : ℕ → ℝ := fun _ ↦ αval
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / (T * αval) +
        αval * (((1 - q) / q + 1 / w₄) * (boundedOpConst F L M D xref) ^ 2 +
          6 * M ^ 2 + 13 * σ ^ 2) / 2 +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αseq (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)) ∂P := by
  intro αval αseq q xIt
  let B : ℝ := boundedOpConst F L M D xref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hc_step_pos : 0 < Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) :=
    div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hαval_pos : 0 < αval := lt_min (div_pos hαbar hsqrtT_pos) hc_step_pos
  have hbase := lem_Kor_normal_avg (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hmono hgrowth hxRef hh₀ hT
    αseq Nseq hN_pos (fun _ _ ↦ hαval_pos) (fun _ _ ↦ min_le_right _ _) hm₀ hx₀_meas hx₀_mem
    ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg
    hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁ hvarInt₂ hvar₂
  have hsum_eq : ∑ _k ∈ Finset.Icc 1 T, αseq _k = (T : ℝ) * αval := by
    dsimp only [αseq]
    rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
  have hsum_sq : ∑ _k ∈ Finset.Icc 1 T, (αseq _k) ^ 2 = (T : ℝ) * αval ^ 2 := by
    dsimp only [αseq]
    rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hα_ne : αval ≠ 0 := hαval_pos.ne'
  have heq2 : (K * ((T : ℝ) * αval ^ 2)) / (2 * ((T : ℝ) * αval)) = αval * K / 2 := by
    field_simp [hT_ne, hα_ne]
  dsimp only [B, q, K] at hbase heq2 ⊢
  rw [hsum_eq, hsum_sq, heq2] at hbase
  exact hbase

/-- Literal constant-step **Theorem** (second part) when
`αbar / √T ≤ √(1 - w₄) / (√2 L)`: yields the paper's `(1)` coefficient on the second term
(absorbing the sharp `1 / 2` factor). -/
theorem thm_Kor1_const_of_le {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c w₄ αbar : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hw₄₀ : 0 < w₄) (hw₄₁ : w₄ < 1) (hαbar : 0 < αbar)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 < L) (hM : 0 ≤ M)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (hα_le : αbar / Real.sqrt T ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    (Nseq : ℕ → ℕ) (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₁ k))
    (hξ₂_meas : ∀ k ∈ Finset.Icc 1 (T + 1), Measurable (ξ₂ k))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hξ₁_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₁ k)) (korFiltU m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hξ₂_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ₂ k)) (korFiltMid m₀ ξ₁ ξ₂ ω Nseq (k - 1)) P)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
    (hFhat_int₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ₂ k s)) P)
    (hunbiased₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ₂ k s) ∂P = F x)
    (hvarInt₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₁ k s) - F x‖ ^ 2) P)
    (hvar₁ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₁ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2)
    (hvarInt₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ₂ k s) - F x‖ ^ 2) P)
    (hvar₂ : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ₂ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) :
    let αseq : ℕ → ℝ :=
      fun _ ↦ min (αbar / Real.sqrt T) (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / (αbar * Real.sqrt T) +
        αbar * (((1 - q) / q + 1 / w₄) * (boundedOpConst F L M D xref) ^ 2 +
          6 * M ^ 2 + 13 * σ ^ 2) / Real.sqrt T +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αseq (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)) ∂P := by
  intro αseq q xIt
  let αval : ℝ := min (αbar / Real.sqrt T) (Real.sqrt (1 - w₄) / (Real.sqrt 2 * L))
  let B : ℝ := boundedOpConst F L M D xref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hcap := thm_Kor1_const_capped (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hαbar hg_meas
    hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hmono hgrowth
    hxRef hh₀ hT Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas
    hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁
    hvarInt₂ hvar₂
  have hαval_eq : αval = αbar / Real.sqrt T := min_eq_left hα_le
  have hα_ne : αbar ≠ 0 := hαbar.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hsqrtT_ne : Real.sqrt T ≠ 0 := hsqrtT_pos.ne'
  have heq1 : D / ((T : ℝ) * (αbar / Real.sqrt T)) = D / (αbar * Real.sqrt T) := by
    field_simp [hα_ne, hT_ne, hsqrtT_ne]
    rw [Real.sq_sqrt hT_pos.le]
  have heq2 : (αbar / Real.sqrt T) * K / 2 = αbar * K / (2 * Real.sqrt T) := by ring
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hle2 : αbar * K / (2 * Real.sqrt T) ≤ αbar * K / Real.sqrt T :=
    div_le_div_of_nonneg_left (mul_nonneg hαbar.le hK_nn) hsqrtT_pos (by linarith)
  dsimp only [αval] at hαval_eq
  dsimp only [xIt, αseq, αval] at hcap ⊢
  rw [hαval_eq] at hcap ⊢
  rw [heq1, heq2] at hcap
  dsimp only [B, q, K] at hcap hle2 ⊢
  linarith

/-- **Remark:** infeasibility bounds for Algorithm 1 with
`N_k = ⌈k ^ (1 / r)⌉` (`1 ≤ r`), `γ_k = α_k`: (1) ratio bound for `cappedStep`, (2)–(3) the two
`O(1 / T)` / `O(1 / √T)` branches, and (4) `O(1 / T)` bound for constant step sizes. -/
theorem rem_sample_root_growth {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c w₄ αbar : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hw₄₁ : w₄ < 1) (hαbar : 0 < αbar)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M r : ℝ} (hFhat_meas : Measurable (Function.uncurry Fhat))
    (hL : 0 < L) (hM : 0 ≤ M) (hr : 1 ≤ r)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y) {T : ℕ} (hT : 1 ≤ T)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₁ j))
    (hξ₂_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₂ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))),
      Indep (mα.comap (ω t i))
        (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω (fun t ↦ Nat.ceil ((t : ℝ) ^ (1 / r))) (t - 1))
          (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil ((t : ℝ) ^ (1 / r))
    let c_step : ℝ := Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)
    let αseq : ℕ → ℝ := cappedStep αbar c_step
    let αconst : ℕ → ℝ := fun _ ↦ min (αbar / Real.sqrt T) c_step
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let G_r : ℝ := 2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r
    let xIt : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    let xConst : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αconst Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    (∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αseq (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T αseq (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D *
        ((min (αbar / Real.sqrt 2) c_step / (T * min (αbar / Real.sqrt ((T : ℝ) + 1)) c_step)) *
          G_r)) ∧
    (Real.sqrt (1 - w₄) * T / (Real.sqrt 2 * L) ≤ αbar * Real.sqrt T / Real.sqrt 2 →
      ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αseq (fun t ↦ xIt t s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun t ↦ xIt t s)) ∂P ≤
        B * Real.sqrt D * ((min (αbar * L / Real.sqrt (1 - w₄)) 1 / T) * G_r)) ∧
    (αbar * Real.sqrt T / Real.sqrt 2 < Real.sqrt (1 - w₄) * T / (Real.sqrt 2 * L) →
      ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αseq (fun t ↦ xIt t s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun t ↦ xIt t s)) ∂P ≤
        B * Real.sqrt D * ((min 1 (Real.sqrt (1 - w₄) / (αbar * L)) / Real.sqrt T) * G_r)) ∧
    (∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αconst (fun t ↦ xConst t s))
        (projectedWeightedAvg (feasibleSet Y g) T αconst (fun t ↦ xConst t s)) ∂P ≤
      B * Real.sqrt D / T * G_r) := by
  intro Nseq c_step αseq αconst B q G_r xIt xConst
  have ⟨xStar, hxStar⟩ := hSne
  have hD : 0 ≤ D := by
    simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  have hB : 0 ≤ B := boundedOpConst_nonneg F hL.le hM D xref
  have hBD : 0 ≤ B * Real.sqrt D := mul_nonneg hB (Real.sqrt_nonneg D)
  have hc_step_pos : 0 < c_step := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have h1q_lt : 1 - q < 1 := sub_lt_self 1 hq_pos
  have hlog_pos : 0 < Real.log (1 / (1 - q)) := Real.log_pos (one_lt_one_div h1q_pos h1q_lt)
  have hGr_nn : 0 ≤ G_r := by dsimp [G_r]; positivity
  have hdecay := rem_sample_root_growth_weighted (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas hL.le hr hgrowth hxRef hT αseq αseq
    (fun k _ ↦ cappedStep_nonneg hαbar.le hc_step_pos.le k)
    (Finset.sum_pos (fun k _ ↦ cappedStep_pos hαbar hc_step_pos k)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩)
    hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hω_indep hc_pos hq_lt hc_reg
  dsimp only at hdecay
  have htwo := cappedStep_max_div_sum_le hαbar hL hw₄₁ hT
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hratio_le : ((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) αseq /
        ∑ t ∈ Finset.Icc 1 T, αseq t) ≤
      min (αbar / Real.sqrt 2) c_step / (T * min (αbar / Real.sqrt ((T : ℝ) + 1)) c_step) := by
    have hsup : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) αseq =
        min (αbar / Real.sqrt 2) c_step := by
      rw [cappedStep_sup'_eq hαbar.le hT, cappedStep_apply]; norm_num
    have hden_pos : 0 < (T : ℝ) * min (αbar / Real.sqrt ((T : ℝ) + 1)) c_step :=
      mul_pos hT_pos (lt_min (div_pos hαbar (Real.sqrt_pos.mpr (by positivity))) hc_step_pos)
    have hsum_lb : (T : ℝ) * min (αbar / Real.sqrt ((T : ℝ) + 1)) c_step ≤
        ∑ t ∈ Finset.Icc 1 T, αseq t := by
      have hterm : ∀ t ∈ Finset.Icc 1 T, cappedStep αbar c_step T ≤ αseq t := fun t ht ↦
        cappedStep_antitone hαbar.le c_step (Finset.mem_Icc.mp ht).2
      calc (T : ℝ) * min (αbar / Real.sqrt ((T : ℝ) + 1)) c_step
          = ∑ _t ∈ Finset.Icc 1 T, cappedStep αbar c_step T := by
              rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul,
                cappedStep_apply]
        _ ≤ ∑ t ∈ Finset.Icc 1 T, αseq t := Finset.sum_le_sum hterm
    rw [hsup]
    exact div_le_div_of_nonneg_left (le_min (by positivity) hc_step_pos.le) hden_pos hsum_lb
  have hpart1 : ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αseq (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T αseq (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D *
        ((min (αbar / Real.sqrt 2) c_step / (T * min (αbar / Real.sqrt ((T : ℝ) + 1)) c_step)) *
          G_r) :=
    hdecay.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio_le hGr_nn) hBD)
  have hpart2 : Real.sqrt (1 - w₄) * T / (Real.sqrt 2 * L) ≤ αbar * Real.sqrt T / Real.sqrt 2 →
      ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αseq (fun t ↦ xIt t s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun t ↦ xIt t s)) ∂P ≤
        B * Real.sqrt D * ((min (αbar * L / Real.sqrt (1 - w₄)) 1 / T) * G_r) := fun hbr ↦
    hdecay.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (htwo.1 hbr) hGr_nn) hBD)
  have hpart3 : αbar * Real.sqrt T / Real.sqrt 2 < Real.sqrt (1 - w₄) * T / (Real.sqrt 2 * L) →
      ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αseq (fun t ↦ xIt t s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun t ↦ xIt t s)) ∂P ≤
        B * Real.sqrt D * ((min 1 (Real.sqrt (1 - w₄) / (αbar * L)) / Real.sqrt T) * G_r) :=
    fun hbr ↦ hdecay.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (htwo.2 hbr) hGr_nn) hBD)
  have hconst_pos : 0 < min (αbar / Real.sqrt T) c_step :=
    lt_min (div_pos hαbar (Real.sqrt_pos.mpr hT_pos)) hc_step_pos
  have hpart4 : ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αconst (fun t ↦ xConst t s))
        (projectedWeightedAvg (feasibleSet Y g) T αconst (fun t ↦ xConst t s)) ∂P ≤
      B * Real.sqrt D / T * G_r := by
    have hc_dec := rem_sample_root_growth_weighted (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas
      hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas hL.le hr hgrowth hxRef hT
      αconst αconst (fun _ _ ↦ hconst_pos.le)
      (Finset.sum_pos (fun _ _ ↦ hconst_pos) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩)
      hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hω_indep hc_pos hq_lt hc_reg
    dsimp only at hc_dec
    rw [const_max_div_sum_eq hconst_pos hT] at hc_dec
    exact hc_dec.trans_eq (by ring)
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end KorpelevichStepRates

end

end Papers.arxiv_2509_12613
