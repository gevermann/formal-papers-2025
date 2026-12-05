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

public import Papers.arxiv_2509_12613.Korpelevich

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Inverse Step-Size Weighted and Parameter-Free Korpelevich Rates

Section 5.2 convergence rates for Algorithm 1 (Modified Stochastic Korpelevich Method) under
inverse step-size weights `γ_k = α_k⁻¹`
and the uncapped parameter-free diminishing step-size regime.

## Main declarations

- `kor_inv_avg_expectation`, `thm_Kor2_capped`, `thm_Kor2_of_le`: Theorem `\label{thm_Kor2}`
  `O(1 / √T)` convergence rate with inverse step-size weights `γ_k = α_k⁻¹`.
- `rem_infeas_conv_inv_avg_general`, `rem_infeas_conv_inv_avg`: Remark
  `\label{rem_infeas_conv_inv_avg}` `O(1 / T)` infeasibility decay under `γ_k = α_k⁻¹`.
- `rem_Kor_parameter_free`, `rem_Kor_parameter_free_infeas`: Remark `\label{rem_Kor_parameter_free}`
  uncapped parameter-free convergence rates and `O(1 / T)` infeasibility bound.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 5.2: `\label{thm_Kor2}` (lines 1110–1116; the uncapped bound on `α_T⁻¹ ^ 2` requires
  `αbar ≤ √(1 - w₄) / L`, while `thm_Kor2_capped` holds for all `αbar > 0`), and
  `\label{rem_Kor_parameter_free}`.
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section KorpelevichInvHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma path_sum_inv_of_step {α Ξ : Type*} {Y : Set H} {g : α → H → ℝ}
    {subgradSel : α → H → H} (d₀ : H) (β M_g D : ℝ) (F : H → H) (Fhat : H → Ξ → H)
    (M q C_B C_extra : ℝ) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ₁ ξ₂ : ℕ → Ξ)
    (ω : ℕ → ℕ → α) {x₀ h₀ x : H} {T : ℕ} (hT : 1 ≤ T)
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a)) (hSne : (feasibleSet Y g).Nonempty)
    (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D) (hx₀ : x₀ ∈ Y)
    (hh₀ : h₀ ∈ feasibleSet Y g) (hx : x ∈ feasibleSet Y g)
    (hant : Antitone αseq) (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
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
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
        ⟪F x, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ ≤
      2 * D * (αseq T)⁻¹ ^ 2 -
        (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
          ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        (q / (1 - q)) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
          Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * ∑ k ∈ Finset.Icc 1 T, γ k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
        ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
          (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra +
            7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) := by
  intro xIt v u b₁ b₂ h γ
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k := fun k hk ↦ inv_pos.mpr (hα_pos k hk)
  have hγ_sum_ne : ∑ k ∈ Finset.Icc 1 T, γ k ≠ 0 :=
    (Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hlhs : ∑ k ∈ Finset.Icc 1 T,
      2 * γ k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ =
      2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
        ⟪F x, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ := by
    rw [projectedWeightedAvg_def]
    exact kor_two_mul_sum_inner_eq hγ_sum_ne (F x)
      (fun k ↦ Optimization.metricProj (feasibleSet Y g) (xIt k)) x
  let φ : ℕ → ℝ := fun k ↦ ‖v k - x‖ ^ 2 + ‖h k - x‖ ^ 2
  have hper : ∀ k ∈ Finset.Icc 1 T,
      2 * γ k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
        (((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) +
          ((αseq k)⁻¹ ^ 2 - (αseq (k - 1))⁻¹ ^ 2) * φ k) -
          (β * (2 - β) / M_g ^ 2) * ((γ k / αseq k) * ∑ i ∈ Finset.Icc 1 (Nseq k),
            (max (g (ω k i)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2) +
          (q / (1 - q)) * ((γ k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2) +
          2 * (γ k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ) +
          (γ k * αseq k) * (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra +
            7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) := by
    intro k hk
    have hαk_ne : αseq k ≠ 0 := (hα_pos k hk).ne'
    have hmul := mul_le_mul_of_nonneg_left (hstep k hk) (inv_nonneg.mpr (sq_nonneg (αseq k)))
    have hL : ((αseq k) ^ 2)⁻¹ *
        (2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ) =
        2 * γ k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ := by
      dsimp [γ]; field_simp [hαk_ne]
    have hR : ((αseq k) ^ 2)⁻¹ *
        (‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
          (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
            (max (g (ω k i)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
          (q / (1 - q)) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
          2 * αseq k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
          (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra +
            7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) * (αseq k) ^ 2) =
        (((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) +
          ((αseq k)⁻¹ ^ 2 - (αseq (k - 1))⁻¹ ^ 2) * φ k) -
          (β * (2 - β) / M_g ^ 2) * ((γ k / αseq k) * ∑ i ∈ Finset.Icc 1 (Nseq k),
            (max (g (ω k i)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2) +
          (q / (1 - q)) * ((γ k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2) +
          2 * (γ k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ) +
          (γ k * αseq k) * (C_B * ‖F x‖ ^ 2 + 6 * M ^ 2 + C_extra +
            7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) := by
      dsimp [φ, γ]; field_simp [hαk_ne]; ring
    linarith
  have hsum := Finset.sum_le_sum hper
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  have hφ_bd : ∀ k ∈ Finset.Icc 1 T, φ k ≤ 2 * D := fun k _ ↦ by
    have hvk : v k ∈ Y := korpelevichV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq
      ξ₁ ξ₂ ω hx₀ k
    have hhk : h k ∈ Y := feasibleSet_subset_base Y g
      (projErrSeq_mem hScl hSconv b₂ αseq hh₀ k)
    have h1 : ‖v k - x‖ ^ 2 ≤ D := hdiam _ hvk _ hxY
    have h2 : ‖h k - x‖ ^ 2 ≤ D := hdiam _ hhk _ hxY
    dsimp [φ]; linarith
  have htele : ∑ k ∈ Finset.Icc 1 T,
      ((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) ≤
      2 * D * (αseq 0)⁻¹ ^ 2 := by
    let ψ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹ ^ 2 * φ (k + 1)
    have hIcc : Finset.Icc 1 T = (Finset.range T).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨hm1, hmT⟩ ↦ ⟨m - 1, by omega, by omega⟩,
        fun ⟨i, hiT, hm⟩ ↦ by subst hm; exact ⟨Nat.succ_pos i, hiT⟩⟩
    have hcongr : ∑ k ∈ Finset.Icc 1 T,
        ((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) = ψ 0 - ψ T := by
      rw [hIcc, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one]
      exact Finset.sum_range_sub' ψ T
    rw [hcongr]
    have h1_mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
    have hψ0 : ψ 0 ≤ 2 * D * (αseq 0)⁻¹ ^ 2 := by
      dsimp [ψ]; nlinarith [hφ_bd 1 h1_mem, sq_nonneg (αseq 0)⁻¹]
    have hψT : 0 ≤ ψ T := by
      dsimp [ψ, φ]; exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hdiff_sum : ∑ k ∈ Finset.Icc 1 T, ((αseq k)⁻¹ ^ 2 - (αseq (k - 1))⁻¹ ^ 2) * φ k ≤
      2 * D * ((αseq T)⁻¹ ^ 2 - (αseq 0)⁻¹ ^ 2) :=
    sum_inv_sq_sub_mul_le hα_pos hant hφ_bd
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  linarith

private lemma kor_inv_avg_uncapped_rhs {αbar D K lhs V : ℝ} {T : ℕ}
    (hαbar : 0 < αbar) (hD : 0 ≤ D) (hK : 0 ≤ K) (hT : 2 ≤ T)
    (hbase : lhs ≤
      D * (Real.sqrt ((T : ℝ) + 1) / αbar) ^ 2 /
          (∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹) +
        (K * T) / (2 * ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹) + V) :
    lhs ≤ (3 * D / αbar + αbar * K) /
        (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) + V := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT1_le : (T : ℝ) + 1 ≤ (3 / 2 : ℝ) * T := by
    have h2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hcoeff_pos : 0 < Real.sqrt (3 / 2) - 2 / 3 := by
    have hlt : (2 / 3 : ℝ) < Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  let S_lb : ℝ := (1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2)
  have hS_lb_pos : 0 < S_lb :=
    mul_pos (mul_pos (one_div_pos.mpr hαbar) hcoeff_pos) (Real.rpow_pos_of_pos hT_pos _)
  have hS_ge : S_lb ≤ ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹ :=
    sum_sqrt_ge hαbar hT
  have hnum1 : D * (Real.sqrt ((T : ℝ) + 1) / αbar) ^ 2 ≤ D * ((3 / 2 : ℝ) * T / αbar ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hD
    rw [div_pow, Real.sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right hT1_le (sq_nonneg αbar)
  have hterm1 : D * (Real.sqrt ((T : ℝ) + 1) / αbar) ^ 2 /
      (∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹) ≤
      D * ((3 / 2 : ℝ) * T / αbar ^ 2) / S_lb :=
    div_le_div₀ (by positivity) hnum1 hS_lb_pos hS_ge
  have hterm2 : (K * T) / (2 * ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹) ≤
      (K * T) / (2 * S_lb) :=
    div_le_div_of_nonneg_left (mul_nonneg hK hT_pos.le) (by positivity) (by linarith)
  have hpow : (T : ℝ) ^ ((3 : ℝ) / 2) = (T : ℝ) * Real.sqrt T :=
    rpow_three_halves_eq_mul_sqrt hT_pos.le
  have hα_ne : αbar ≠ 0 := hαbar.ne'
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hc_ne : Real.sqrt (3 / 2) - 2 / 3 ≠ 0 := hcoeff_pos.ne'
  have hid : D * ((3 / 2 : ℝ) * T / αbar ^ 2) / S_lb + (K * T) / (2 * S_lb) =
      (3 * D / αbar + αbar * K) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) := by
    dsimp [S_lb]; rw [hpow]; field_simp [hα_ne, hT_ne, hsqrtT_ne, hc_ne]
  linarith

end KorpelevichInvHelpers

section KorpelevichInvRates

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Expected modified dual-gap inequality for Algorithm 1 with inverse step-size weights
`γ_k = α_k⁻¹` (`\eqref{inv_avg_eq1}`–`\eqref{inv_avg_eq2}` and Section 5.2 intermediate bound),
for any antitone positive step-size sequence `α_k ≤ √(1 - w₄) / (√2 L)`. -/
theorem kor_inv_avg_expectation {Y : Set H}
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
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k) (hant : Antitone αseq)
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
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      D * (αseq T)⁻¹ ^ 2 / (∑ k ∈ Finset.Icc 1 T, γ k) +
        ((((1 - q) / q + 1 / w₄) * (boundedOpConst F L M D xref) ^ 2 +
            6 * M ^ 2 + 13 * σ ^ 2) * T) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T γ (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)) ∂P := by
  intro γ q xIt
  let B : ℝ := boundedOpConst F L M D xref
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  let ζ : ℝ := q / (1 - q)
  have hζ_pos : 0 < ζ := div_pos hq_pos h1q_pos
  have hCB : 0 ≤ (1 - q) / q + 1 / w₄ := by positivity
  have hζ_inv : 1 / ζ + 1 / w₄ = (1 - q) / q + 1 / w₄ := by
    dsimp [ζ]; rw [one_div_div]
  have hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k := fun k hk ↦ inv_pos.mpr (hα_pos k hk)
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
      2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
          ⟪F x, projectedWeightedAvg (feasibleSet Y g) T γ xIt' - x⟫_ℝ ≤
        2 * D * (αseq T)⁻¹ ^ 2 - (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
            ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2 +
          (q / (1 - q)) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
            Metric.infDist (xIt' k) (feasibleSet Y g) ^ 2 +
          2 * ∑ k ∈ Finset.Icc 1 T, γ k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
          ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
            (((1 - q) / q + 1 / w₄) * ‖F x‖ ^ 2 + 6 * M ^ 2 + 0 +
              7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) := fun s x hx ↦ by
    simpa only [add_zero] using path_sum_inv_of_step d₀ β M_g D F Fhat M q
      ((1 - q) / q + 1 / w₄) 0 αseq Nseq (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s)
      (fun t i ↦ ω t i s) hT hYcl hYconv hgcont hgconv hSne hdiam (hx₀_mem s) hh₀ hx
      hant hα_pos fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hlem := lem_Kor2 hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne Fhat hL
          hw₄₀ hw₄₁ hζ_pos hmono hgrowth αseq Nseq (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s)
          (fun t i ↦ ω t i s) (h₀ := h₀) (hx₀_mem s) hx hk1 (hα_pos k hk) (hα_ub k hk)
        rw [hζ_inv, korErr₁_def, korErr₂_def] at hlem
        dsimp only at hlem ⊢
        simpa only [add_zero] using hlem
  have hexp := kor_expectation_weighted (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL.le hM hgrowth hxRef hh₀ hT
    αseq γ Nseq hN_pos hα_pos hγ_pos hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas
    hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁
    hvar₁ hvarInt₂ hvar₂ hCB hpath
  have hγ_sum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, γ k :=
    Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hγ_sum_ne : ∑ k ∈ Finset.Icc 1 T, γ k ≠ 0 := hγ_sum_pos.ne'
  have hinit : 2 * D * (αseq T)⁻¹ ^ 2 / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) =
      D * (αseq T)⁻¹ ^ 2 / (∑ k ∈ Finset.Icc 1 T, γ k) := by
    field_simp [hγ_sum_ne]
  have hprod : ∑ k ∈ Finset.Icc 1 T, γ k * αseq k = (T : ℝ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 T, γ k * αseq k = 1 := fun k hk ↦ by
      dsimp [γ]; exact inv_mul_cancel₀ (hα_pos k hk).ne'
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega,
      nsmul_eq_mul, mul_one]
  simpa only [add_zero, hinit, hprod] using hexp

/-- Repaired **Theorem** (valid for all `αbar > 0`, `2 ≤ T`): expected
modified dual-gap bound with inverse step-size weights `γ_k = (cappedStep αbar c_step k)⁻¹`. -/
theorem thm_Kor2_capped {Y : Set H}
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
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 2 ≤ T)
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
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      D * (max (Real.sqrt ((T : ℝ) + 1) / αbar) c_step⁻¹) ^ 2 /
          max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2))
            (c_step⁻¹ * T) +
        ((((1 - q) / q + 1 / w₄) * (boundedOpConst F L M D xref) ^ 2 +
            6 * M ^ 2 + 13 * σ ^ 2) * T) /
          (2 * max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2))
            (c_step⁻¹ * T)) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T γ (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)) ∂P := by
  intro c_step αseq γ q xIt
  let B : ℝ := boundedOpConst F L M D xref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have ⟨xStar, hxStar⟩ := hSne
  have hD : 0 ≤ D := by
    simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  have hT1 : 1 ≤ T := by omega
  have hc_step_pos : 0 < c_step := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hbase := kor_inv_avg_expectation (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas
    hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hmono hgrowth
    hxRef hh₀ hT1 αseq Nseq hN_pos (cappedStep_antitone hαbar.le c_step)
    (fun k _ ↦ cappedStep_pos hαbar hc_step_pos k) (fun k _ ↦ cappedStep_le_cap αbar c_step k)
    hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos
    hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁ hvarInt₂ hvar₂
  have hmax_inv : (αseq T)⁻¹ = max (Real.sqrt ((T : ℝ) + 1) / αbar) c_step⁻¹ := by
    rw [← inv_cappedStep_max_eq hαbar hc_step_pos hT1]
    refine le_antisymm (Finset.le_sup' (fun k ↦ (cappedStep αbar c_step k)⁻¹)
      (Finset.mem_Icc.mpr ⟨hT1, le_rfl⟩)) ?_
    exact Finset.sup'_le _ _ fun k hk ↦
      inv_anti₀ (cappedStep_pos hαbar hc_step_pos T)
        (cappedStep_antitone hαbar.le c_step (Finset.mem_Icc.mp hk).2)
  have hsum_ge := inv_cappedStep_sum_ge hαbar hc_step_pos hT
  have hden_pos : 0 < max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) *
      (T : ℝ) ^ ((3 : ℝ) / 2)) (c_step⁻¹ * T) :=
    lt_max_of_lt_right (mul_pos (inv_pos.mpr hc_step_pos) (Nat.cast_pos.mpr hT1))
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hT_nn : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h1 : D * (αseq T)⁻¹ ^ 2 / (∑ k ∈ Finset.Icc 1 T, γ k) ≤
      D * (max (Real.sqrt ((T : ℝ) + 1) / αbar) c_step⁻¹) ^ 2 /
        max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2))
          (c_step⁻¹ * T) := by
    rw [hmax_inv]
    exact div_le_div_of_nonneg_left (mul_nonneg hD (sq_nonneg _)) hden_pos hsum_ge
  have h2 : (K * T) / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) ≤
      (K * T) / (2 * max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) *
        (T : ℝ) ^ ((3 : ℝ) / 2)) (c_step⁻¹ * T)) :=
    div_le_div_of_nonneg_left (mul_nonneg hK_nn hT_nn) (by positivity) (by linarith)
  dsimp only [B, q, K] at hbase h1 h2 ⊢
  linarith

/-- Literal **Theorem** when `αbar ≤ √(1 - w₄) / L` (`2 ≤ T`): `O(1 / √T)`
expected modified dual-gap rate under inverse step-size weights `γ_k = α_k⁻¹`. -/
theorem thm_Kor2_of_le {Y : Set H}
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
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 2 ≤ T)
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
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      (3 * D / αbar + αbar * (((1 - q) / q + 1 / w₄) *
          (boundedOpConst F L M D xref) ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2)) /
          (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T γ (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)) ∂P := by
  intro αseq γ q xIt
  let B : ℝ := boundedOpConst F L M D xref
  let K : ℝ := ((1 - q) / q + 1 / w₄) * B ^ 2 + 6 * M ^ 2 + 13 * σ ^ 2
  have ⟨xStar, hxStar⟩ := hSne
  have hD : 0 ≤ D := by
    simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  have hT1 : 1 ≤ T := by omega
  have hc_step_pos : 0 < Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) :=
    div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hbase := kor_inv_avg_expectation (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hw₄₀ hw₄₁ hg_meas
    hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hmono hgrowth
    hxRef hh₀ hT1 αseq Nseq hN_pos (cappedStep_antitone hαbar.le _)
    (fun k _ ↦ cappedStep_pos hαbar hc_step_pos k) (fun k _ ↦ cappedStep_le_cap _ _ k) hm₀
    hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos
    hq_lt hc_reg hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁ hvarInt₂ hvar₂
  have hdiv2 : αbar / Real.sqrt 2 ≤ Real.sqrt (1 - w₄) / (Real.sqrt 2 * L) := by
    have h := div_le_div_of_nonneg_right hα_le (Real.sqrt_nonneg 2)
    rwa [div_div, mul_comm L (Real.sqrt 2)] at h
  have hαT : αseq T = αbar / Real.sqrt ((T : ℝ) + 1) :=
    cappedStep_eq_uncapped hαbar.le hT1 hdiv2
  have hsum_eq : ∑ k ∈ Finset.Icc 1 T, (αseq k)⁻¹ =
      ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp [αseq]
    rw [cappedStep_eq_uncapped hαbar.le (Finset.mem_Icc.mp hk).1 hdiv2]
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  dsimp only [γ] at hbase ⊢
  rw [hαT, inv_div, hsum_eq] at hbase
  exact kor_inv_avg_uncapped_rhs hαbar hD hK_nn hT hbase

/-- General infeasibility bound of **Remark** under inverse
step-size weights `γ_k = α_k⁻¹` and any `N_k ≥ 1`. -/
theorem rem_infeas_conv_inv_avg_general {Y : Set H}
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
    {xref : H} (hxRef : xref ∈ Y) {T : ℕ} (hT : 1 ≤ T) (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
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
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D *
        (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) (fun t ↦ (Real.sqrt (1 - q)) ^ Nseq t) :=
  rem_sample_root_growth_general hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
    hMg_pos hbd hSne hdiam hFhat_meas hL hgrowth hxRef hT αseq (fun k ↦ (αseq k)⁻¹) Nseq
    (fun k hk ↦ (inv_pos.mpr (hα_pos k hk)).le)
    (Finset.sum_pos (fun k hk ↦ inv_pos.mpr (hα_pos k hk))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩)
    hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hω_indep hc_pos hq_lt hc_reg

/-- **Remark:** `O(1 / T)` infeasibility decay for
Algorithm 1 with `N_k = ⌈k ^ (1 / r)⌉` (`1 ≤ r`) and inverse step-size weights
`γ_k = (cappedStep αbar c_step k)⁻¹` (`2 ≤ T`): yields both the exact max/max bound from
`main.tex` line 1173 and the simplified `O(1 / T)` upper estimate. -/
theorem rem_infeas_conv_inv_avg {Y : Set H}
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
    {xref : H} (hxRef : xref ∈ Y) {T : ℕ} (hT : 2 ≤ T)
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
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let G_r : ℝ := 2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r
    let xIt : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    (∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D *
        ((max (Real.sqrt ((T : ℝ) + 1) / αbar) c_step⁻¹ /
          max ((1 / αbar) * (Real.sqrt (3 / 2) - 2 / 3) * (T : ℝ) ^ ((3 : ℝ) / 2))
            (c_step⁻¹ * T)) * G_r)) ∧
    (∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D * (((Real.sqrt 2 / (Real.sqrt (3 / 2) - 2 / 3)) / T) * G_r)) := by
  intro Nseq c_step αseq γ B q G_r xIt
  have ⟨xStar, hxStar⟩ := hSne
  have hD : 0 ≤ D := by
    simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  have hB : 0 ≤ B := boundedOpConst_nonneg F hL.le hM D xref
  have hBD : 0 ≤ B * Real.sqrt D := mul_nonneg hB (Real.sqrt_nonneg D)
  have hT1 : 1 ≤ T := by omega
  have hc_step_pos : 0 < c_step := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hlog_pos : 0 < Real.log (1 / (1 - q)) :=
    Real.log_pos (one_lt_one_div h1q_pos (sub_lt_self 1 hq_pos))
  have hGr_nn : 0 ≤ G_r := by dsimp [G_r]; positivity
  have hdecay := rem_sample_root_growth_weighted (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas hL.le hr hgrowth hxRef hT1 αseq γ
    (fun k _ ↦ (inv_pos.mpr (cappedStep_pos hαbar hc_step_pos k)).le)
    (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (cappedStep_pos hαbar hc_step_pos k))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩)
    hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hω_indep hc_pos hq_lt hc_reg
  dsimp only at hdecay
  refine ⟨hdecay.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (inv_cappedStep_max_div_sum_le hαbar hc_step_pos hT) hGr_nn) hBD), ?_⟩
  exact hdecay.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (inv_cappedStep_max_div_sum_le_div hαbar hc_step_pos hT) hGr_nn) hBD)

/-- **Remark:** parameter-free convergence rates of
Algorithm 1 with uncapped diminishing step sizes `α_k = αbar / √(k + 1)` (`αbar > 0`, with no
upper-bound cap on `αbar` or `w₄` dependence): (1) `O(log T / √T)` under `γ_k = α_k` (`1 ≤ T`),
and (2) `O(1 / √T)` under `γ_k = α_k⁻¹` (`2 ≤ T`). -/
theorem rem_Kor_parameter_free {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c αbar : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hαbar : 0 < αbar)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 ≤ L) (hM : 0 ≤ M)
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
    let αseq : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let γ_inv : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let K : ℝ := (1 / q) * B ^ 2 + 6 * M ^ 2 + 2 * L ^ 2 * D + 13 * σ ^ 2
    let xIt : ℕ → Ω → H := fun k s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
    (∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      Real.sqrt 2 * D / (αbar * Real.sqrt T) +
        ((αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) / Real.sqrt T +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αseq (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)) ∂P) ∧
    (2 ≤ T →
      ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T γ_inv (fun k ↦ xIt k s)) ∂P ≤
        (3 * D / αbar + αbar * K) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
          ∫ s, infeasTerm (feasibleSet Y g) F
            (weightedAvg T γ_inv (fun k ↦ xIt k s))
            (projectedWeightedAvg (feasibleSet Y g) T γ_inv (fun k ↦ xIt k s)) ∂P) := by
  intro αseq γ_inv B q K xIt
  have ⟨xStar, hxStar⟩ := hSne
  have hD : 0 ≤ D := by
    simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  let ζ : ℝ := q / (1 - q)
  have hζ_pos : 0 < ζ := div_pos hq_pos h1q_pos
  have hCB : 0 ≤ 1 / q := by positivity
  have hζ_inv : 1 / ζ + 1 = 1 / q := by
    dsimp [ζ]; field_simp [hq_pos.ne', h1q_pos.ne']; ring
  have hα_pos : ∀ k, 0 < αseq k := fun k ↦ div_pos hαbar (Real.sqrt_pos.mpr (by positivity))
  have hα_ant : Antitone αseq := fun k j hkj ↦ by
    dsimp [αseq]
    exact div_le_div_of_nonneg_left hαbar.le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hkj))
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
  have hnorm_part : ∫ s, modDualGap (feasibleSet Y g) F
        (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      Real.sqrt 2 * D / (αbar * Real.sqrt T) +
        ((αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) / Real.sqrt T +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αseq (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)) ∂P := by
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
              ((1 / q) * ‖F x‖ ^ 2 + 6 * M ^ 2 + 2 * L ^ 2 * D +
                7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) := fun s x hx ↦ by
      exact kor_path_sum_normal d₀ β M_g D F Fhat M q (1 / q) (2 * L ^ 2 * D) αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) hT hYcl hYconv hgcont hgconv hSne
        hdiam (hx₀_mem s) hh₀ hx (fun k _ ↦ hα_pos k) fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hlem := lem_Kor2_unbounded hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne
            hdiam Fhat hζ_pos hmono hgrowth αseq Nseq (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s)
            (fun t i ↦ ω t i s) (h₀ := h₀) (hx₀_mem s) hx hk1 (hα_pos k)
          rw [hζ_inv, korErr₁_def, korErr₂_def] at hlem
          dsimp only at hlem ⊢
          exact hlem
    have hexp := kor_expectation_weighted (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
      hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hgrowth hxRef hh₀ hT
      αseq αseq Nseq hN_pos (fun k _ ↦ hα_pos k) (fun k _ ↦ hα_pos k) hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂
      ω hξ₁_meas hξ₂_meas hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg hFhat_int₂
      hunbiased₂ hvarInt₁ hvar₁ hvarInt₂ hvar₂ hCB hpath
    have hsum_ge := sum_invSqrt_ge hαbar hT
    have hsum_sq := sum_invSqrt_sq_le αbar T
    have hden_pos : 0 < αbar * Real.sqrt T / Real.sqrt 2 := by
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      positivity
    have hsq_eq : ∑ k ∈ Finset.Icc 1 T, αseq k * αseq k = ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ (sq (αseq k)).symm
    have h1 : 2 * D / (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) ≤
        2 * D / (2 * (αbar * Real.sqrt T / Real.sqrt 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : (K * ∑ k ∈ Finset.Icc 1 T, αseq k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) ≤
        (K * (αbar ^ 2 * Real.log ((T : ℝ) + 1))) /
          (2 * (αbar * Real.sqrt T / Real.sqrt 2)) := by
      rw [hsq_eq]
      exact div_le_div₀ (mul_nonneg hK_nn (mul_nonneg (sq_nonneg _) hlog_nn))
        (mul_le_mul_of_nonneg_left hsum_sq hK_nn) (by positivity) (by linarith)
    have hα_ne : αbar ≠ 0 := hαbar.ne'
    have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne'
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have heq1 : 2 * D / (2 * (αbar * Real.sqrt T / Real.sqrt 2)) =
        Real.sqrt 2 * D / (αbar * Real.sqrt T) := by
      field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]
    have heq2 : (K * (αbar ^ 2 * Real.log ((T : ℝ) + 1))) /
          (2 * (αbar * Real.sqrt T / Real.sqrt 2)) =
        ((αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) / Real.sqrt T := by
      field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]
      rw [Real.sq_sqrt (by norm_num)]
    dsimp only [K, αseq] at hexp h1 h2 heq2 ⊢
    linarith
  refine ⟨hnorm_part, fun hT2 ↦ ?_⟩
  have hpath_inv : ∀ s : Ω, ∀ x ∈ feasibleSet Y g,
      let u := fun k ↦ korpelevichU Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let v := fun k ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let xIt' := fun k ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) (x₀ s) k
      let b₁ : ℕ → H := fun j ↦ F (xIt' (j - 1)) - Fhat (xIt' (j - 1)) (ξ₁ j s)
      let b₂ : ℕ → H := fun j ↦ F (u j) - Fhat (u j) (ξ₂ j s)
      let h := projErrSeq (feasibleSet Y g) b₂ αseq h₀
      2 * (∑ k ∈ Finset.Icc 1 T, γ_inv k) *
          ⟪F x, projectedWeightedAvg (feasibleSet Y g) T γ_inv xIt' - x⟫_ℝ ≤
        2 * D * (αseq T)⁻¹ ^ 2 -
          (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (γ_inv k / αseq k) *
            ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2 +
          (q / (1 - q)) * ∑ k ∈ Finset.Icc 1 T, (γ_inv k / αseq k) *
            Metric.infDist (xIt' k) (feasibleSet Y g) ^ 2 +
          2 * ∑ k ∈ Finset.Icc 1 T, γ_inv k * ⟪b₂ (k + 1), u (k + 1) - h k⟫_ℝ +
          ∑ k ∈ Finset.Icc 1 T, (γ_inv k * αseq k) *
            ((1 / q) * ‖F x‖ ^ 2 + 6 * M ^ 2 + 2 * L ^ 2 * D +
              7 * ‖b₂ (k + 1)‖ ^ 2 + 6 * ‖b₁ (k + 1)‖ ^ 2) := fun s x hx ↦ by
    exact path_sum_inv_of_step d₀ β M_g D F Fhat M q (1 / q) (2 * L ^ 2 * D) αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun t i ↦ ω t i s) hT hYcl hYconv hgcont hgconv hSne
      hdiam (hx₀_mem s) hh₀ hx hα_ant (fun k _ ↦ hα_pos k) fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hlem := lem_Kor2_unbounded hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne
          hdiam Fhat hζ_pos hmono hgrowth αseq Nseq (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s)
          (fun t i ↦ ω t i s) (h₀ := h₀) (hx₀_mem s) hx hk1 (hα_pos k)
        rw [hζ_inv, korErr₁_def, korErr₂_def] at hlem
        dsimp only at hlem ⊢
        exact hlem
  have hexp_inv := kor_expectation_weighted (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hgrowth hxRef hh₀ hT αseq
    γ_inv Nseq hN_pos (fun k _ ↦ hα_pos k) (fun k _ ↦ inv_pos.mpr (hα_pos k)) hm₀ hx₀_meas
    hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hξ₁_indep hξ₂_indep hω_indep hc_pos hq_lt hc_reg
    hFhat_int₂ hunbiased₂ hvarInt₁ hvar₁ hvarInt₂ hvar₂ hCB hpath_inv
  have hγ_sum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, γ_inv k :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hα_pos k)) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hγ_sum_ne : ∑ k ∈ Finset.Icc 1 T, γ_inv k ≠ 0 := hγ_sum_pos.ne'
  have hinit : 2 * D * (αseq T)⁻¹ ^ 2 / (2 * ∑ k ∈ Finset.Icc 1 T, γ_inv k) =
      D * (Real.sqrt ((T : ℝ) + 1) / αbar) ^ 2 / ∑ k ∈ Finset.Icc 1 T, γ_inv k := by
    have hinvT : (αseq T)⁻¹ = Real.sqrt ((T : ℝ) + 1) / αbar := by
      dsimp [αseq]; exact inv_div _ _
    rw [hinvT]; field_simp [hγ_sum_ne]
  have hprod : ∑ k ∈ Finset.Icc 1 T, γ_inv k * αseq k = (T : ℝ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 T, γ_inv k * αseq k = 1 := fun k _ ↦ by
      dsimp [γ_inv]; exact inv_mul_cancel₀ (hα_pos k).ne'
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega,
      nsmul_eq_mul, mul_one]
  dsimp only [K] at hexp_inv ⊢
  rw [hinit, hprod] at hexp_inv
  exact kor_inv_avg_uncapped_rhs hαbar hD hK_nn hT2 hexp_inv

/-- Parameter-free `O(1 / T)` infeasibility bound of **Remark**
under uncapped `α_k = αbar / √(k + 1)`, `γ_k = α_k⁻¹`, and `N_k = ⌈k ^ (1 / r)⌉` (`1 ≤ r`,
`2 ≤ T`). -/
theorem rem_Kor_parameter_free_infeas {Y : Set H}
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c αbar : ℝ}
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hαbar : 0 < αbar)
    (hg_meas : Measurable (Function.uncurry g))
    (hsel_meas : Measurable (Function.uncurry subgradSel))
    (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    {F : H → H} {Fhat : H → Ξ → H} {L M r : ℝ} (hFhat_meas : Measurable (Function.uncurry Fhat))
    (hL : 0 ≤ L) (hr : 1 ≤ r)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y) {T : ℕ} (hT : 2 ≤ T)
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
    let αseq : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D *
        ((Real.sqrt 3 / (Real.sqrt 2 * (Real.sqrt (3 / 2) - 2 / 3) * T)) *
          (2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r)) := by
  intro Nseq αseq γ B q xIt
  have ⟨xStar, hxStar⟩ := hSne
  have hD : 0 ≤ D := by
    simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  have hM : 0 ≤ M := by
    have h := hgrowth xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
    simpa using h
  have hB : 0 ≤ B := boundedOpConst_nonneg F hL hM D xref
  have hBD : 0 ≤ B * Real.sqrt D := mul_nonneg hB (Real.sqrt_nonneg D)
  have hT1 : 1 ≤ T := by omega
  have hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k := fun k _ ↦ by
    dsimp [γ, αseq]; exact inv_pos.mpr (div_pos hαbar (Real.sqrt_pos.mpr (by positivity)))
  have hdecay := rem_sample_root_growth_weighted (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas hL hr hgrowth hxRef hT1 αseq γ
    (fun k hk ↦ (hγ_pos k hk).le)
    (Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩⟩)
    hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hω_indep hc_pos hq_lt hc_reg
  dsimp only at hdecay
  have hsup : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT1) γ =
      Real.sqrt ((T : ℝ) + 1) / αbar := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      dsimp [γ, αseq]; rw [inv_div]
      exact div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hk).2)) hαbar.le
    · have hmem : T ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hT1, le_rfl⟩
      have hle := Finset.le_sup' γ hmem
      dsimp [γ, αseq] at hle
      rwa [inv_div] at hle
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hlog_pos : 0 < Real.log (1 / (1 - q)) :=
    Real.log_pos (one_lt_one_div h1q_pos (sub_lt_self 1 hq_pos))
  have hGr_nn : 0 ≤ 2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r := by positivity
  have hinv := invSqrt_max_div_sum_inv_le hαbar hT
  have hratio : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT1) γ /
        (∑ t ∈ Finset.Icc 1 T, γ t) ≤
      Real.sqrt 3 / (Real.sqrt 2 * (Real.sqrt (3 / 2) - 2 / 3) * T) := by
    rw [hsup]
    exact hinv
  exact hdecay.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hGr_nn) hBD)

end KorpelevichInvRates

end

end Papers.arxiv_2509_12613
