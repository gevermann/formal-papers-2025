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

public import Papers.arxiv_2509_12613.SetValuedCore
public import Papers.arxiv_2509_12613.SetValuedKorpelevich
public import Papers.arxiv_2509_12613.Popov

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Set-Valued Popov Convergence Rates and Infeasibility Bounds

Section 7 (`\label{sec:multi_valued_F}`, `main.tex` lines 1405–1473) set-valued extension of
Algorithm 3 (Modified Stochastic Popov Method) and expected infeasibility wrappers for Algorithms 1
and 3 in the set-valued setting.

## Main results

- `popov_expectation_weighted_mv`, `popov_expectation_weighted_eight_mv`: general weighted
  expected `modDualGapMV` bounds for Algorithm 3 (`5 * σ^2` sharp and `8 * σ^2` paper constants).
- `thm_Popov_mv`: set-valued counterpart of `\label{thm_Popov}` covering diminishing `γ_k = α_k`,
  constant uniform, and diminishing `γ_k = α_k⁻¹` (`2 ≤ T`) regimes.
- `popov_infeas_mv`, `korpelevich_infeas_mv`: set-valued expected infeasibility bounds
  `B_mv * 𝔼[‖xHat - xTil‖]` for Algorithms 3 and 1 under an arbitrary schedule `Nseq`.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`), Section 7
(`\label{sec:multi_valued_F}`, lines 1405–1473).
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section SetValuedPopovPathSums

private lemma sum_Icc_tele_succ_mv (φ : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (φ k - φ (k + 1)) = φ 1 - φ (T + 1) := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]; linarith

private lemma sum_Icc_inv_tele_succ_mv (α φ : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, ((α (k - 1))⁻¹ ^ 2 * φ k - (α k)⁻¹ ^ 2 * φ (k + 1)) =
      (α 0)⁻¹ ^ 2 * φ 1 - (α T)⁻¹ ^ 2 * φ (T + 1) := by
  induction T with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      have hsub : n + 1 - 1 = n := Nat.succ_sub_one n
      rw [hsub] at *; linarith

section PathSumCommon

variable {H α Ξ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Y : Set H} {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) (β M_g D : ℝ)
  {F : H → Set H} {sel : H → H} (Fhat : H → Ξ → H) {L M q : ℝ} (hL : 0 ≤ L) (hq₀ : 0 < q)
  (hq₁ : q < 1) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y) (hgcont : ∀ a, Continuous (g a))
  (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
  (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
    subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
  (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
  (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
  (hβ₀ : 0 < β) (hβ₂ : β < 2) (hsel_mem : ∀ z ∈ Y, sel z ∈ F z)
  (hmono : IsSetValuedMonotoneOn Y F) (hgrowth : IsSetValuedGrowthOn Y L M F)
  {xref fref : H} (hxRef : xref ∈ Y) (hfRef : fref ∈ F xref)
  (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α)
  {x₀ h₀ x fx : H} {T : ℕ} (hT : 1 ≤ T) (hx₀ : x₀ ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g)
  (hx : x ∈ feasibleSet Y g) (hfx : fx ∈ F x) (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)

include hL hq₀ hq₁ hYcl hYconv hgcont hgconv hsel hbd hSne hdiam hβ₀ hβ₂ hsel_mem hmono hgrowth
  hxRef hfRef hT hx₀ hh₀ hx hfx hα_pos

private lemma popov_path_sum_normal_mv :
    let B : ℝ := boundedSetValuedOpConst L M D fref
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β sel Fhat αseq Nseq ξ ω x₀
    let h := projErrSeq (feasibleSet Y g) b αseq h₀
    2 * (∑ k ∈ Finset.Icc 1 T, αseq k) *
        ⟪fx, projectedWeightedAvg (feasibleSet Y g) T αseq xIt - x⟫_ℝ ≤
      2 * D - (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (αseq k / αseq k) *
          ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        (q / (1 - q)) * ∑ k ∈ Finset.Icc 1 T, (αseq k / αseq k) *
          Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * ∑ k ∈ Finset.Icc 1 T, αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
        ∑ k ∈ Finset.Icc 1 T, (αseq k * αseq k) *
          (((1 - q) / q + 3) * B ^ 2 + 2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2) := by
  intro B u v xIt b h
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hα_sum_ne : ∑ k ∈ Finset.Icc 1 T, αseq k ≠ 0 :=
    (Finset.sum_pos hα_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hlhs : ∑ k ∈ Finset.Icc 1 T,
      2 * αseq k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ =
      2 * (∑ k ∈ Finset.Icc 1 T, αseq k) *
        ⟪fx, projectedWeightedAvg (feasibleSet Y g) T αseq xIt - x⟫_ℝ := by
    rw [projectedWeightedAvg_def]
    exact kor_two_mul_sum_inner_eq hα_sum_ne fx
      (fun k ↦ Optimization.metricProj (feasibleSet Y g) (xIt k)) x
  let φ : ℕ → ℝ := fun k ↦ ‖v k - x‖ ^ 2 + ‖h k - x‖ ^ 2
  have htele : ∑ k ∈ Finset.Icc 1 T, (φ k - φ (k + 1)) ≤ 2 * D := by
    rw [sum_Icc_tele_succ_mv φ T]
    have hv1 := popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ 1
    have hh1 := feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv b αseq hh₀ 1)
    have hnn : 0 ≤ φ (T + 1) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    dsimp [φ] at hnn ⊢
    linarith [hdiam _ hv1 _ (feasibleSet_subset_base Y g hx),
      hdiam _ hh1 _ (feasibleSet_subset_base Y g hx)]
  let ζ : ℝ := q / (1 - q)
  have hζ : 0 < ζ := div_pos hq₀ (sub_pos.mpr hq₁)
  have hζ_eq : 1 / ζ + 3 = (1 - q) / q + 3 := by dsimp [ζ]; rw [one_div_div]
  have hper : ∀ k ∈ Finset.Icc 1 T,
      2 * αseq k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
        (φ k - φ (k + 1)) -
          (β * (2 - β) / M_g ^ 2) * ((αseq k / αseq k) * ∑ i ∈ Finset.Icc 1 (Nseq k),
            (max (g (ω k i)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2) +
          ζ * ((αseq k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2) +
          2 * (αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ) +
          (αseq k * αseq k) *
            (((1 - q) / q + 3) * B ^ 2 + 2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2) :=
    fun k hk ↦ by
      have hlem := lem_Popov2_diff_mv hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne hdiam
        Fhat hL hζ hsel_mem hmono hgrowth hxRef hfRef αseq Nseq ξ ω (h₀ := h₀) hx₀ hx hfx
        (Finset.mem_Icc.mp hk).1 (hα_pos k hk)
      rw [hζ_eq] at hlem; rw [div_self (hα_pos k hk).ne', one_mul, one_mul]
      have hsq : αseq k * αseq k = (αseq k) ^ 2 := (sq _).symm
      dsimp [φ, B, u, v, xIt, b, h] at hlem ⊢; linarith
  have hsum := Finset.sum_le_sum hper
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  dsimp [ζ] at hsum; linarith

private lemma popov_path_sum_inv_mv (hant : Antitone αseq) :
    let B : ℝ := boundedSetValuedOpConst L M D fref
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β sel Fhat αseq Nseq ξ ω x₀
    let h := projErrSeq (feasibleSet Y g) b αseq h₀
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
        ⟪fx, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ ≤
      2 * D * (αseq T)⁻¹ ^ 2 -
        (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
          ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
        (q / (1 - q)) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
          Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * ∑ k ∈ Finset.Icc 1 T, γ k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
        ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
          (((1 - q) / q + 3) * B ^ 2 + 2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2) := by
  intro B u v xIt b h γ
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hγ_sum_ne : ∑ k ∈ Finset.Icc 1 T, γ k ≠ 0 :=
    (Finset.sum_pos (fun k hk ↦ inv_pos.mpr (hα_pos k hk))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hlhs : ∑ k ∈ Finset.Icc 1 T,
      2 * γ k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ =
      2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
        ⟪fx, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ := by
    rw [projectedWeightedAvg_def]
    exact kor_two_mul_sum_inner_eq hγ_sum_ne fx
      (fun k ↦ Optimization.metricProj (feasibleSet Y g) (xIt k)) x
  let φ : ℕ → ℝ := fun k ↦ ‖v k - x‖ ^ 2 + ‖h k - x‖ ^ 2
  let ζ : ℝ := q / (1 - q)
  have hζ : 0 < ζ := div_pos hq₀ (sub_pos.mpr hq₁)
  have hζ_eq : 1 / ζ + 3 = (1 - q) / q + 3 := by dsimp [ζ]; rw [one_div_div]
  have hper : ∀ k ∈ Finset.Icc 1 T,
      2 * γ k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
        (((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) +
          ((αseq k)⁻¹ ^ 2 - (αseq (k - 1))⁻¹ ^ 2) * φ k) -
          (β * (2 - β) / M_g ^ 2) * ((γ k / αseq k) * ∑ i ∈ Finset.Icc 1 (Nseq k),
            (max (g (ω k i)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2) +
          ζ * ((γ k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2) +
          2 * (γ k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ) +
          (γ k * αseq k) *
            (((1 - q) / q + 3) * B ^ 2 + 2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2) :=
    fun k hk ↦ by
      have hαk_ne : αseq k ≠ 0 := (hα_pos k hk).ne'
      have hlem := lem_Popov2_diff_mv hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne hdiam
        Fhat hL hζ hsel_mem hmono hgrowth hxRef hfRef αseq Nseq ξ ω (h₀ := h₀) hx₀ hx hfx
        (Finset.mem_Icc.mp hk).1 (hα_pos k hk)
      rw [hζ_eq] at hlem
      have hmul := mul_le_mul_of_nonneg_left hlem (inv_nonneg.mpr (sq_nonneg (αseq k)))
      have hL_eq : ((αseq k) ^ 2)⁻¹ *
          (2 * αseq k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ) =
          2 * γ k * ⟪fx, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ := by
        dsimp [γ, xIt]; field_simp [hαk_ne]
      have hR_eq : ((αseq k) ^ 2)⁻¹ *
          (‖v k - x‖ ^ 2 - ‖v (k + 1) - x‖ ^ 2 + ‖h k - x‖ ^ 2 - ‖h (k + 1) - x‖ ^ 2 -
            (β * (2 - β) / M_g ^ 2) * ∑ i ∈ Finset.Icc 1 (Nseq k),
              (max (g (ω k i)
                (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2 +
            ζ * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
            2 * αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
            (((1 - q) / q + 3) * B ^ 2 + 2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2) *
              (αseq k) ^ 2) =
          (((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) +
            ((αseq k)⁻¹ ^ 2 - (αseq (k - 1))⁻¹ ^ 2) * φ k) -
            (β * (2 - β) / M_g ^ 2) * ((γ k / αseq k) * ∑ i ∈ Finset.Icc 1 (Nseq k),
              (max (g (ω k i)
                (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2) +
            ζ * ((γ k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2) +
            2 * (γ k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ) +
            (γ k * αseq k) *
              (((1 - q) / q + 3) * B ^ 2 + 2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2) := by
        dsimp [φ, γ, B, u, v, xIt, b, h]; field_simp [hαk_ne]; ring
      dsimp [B, u, v, xIt, b, h] at hlem hmul ⊢; linarith
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  have hφ_bd : ∀ k ∈ Finset.Icc 1 T, φ k ≤ 2 * D := fun k _ ↦ by
    have hvk := popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ k
    have hhk := feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv b αseq hh₀ k)
    dsimp [φ]; linarith [hdiam _ hvk _ hxY, hdiam _ hhk _ hxY]
  have htele : ∑ k ∈ Finset.Icc 1 T,
      ((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) ≤ 2 * D * (αseq 0)⁻¹ ^ 2 := by
    rw [sum_Icc_inv_tele_succ_mv αseq φ T]
    have hlb := mul_le_mul_of_nonneg_left (hφ_bd 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))
      (sq_nonneg (αseq 0)⁻¹)
    have hnn : 0 ≤ (αseq T)⁻¹ ^ 2 * φ (T + 1) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hdiff_sum := sum_inv_sq_sub_mul_le hα_pos hant hφ_bd
  have hsum := Finset.sum_le_sum hper
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  dsimp [ζ] at hsum; linarith

end PathSumCommon

end SetValuedPopovPathSums

section SetValuedPopovExpectation

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
  {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
  (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
  (hsel_meas : Measurable (Function.uncurry subgradSel))
  (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
  (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
    subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
  (hMg_pos : 0 < M_g)
  (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
  (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
  {Fhat : H → Ξ → H} (hFhat_meas : Measurable (Function.uncurry Fhat))
  {T : ℕ} (αseq γ : ℕ → ℝ) (Nseq : ℕ → ℕ)
  (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k) (hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k)
  (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
  (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
  (hξ_meas : ∀ j ≤ T + 1, Measurable (ξ j))
  (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))

section PopovExpHelpers

include hYcl hYconv hg_meas hsel_meas hgcont hgconv hSne hdiam hFhat_meas hα_pos hγ_pos hm₀
  hx₀_meas hx₀_mem hξ_meas hω_meas

private lemma popov_feas_cancel_mv (hβ₀ : 0 < β) (hβ₂ : β < 2)
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hMg_pos : 0 < M_g)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (popovFiltV m₀ ξ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let xIt : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let vIt : ℕ → Ω → H := fun k s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let ζ : ℝ := q / (1 - q)
    let feasTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k / αseq k) *
      ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2
    let distTerm : ℕ → Ω → ℝ := fun k s ↦
      (γ k / αseq k) * Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2
    (Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, feasTerm k s) P) ∧
    (Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, distTerm k s) P) ∧
    (ζ * ∫ s, ∑ k ∈ Finset.Icc 1 T, distTerm k s ∂P -
      (β * (2 - β) / M_g ^ 2) * ∫ s, ∑ k ∈ Finset.Icc 1 T, feasTerm k s ∂P ≤ 0) := by
  intro xIt vIt q ζ feasTerm distTerm
  obtain ⟨xStar, hxStar⟩ := hSne
  have hYne : Y.Nonempty := ⟨xStar, feasibleSet_subset_base Y g hxStar⟩
  have hξ_T : ∀ j ≤ T, Measurable (ξ j) := fun j hj ↦ hξ_meas j (hj.trans (Nat.le_succ T))
  have hx_meas : ∀ k ∈ Finset.Icc 1 T, Measurable (xIt k) := fun k hk ↦
    (measurable_popovX_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas k).mono
      (popovFiltX_le hm₀ hξ_T hω_meas (Finset.mem_Icc.mp hk).2) le_rfl
  have hx_mem : ∀ k ∈ Finset.Icc 1 T, ∀ s, xIt k s ∈ Y := fun k _ s ↦
    popovX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) k
  have hmV_le : ∀ k ∈ Finset.Icc 1 T, popovFiltV m₀ ξ ω Nseq (k - 1) ≤ mΩ := fun k hk ↦
    popovFiltV_le hm₀ hξ_meas hω_meas (by have := (Finset.mem_Icc.mp hk).2; omega)
  have hv_filt : ∀ k ∈ Finset.Icc 1 T,
      Measurable[popovFiltV m₀ ξ ω Nseq (k - 1)] (vIt k) := fun k hk ↦ by
    have hk_eq : k = (k - 1) + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
    have hv1 := measurable_popovV_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
      d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas (k - 1)
    have heq : vIt k = fun s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) ((k - 1) + 1) := by
      ext s; dsimp [vIt]; rw [← hk_eq]
    rwa [heq]
  have hv_mem : ∀ k s, vIt k s ∈ Y := fun k s ↦
    popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) k
  have hi_int : ∀ k ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq k),
      Integrable (fun s ↦ (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2) P :=
    fun k hk i hi ↦ integrable_max_g_sq hdiam hg_meas hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩
      (hω_meas k hk i hi)
      (measurable_feasIter (hmV_le k hk) d₀ β hg_meas hsel_meas (hv_filt k hk)
        fun j hj1 hji ↦ hω_meas k hk j (Finset.mem_Icc.mpr ⟨hj1,
          hji.trans ((Nat.sub_le i 1).trans (Finset.mem_Icc.mp hi).2)⟩))
      (ae_of_all P fun s ↦
        feasIter_mem hYne hYcl hYconv g subgradSel d₀ β (hv_mem k s) (fun j ↦ ω k j s) (i - 1))
  have h_feas_int : ∀ k ∈ Finset.Icc 1 T, Integrable (feasTerm k) P := fun k hk ↦
    (MeasureTheory.integrable_finsetSum (Finset.Icc 1 (Nseq k)) (hi_int k hk)).const_mul _
  have h_dist_int : ∀ k ∈ Finset.Icc 1 T, Integrable (distTerm k) P := fun k hk ↦
    (integrable_infDist_sq_of_mem ⟨xStar, hxStar⟩ (feasibleSet_subset_base Y g) hdiam
      (hx_meas k hk) (ae_of_all P (hx_mem k hk))).const_mul _
  refine ⟨by simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_feas_int,
    by simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_dist_int, ?_⟩
  rw [MeasureTheory.integral_finsetSum _ h_dist_int, MeasureTheory.integral_finsetSum _ h_feas_int,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun k hk ↦ ?_
  have hk_eq : k = (k - 1) + 1 := by have := (Finset.mem_Icc.mp hk).1; omega
  have hce := thm_inf_updates_condExp_sum (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam (hmV_le k hk) (hv_filt k hk)
    (hv_mem k) (hω_meas k hk) (hω_indep k hk) hc_pos hq_lt (hc_reg k hk)
  have hxIt_pt : ∀ s, feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (Nseq k) =
      xIt k s := fun s ↦ by
    dsimp [xIt, vIt]; conv_rhs => rw [hk_eq, popovX_succ, ← hk_eq]
  dsimp only at hce; simp_rw [hxIt_pt] at hce
  have hint_ce := integral_mono_ae (integrable_condExp.const_mul _)
    ((MeasureTheory.integrable_finsetSum _ fun _ _ ↦ integrable_condExp).const_mul _)
    (hce.mono fun s hs ↦ by simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hs)
  rw [integral_const_mul, integral_const_mul, integral_condExp (hmV_le k hk),
    MeasureTheory.integral_finsetSum _ (fun _ _ ↦ integrable_condExp)] at hint_ce
  have hsum_ce : ∑ i ∈ Finset.Icc 1 (Nseq k), ∫ s,
      P[fun s ↦ (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 |
        popovFiltV m₀ ξ ω Nseq (k - 1)] s ∂P =
      ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P := by
    rw [MeasureTheory.integral_finsetSum _ (hi_int k hk)]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_condExp (hmV_le k hk)
  rw [hsum_ce] at hint_ce
  have hq_nn : 0 ≤ q :=
    div_nonneg (mul_nonneg hβ₀.le (sub_nonneg.mpr hβ₂.le)) (mul_nonneg hc_pos.le (sq_nonneg M_g))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hζ_le : ζ ≤ (1 - q)⁻¹ ^ Nseq k - 1 := by
    have hpow : (1 - q)⁻¹ ≤ (1 - q)⁻¹ ^ Nseq k :=
      le_self_pow₀ ((one_le_inv₀ h1q_pos).mpr (by linarith))
        (Nat.one_le_iff_ne_zero.mp (hN_pos k hk))
    have hζ_eq : ζ = (1 - q)⁻¹ - 1 := by dsimp [ζ]; field_simp [h1q_pos.ne']; ring
    linarith
  have hcomb : ζ * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P ≤
      (β * (2 - β) / M_g ^ 2) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P :=
    (mul_le_mul_of_nonneg_right hζ_le (integral_nonneg fun _ ↦ sq_nonneg _)).trans
      (by simpa [smul_eq_mul] using hint_ce)
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (hγ_pos k hk).le (hα_pos k hk).le)
  have hd_eq : ∫ s, distTerm k s ∂P =
      (γ k / αseq k) * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P :=
    integral_const_mul _ _
  have hf_eq : ∫ s, feasTerm k s ∂P =
      (γ k / αseq k) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
        (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0) ^ 2 ∂P :=
    integral_const_mul _ _
  rw [hd_eq, hf_eq]
  linarith [show ζ * ((γ k / αseq k) * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P) =
    (γ k / αseq k) * (ζ * ∫ s, Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2 ∂P) by ring,
    show (β * (2 - β) / M_g ^ 2) * ((γ k / αseq k) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k),
      (max (g (ω k i s) (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0)
        ^ 2 ∂P) =
    (γ k / αseq k) * ((β * (2 - β) / M_g ^ 2) * ∫ s, ∑ i ∈ Finset.Icc 1 (Nseq k),
      (max (g (ω k i s) (feasIter Y g subgradSel d₀ β (vIt k s) (fun j ↦ ω k j s) (i - 1))) 0)
        ^ 2 ∂P) by ring]

private lemma popov_err_moments_mv {sel : H → H} {σ : ℝ} (hsel_F_meas : Measurable sel)
    {h₀ : H} (hh₀ : h₀ ∈ feasibleSet Y g)
    (hξ_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
      Indep (mΞ.comap (ξ k)) (popovFiltU m₀ ξ ω Nseq (k - 1)) P)
    (hFhat_int : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ k s)) P)
    (hunbiased : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ k s) ∂P = sel x)
    (hvarInt : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ k s) - sel x‖ ^ 2) P)
    (hvar : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ k s) - sel x‖ ^ 2 ∂P ≤ σ ^ 2)
    (C₀ : ℝ) :
    let uIt : ℕ → Ω → H := fun k s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let b : ℕ → Ω → H := fun j s ↦ sel (uIt j s) - Fhat (uIt j s) (ξ j s)
    let hIt : ℕ → Ω → H := fun k s ↦ projErrSeq (feasibleSet Y g) (fun j ↦ b j s) αseq h₀ k
    let innTerm : ℕ → Ω → ℝ := fun k s ↦ γ k * ⟪b (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ
    let errTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k * αseq k) *
      (C₀ + 2 * ‖b (k + 1) s - b k s‖ ^ 2 + ‖b (k + 1) s‖ ^ 2)
    (Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, innTerm k s) P) ∧
    (∫ s, 2 * ∑ k ∈ Finset.Icc 1 T, innTerm k s ∂P = 0) ∧
    (Integrable (fun s ↦ ∑ k ∈ Finset.Icc 1 T, errTerm k s) P) ∧
    (∫ s, ∑ k ∈ Finset.Icc 1 T, errTerm k s ∂P ≤
      (C₀ + 5 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) := by
  intro uIt b hIt innTerm errTerm
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hξ_T : ∀ j ≤ T, Measurable (ξ j) := fun j hj ↦ hξ_meas j (hj.trans (Nat.le_succ T))
  have hb_sq : ∀ j ∈ Finset.Icc 1 (T + 1),
      Integrable (fun s ↦ ‖b j s‖ ^ 2) P ∧ ∫ s, ‖b j s‖ ^ 2 ∂P ≤ σ ^ 2 := fun j hj ↦ by
    have hj_b := Finset.mem_Icc.mp hj
    have hj_eq : j = (j - 1) + 1 := by omega
    have hu_filt : Measurable[popovFiltU m₀ ξ ω Nseq (j - 1)] (uIt j) := by
      have hu1 := measurable_popovU_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
        d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas (j - 1)
      have heq : uIt j = fun s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
          (fun m ↦ ξ m s) (fun t i ↦ ω t i s) (x₀ s) ((j - 1) + 1) := by
        ext s; dsimp [uIt]; rw [← hj_eq]
      rwa [heq]
    exact stochError_sq_integrable_and_integral_le (popovFiltU_le hm₀ hξ_T hω_meas (by omega))
      hYcl.measurableSet hsel_F_meas hFhat_meas hu_filt
      (fun s ↦ popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) j)
      (hξ_meas j hj_b.2) (hξ_indep j hj) (hvarInt j hj) (hvar j hj)
  have hcross_zero : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ⟪b (k + 1) s, b k s⟫_ℝ) P ∧
        ∫ s, ⟪b (k + 1) s, b k s⟫_ℝ ∂P = 0 := fun k hk ↦ by
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk_mem' : k ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hk_le.trans (Nat.le_succ T)⟩
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    have hu_filt := measurable_popovU_succ_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas
      αseq Nseq ξ ω hx₀_meas k
    have huk_U : Measurable[popovFiltU m₀ ξ ω Nseq k] (uIt k) :=
      (measurable_popovU_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas k).mono
        (popovFiltX_le_popovFiltU m₀ ξ ω Nseq k) le_rfl
    have hξk_U : Measurable[popovFiltU m₀ ξ ω Nseq k] (ξ k) := by
      rw [popovFiltU_def]; exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
    have hind := hξ_indep (k + 1) hk1_mem; simp only [Nat.add_sub_cancel] at hind
    exact stochError_inner_L2_integrable_and_integral_eq_zero
      (popovFiltU_le hm₀ hξ_T hω_meas hk_le) hYcl.measurableSet hsel_F_meas hFhat_meas hu_filt
      ((hsel_F_meas.comp huk_U).sub (hFhat_meas.comp (huk_U.prodMk hξk_U)))
      (fun s ↦ popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _
        (hx₀_mem s) (k + 1)) (hb_sq k hk_mem').1 (hξ_meas (k + 1) (Nat.succ_le_succ hk_le)) hind
      (hFhat_int (k + 1) hk1_mem) (hunbiased (k + 1) hk1_mem)
      (hvarInt (k + 1) hk1_mem) (hvar (k + 1) hk1_mem)
  have hb_V : ∀ m : ℕ, Measurable[popovFiltV m₀ ξ ω Nseq m] (b (m + 1)) := fun m ↦ by
    have hu_V : Measurable[popovFiltV m₀ ξ ω Nseq m] (uIt (m + 1)) :=
      (measurable_popovU_succ_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas m).mono
        (popovFiltU_le_popovFiltV m₀ ξ ω Nseq m) le_rfl
    have hξ_V : Measurable[popovFiltV m₀ ξ ω Nseq m] (ξ (m + 1)) := by
      rw [popovFiltV_def]; exact (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
    exact (hsel_F_meas.comp hu_V).sub (hFhat_meas.comp (hu_V.prodMk hξ_V))
  have hinner_zero : ∀ k ∈ Finset.Icc 1 T,
      Integrable (fun s ↦ ⟪b (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ) P ∧
        ∫ s, ⟪b (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ ∂P = 0 := fun k hk ↦ by
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    have hu_U := measurable_popovU_succ_filt (Y := Y) d₀ β hg_meas hsel_meas hFhat_meas
      αseq Nseq ξ ω hx₀_meas k
    have hh_U : Measurable[popovFiltU m₀ ξ ω Nseq k] (hIt k) :=
      (measurable_projErrSeq_popov (feasibleSet Y g) ξ ω Nseq hb_V αseq h₀ k).mono
        (popovFiltX_le_popovFiltU m₀ ξ ω Nseq k) le_rfl
    have hu_mem : ∀ s, uIt (k + 1) s ∈ Y := fun s ↦
      popovU_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) (k + 1)
    have hW_bd : ∀ s, ‖uIt (k + 1) s - hIt k s‖ ≤ Real.sqrt D := fun s ↦
      norm_sub_le_sqrt_diam hdiam (hu_mem s)
        (feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv _ αseq hh₀ k))
    have hind := hξ_indep (k + 1) hk1_mem; simp only [Nat.add_sub_cancel] at hind
    exact stochError_inner_integrable_and_integral_eq_zero
      (popovFiltU_le hm₀ hξ_T hω_meas hk_le) hYcl.measurableSet hsel_F_meas hFhat_meas hu_U
      (hu_U.sub hh_U) hu_mem hW_bd (hξ_meas (k + 1) (Nat.succ_le_succ hk_le)) hind
      (hFhat_int (k + 1) hk1_mem) (hunbiased (k + 1) hk1_mem)
      (hvarInt (k + 1) hk1_mem) (hvar (k + 1) hk1_mem)
  have herr_eq : ∀ k s, errTerm k s = (γ k * αseq k) *
      (C₀ + 3 * ‖b (k + 1) s‖ ^ 2 + 2 * ‖b k s‖ ^ 2 - 4 * ⟪b (k + 1) s, b k s⟫_ℝ) := fun k s ↦ by
    dsimp [errTerm]; rw [norm_sub_sq_real]; ring
  have h_inn_int : ∀ k ∈ Finset.Icc 1 T, Integrable (innTerm k) P := fun k hk ↦
    (hinner_zero k hk).1.const_mul _
  have h_err_int : ∀ k ∈ Finset.Icc 1 T, Integrable (errTerm k) P := fun k hk ↦ by
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk_mem' : k ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hk_le.trans (Nat.le_succ T)⟩
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    exact (((((integrable_const C₀).add ((hb_sq (k + 1) hk1_mem).1.const_mul 3)).add
      ((hb_sq k hk_mem').1.const_mul 2)).sub
      ((hcross_zero k hk).1.const_mul 4)).const_mul (γ k * αseq k)).congr
      (ae_of_all P fun s ↦ (herr_eq k s).symm)
  refine ⟨by simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_inn_int, ?_,
    by simpa only [Finset.sum_apply] using MeasureTheory.integrable_finsetSum _ h_err_int, ?_⟩
  · rw [integral_const_mul, MeasureTheory.integral_finsetSum _ h_inn_int]
    have h0 : ∀ k ∈ Finset.Icc 1 T, ∫ s, innTerm k s ∂P = 0 := fun k hk ↦ by
      change ∫ s, γ k * ⟪b (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ ∂P = 0
      rw [integral_const_mul, (hinner_zero k hk).2, mul_zero]
    rw [Finset.sum_eq_zero h0, mul_zero]
  · rw [MeasureTheory.integral_finsetSum _ h_err_int, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ T := (Finset.mem_Icc.mp hk).2
    have hk_mem' : k ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, hk_le.trans (Nat.le_succ T)⟩
    have hk1_mem : k + 1 ∈ Finset.Icc 1 (T + 1) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_succ hk_le⟩
    have h1 : Integrable (fun _ : Ω ↦ C₀) P := integrable_const _
    have h2 : Integrable (fun s ↦ 3 * ‖b (k + 1) s‖ ^ 2) P := (hb_sq (k + 1) hk1_mem).1.const_mul 3
    have h3 : Integrable (fun s ↦ 2 * ‖b k s‖ ^ 2) P := (hb_sq k hk_mem').1.const_mul 2
    have h4 : Integrable (fun s ↦ 4 * ⟪b (k + 1) s, b k s⟫_ℝ) P :=
      (hcross_zero k hk).1.const_mul 4
    have h12 : Integrable (fun s ↦ C₀ + 3 * ‖b (k + 1) s‖ ^ 2) P := h1.add h2
    have h123 : Integrable (fun s ↦ C₀ + 3 * ‖b (k + 1) s‖ ^ 2 + 2 * ‖b k s‖ ^ 2) P := h12.add h3
    have heq : ∫ s, errTerm k s ∂P = (γ k * αseq k) *
        (C₀ + 3 * ∫ s, ‖b (k + 1) s‖ ^ 2 ∂P + 2 * ∫ s, ‖b k s‖ ^ 2 ∂P -
          4 * ∫ s, ⟪b (k + 1) s, b k s⟫_ℝ ∂P) := by
      simp_rw [herr_eq k]
      rw [integral_const_mul, integral_sub h123 h4, integral_add h12 h3,
        integral_add h1 h2, integral_const, integral_const_mul, integral_const_mul,
        integral_const_mul]
      simp only [probReal_univ, one_smul]
    rw [heq, (hcross_zero k hk).2, mul_zero, sub_zero]
    have hle : C₀ + 3 * ∫ s, ‖b (k + 1) s‖ ^ 2 ∂P + 2 * ∫ s, ‖b k s‖ ^ 2 ∂P ≤
        C₀ + 5 * σ ^ 2 := by linarith [(hb_sq (k + 1) hk1_mem).2, (hb_sq k hk_mem').2]
    exact (mul_le_mul_of_nonneg_left hle
      (mul_nonneg (hγ_pos k hk).le (hα_pos k hk).le)).trans_eq (by ring)

end PopovExpHelpers

section WeightedPopovMV

variable {F : H → Set H} {sel : H → H} {L M σ : ℝ}
  (hsel_mem : ∀ z ∈ Y, sel z ∈ F z) (hsel_F_meas : Measurable sel) (hL : 0 ≤ L)
  (hgrowth : IsSetValuedGrowthOn Y L M F)
  {xref fref h₀ : H} (hxRef : xref ∈ Y) (hfRef : fref ∈ F xref) (hh₀ : h₀ ∈ feasibleSet Y g)
  (hT : 1 ≤ T) (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
  (hξ_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
    Indep (mΞ.comap (ξ k)) (popovFiltU m₀ ξ ω Nseq (k - 1)) P)
  (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
    Indep (mα.comap (ω t i)) (feasFilt (popovFiltV m₀ ξ ω Nseq (t - 1)) (ω t) (i - 1)) P)
  (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
  (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
    Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
  (hFhat_int : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ k s)) P)
  (hunbiased : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ k s) ∂P = sel x)
  (hvarInt : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
    Integrable (fun s ↦ ‖Fhat x (ξ k s) - sel x‖ ^ 2) P)
  (hvar : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ k s) - sel x‖ ^ 2 ∂P ≤ σ ^ 2)
  {initBound C_B : ℝ}
  (hpath_sum : ∀ s : Ω, ∀ x ∈ feasibleSet Y g, ∀ fx ∈ F x,
    let u := fun k ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let v := fun k ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let xIt := fun k ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let b : ℕ → H := fun j ↦ sel (u j) - Fhat (u j) (ξ j s)
    let h := projErrSeq (feasibleSet Y g) b αseq h₀
    2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
        ⟪fx, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ ≤
      initBound - (β * (2 - β) / M_g ^ 2) * ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) *
          ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
            (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2 +
        (β * (2 - β) / (c * M_g ^ 2) / (1 - β * (2 - β) / (c * M_g ^ 2))) *
          ∑ k ∈ Finset.Icc 1 T, (γ k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2 +
        2 * ∑ k ∈ Finset.Icc 1 T, γ k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ +
        ∑ k ∈ Finset.Icc 1 T, (γ k * αseq k) *
          (C_B * (boundedSetValuedOpConst L M D fref) ^ 2 +
            2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2))

include hYcl hYconv hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas
  hα_pos hγ_pos hm₀ hx₀_meas hx₀_mem hξ_meas hω_meas hsel_mem hsel_F_meas hL hgrowth hxRef hfRef
  hh₀ hT hN_pos hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar hpath_sum

/-- General weighted expected modified dual-gap bound for Algorithm 3 (`popovX`) in the set-valued
setting (`modDualGapMV`, Section 7, lines 1454–1473), yielding the sharp variance coefficient
`5 * σ^2`. -/
theorem popov_expectation_weighted_mv :
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let xIt : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B_mv ^ 2 + 5 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        B_mv * ∫ s, ‖weightedAvg T γ (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)‖ ∂P := by
  intro B_mv xIt
  obtain ⟨xStar, hxStar⟩ := hSne
  have hYne : Y.Nonempty := ⟨xStar, feasibleSet_subset_base Y g hxStar⟩
  have hScl := isClosed_feasibleSet_of_continuous hYcl hgcont
  have hSconv := convex_feasibleSet hYconv hgconv
  have hGne : ∃ x ∈ feasibleSet Y g, (F x).Nonempty :=
    ⟨xStar, hxStar, sel xStar, hsel_mem xStar (feasibleSet_subset_base Y g hxStar)⟩
  have hF_bd_S : ∀ x ∈ feasibleSet Y g, ∀ fx ∈ F x, ‖fx‖ ≤ B_mv := fun x hx fx hfx ↦
    norm_le_boundedSetValuedOpConst hL hxRef hfRef hdiam hgrowth
      (feasibleSet_subset_base Y g hx) hfx
  have hγ_nonneg : ∀ k ∈ Finset.Icc 1 T, 0 ≤ γ k := fun k hk ↦ (hγ_pos k hk).le
  have hγ_sum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, γ k :=
    Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  let uIt : ℕ → Ω → H := fun k s ↦ popovU Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
  let vIt : ℕ → Ω → H := fun k s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
  let b : ℕ → Ω → H := fun j s ↦ sel (uIt j s) - Fhat (uIt j s) (ξ j s)
  let hIt : ℕ → Ω → H := fun k s ↦ projErrSeq (feasibleSet Y g) (fun j ↦ b j s) αseq h₀ k
  let xHat : Ω → H := fun s ↦ weightedAvg T γ (fun k ↦ xIt k s)
  let xTil : Ω → H := fun s ↦ projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)
  have hξ_T : ∀ j ≤ T, Measurable (ξ j) := fun j hj ↦ hξ_meas j (hj.trans (Nat.le_succ T))
  have hx_meas : ∀ k ∈ Finset.Icc 1 T, Measurable (xIt k) := fun k hk ↦
    (measurable_popovX_filt d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas k).mono
      (popovFiltX_le hm₀ hξ_T hω_meas (Finset.mem_Icc.mp hk).2) le_rfl
  have hx_mem : ∀ k ∈ Finset.Icc 1 T, ∀ s, xIt k s ∈ Y := fun k _ s ↦
    popovX_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) k
  have hxHat_meas : Measurable xHat := measurable_weightedAvg T γ hx_meas
  have hxTil_meas : Measurable xTil := measurable_projectedWeightedAvg (feasibleSet Y g) T γ hx_meas
  have hxHat_mem : ∀ s, xHat s ∈ Y := fun s ↦
    weightedAvg_mem_of_convex hYconv hγ_nonneg hγ_sum_pos fun k hk ↦ hx_mem k hk s
  have hxTil_mem : ∀ s, xTil s ∈ feasibleSet Y g := fun s ↦
    projectedWeightedAvg_mem ⟨xStar, hxStar⟩ hScl hSconv (fun k ↦ xIt k s) hγ_nonneg hγ_sum_pos
  have hint_dg := integrable_dualGapMV (P := P) hGne (feasibleSet_subset_base Y g) hdiam
    hF_bd_S hxTil_meas (ae_of_all P fun s ↦ feasibleSet_subset_base Y g (hxTil_mem s))
  let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
  let ζ : ℝ := q / (1 - q)
  let feasTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k / αseq k) *
    ∑ i ∈ Finset.Icc 1 (Nseq k), (max (g (ω k i s)
      (feasIter Y g subgradSel d₀ β (vIt k s) (fun i ↦ ω k i s) (i - 1))) 0) ^ 2
  let distTerm : ℕ → Ω → ℝ := fun k s ↦
    (γ k / αseq k) * Metric.infDist (xIt k s) (feasibleSet Y g) ^ 2
  let innTerm : ℕ → Ω → ℝ := fun k s ↦ γ k * ⟪b (k + 1) s, uIt (k + 1) s - hIt k s⟫_ℝ
  let errTerm : ℕ → Ω → ℝ := fun k s ↦ (γ k * αseq k) *
    (C_B * B_mv ^ 2 + 2 * ‖b (k + 1) s - b k s‖ ^ 2 + ‖b (k + 1) s‖ ^ 2)
  obtain ⟨h_sum_feas_int, h_sum_dist_int, h_feas_cancel⟩ :=
    popov_feas_cancel_mv (P := P) hYcl hYconv d₀ hg_meas hsel_meas hgcont hgconv ⟨xStar, hxStar⟩
      hdiam hFhat_meas αseq γ Nseq hα_pos hγ_pos hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas hβ₀ hβ₂
      hsel hMg_pos hbd hN_pos hω_indep hc_pos hq_lt hc_reg
  obtain ⟨h_sum_inn_int, h_inn_eval, h_sum_err_int, h_err_eval⟩ :=
    popov_err_moments_mv (P := P) hYcl hYconv d₀ (β := β) hg_meas hsel_meas hgcont hgconv
      ⟨xStar, hxStar⟩ hdiam hFhat_meas αseq γ Nseq hα_pos hγ_pos hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas
      hω_meas hsel_F_meas hh₀ hξ_indep hFhat_int hunbiased hvarInt hvar (C_B * B_mv ^ 2)
  have hpath_dg : ∀ s : Ω,
      (2 * ∑ k ∈ Finset.Icc 1 T, γ k) * dualGapMV (feasibleSet Y g) F (xTil s) ≤
        initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
          (∑ k ∈ Finset.Icc 1 T, errTerm k s) := fun s ↦ by
    have hle_all : ∀ x ∈ feasibleSet Y g, ∀ fx ∈ F x,
        ⟪fx, xTil s - x⟫_ℝ ≤
          (initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
            ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
            2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
            (∑ k ∈ Finset.Icc 1 T, errTerm k s)) / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) :=
      fun x hx fx hfx ↦ by
        rw [le_div_iff₀ (by positivity)]
        have hp' : 2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪fx, xTil s - x⟫_ℝ ≤
            initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
              ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
              2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
              (∑ k ∈ Finset.Icc 1 T, errTerm k s) := by
          simpa [feasTerm, distTerm, innTerm, errTerm, b, uIt, xIt, hIt, vIt, xTil, B_mv, q, ζ]
            using hpath_sum s x hx fx hfx
        linarith [show ⟪fx, xTil s - x⟫_ℝ * (2 * ∑ k ∈ Finset.Icc 1 T, γ k) =
          2 * (∑ k ∈ Finset.Icc 1 T, γ k) * ⟪fx, xTil s - x⟫_ℝ by ring]
    exact (mul_le_mul_of_nonneg_left (dualGapMV_le_of_forall hGne hle_all)
      (by positivity : 0 ≤ 2 * ∑ k ∈ Finset.Icc 1 T, γ k)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have h0 : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s)) P :=
    (integrable_const initBound).sub (h_sum_feas_int.const_mul (β * (2 - β) / M_g ^ 2))
  have h1 : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
        ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s)) P := h0.add (h_sum_dist_int.const_mul ζ)
  have h2 : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
        ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
        2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s)) P := h1.add (h_sum_inn_int.const_mul 2)
  have h3 : Integrable (fun s ↦
      initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
        ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
        2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
        (∑ k ∈ Finset.Icc 1 T, errTerm k s)) P := h2.add h_sum_err_int
  have hint_main := integral_mono (hint_dg.const_mul (2 * ∑ k ∈ Finset.Icc 1 T, γ k)) h3 hpath_dg
  have hrhs_split :
      ∫ s, initBound - (β * (2 - β) / M_g ^ 2) * (∑ k ∈ Finset.Icc 1 T, feasTerm k s) +
          ζ * (∑ k ∈ Finset.Icc 1 T, distTerm k s) +
          2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) +
          (∑ k ∈ Finset.Icc 1 T, errTerm k s) ∂P =
        initBound - (β * (2 - β) / M_g ^ 2) * (∫ s, ∑ k ∈ Finset.Icc 1 T, feasTerm k s ∂P) +
          ζ * (∫ s, ∑ k ∈ Finset.Icc 1 T, distTerm k s ∂P) +
          (∫ s, 2 * (∑ k ∈ Finset.Icc 1 T, innTerm k s) ∂P) +
          (∫ s, ∑ k ∈ Finset.Icc 1 T, errTerm k s ∂P) := by
    rw [integral_add h2 h_sum_err_int, integral_add h1 (h_sum_inn_int.const_mul 2),
      integral_add h0 (h_sum_dist_int.const_mul ζ),
      integral_sub (integrable_const initBound)
        (h_sum_feas_int.const_mul (β * (2 - β) / M_g ^ 2)),
      integral_const, integral_const_mul, integral_const_mul]
    simp only [probReal_univ, one_smul]
    rfl
  rw [integral_const_mul, hrhs_split, h_inn_eval] at hint_main
  have hdg_div : ∫ s, dualGapMV (feasibleSet Y g) F (xTil s) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B_mv ^ 2 + 5 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) := by
    rw [← add_div, le_div_iff₀ (by positivity)]
    linarith [hint_main, h_feas_cancel, h_err_eval]
  have hsplit := integral_modDualGapMV_le_add_mul_norm (P := P) (feasibleSet_subset_base Y g)
    hdiam hF_bd_S hxHat_meas hxTil_meas (ae_of_all P hxHat_mem) (ae_of_all P hxTil_mem)
    (ae_of_all P fun s ↦ ⟨sel (xTil s), hsel_mem _ (feasibleSet_subset_base Y g (hxTil_mem s))⟩)
  linarith

/-- Corollary of `popov_expectation_weighted_mv` replacing the sharp `5 * σ^2` variance coefficient
with the paper's `8 * σ^2` constant. -/
theorem popov_expectation_weighted_eight_mv :
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let xIt : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      initBound / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ((C_B * B_mv ^ 2 + 8 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        B_mv * ∫ s, ‖weightedAvg T γ (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)‖ ∂P := by
  intro B_mv xIt
  have h5 := popov_expectation_weighted_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas αseq γ Nseq hα_pos hγ_pos hm₀ hx₀_meas
    hx₀_mem ξ ω hξ_meas hω_meas hsel_mem hsel_F_meas hL hgrowth hxRef hfRef hh₀ hT hN_pos
    hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar hpath_sum
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 T, γ k * αseq k :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (hγ_pos k hk).le (hα_pos k hk).le
  have hγ_sum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, γ k :=
    Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have h58 : C_B * B_mv ^ 2 + 5 * σ ^ 2 ≤ C_B * B_mv ^ 2 + 8 * σ ^ 2 := by linarith [sq_nonneg σ]
  have hdiv : ((C_B * B_mv ^ 2 + 5 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
        (2 * ∑ k ∈ Finset.Icc 1 T, γ k) ≤
      ((C_B * B_mv ^ 2 + 8 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, γ k * αseq k) /
        (2 * ∑ k ∈ Finset.Icc 1 T, γ k) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h58 hsum_nn) (by positivity)
  linarith

end WeightedPopovMV

end SetValuedPopovExpectation

section SetValuedPopovRates

private lemma popov_inv_rhs_le_mv {αbar D K lhs V : ℝ} {T : ℕ}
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
  have hS_ge := sum_sqrt_ge hαbar hT
  have hnum1 : D * (Real.sqrt ((T : ℝ) + 1) / αbar) ^ 2 ≤ D * ((3 / 2 : ℝ) * T / αbar ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hD
    rw [div_pow, Real.sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right hT1_le (sq_nonneg αbar)
  have hterm1 := div_le_div₀ (by positivity) hnum1 hS_lb_pos hS_ge
  have hterm2 : (K * T) / (2 * ∑ k ∈ Finset.Icc 1 T, (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹) ≤
      (K * T) / (2 * S_lb) :=
    div_le_div_of_nonneg_left (mul_nonneg hK hT_pos.le) (by positivity)
      (mul_le_mul_of_nonneg_left hS_ge (by norm_num))
  have hid : D * ((3 / 2 : ℝ) * T / αbar ^ 2) / S_lb + (K * T) / (2 * S_lb) =
      (3 * D / αbar + αbar * K) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) := by
    dsimp [S_lb]; rw [rpow_three_halves_eq_mul_sqrt hT_pos.le]
    field_simp [hαbar.ne', hT_pos.ne', (Real.sqrt_pos.mpr hT_pos).ne', hcoeff_pos.ne']
  linarith

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
  {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
  (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
  (hsel_meas : Measurable (Function.uncurry subgradSel))
  (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
  (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
    subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
  (hMg_pos : 0 < M_g)
  (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
  (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
  {F : H → Set H} {sel : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ}
  (hsel_mem : ∀ z ∈ Y, sel z ∈ F z) (hsel_F_meas : Measurable sel)
  (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 ≤ L)
  (hmono : IsSetValuedMonotoneOn Y F) (hgrowth : IsSetValuedGrowthOn Y L M F)
  {xref fref h₀ : H} (hxRef : xref ∈ Y) (hfRef : fref ∈ F xref) (hh₀ : h₀ ∈ feasibleSet Y g)
  {T : ℕ} (hT : 1 ≤ T) (Nseq : ℕ → ℕ) (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
  (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
  (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
  (hξ_meas : ∀ j ≤ T + 1, Measurable (ξ j))
  (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
  (hξ_indep : ∀ k ∈ Finset.Icc 1 (T + 1),
    Indep (mΞ.comap (ξ k)) (popovFiltU m₀ ξ ω Nseq (k - 1)) P)
  (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
    Indep (mα.comap (ω t i)) (feasFilt (popovFiltV m₀ ξ ω Nseq (t - 1)) (ω t) (i - 1)) P)
  (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
  (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
    Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)
  (hFhat_int : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, Integrable (fun s ↦ Fhat x (ξ k s)) P)
  (hunbiased : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ k s) ∂P = sel x)
  (hvarInt : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
    Integrable (fun s ↦ ‖Fhat x (ξ k s) - sel x‖ ^ 2) P)
  (hvar : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ k s) - sel x‖ ^ 2 ∂P ≤ σ ^ 2)

include hYcl hYconv hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hsel_mem
  hsel_F_meas hFhat_meas hL hmono hgrowth hxRef hfRef hh₀ hT hN_pos hm₀ hx₀_meas hx₀_mem hξ_meas
  hω_meas hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar

private lemma popov_expectation_normal_avg_mv (αseq : ℕ → ℝ)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k) :
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / ∑ k ∈ Finset.Icc 1 T, αseq k +
        ((((1 - q) / q + 3) * B_mv ^ 2 + 8 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2) /
          (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) +
        B_mv * ∫ s, ‖weightedAvg T αseq (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)‖ ∂P := by
  intro B_mv q xIt
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have hexp := popov_expectation_weighted_eight_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas
    hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas αseq αseq Nseq hα_pos hα_pos
    hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas hsel_mem hsel_F_meas hL hgrowth hxRef hfRef hh₀ hT
    hN_pos hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar
    (initBound := 2 * D) (C_B := (1 - q) / q + 3) fun s x hx fx hfx ↦ by
      have hp := popov_path_sum_normal_mv d₀ β M_g D Fhat hL hq_pos hq_lt hYcl hYconv hgcont
        hgconv hsel hbd hSne hdiam hβ₀ hβ₂ hsel_mem hmono hgrowth hxRef hfRef αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) hT (hx₀_mem s) hh₀ hx hfx hα_pos
      dsimp only [q] at hp ⊢; simp_rw [popovErr_def] at hp ⊢; exact hp
  have hsum_ne : ∑ k ∈ Finset.Icc 1 T, αseq k ≠ 0 :=
    (Finset.sum_pos hα_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hinit : 2 * D / (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) = D / ∑ k ∈ Finset.Icc 1 T, αseq k := by
    field_simp [hsum_ne]
  have hsq : ∑ k ∈ Finset.Icc 1 T, αseq k * αseq k = ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ (sq (αseq k)).symm
  dsimp only [B_mv, q, xIt] at hexp ⊢; rwa [hinit, hsq] at hexp

private lemma popov_expectation_inv_avg_mv (αseq : ℕ → ℝ) (hant : Antitone αseq)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k) :
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      D * (αseq T)⁻¹ ^ 2 / ∑ k ∈ Finset.Icc 1 T, γ k +
        ((((1 - q) / q + 3) * B_mv ^ 2 + 8 * σ ^ 2) * T) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        B_mv * ∫ s, ‖weightedAvg T γ (fun k ↦ xIt k s) -
          projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)‖ ∂P := by
  intro γ B_mv q xIt
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k := fun k hk ↦ inv_pos.mpr (hα_pos k hk)
  have hexp := popov_expectation_weighted_eight_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas
    hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas αseq γ Nseq hα_pos hγ_pos hm₀
    hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas hsel_mem hsel_F_meas hL hgrowth hxRef hfRef hh₀ hT hN_pos
    hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar
    (initBound := 2 * D * (αseq T)⁻¹ ^ 2) (C_B := (1 - q) / q + 3) fun s x hx fx hfx ↦ by
      have hp := popov_path_sum_inv_mv d₀ β M_g D Fhat hL hq_pos hq_lt hYcl hYconv hgcont
        hgconv hsel hbd hSne hdiam hβ₀ hβ₂ hsel_mem hmono hgrowth hxRef hfRef αseq Nseq
        (fun j ↦ ξ j s) (fun t i ↦ ω t i s) hT (hx₀_mem s) hh₀ hx hfx hα_pos hant
      dsimp only [γ, q] at hp ⊢; simp_rw [popovErr_def] at hp ⊢; exact hp
  have hγ_sum_ne : ∑ k ∈ Finset.Icc 1 T, γ k ≠ 0 :=
    (Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩).ne'
  have hinit : 2 * D * (αseq T)⁻¹ ^ 2 / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) =
      D * (αseq T)⁻¹ ^ 2 / ∑ k ∈ Finset.Icc 1 T, γ k := by field_simp [hγ_sum_ne]
  have hprod : ∑ k ∈ Finset.Icc 1 T, γ k * αseq k = (T : ℝ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 T, γ k * αseq k = 1 := fun k hk ↦ inv_mul_cancel₀ (hα_pos k hk).ne'
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega,
      nsmul_eq_mul, mul_one]
  dsimp only [γ, B_mv, q, xIt] at hexp ⊢; rwa [hinit, hprod] at hexp

/-- **Set-Valued Theorem (`\label{thm_Popov}`, Section 7):** Uncapped convergence rate bounds for
Algorithm 3 (Modified Stochastic Popov Method) on a set-valued monotone operator `F` with
controlled growth and measurable selection `sel`, under `αbar > 0`, `0 < β < 2`, and `0 ≤ L`:
- Part (i), diminishing `α_k = αbar / √(k + 1)` and `γ_k = α_k` (`1 ≤ T`): `O(log T / √T)`;
- Part (i), constant `α_k = αbar / √T` and uniform average `T⁻¹ • ∑ x_k` (`1 ≤ T`): `O(1 / √T)`;
- Part (ii), diminishing `α_k = αbar / √(k + 1)` and inverse weights `γ_k = α_k⁻¹` (`2 ≤ T`):
  `O(1 / √T)`. -/
theorem thm_Popov_mv {αbar : ℝ} (hαbar : 0 < αbar) :
    let αdim : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let αconst : ℕ → ℝ := fun _ ↦ αbar / Real.sqrt T
    let γ_inv : ℕ → ℝ := fun k ↦ (αdim k)⁻¹
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let K : ℝ := ((1 - q) / q + 3) * B_mv ^ 2 + 8 * σ ^ 2
    let xDim : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αdim Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let xConst : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αconst Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    (∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T αdim (fun k ↦ xDim k s)) ∂P ≤
      (Real.sqrt 2 * D / αbar + (αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) /
          Real.sqrt T +
        B_mv * ∫ s, ‖weightedAvg T αdim (fun k ↦ xDim k s) -
          projectedWeightedAvg (feasibleSet Y g) T αdim (fun k ↦ xDim k s)‖ ∂P) ∧
    (∫ s, modDualGapMV (feasibleSet Y g) F
          ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s) ∂P ≤
      (D / αbar + αbar * K) / Real.sqrt T +
        B_mv * ∫ s, ‖(T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s -
          projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun k ↦ xConst k s)‖ ∂P) ∧
    (2 ≤ T →
      ∫ s, modDualGapMV (feasibleSet Y g) F (weightedAvg T γ_inv (fun k ↦ xDim k s)) ∂P ≤
        (3 * D / αbar + αbar * K) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
          B_mv * ∫ s, ‖weightedAvg T γ_inv (fun k ↦ xDim k s) -
            projectedWeightedAvg (feasibleSet Y g) T γ_inv (fun k ↦ xDim k s)‖ ∂P) := by
  intro αdim αconst γ_inv B_mv q K xDim xConst
  obtain ⟨xStar, hxStar⟩ := hSne
  have hD : 0 ≤ D := by
    simpa using hdiam xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hα_pos : ∀ k, 0 < αdim k := fun k ↦ div_pos hαbar (Real.sqrt_pos.mpr (by positivity))
  have hα_ant : Antitone αdim := fun k j hkj ↦ by
    dsimp [αdim]
    exact div_le_div_of_nonneg_left hαbar.le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hkj))
  have hpart1 : ∫ s, modDualGapMV (feasibleSet Y g) F
        (weightedAvg T αdim (fun k ↦ xDim k s)) ∂P ≤
      (Real.sqrt 2 * D / αbar + (αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) /
          Real.sqrt T +
        B_mv * ∫ s, ‖weightedAvg T αdim (fun k ↦ xDim k s) -
          projectedWeightedAvg (feasibleSet Y g) T αdim (fun k ↦ xDim k s)‖ ∂P := by
    have hbase := popov_expectation_normal_avg_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas
      hsel_meas hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam hsel_mem hsel_F_meas
      hFhat_meas hL hmono hgrowth hxRef hfRef hh₀ hT Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas
      hω_meas hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar αdim
      (fun k _ ↦ hα_pos k)
    have hsum_ge := sum_invSqrt_ge hαbar hT
    have hsum_sq := sum_invSqrt_sq_le αbar T
    have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
    have hden_pos : 0 < αbar * Real.sqrt T / Real.sqrt 2 := by positivity
    have h1 := div_le_div_of_nonneg_left hD hden_pos hsum_ge
    have h2 : K * (∑ k ∈ Finset.Icc 1 T, (αdim k) ^ 2) / (2 * ∑ k ∈ Finset.Icc 1 T, αdim k) ≤
        K * (αbar ^ 2 * Real.log ((T : ℝ) + 1)) / (2 * (αbar * Real.sqrt T / Real.sqrt 2)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsum_sq hK_nn)
        (by positivity) (by linarith)
    have hid : D / (αbar * Real.sqrt T / Real.sqrt 2) +
          K * (αbar ^ 2 * Real.log ((T : ℝ) + 1)) / (2 * (αbar * Real.sqrt T / Real.sqrt 2)) =
        (Real.sqrt 2 * D / αbar + (αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) /
          Real.sqrt T := by
      field_simp [hαbar.ne', hsqrtT_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      rw [Real.sq_sqrt (by norm_num)]
    dsimp only [K, B_mv, q, xDim, αdim] at hbase h1 h2 hid ⊢; linarith
  have hpart2 : ∫ s, modDualGapMV (feasibleSet Y g) F
        ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s) ∂P ≤
      (D / αbar + αbar * K) / Real.sqrt T +
        B_mv * ∫ s, ‖(T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s -
          projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun k ↦ xConst k s)‖ ∂P :=
    by
      have hc_pos' : 0 < αbar / Real.sqrt T := div_pos hαbar hsqrtT_pos
      have hbase := popov_expectation_normal_avg_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas
        hsel_meas hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam hsel_mem hsel_F_meas
        hFhat_meas hL hmono hgrowth hxRef hfRef hh₀ hT Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas
        hω_meas hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar αconst
        (fun _ _ ↦ hc_pos')
      have hcongr_w : ∀ s, weightedAvg T αconst (fun k ↦ xConst k s) =
          (T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s := fun s ↦ weightedAvg_const hT hc_pos'.ne' _
      have hcongr_p : ∀ s, projectedWeightedAvg (feasibleSet Y g) T αconst (fun k ↦ xConst k s) =
          projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun k ↦ xConst k s) :=
        fun s ↦ projectedWeightedAvg_const (feasibleSet Y g) hT hc_pos'.ne' _
      have hsum_eq : ∑ k ∈ Finset.Icc 1 T, αconst k = (T : ℝ) * (αbar / Real.sqrt T) := by
        dsimp only [αconst]
        rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
      have hsum_sq : ∑ k ∈ Finset.Icc 1 T, (αconst k) ^ 2 =
          (T : ℝ) * (αbar / Real.sqrt T) ^ 2 := by
        dsimp only [αconst]
        rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
      have heq1 : D / ((T : ℝ) * (αbar / Real.sqrt T)) = (D / αbar) / Real.sqrt T := by
        field_simp [hαbar.ne', hT_pos.ne', hsqrtT_pos.ne']; rw [Real.sq_sqrt hT_pos.le]
      have heq2 : K * ((T : ℝ) * (αbar / Real.sqrt T) ^ 2) /
            (2 * ((T : ℝ) * (αbar / Real.sqrt T))) = (αbar * K) / (2 * Real.sqrt T) := by
        field_simp [hαbar.ne', hT_pos.ne', hsqrtT_pos.ne']
      have hle2 : (αbar * K) / (2 * Real.sqrt T) ≤ (αbar * K) / Real.sqrt T :=
        div_le_div_of_nonneg_left (mul_nonneg hαbar.le hK_nn) hsqrtT_pos (by linarith)
      have hrhs_eq : (D / αbar) / Real.sqrt T + (αbar * K) / Real.sqrt T =
          (D / αbar + αbar * K) / Real.sqrt T := (add_div _ _ _).symm
      dsimp only [q, B_mv, xConst] at hbase ⊢
      change ∫ s, modDualGapMV (feasibleSet Y g) F
          (weightedAvg T αconst (fun k ↦ xConst k s)) ∂P ≤
        D / ∑ k ∈ Finset.Icc 1 T, αconst k +
          (K * ∑ k ∈ Finset.Icc 1 T, (αconst k) ^ 2) / (2 * ∑ k ∈ Finset.Icc 1 T, αconst k) +
          B_mv * ∫ s, ‖weightedAvg T αconst (fun k ↦ xConst k s) -
            projectedWeightedAvg (feasibleSet Y g) T αconst (fun k ↦ xConst k s)‖ ∂P at hbase
      rw [hsum_eq, hsum_sq, heq1, heq2] at hbase
      simp_rw [hcongr_w, hcongr_p] at hbase
      dsimp only [K, B_mv, q] at hbase hle2 hrhs_eq ⊢; linarith
  refine ⟨hpart1, hpart2, fun hT2 ↦ ?_⟩
  have hbase_inv := popov_expectation_inv_avg_mv (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas
    hsel_meas hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam hsel_mem hsel_F_meas hFhat_meas
    hL hmono hgrowth hxRef hfRef hh₀ hT Nseq hN_pos hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas
    hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar αdim hα_ant
    (fun k _ ↦ hα_pos k)
  have hinvT : (αdim T)⁻¹ = Real.sqrt ((T : ℝ) + 1) / αbar := by dsimp [αdim]; exact inv_div _ _
  dsimp only [K, B_mv, q, xDim, γ_inv, αdim] at hbase_inv ⊢
  rw [hinvT] at hbase_inv
  exact popov_inv_rhs_le_mv hαbar hD hK_nn hT2 hbase_inv

end SetValuedPopovRates

section SetValuedInfeasibilityCorollaries

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Set H} (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
  {g : α → H → ℝ} {subgradSel : α → H → H} (d₀ : H) {β M_g D c : ℝ}
  (hβ₀ : 0 < β) (hβ₂ : β < 2) (hg_meas : Measurable (Function.uncurry g))
  (hsel_meas : Measurable (Function.uncurry subgradSel))
  (hgcont : ∀ a, Continuous (g a)) (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
  (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
    subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
  (hMg_pos : 0 < M_g)
  (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
  (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
  {Fhat : H → Ξ → H} (hFhat_meas : Measurable (Function.uncurry Fhat))
  {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (fref : H)
  {T : ℕ} (hT : 1 ≤ T) (αseq γ : ℕ → ℝ) (Nseq : ℕ → ℕ)
  (hγ_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
  (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
  (ω : ℕ → ℕ → Ω → α)
  (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
  (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
  (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
    Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P)

include hYcl hYconv hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas
  hL hM hT hγ_nonneg hγ_sum hm₀ hx₀_meas hx₀_mem hω_meas hc_pos hq_lt hc_reg

/-- Set-valued expected infeasibility bound `B_mv * 𝔼[‖xHat - xTil‖]` for Algorithm 3 (`popovX`)
under an arbitrary sample-size schedule `Nseq` (combining `setValued_infeas_part1` with
`popovX`). -/
theorem popov_infeas_mv (ξ : ℕ → Ω → Ξ) (hξ_meas : ∀ j ≤ T, Measurable (ξ j))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (popovFiltV m₀ ξ ω Nseq (t - 1)) (ω t) (i - 1)) P) :
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
    B_mv * ∫ s, ‖weightedAvg T γ (fun t ↦ xIt t s) -
        projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)‖ ∂P ≤
      B_mv * Real.sqrt D *
        (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
          (fun t ↦ (Real.sqrt (1 - q)) ^ (Nseq t)) := by
  intro B_mv q xIt
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  let v : ℕ → Ω → H := fun t s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
  have hmFilt : ∀ t ∈ Finset.Icc 1 T, popovFiltV m₀ ξ ω Nseq (t - 1) ≤ mΩ := fun t ht ↦ by
    have hT1 : T - 1 + 1 = T := by omega
    have hξ' : ∀ j ≤ T - 1 + 1, Measurable (ξ j) := by rwa [hT1]
    have hω' : ∀ u ∈ Finset.Icc 1 (T - 1), ∀ i ∈ Finset.Icc 1 (Nseq u), Measurable (ω u i) :=
      fun u hu ↦ hω_meas u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
        (Finset.mem_Icc.mp hu).2.trans (by omega)⟩)
    exact popovFiltV_le hm₀ hξ' hω' (by have := (Finset.mem_Icc.mp ht).2; omega)
  have hv_meas : ∀ t ∈ Finset.Icc 1 T, Measurable[popovFiltV m₀ ξ ω Nseq (t - 1)] (v t) :=
    fun t ht ↦ by
      have ht1 : t = (t - 1) + 1 := by have := (Finset.mem_Icc.mp ht).1; omega
      have hm := measurable_popovV_succ_filt (Y := Y) (g := g) (subgradSel := subgradSel)
        d₀ β hg_meas hsel_meas hFhat_meas αseq Nseq ξ ω hx₀_meas (t - 1)
      have heq : v t = fun s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
          (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) ((t - 1) + 1) := by
        ext s; dsimp [v]; rw [← ht1]
      rwa [heq]
  have hv_mem : ∀ t ∈ Finset.Icc 1 T, ∀ s, v t s ∈ Y := fun t _ s ↦
    popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq _ _ (hx₀_mem s) t
  have hres := setValued_infeas_part1 (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont
    hgconv hsel hMg_pos hbd hSne hdiam hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω hc_pos hq_lt
    (boundedSetValuedOpConst_nonneg hL hM D fref) hT Nseq hω_meas hω_indep hc_reg
  have hx_eq : ∀ s, ∀ t ∈ Finset.Icc 1 T,
      xIt t s = feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t) :=
    fun s t ht ↦ by
      have ht1 : t = (t - 1) + 1 := by have := (Finset.mem_Icc.mp ht).1; omega
      dsimp [xIt, v]; conv_lhs => rw [ht1, popovX_succ, ← ht1]
  have hcongr_w : ∀ s, weightedAvg T γ (fun t ↦ xIt t s) =
      weightedAvg T γ (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [weightedAvg_def, weightedAvg_def]; congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq s t ht]
  have hcongr_p : ∀ s, projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s) =
      projectedWeightedAvg (feasibleSet Y g) T γ
        (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [projectedWeightedAvg_def, projectedWeightedAvg_def, weightedAvg_def, weightedAvg_def]
      congr 1; exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq s t ht]
  simpa only [hcongr_w, hcongr_p] using hres

/-- Set-valued expected infeasibility bound `B_mv * 𝔼[‖xHat - xTil‖]` for Algorithm 1
(`korpelevichX`) under an arbitrary sample-size schedule `Nseq` (combining `setValued_infeas_part1`
with `korpelevichX`). -/
theorem korpelevich_infeas_mv (ξ₁ ξ₂ : ℕ → Ω → Ξ)
    (hξ₁_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₁ j))
    (hξ₂_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₂ j))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1)) (ω t) (i - 1)) P) :
    let B_mv : ℝ := boundedSetValuedOpConst L M D fref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    B_mv * ∫ s, ‖weightedAvg T γ (fun t ↦ xIt t s) -
        projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)‖ ∂P ≤
      B_mv * Real.sqrt D *
        (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
          (fun t ↦ (Real.sqrt (1 - q)) ^ (Nseq t)) := by
  intro B_mv q xIt
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  let v : ℕ → Ω → H := fun t s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
  have hmFilt : ∀ t ∈ Finset.Icc 1 T, korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1) ≤ mΩ := fun t ht ↦ by
    have hT1 : T - 1 + 1 = T := by omega
    have h1' : ∀ j ∈ Finset.Icc 1 (T - 1 + 1), Measurable (ξ₁ j) := by rwa [hT1]
    have h2' : ∀ j ∈ Finset.Icc 1 (T - 1 + 1), Measurable (ξ₂ j) := by rwa [hT1]
    have hω' : ∀ u ∈ Finset.Icc 1 (T - 1), ∀ i ∈ Finset.Icc 1 (Nseq u), Measurable (ω u i) :=
      fun u hu ↦ hω_meas u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
        (Finset.mem_Icc.mp hu).2.trans (by omega)⟩)
    exact korFiltV_le hm₀ h1' h2' hω' (by have := (Finset.mem_Icc.mp ht).2; omega)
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
  have hres := setValued_infeas_part1 (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont
    hgconv hsel hMg_pos hbd hSne hdiam hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω hc_pos hq_lt
    (boundedSetValuedOpConst_nonneg hL hM D fref) hT Nseq hω_meas hω_indep hc_reg
  have hx_eq : ∀ s, ∀ t ∈ Finset.Icc 1 T,
      xIt t s = feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t) :=
    fun s t ht ↦ by
      have ht1 : t = (t - 1) + 1 := by have := (Finset.mem_Icc.mp ht).1; omega
      dsimp [xIt, v]; conv_lhs => rw [ht1, korpelevichX_succ, ← ht1]
  have hcongr_w : ∀ s, weightedAvg T γ (fun t ↦ xIt t s) =
      weightedAvg T γ (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [weightedAvg_def, weightedAvg_def]; congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq s t ht]
  have hcongr_p : ∀ s, projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s) =
      projectedWeightedAvg (feasibleSet Y g) T γ
        (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [projectedWeightedAvg_def, projectedWeightedAvg_def, weightedAvg_def, weightedAvg_def]
      congr 1; exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq s t ht]
  simpa only [hcongr_w, hcongr_p] using hres

end SetValuedInfeasibilityCorollaries

end

end Papers.arxiv_2509_12613
