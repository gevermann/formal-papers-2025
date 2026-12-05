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

public import Papers.arxiv_2509_12613.PopovCore
public import Papers.arxiv_2509_12613.KorpelevichInvAvg

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence Rates and Sample-Size Schedules for the Modified Stochastic Popov Method

Section 6 pathwise weighted summing, expected modified dual-gap convergence rates, polynomial
sample-size infeasibility bounds (`N_k = ⌈k ^ (1 / r)⌉`), and
logarithmic sample-size schedule bounds (`N_k = ⌈log_m (k + 1)⌉`) for Algorithm 3 (Modified
Stochastic Popov Method) and the corresponding logarithmic schedule remark for Algorithm 1
(Modified Stochastic Korpelevich Method).

## Main declarations

- `weightedAvg_const`, `projectedWeightedAvg_const`: simplification of uniform-weight averages
  to `(T : ℝ)⁻¹ • ∑ k ∈ Icc 1 T, ...`.
- `popov_path_sum_normal`, `popov_path_sum_inv`: pathwise weighted telescoping sum bounds for
  Algorithm 3 under `γ_k = α_k` and `γ_k = α_k⁻¹` (uncapped `α_k > 0`, `0 ≤ L`).
- `popov_expectation_normal_avg`, `popov_expectation_inv_avg`: intermediate expected modified
  dual-gap inequalities (`main.tex` lines 1358 and 1365).
- `thm_Popov`: Theorem `\label{thm_Popov}` covering (i) diminishing `α_k = αbar / √(k + 1)` with
  `γ_k = α_k` (`O(log T / √T)`), (i) constant `α_k = αbar / √T` with uniform average (`O(1 / √T)`),
  and (ii) diminishing `α_k = αbar / √(k + 1)` with inverse weights `γ_k = α_k⁻¹` (`O(1 / √T)`).
- `popov_infeas_general`, `popov_infeas_root_growth`: arbitrary and `N_k = ⌈k ^ (1 / r)⌉`
  infeasibility bounds for Algorithm 3 (`main.tex` lines 1371–1379).
- `popov_log_schedule_infeas`, `korpelevich_log_schedule_infeas`: Section 6 remark (`main.tex`
  lines 1381–1393) on `N_k = ⌈log_m (k + 1)⌉` (`1 < m`) for both Popov and Korpelevich.

## Source correspondence

Read against `main.tex` (`arXiv:2509.12613v3`):

- Section 6: `\label{thm_Popov}` (lines 1335–1368; routes through
  `lem_Popov2_diff` and `popov_expectation_weighted`, yielding expected variance coefficient
  `5 * σ^2 ≤ 8 * σ^2`), infeasibility bounds at lines 1371–1379, and logarithmic-schedule remark
  at lines 1381–1393 (with `N_k = ⌈log_m (k + 1)⌉` and weights `γ_k = α_k`, the infeasibility
  bound decays as `O(T ^ (1 / 2 - a))` and converges to `0` whenever `1 / 2 < a < 1`).
-/

public section

open Set BigOperators Filter Topology MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2509_12613

noncomputable section

section PopovPathwiseSums

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A weighted average with constant nonzero weight `c` over `Icc 1 T` (`1 ≤ T`) equals the
uniform average `(T : ℝ)⁻¹ • ∑ k ∈ Icc 1 T, x k`. -/
theorem weightedAvg_const {T : ℕ} (hT : 1 ≤ T) {c : ℝ} (hc : c ≠ 0) (x : ℕ → H) :
    weightedAvg T (fun _ ↦ c) x = (T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, x k := by
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  rw [weightedAvg_def, Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul,
    ← Finset.smul_sum, smul_smul]
  congr 1
  field_simp [hT_ne, hc]

/-- A projected weighted average with constant nonzero weight `c` over `Icc 1 T` (`1 ≤ T`) equals
the uniform projected average `projectedWeightedAvg S T (fun _ ↦ 1) x`. -/
theorem projectedWeightedAvg_const (S : Set H) {T : ℕ} (hT : 1 ≤ T) {c : ℝ} (hc : c ≠ 0)
    (x : ℕ → H) :
    projectedWeightedAvg S T (fun _ ↦ c) x = projectedWeightedAvg S T (fun _ ↦ (1 : ℝ)) x := by
  rw [projectedWeightedAvg_def, projectedWeightedAvg_def,
    weightedAvg_const hT hc, weightedAvg_const hT one_ne_zero]

private lemma sum_Icc_tele_succ (φ : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, (φ k - φ (k + 1)) = φ 1 - φ (T + 1) := by
  induction T with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      linarith

private lemma sum_Icc_inv_tele_succ (α φ : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Icc 1 T, ((α (k - 1))⁻¹ ^ 2 * φ k - (α k)⁻¹ ^ 2 * φ (k + 1)) =
      (α 0)⁻¹ ^ 2 * φ 1 - (α T)⁻¹ ^ 2 * φ (T + 1) := by
  induction T with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
      have hsub : n + 1 - 1 = n := Nat.succ_sub_one n
      rw [hsub] at *
      linarith

/-- Pathwise telescoping sum bound for Algorithm 3 (`popovX`) under step-size weights `γ_k = α_k`.
Requires only `0 ≤ L` and `0 < α_k` (no upper step-size cap). -/
theorem popov_path_sum_normal {α Ξ : Type*} {Y : Set H} {g : α → H → ℝ}
    {subgradSel : α → H → H} (d₀ : H) (β M_g D : ℝ) (F : H → H) (Fhat : H → Ξ → H)
    {L M q : ℝ} (hL : 0 ≤ L) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M) {xref : H} (hxRef : xref ∈ Y)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ h₀ x : H} {T : ℕ} (hT : 1 ≤ T) (hx₀ : x₀ ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g)
    (hx : x ∈ feasibleSet Y g) (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k) :
    let B : ℝ := boundedOpConst F L M D xref
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β F Fhat αseq Nseq ξ ω x₀
    let h := projErrSeq (feasibleSet Y g) b αseq h₀
    2 * (∑ k ∈ Finset.Icc 1 T, αseq k) *
        ⟪F x, projectedWeightedAvg (feasibleSet Y g) T αseq xIt - x⟫_ℝ ≤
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
      2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ =
      2 * (∑ k ∈ Finset.Icc 1 T, αseq k) *
        ⟪F x, projectedWeightedAvg (feasibleSet Y g) T αseq xIt - x⟫_ℝ := by
    rw [projectedWeightedAvg_def]
    exact kor_two_mul_sum_inner_eq hα_sum_ne (F x)
      (fun k ↦ Optimization.metricProj (feasibleSet Y g) (xIt k)) x
  let φ : ℕ → ℝ := fun k ↦ ‖v k - x‖ ^ 2 + ‖h k - x‖ ^ 2
  have htele : ∑ k ∈ Finset.Icc 1 T, (φ k - φ (k + 1)) ≤ 2 * D := by
    rw [sum_Icc_tele_succ φ T]
    have hv1 : v 1 ∈ Y :=
      popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ 1
    have hh1 : h 1 ∈ Y :=
      feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv b αseq hh₀ 1)
    have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
    have h1 : ‖v 1 - x‖ ^ 2 ≤ D := hdiam _ hv1 _ hxY
    have h2 : ‖h 1 - x‖ ^ 2 ≤ D := hdiam _ hh1 _ hxY
    have hnn : 0 ≤ φ (T + 1) := add_nonneg (sq_nonneg _) (sq_nonneg _)
    dsimp [φ] at hnn ⊢; linarith
  let ζ : ℝ := q / (1 - q)
  have hζ : 0 < ζ := div_pos hq₀ (sub_pos.mpr hq₁)
  have hζ_eq : 1 / ζ + 3 = (1 - q) / q + 3 := by dsimp [ζ]; rw [one_div_div]
  have hper : ∀ k ∈ Finset.Icc 1 T,
      2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
        (φ k - φ (k + 1)) -
          (β * (2 - β) / M_g ^ 2) * ((αseq k / αseq k) * ∑ i ∈ Finset.Icc 1 (Nseq k),
            (max (g (ω k i)
              (feasIter Y g subgradSel d₀ β (v k) (fun i ↦ ω k i) (i - 1))) 0) ^ 2) +
          ζ * ((αseq k / αseq k) * Metric.infDist (xIt k) (feasibleSet Y g) ^ 2) +
          2 * (αseq k * ⟪b (k + 1), u (k + 1) - h k⟫_ℝ) +
          (αseq k * αseq k) *
            (((1 - q) / q + 3) * B ^ 2 + 2 * ‖b (k + 1) - b k‖ ^ 2 + ‖b (k + 1)‖ ^ 2) :=
    fun k hk ↦ by
      have hlem := lem_Popov2_diff hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne hdiam
        Fhat hL hζ hmono hgrowth hxRef αseq Nseq ξ ω (h₀ := h₀) hx₀ hx
        (Finset.mem_Icc.mp hk).1 (hα_pos k hk)
      rw [hζ_eq] at hlem
      have hdiv1 : αseq k / αseq k = 1 := div_self (hα_pos k hk).ne'
      rw [hdiv1, one_mul, one_mul]
      have hsq : αseq k * αseq k = (αseq k) ^ 2 := (sq _).symm
      dsimp [φ, B, u, v, xIt, b, h] at hlem ⊢
      linarith
  have hsum := Finset.sum_le_sum hper
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  dsimp [ζ] at hsum
  linarith

/-- Pathwise telescoping sum bound for Algorithm 3 (`popovX`) under inverse step-size weights
`γ_k = α_k⁻¹`, for any antitone positive step-size sequence `αseq` and `0 ≤ L`. -/
theorem popov_path_sum_inv {α Ξ : Type*} {Y : Set H} {g : α → H → ℝ}
    {subgradSel : α → H → H} (d₀ : H) (β M_g D : ℝ) (F : H → H) (Fhat : H → Ξ → H)
    {L M q : ℝ} (hL : 0 ≤ L) (hq₀ : 0 < q) (hq₁ : q < 1)
    (hYcl : IsClosed Y) (hYconv : Convex ℝ Y) (hgcont : ∀ a, Continuous (g a))
    (hgconv : ∀ a, ConvexOn ℝ Set.univ (g a))
    (hsel : ∀ a, ∀ z ∈ Y, 0 < max (g a z) 0 →
      subgradSel a z ∈ Optimization.hilbertSubdiff (fun y ↦ max (g a y) 0) z)
    (hbd : ∀ a, ∀ z ∈ Y, ∀ d ∈ Optimization.hilbertSubdiff (g a) z, ‖d‖ ≤ M_g)
    (hSne : (feasibleSet Y g).Nonempty) (hdiam : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ^ 2 ≤ D)
    (hβ₀ : 0 < β) (hβ₂ : β < 2) (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M) {xref : H} (hxRef : xref ∈ Y)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ) (ξ : ℕ → Ξ) (ω : ℕ → ℕ → α)
    {x₀ h₀ x : H} {T : ℕ} (hT : 1 ≤ T) (hx₀ : x₀ ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g)
    (hx : x ∈ feasibleSet Y g) (hant : Antitone αseq)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k) :
    let B : ℝ := boundedOpConst F L M D xref
    let u := popovU Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let v := popovV Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let xIt := popovX Y g subgradSel d₀ β Fhat αseq Nseq ξ ω x₀
    let b := popovErr Y g subgradSel d₀ β F Fhat αseq Nseq ξ ω x₀
    let h := projErrSeq (feasibleSet Y g) b αseq h₀
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    2 * (∑ k ∈ Finset.Icc 1 T, γ k) *
        ⟪F x, projectedWeightedAvg (feasibleSet Y g) T γ xIt - x⟫_ℝ ≤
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
  let ζ : ℝ := q / (1 - q)
  have hζ : 0 < ζ := div_pos hq₀ (sub_pos.mpr hq₁)
  have hζ_eq : 1 / ζ + 3 = (1 - q) / q + 3 := by dsimp [ζ]; rw [one_div_div]
  have hper : ∀ k ∈ Finset.Icc 1 T,
      2 * γ k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ ≤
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
      have hlem := lem_Popov2_diff hYcl hYconv d₀ hβ₀ hβ₂ hgcont hgconv hsel hbd hSne hdiam
        Fhat hL hζ hmono hgrowth hxRef αseq Nseq ξ ω (h₀ := h₀) hx₀ hx
        (Finset.mem_Icc.mp hk).1 (hα_pos k hk)
      rw [hζ_eq] at hlem
      have hmul := mul_le_mul_of_nonneg_left hlem (inv_nonneg.mpr (sq_nonneg (αseq k)))
      have hL_eq : ((αseq k) ^ 2)⁻¹ *
          (2 * αseq k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ) =
          2 * γ k * ⟪F x, Optimization.metricProj (feasibleSet Y g) (xIt k) - x⟫_ℝ := by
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
      dsimp [B, u, v, xIt, b, h] at hlem hmul ⊢
      linarith
  have hxY : x ∈ Y := feasibleSet_subset_base Y g hx
  have hφ_bd : ∀ k ∈ Finset.Icc 1 T, φ k ≤ 2 * D := fun k _ ↦ by
    have hvk : v k ∈ Y :=
      popovV_mem hYne hYcl hYconv g subgradSel d₀ β Fhat αseq Nseq ξ ω hx₀ k
    have hhk : h k ∈ Y :=
      feasibleSet_subset_base Y g (projErrSeq_mem hScl hSconv b αseq hh₀ k)
    have h1 : ‖v k - x‖ ^ 2 ≤ D := hdiam _ hvk _ hxY
    have h2 : ‖h k - x‖ ^ 2 ≤ D := hdiam _ hhk _ hxY
    dsimp [φ]; linarith
  have htele : ∑ k ∈ Finset.Icc 1 T,
      ((αseq (k - 1))⁻¹ ^ 2 * φ k - (αseq k)⁻¹ ^ 2 * φ (k + 1)) ≤
      2 * D * (αseq 0)⁻¹ ^ 2 := by
    rw [sum_Icc_inv_tele_succ αseq φ T]
    have h1 : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
    have hlb : (αseq 0)⁻¹ ^ 2 * φ 1 ≤ (αseq 0)⁻¹ ^ 2 * (2 * D) :=
      mul_le_mul_of_nonneg_left (hφ_bd 1 h1) (sq_nonneg _)
    have hnn : 0 ≤ (αseq T)⁻¹ ^ 2 * φ (T + 1) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    linarith
  have hdiff_sum : ∑ k ∈ Finset.Icc 1 T, ((αseq k)⁻¹ ^ 2 - (αseq (k - 1))⁻¹ ^ 2) * φ k ≤
      2 * D * ((αseq T)⁻¹ ^ 2 - (αseq 0)⁻¹ ^ 2) :=
    sum_inv_sq_sub_mul_le hα_pos hant hφ_bd
  have hsum := Finset.sum_le_sum hper
  rw [hlhs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  dsimp [ζ] at hsum
  linarith

private lemma popovFiltV_le_pred {Ω Ξ α : Type*} [mΞ : MeasurableSpace Ξ] [mα : MeasurableSpace α]
    {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ)
    {ξ : ℕ → Ω → Ξ} {ω : ℕ → ℕ → Ω → α} {Nseq : ℕ → ℕ} {T : ℕ} (hT : 1 ≤ T)
    (hξ : ∀ j ≤ T, Measurable (ξ j))
    (hω : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i)) :
    ∀ t ∈ Finset.Icc 1 T, popovFiltV m₀ ξ ω Nseq (t - 1) ≤ mΩ := fun t ht ↦ by
  have hT1 : T - 1 + 1 = T := by omega
  have hξ' : ∀ j ≤ T - 1 + 1, Measurable (ξ j) := by rwa [hT1]
  have hω' : ∀ u ∈ Finset.Icc 1 (T - 1), ∀ i ∈ Finset.Icc 1 (Nseq u), Measurable (ω u i) :=
    fun u hu ↦ hω u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
      (Finset.mem_Icc.mp hu).2.trans (by omega)⟩)
  exact popovFiltV_le hm₀ hξ' hω' (by have := (Finset.mem_Icc.mp ht).2; omega)

private lemma korFiltV_le_pred' {Ω Ξ α : Type*} [mΞ : MeasurableSpace Ξ] [mα : MeasurableSpace α]
    {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm₀ : m₀ ≤ mΩ)
    {ξ₁ ξ₂ : ℕ → Ω → Ξ} {ω : ℕ → ℕ → Ω → α} {Nseq : ℕ → ℕ} {T : ℕ} (hT : 1 ≤ T)
    (hξ₁ : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₁ j))
    (hξ₂ : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₂ j))
    (hω : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i)) :
    ∀ t ∈ Finset.Icc 1 T, korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1) ≤ mΩ := fun t ht ↦ by
  have hT1 : T - 1 + 1 = T := by omega
  have h1' : ∀ j ∈ Finset.Icc 1 (T - 1 + 1), Measurable (ξ₁ j) := by rwa [hT1]
  have h2' : ∀ j ∈ Finset.Icc 1 (T - 1 + 1), Measurable (ξ₂ j) := by rwa [hT1]
  have hω' : ∀ u ∈ Finset.Icc 1 (T - 1), ∀ i ∈ Finset.Icc 1 (Nseq u), Measurable (ω u i) :=
    fun u hu ↦ hω u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1,
      (Finset.mem_Icc.mp hu).2.trans (by omega)⟩)
  exact korFiltV_le hm₀ h1' h2' hω' (by have := (Finset.mem_Icc.mp ht).2; omega)

end PopovPathwiseSums

section PopovConvergenceRates

variable {H α Ξ Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [mα : MeasurableSpace α] [mΞ : MeasurableSpace Ξ]
  {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Intermediate expected modified dual-gap bound (`main.tex` line 1358) for Algorithm 3 under
step-size weights `γ_k = α_k` and any positive step-size sequence `αseq` (`0 ≤ L`). -/
theorem popov_expectation_normal_avg {Y : Set H}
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
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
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
    (hunbiased : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ k s) ∂P = F x)
    (hvarInt : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ k s) - F x‖ ^ 2) P)
    (hvar : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) :
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T αseq (fun k ↦ xIt k s)) ∂P ≤
      D / ∑ k ∈ Finset.Icc 1 T, αseq k +
        ((((1 - q) / q + 3) * B ^ 2 + 8 * σ ^ 2) * ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2) /
          (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αseq (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T αseq (fun k ↦ xIt k s)) ∂P := by
  intro B q xIt
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have hexp := popov_expectation_weighted_eight (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hgrowth hxRef hh₀ hT
    αseq αseq Nseq hN_pos hα_pos hα_pos hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas hξ_indep
    hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar
    (initBound := 2 * D) (C_B := (1 - q) / q + 3) fun s x hx ↦ by
      have hp := popov_path_sum_normal d₀ β M_g D F Fhat hL hq_pos hq_lt hYcl hYconv hgcont
        hgconv hsel hbd hSne hdiam hβ₀ hβ₂ hmono hgrowth hxRef αseq Nseq (fun j ↦ ξ j s)
        (fun t i ↦ ω t i s) hT (hx₀_mem s) hh₀ hx hα_pos
      dsimp only [q] at hp ⊢
      simp_rw [popovErr_def] at hp ⊢
      exact hp
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, αseq k :=
    Finset.sum_pos hα_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hsum_ne : ∑ k ∈ Finset.Icc 1 T, αseq k ≠ 0 := hsum_pos.ne'
  have hinit : 2 * D / (2 * ∑ k ∈ Finset.Icc 1 T, αseq k) = D / ∑ k ∈ Finset.Icc 1 T, αseq k := by
    field_simp [hsum_ne]
  have hsq : ∑ k ∈ Finset.Icc 1 T, αseq k * αseq k = ∑ k ∈ Finset.Icc 1 T, (αseq k) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ (sq (αseq k)).symm
  dsimp only [B, q, xIt] at hexp ⊢
  rwa [hinit, hsq] at hexp

/-- Intermediate expected modified dual-gap bound (`main.tex` line 1365) for Algorithm 3 under
inverse step-size weights `γ_k = α_k⁻¹` and any antitone positive step-size sequence `αseq`
(`0 ≤ L`). -/
theorem popov_expectation_inv_avg {Y : Set H}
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
    {F : H → H} {Fhat : H → Ξ → H} {L M σ : ℝ} (hF_meas : Measurable F)
    (hFhat_meas : Measurable (Function.uncurry Fhat)) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hmono : GameTheory.IsMonotoneOperatorOn Y F)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref h₀ : H} (hxRef : xref ∈ Y) (hh₀ : h₀ ∈ feasibleSet Y g) {T : ℕ} (hT : 1 ≤ T)
    (αseq : ℕ → ℝ) (Nseq : ℕ → ℕ)
    (hN_pos : ∀ k ∈ Finset.Icc 1 T, 1 ≤ Nseq k) (hant : Antitone αseq)
    (hα_pos : ∀ k ∈ Finset.Icc 1 T, 0 < αseq k)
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
    (hunbiased : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ k s) ∂P = F x)
    (hvarInt : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ k s) - F x‖ ^ 2) P)
    (hvar : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) :
    let γ : ℕ → ℝ := fun k ↦ (αseq k)⁻¹
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T γ (fun k ↦ xIt k s)) ∂P ≤
      D * (αseq T)⁻¹ ^ 2 / ∑ k ∈ Finset.Icc 1 T, γ k +
        ((((1 - q) / q + 3) * B ^ 2 + 8 * σ ^ 2) * T) /
          (2 * ∑ k ∈ Finset.Icc 1 T, γ k) +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T γ (fun k ↦ xIt k s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun k ↦ xIt k s)) ∂P := by
  intro γ B q xIt
  have hq_pos : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have hγ_pos : ∀ k ∈ Finset.Icc 1 T, 0 < γ k := fun k hk ↦ inv_pos.mpr (hα_pos k hk)
  have hexp := popov_expectation_weighted_eight (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_meas hFhat_meas hL hM hgrowth hxRef hh₀ hT
    αseq γ Nseq hN_pos hα_pos hγ_pos hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas hξ_indep
    hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar
    (initBound := 2 * D * (αseq T)⁻¹ ^ 2) (C_B := (1 - q) / q + 3) fun s x hx ↦ by
      have hp := popov_path_sum_inv d₀ β M_g D F Fhat hL hq_pos hq_lt hYcl hYconv hgcont
        hgconv hsel hbd hSne hdiam hβ₀ hβ₂ hmono hgrowth hxRef αseq Nseq (fun j ↦ ξ j s)
        (fun t i ↦ ω t i s) hT (hx₀_mem s) hh₀ hx hant hα_pos
      dsimp only [γ, q] at hp ⊢
      simp_rw [popovErr_def] at hp ⊢
      exact hp
  have hγ_sum_pos : 0 < ∑ k ∈ Finset.Icc 1 T, γ k :=
    Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  have hγ_sum_ne : ∑ k ∈ Finset.Icc 1 T, γ k ≠ 0 := hγ_sum_pos.ne'
  have hinit : 2 * D * (αseq T)⁻¹ ^ 2 / (2 * ∑ k ∈ Finset.Icc 1 T, γ k) =
      D * (αseq T)⁻¹ ^ 2 / ∑ k ∈ Finset.Icc 1 T, γ k := by
    field_simp [hγ_sum_ne]
  have hprod : ∑ k ∈ Finset.Icc 1 T, γ k * αseq k = (T : ℝ) := by
    have h1 : ∀ k ∈ Finset.Icc 1 T, γ k * αseq k = 1 := fun k hk ↦ by
      dsimp [γ]; exact inv_mul_cancel₀ (hα_pos k hk).ne'
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega,
      nsmul_eq_mul, mul_one]
  dsimp only [γ, B, q, xIt] at hexp ⊢
  rwa [hinit, hprod] at hexp

private lemma popov_inv_rhs_le {αbar D K lhs V : ℝ} {T : ℕ}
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

/-- **Theorem:** Uncapped convergence rate bounds for Algorithm 3
(Modified Stochastic Popov Method) under `αbar > 0`, `0 < β < 2`, and `0 ≤ L`:
- Part (i), diminishing `α_k = αbar / √(k + 1)` and `γ_k = α_k` (`1 ≤ T`): `O(log T / √T)`;
- Part (i), constant `α_k = αbar / √T` and uniform average `T⁻¹ • ∑ x_k` (`1 ≤ T`): `O(1 / √T)`;
- Part (ii), diminishing `α_k = αbar / √(k + 1)` and inverse weights `γ_k = α_k⁻¹` (`2 ≤ T`):
  `O(1 / √T)`. -/
theorem thm_Popov {Y : Set H}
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
    (hunbiased : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, Fhat x (ξ k s) ∂P = F x)
    (hvarInt : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y,
      Integrable (fun s ↦ ‖Fhat x (ξ k s) - F x‖ ^ 2) P)
    (hvar : ∀ k ∈ Finset.Icc 1 (T + 1), ∀ x ∈ Y, ∫ s, ‖Fhat x (ξ k s) - F x‖ ^ 2 ∂P ≤ σ ^ 2) :
    let αdim : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let αconst : ℕ → ℝ := fun _ ↦ αbar / Real.sqrt T
    let γ_inv : ℕ → ℝ := fun k ↦ (αdim k)⁻¹
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let K : ℝ := ((1 - q) / q + 3) * (boundedOpConst F L M D xref) ^ 2 + 8 * σ ^ 2
    let xDim : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αdim Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    let xConst : ℕ → Ω → H := fun k s ↦ popovX Y g subgradSel d₀ β Fhat αconst Nseq
      (fun j ↦ ξ j s) (fun t i ↦ ω t i s) (x₀ s) k
    (∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T αdim (fun k ↦ xDim k s)) ∂P ≤
      (Real.sqrt 2 * D / αbar + (αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) /
          Real.sqrt T +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αdim (fun k ↦ xDim k s))
          (projectedWeightedAvg (feasibleSet Y g) T αdim (fun k ↦ xDim k s)) ∂P) ∧
    (∫ s, modDualGap (feasibleSet Y g) F
          ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s) ∂P ≤
      (D / αbar + αbar * K) / Real.sqrt T +
        ∫ s, infeasTerm (feasibleSet Y g) F
          ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s)
          (projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun k ↦ xConst k s)) ∂P) ∧
    (2 ≤ T →
      ∫ s, modDualGap (feasibleSet Y g) F (weightedAvg T γ_inv (fun k ↦ xDim k s)) ∂P ≤
        (3 * D / αbar + αbar * K) / (2 * (Real.sqrt (3 / 2) - 2 / 3) * Real.sqrt T) +
          ∫ s, infeasTerm (feasibleSet Y g) F
            (weightedAvg T γ_inv (fun k ↦ xDim k s))
            (projectedWeightedAvg (feasibleSet Y g) T γ_inv (fun k ↦ xDim k s)) ∂P) := by
  intro αdim αconst γ_inv q K xDim xConst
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
  have hpart1 : ∫ s, modDualGap (feasibleSet Y g) F
        (weightedAvg T αdim (fun k ↦ xDim k s)) ∂P ≤
      (Real.sqrt 2 * D / αbar + (αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) /
          Real.sqrt T +
        ∫ s, infeasTerm (feasibleSet Y g) F
          (weightedAvg T αdim (fun k ↦ xDim k s))
          (projectedWeightedAvg (feasibleSet Y g) T αdim (fun k ↦ xDim k s)) ∂P := by
    have hbase := popov_expectation_normal_avg (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
      hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam hF_meas hFhat_meas hL hM hmono hgrowth
      hxRef hh₀ hT αdim Nseq hN_pos (fun k _ ↦ hα_pos k) hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas
      hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar
    have hsum_ge := sum_invSqrt_ge hαbar hT
    have hsum_sq := sum_invSqrt_sq_le αbar T
    have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
    have hden_pos : 0 < αbar * Real.sqrt T / Real.sqrt 2 := by positivity
    have h1 : D / ∑ k ∈ Finset.Icc 1 T, αdim k ≤ D / (αbar * Real.sqrt T / Real.sqrt 2) :=
      div_le_div_of_nonneg_left hD hden_pos hsum_ge
    have h2 : K * (∑ k ∈ Finset.Icc 1 T, (αdim k) ^ 2) / (2 * ∑ k ∈ Finset.Icc 1 T, αdim k) ≤
        K * (αbar ^ 2 * Real.log ((T : ℝ) + 1)) / (2 * (αbar * Real.sqrt T / Real.sqrt 2)) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsum_sq hK_nn)
        (by positivity) (by linarith)
    have hα_ne : αbar ≠ 0 := hαbar.ne'
    have hsqrtT_ne : Real.sqrt T ≠ 0 := hsqrtT_pos.ne'
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hid : D / (αbar * Real.sqrt T / Real.sqrt 2) +
          K * (αbar ^ 2 * Real.log ((T : ℝ) + 1)) / (2 * (αbar * Real.sqrt T / Real.sqrt 2)) =
        (Real.sqrt 2 * D / αbar + (αbar / Real.sqrt 2) * K * Real.log ((T : ℝ) + 1)) /
          Real.sqrt T := by
      field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]
      rw [Real.sq_sqrt (by norm_num)]
    dsimp only [K, q, xDim, αdim] at hbase h1 h2 hid ⊢
    linarith
  have hpart2 : ∫ s, modDualGap (feasibleSet Y g) F
        ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s) ∂P ≤
      (D / αbar + αbar * K) / Real.sqrt T +
        ∫ s, infeasTerm (feasibleSet Y g) F
          ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s)
          (projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun k ↦ xConst k s)) ∂P :=
    by
      have hc_pos' : 0 < αbar / Real.sqrt T := div_pos hαbar hsqrtT_pos
      have hbase := popov_expectation_normal_avg (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
        hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam hF_meas hFhat_meas hL hM hmono hgrowth
        hxRef hh₀ hT αconst Nseq hN_pos (fun _ _ ↦ hc_pos') hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas
        hω_meas hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar
      have hcongr_w : ∀ s, weightedAvg T αconst (fun k ↦ xConst k s) =
          (T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s := fun s ↦
        weightedAvg_const hT hc_pos'.ne' _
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
      have hα_ne : αbar ≠ 0 := hαbar.ne'
      have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
      have hsqrtT_ne : Real.sqrt T ≠ 0 := hsqrtT_pos.ne'
      have heq1 : D / ((T : ℝ) * (αbar / Real.sqrt T)) = (D / αbar) / Real.sqrt T := by
        field_simp [hα_ne, hT_ne, hsqrtT_ne]
        rw [Real.sq_sqrt hT_pos.le]
      have heq2 : K * ((T : ℝ) * (αbar / Real.sqrt T) ^ 2) /
            (2 * ((T : ℝ) * (αbar / Real.sqrt T))) = (αbar * K) / (2 * Real.sqrt T) := by
        field_simp [hα_ne, hT_ne, hsqrtT_ne]
      have hle2 : (αbar * K) / (2 * Real.sqrt T) ≤ (αbar * K) / Real.sqrt T :=
        div_le_div_of_nonneg_left (mul_nonneg hαbar.le hK_nn) hsqrtT_pos (by linarith)
      have hrhs_eq : (D / αbar) / Real.sqrt T + (αbar * K) / Real.sqrt T =
          (D / αbar + αbar * K) / Real.sqrt T := (add_div _ _ _).symm
      dsimp only [q, xConst] at hbase ⊢
      have hsum_eq' : ∑ k ∈ Finset.Icc 1 T, αconst k = (T : ℝ) * (αbar / Real.sqrt T) := hsum_eq
      have hsum_sq' : ∑ k ∈ Finset.Icc 1 T, (αconst k) ^ 2 =
          (T : ℝ) * (αbar / Real.sqrt T) ^ 2 := hsum_sq
      change ∫ s, modDualGap (feasibleSet Y g) F
          (weightedAvg T αconst (fun k ↦ xConst k s)) ∂P ≤
        D / ∑ k ∈ Finset.Icc 1 T, αconst k +
          (K * ∑ k ∈ Finset.Icc 1 T, (αconst k) ^ 2) / (2 * ∑ k ∈ Finset.Icc 1 T, αconst k) +
          ∫ s, infeasTerm (feasibleSet Y g) F
            (weightedAvg T αconst (fun k ↦ xConst k s))
            (projectedWeightedAvg (feasibleSet Y g) T αconst (fun k ↦ xConst k s)) ∂P at hbase
      rw [hsum_eq', hsum_sq', heq1, heq2] at hbase
      simp_rw [hcongr_w, hcongr_p] at hbase
      dsimp only [K, q] at hbase hle2 hrhs_eq ⊢
      linarith
  refine ⟨hpart1, hpart2, fun hT2 ↦ ?_⟩
  have hbase_inv := popov_expectation_inv_avg (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd ⟨xStar, hxStar⟩ hdiam hF_meas hFhat_meas hL hM hmono hgrowth
    hxRef hh₀ hT αdim Nseq hN_pos hα_ant (fun k _ ↦ hα_pos k) hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas
    hω_meas hξ_indep hω_indep hc_pos hq_lt hc_reg hFhat_int hunbiased hvarInt hvar
  have hinvT : (αdim T)⁻¹ = Real.sqrt ((T : ℝ) + 1) / αbar := by
    dsimp [αdim]; exact inv_div _ _
  dsimp only [K, q, xDim, γ_inv, αdim] at hbase_inv ⊢
  rw [hinvT] at hbase_inv
  exact popov_inv_rhs_le hαbar hD hK_nn hT2 hbase_inv

private lemma popov_infeas_transfer {Y : Set H}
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
    (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ_meas : ∀ j ≤ T, Measurable (ξ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (popovFiltV m₀ ξ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
        ∑ t ∈ Finset.Icc 1 T, γ t := by
  intro B q xIt
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  let v : ℕ → Ω → H := fun t s ↦ popovV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
  have hmFilt : ∀ t ∈ Finset.Icc 1 T, popovFiltV m₀ ξ ω Nseq (t - 1) ≤ mΩ :=
    popovFiltV_le_pred hm₀ hT hξ_meas hω_meas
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
  have hF_bd : ∀ x ∈ feasibleSet Y g, ‖F x‖ ≤ B := fun x hx ↦
    norm_le_boundedOpConst hL hxRef hdiam hgrowth (feasibleSet_subset_base Y g hx)
  have hres := integral_infeasTerm_feasIter_le (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_bd hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω Nseq
    hω_meas hω_indep hc_pos hq_lt hc_reg
  have hx_eq_Icc : ∀ s, ∀ t ∈ Finset.Icc 1 T,
      xIt t s = feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t) :=
    fun s t ht ↦ by
      have ht1 : t = (t - 1) + 1 := by have := (Finset.mem_Icc.mp ht).1; omega
      dsimp [xIt, v]; conv_lhs => rw [ht1, popovX_succ, ← ht1]
  have hcongr_w : ∀ s, weightedAvg T γ (fun t ↦ xIt t s) =
      weightedAvg T γ
        (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [weightedAvg_def, weightedAvg_def]; congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq_Icc s t ht]
  have hcongr_p : ∀ s, projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s) =
      projectedWeightedAvg (feasibleSet Y g) T γ
        (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [projectedWeightedAvg_def, projectedWeightedAvg_def, weightedAvg_def, weightedAvg_def]
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq_Icc s t ht]
  simpa only [hcongr_w, hcongr_p] using hres

private lemma kor_infeas_transfer {Y : Set H}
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
      B * Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * (Real.sqrt (1 - q)) ^ (Nseq t)) /
        ∑ t ∈ Finset.Icc 1 T, γ t := by
  intro B q xIt
  have hYne : Y.Nonempty := hSne.mono (feasibleSet_subset_base Y g)
  let v : ℕ → Ω → H := fun t s ↦ korpelevichV Y g subgradSel d₀ β Fhat αseq Nseq
    (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
  have hmFilt : ∀ t ∈ Finset.Icc 1 T, korFiltV m₀ ξ₁ ξ₂ ω Nseq (t - 1) ≤ mΩ :=
    korFiltV_le_pred' hm₀ hT hξ₁_meas hξ₂_meas hω_meas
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
  have hres := integral_infeasTerm_feasIter_le (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hF_bd hγ_nonneg hγ_sum hmFilt hv_meas hv_mem ω Nseq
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
      rw [weightedAvg_def, weightedAvg_def]; congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq_Icc s t ht]
  have hcongr_p : ∀ s, projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s) =
      projectedWeightedAvg (feasibleSet Y g) T γ
        (fun t ↦ feasIter Y g subgradSel d₀ β (v t s) (fun i ↦ ω t i s) (Nseq t)) :=
    fun s ↦ by
      rw [projectedWeightedAvg_def, projectedWeightedAvg_def, weightedAvg_def, weightedAvg_def]
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by rw [hx_eq_Icc s t ht]
  simpa only [hcongr_w, hcongr_p] using hres

private lemma ratio_bound_of_weighted_sum {B D lhs : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hBD : 0 ≤ B * Real.sqrt D) {γ a : ℕ → ℝ} (ha_nn : ∀ t, 0 ≤ a t)
    (hγ_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t)
    (hbase : lhs ≤ B * Real.sqrt D * (∑ t ∈ Finset.Icc 1 T, γ t * a t) /
      ∑ t ∈ Finset.Icc 1 T, γ t) :
    (lhs ≤ B * Real.sqrt D * (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) a) ∧
    (lhs ≤ B * Real.sqrt D *
      (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
        ∑ t ∈ Finset.Icc 1 T, a t)) := by
  constructor
  · let mSup := (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) a
    have hsum : ∑ t ∈ Finset.Icc 1 T, γ t * a t ≤ (∑ t ∈ Finset.Icc 1 T, γ t) * mSup := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t ht ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup' a ht) (hγ_nn t ht)
    have hdiv : (∑ t ∈ Finset.Icc 1 T, γ t * a t) / ∑ t ∈ Finset.Icc 1 T, γ t ≤ mSup :=
      (div_le_iff₀ hγ_sum).mpr (hsum.trans_eq (mul_comm _ _))
    exact (hbase.trans_eq (mul_div_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hdiv hBD)
  · let γmax := (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ
    have hsum : ∑ t ∈ Finset.Icc 1 T, γ t * a t ≤ γmax * ∑ t ∈ Finset.Icc 1 T, a t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' γ ht) (ha_nn t)
    have hdiv : (∑ t ∈ Finset.Icc 1 T, γ t * a t) / ∑ t ∈ Finset.Icc 1 T, γ t ≤
        (γmax / ∑ t ∈ Finset.Icc 1 T, γ t) * ∑ t ∈ Finset.Icc 1 T, a t := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsum hγ_sum.le
    exact (hbase.trans_eq (mul_div_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hdiv hBD)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] mα in
private lemma boundedOpConst_mul_sqrt_nonneg {Y : Set H} {g : α → H → ℝ} {F : H → H}
    {L M D : ℝ} (hSne : (feasibleSet Y g).Nonempty) (hL : 0 ≤ L)
    (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M) (xref : H) :
    0 ≤ boundedOpConst F L M D xref * Real.sqrt D := by
  obtain ⟨xStar, hxStar⟩ := hSne
  have hM : 0 ≤ M := by
    simpa using hgrowth xStar (feasibleSet_subset_base Y g hxStar)
      xStar (feasibleSet_subset_base Y g hxStar)
  exact mul_nonneg (boundedOpConst_nonneg F hL hM D xref) (Real.sqrt_nonneg D)

/-- General weighted infeasibility bound for Algorithm 3 (`popovX`, `main.tex` line 1371):
for any nonnegative weights `γ` (`∑ γ > 0`) and sample schedule `Nseq`,
`𝔼[V(xHat_T)] ≤ B * √D * max_{1 ≤ t ≤ T} (√(1 - q)) ^ (N_t)`. -/
theorem popov_infeas_general {Y : Set H}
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
    (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ_meas : ∀ j ≤ T, Measurable (ξ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t),
      Indep (mα.comap (ω t i)) (feasFilt (popovFiltV m₀ ξ ω Nseq (t - 1)) (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nseq t), ∀ x ∈ Y,
      Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let xIt : ℕ → Ω → H := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
      (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
    ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
        (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
      B * Real.sqrt D *
        (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
          (fun t ↦ (Real.sqrt (1 - q)) ^ Nseq t) := by
  intro B q xIt
  have hBD : 0 ≤ B * Real.sqrt D := boundedOpConst_mul_sqrt_nonneg hSne hL hgrowth xref
  have hbase := popov_infeas_transfer (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas
    hgcont hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas hL hgrowth hxRef hT αseq γ Nseq
    hγ_nonneg hγ_sum hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas hω_indep hc_pos hq_lt hc_reg
  exact (ratio_bound_of_weighted_sum hT hBD (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)
    hγ_nonneg hγ_sum hbase).1

private lemma popov_normal_weight_ratio_le {αbar : ℝ} (hα : 0 < αbar) {T : ℕ} (hT : 1 ≤ T) :
    ((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
        (fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1))) /
        (∑ k ∈ Finset.Icc 1 T, αbar / Real.sqrt ((k : ℝ) + 1)) ≤
      1 / Real.sqrt T := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsup : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT)
      (fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)) = αbar / Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hk).1
      exact div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.mpr (by norm_num))
        (Real.sqrt_le_sqrt hk1)
    · have h1mem : (1 : ℕ) ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
      let f : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
      have hle := Finset.le_sup' f h1mem
      dsimp [f] at hle
      rwa [show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num] at hle
  have hden_pos : 0 < αbar * Real.sqrt T / Real.sqrt 2 := by positivity
  have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ αbar / Real.sqrt 2) hden_pos
    (sum_invSqrt_ge hα hT)
  have hα_ne : αbar ≠ 0 := hα.ne'
  have hsqrtT_ne : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (αbar / Real.sqrt 2) / (αbar * Real.sqrt T / Real.sqrt 2) = 1 / Real.sqrt T := by
    field_simp [hα_ne, hsqrtT_ne, hsqrt2_ne]
  rw [hsup]
  rwa [heq] at hdiv

private lemma invSqrt_inv_weight_ratio_le {αbar : ℝ} (hα : 0 < αbar) {T : ℕ} (hT : 2 ≤ T) :
    let γ : ℕ → ℝ := fun k ↦ (αbar / Real.sqrt ((k : ℝ) + 1))⁻¹
    ((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr (by omega)) γ) / (∑ k ∈ Finset.Icc 1 T, γ k) ≤
      Real.sqrt 3 / (Real.sqrt 2 * (Real.sqrt (3 / 2) - 2 / 3) * T) := by
  intro γ
  have hT1 : 1 ≤ T := by omega
  have hsup : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT1) γ =
      Real.sqrt ((T : ℝ) + 1) / αbar := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k hk ↦ ?_
      dsimp [γ]; rw [inv_div]
      exact div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hk).2)) hα.le
    · have hle := Finset.le_sup' γ (Finset.mem_Icc.mpr ⟨hT1, le_rfl⟩)
      dsimp [γ] at hle; rwa [inv_div] at hle
  rw [hsup]
  exact invSqrt_max_div_sum_inv_le hα hT

/-- Polynomial sample-size infeasibility bounds (`main.tex` lines 1371–1378) for Algorithm 3
with `N_k = ⌈k ^ (1 / r)⌉` (`1 ≤ r`), matching all three cases of `thm_Popov`. -/
theorem popov_infeas_root_growth {Y : Set H}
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
    (hL : 0 ≤ L) (hr : 1 ≤ r) (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y) {T : ℕ} (hT : 1 ≤ T)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ_meas : ∀ j ≤ T, Measurable (ξ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T, ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))),
      Indep (mα.comap (ω t i))
        (feasFilt (popovFiltV m₀ ξ ω (fun t ↦ Nat.ceil ((t : ℝ) ^ (1 / r))) (t - 1))
          (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil ((t : ℝ) ^ (1 / r))), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil ((t : ℝ) ^ (1 / r))
    let αdim : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let αconst : ℕ → ℝ := fun _ ↦ αbar / Real.sqrt T
    let γ_inv : ℕ → ℝ := fun k ↦ (αdim k)⁻¹
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let G_r : ℝ := 2 ^ r * Real.Gamma (r + 1) / (Real.log (1 / (1 - q))) ^ r
    let xDim : ℕ → Ω → H := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αdim Nseq
      (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
    let xConst : ℕ → Ω → H := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αconst Nseq
      (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
    (∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αdim (fun t ↦ xDim t s))
        (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P ≤
      (B * Real.sqrt D / Real.sqrt T) * G_r) ∧
    (∫ s, infeasTerm (feasibleSet Y g) F ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s)
        (projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun t ↦ xConst t s)) ∂P ≤
      (B * Real.sqrt D / T) * G_r) ∧
    (2 ≤ T →
      ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ_inv (fun t ↦ xDim t s))
          (projectedWeightedAvg (feasibleSet Y g) T γ_inv (fun t ↦ xDim t s)) ∂P ≤
        (Real.sqrt 3 * B * Real.sqrt D /
          (Real.sqrt 2 * (Real.sqrt (3 / 2) - 2 / 3) * T)) * G_r) := by
  intro Nseq αdim αconst γ_inv B q G_r xDim xConst
  have hBD : 0 ≤ B * Real.sqrt D := boundedOpConst_mul_sqrt_nonneg hSne hL hgrowth xref
  have hq₀ : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hlog_pos : 0 < Real.log (1 / (1 - q)) :=
    Real.log_pos (one_lt_one_div h1q_pos (sub_lt_self 1 hq₀))
  have hGr_nn : 0 ≤ G_r := by dsimp [G_r]; positivity
  have hsum_gam := sum_sqrt_one_sub_pow_ceil_rpow_le hq₀ hq_lt hr T
  have hbase : ∀ (αseq γ : ℕ → ℝ),
      (∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t) → (0 < ∑ t ∈ Finset.Icc 1 T, γ t) →
      let xIt := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
      ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
        B * Real.sqrt D *
          (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
            G_r) := fun αseq γ hγ_nn hγ_sum ↦ by
    intro xIt
    have ht := popov_infeas_transfer (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont
      hgconv hsel hMg_pos hbd hSne hdiam hFhat_meas hL hgrowth hxRef hT αseq γ Nseq
      hγ_nn hγ_sum hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas hω_indep hc_pos hq_lt hc_reg
    have hr1 := (ratio_bound_of_weighted_sum hT hBD
      (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _) hγ_nn hγ_sum ht).2
    have hγmax_nn : 0 ≤ (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ :=
      (hγ_nn 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).trans
        (Finset.le_sup' γ (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))
    exact hr1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_gam (div_nonneg hγmax_nn hγ_sum.le)) hBD)
  have hα_pos : ∀ k, 0 < αdim k := fun k ↦ div_pos hαbar (Real.sqrt_pos.mpr (by positivity))
  have hpart1 : ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T αdim (fun t ↦ xDim t s))
        (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P ≤
      (B * Real.sqrt D / Real.sqrt T) * G_r := by
    have hb1 := hbase αdim αdim (fun k _ ↦ (hα_pos k).le)
      (Finset.sum_pos (fun k _ ↦ hα_pos k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩)
    exact hb1.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (popov_normal_weight_ratio_le hαbar hT) hGr_nn) hBD).trans_eq
        (by ring))
  have hpart2 : ∫ s, infeasTerm (feasibleSet Y g) F
        ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s)
        (projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun t ↦ xConst t s)) ∂P ≤
      (B * Real.sqrt D / T) * G_r := by
    have hb2 := hbase αconst (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (by
      rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_one]
      exact Nat.cast_pos.mpr hT)
    have hcw : ∀ s, weightedAvg T (fun _ ↦ (1 : ℝ)) (fun t ↦ xConst t s) =
        (T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s := fun s ↦
      weightedAvg_const hT one_ne_zero _
    change ∫ s, infeasTerm (feasibleSet Y g) F
        (weightedAvg T (fun _ ↦ (1 : ℝ)) (fun t ↦ xConst t s))
        (projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun t ↦ xConst t s)) ∂P ≤ _
      at hb2
    simp_rw [hcw] at hb2
    rw [const_max_div_sum_eq zero_lt_one hT] at hb2
    exact hb2.trans_eq (by ring)
  refine ⟨hpart1, hpart2, fun hT2 ↦ ?_⟩
  have hγ_pos : ∀ k, 0 < γ_inv k := fun k ↦ inv_pos.mpr (hα_pos k)
  have hb3 := hbase αdim γ_inv (fun k _ ↦ (hγ_pos k).le)
    (Finset.sum_pos (fun k _ ↦ hγ_pos k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩)
  exact hb3.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (invSqrt_inv_weight_ratio_le hαbar hT2) hGr_nn) hBD).trans_eq
      (by ring))

private lemma add_one_rpow_div_self_le {T : ℕ} (hT : 1 ≤ T) {a : ℝ} (ha : a < 1) :
    ((T : ℝ) + 1) ^ (1 - a) / (T : ℝ) ≤ 2 ^ (1 - a) * (T : ℝ) ^ (-a) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1a : 0 ≤ 1 - a := by linarith
  have hle2 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hrpow : ((T : ℝ) + 1) ^ (1 - a) ≤ 2 ^ (1 - a) * (T : ℝ) ^ (1 - a) :=
    (Real.rpow_le_rpow (by positivity) hle2 h1a).trans_eq
      (Real.mul_rpow (by norm_num) hT_pos.le)
  have hsub : (T : ℝ) ^ (1 - a) / (T : ℝ) = (T : ℝ) ^ (-a) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (T : ℝ), ← Real.rpow_add hT_pos]
    congr 1; ring
  calc ((T : ℝ) + 1) ^ (1 - a) / (T : ℝ)
      ≤ (2 ^ (1 - a) * (T : ℝ) ^ (1 - a)) / (T : ℝ) :=
        div_le_div_of_nonneg_right hrpow hT_pos.le
    _ = 2 ^ (1 - a) * (T : ℝ) ^ (-a) := by rw [mul_div_assoc, hsub]

private lemma add_one_rpow_div_sqrt_le {T : ℕ} (hT : 1 ≤ T) {a : ℝ} (ha : a < 1) :
    ((T : ℝ) + 1) ^ (1 - a) / Real.sqrt T ≤ 2 ^ (1 - a) * (T : ℝ) ^ (1 / 2 - a) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1a : 0 ≤ 1 - a := by linarith
  have hle2 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by
    have h1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hrpow : ((T : ℝ) + 1) ^ (1 - a) ≤ 2 ^ (1 - a) * (T : ℝ) ^ (1 - a) :=
    (Real.rpow_le_rpow (by positivity) hle2 h1a).trans_eq
      (Real.mul_rpow (by norm_num) hT_pos.le)
  have hsub : (T : ℝ) ^ (1 - a) / Real.sqrt T = (T : ℝ) ^ (1 / 2 - a) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hT_pos]
    congr 1; ring
  calc ((T : ℝ) + 1) ^ (1 - a) / Real.sqrt T
      ≤ (2 ^ (1 - a) * (T : ℝ) ^ (1 - a)) / Real.sqrt T :=
        div_le_div_of_nonneg_right hrpow (Real.sqrt_nonneg T)
    _ = 2 ^ (1 - a) * (T : ℝ) ^ (1 / 2 - a) := by rw [mul_div_assoc, hsub]

private lemma log_branches_of_ratio_div_T {BD q m C lhs ratio : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hBD : 0 ≤ BD) (hC : 0 ≤ C) (hq₀ : 0 < q) (hq₁ : q < 1) (hm : 1 < m)
    (hdiv : ratio ≤ C / (T : ℝ))
    (hbase : lhs ≤ BD * (ratio *
      ∑ k ∈ Finset.Icc 1 T,
        (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)))) :
    let a := Real.log (1 / (1 - q)) / (2 * Real.log m)
    (1 - m ^ (-2 : ℝ) < q → lhs ≤ BD * (C / T * (1 / (a - 1)))) ∧
    (q < 1 - m ^ (-2 : ℝ) → lhs ≤ BD * C * (2 ^ (1 - a) / (1 - a)) * (T : ℝ) ^ (-a)) ∧
    (q = 1 - m ^ (-2 : ℝ) → lhs ≤ BD * (C * Real.log ((T : ℝ) + 1) / T)) := by
  intro a
  obtain ⟨_, hGt, hLt, hEq⟩ := sum_sqrt_one_sub_pow_ceil_log_le hq₀ hq₁ hm T
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_, fun hq ↦ ?_⟩
  · have ha1 : 0 < a - 1 := sub_pos.mpr ((one_lt_logScheduleParam_iff hq₁ hm).mpr hq)
    have hsum := (hGt hq).1.trans (hGt hq).2
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hdiv hsum (by positivity) (by positivity)) hBD)
  · have ha : a < 1 := (logScheduleParam_lt_one_iff hq₁ hm).mpr hq
    have h1a : 0 < 1 - a := sub_pos.mpr ha
    have hsum := (hLt hq).1.trans (hLt hq).2
    have hstep1 : lhs ≤ BD * (C / T * (((T : ℝ) + 1) ^ (1 - a) / (1 - a))) :=
      hbase.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hdiv hsum (by positivity) (by positivity)) hBD)
    have hdivT := add_one_rpow_div_self_le hT ha
    have heq1 : BD * (C / (T : ℝ) * (((T : ℝ) + 1) ^ (1 - a) / (1 - a))) =
        BD * C / (1 - a) * (((T : ℝ) + 1) ^ (1 - a) / T) := by ring
    have heq2 : BD * C / (1 - a) * (2 ^ (1 - a) * (T : ℝ) ^ (-a)) =
        BD * C * (2 ^ (1 - a) / (1 - a)) * (T : ℝ) ^ (-a) := by ring
    exact hstep1.trans (heq1 ▸ heq2 ▸ mul_le_mul_of_nonneg_left hdivT (by positivity))
  · have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
    have hstep := hbase.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hdiv (hEq hq) (by positivity) (by positivity)) hBD)
    exact hstep.trans_eq (by ring)

private lemma log_branches_of_ratio_div_sqrt {BD q m lhs ratio : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hBD : 0 ≤ BD) (hq₀ : 0 < q) (hq₁ : q < 1) (hm : 1 < m)
    (hdiv : ratio ≤ 1 / Real.sqrt T)
    (hbase : lhs ≤ BD * (ratio *
      ∑ k ∈ Finset.Icc 1 T,
        (Real.sqrt (1 - q)) ^ (Nat.ceil (Real.log ((k : ℝ) + 1) / Real.log m)))) :
    let a := Real.log (1 / (1 - q)) / (2 * Real.log m)
    (1 - m ^ (-2 : ℝ) < q → lhs ≤ BD * (1 / Real.sqrt T * (1 / (a - 1)))) ∧
    (q < 1 - m ^ (-2 : ℝ) → lhs ≤ BD * (2 ^ (1 - a) / (1 - a)) * (T : ℝ) ^ (1 / 2 - a)) ∧
    (q = 1 - m ^ (-2 : ℝ) → lhs ≤ BD * (Real.log ((T : ℝ) + 1) / Real.sqrt T)) := by
  intro a
  obtain ⟨_, hGt, hLt, hEq⟩ := sum_sqrt_one_sub_pow_ceil_log_le hq₀ hq₁ hm T
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_, fun hq ↦ ?_⟩
  · have ha1 : 0 < a - 1 := sub_pos.mpr ((one_lt_logScheduleParam_iff hq₁ hm).mpr hq)
    have hsum := (hGt hq).1.trans (hGt hq).2
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hdiv hsum (by positivity) (by positivity)) hBD)
  · have ha : a < 1 := (logScheduleParam_lt_one_iff hq₁ hm).mpr hq
    have h1a : 0 < 1 - a := sub_pos.mpr ha
    have hsum := (hLt hq).1.trans (hLt hq).2
    have hstep1 : lhs ≤ BD * (1 / Real.sqrt T * (((T : ℝ) + 1) ^ (1 - a) / (1 - a))) :=
      hbase.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hdiv hsum (by positivity) (by positivity)) hBD)
    have hdivS := add_one_rpow_div_sqrt_le hT ha
    have heq1 : BD * (1 / Real.sqrt T * (((T : ℝ) + 1) ^ (1 - a) / (1 - a))) =
        BD / (1 - a) * (((T : ℝ) + 1) ^ (1 - a) / Real.sqrt T) := by ring
    have heq2 : BD / (1 - a) * (2 ^ (1 - a) * (T : ℝ) ^ (1 / 2 - a)) =
        BD * (2 ^ (1 - a) / (1 - a)) * (T : ℝ) ^ (1 / 2 - a) := by ring
    exact hstep1.trans (heq1 ▸ heq2 ▸ mul_le_mul_of_nonneg_left hdivS (by positivity))
  · have hlog_nn : 0 ≤ Real.log ((T : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T])
    have hstep := hbase.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hdiv (hEq hq) (by positivity) (by positivity)) hBD)
    exact hstep.trans_eq (by ring)

/-- Logarithmic sample-size schedule infeasibility bounds (Section 6 remark, `main.tex` lines
1255–1267) for Algorithm 3 with `N_k = ⌈log_m (k + 1)⌉` (`1 < m`) and
`a = log(1 / (1 - q)) / (2 * log m)`:
- (1) constant step size `α_k = αbar / √T` and `1/T ∑ x_k`: `O(1/T)` for `a > 1`,
  `O(T^(-a))` for `a < 1`, `O(log(T+1)/T)` for `a = 1`;
- (2) diminishing `α_k = αbar / √(k + 1)` with inverse weights `γ_k = α_k⁻¹` (`2 ≤ T`):
  `O(1/T)` for `a > 1`, `O(T^(-a))` for `a < 1`, `O(log(T+1)/T)` for `a = 1`;
- (3) diminishing `α_k = αbar / √(k + 1)` with `γ_k = α_k`: `O(1/√T)` for `a > 1`,
  `O(T^(1/2 - a))` for `a < 1`, `O(log(T+1)/√T)` for `a = 1`. -/
theorem popov_log_schedule_infeas {Y : Set H}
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
    {F : H → H} {Fhat : H → Ξ → H} {L M m : ℝ} (hFhat_meas : Measurable (Function.uncurry Fhat))
    (hL : 0 ≤ L) (hm : 1 < m) (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y) {T : ℕ} (hT : 1 ≤ T)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ_meas : ∀ j ≤ T, Measurable (ξ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)),
        Indep (mα.comap (ω t i))
          (feasFilt (popovFiltV m₀ ξ ω
            (fun t ↦ Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)) (t - 1))
            (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)
    let αdim : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let αconst : ℕ → ℝ := fun _ ↦ αbar / Real.sqrt T
    let γ_inv : ℕ → ℝ := fun k ↦ (αdim k)⁻¹
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let a : ℝ := Real.log (1 / (1 - q)) / (2 * Real.log m)
    let xDim : ℕ → Ω → H := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αdim Nseq
      (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
    let xConst : ℕ → Ω → H := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αconst Nseq
      (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
    let lhsConst : ℝ := ∫ s, infeasTerm (feasibleSet Y g) F
      ((T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s)
      (projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun t ↦ xConst t s)) ∂P
    let lhsInv : ℝ := ∫ s, infeasTerm (feasibleSet Y g) F
      (weightedAvg T γ_inv (fun t ↦ xDim t s))
      (projectedWeightedAvg (feasibleSet Y g) T γ_inv (fun t ↦ xDim t s)) ∂P
    let lhsDim : ℝ := ∫ s, infeasTerm (feasibleSet Y g) F
      (weightedAvg T αdim (fun t ↦ xDim t s))
      (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P
    let cInv : ℝ := Real.sqrt 3 / (Real.sqrt 2 * (Real.sqrt (3 / 2) - 2 / 3))
    ((1 - m ^ (-2 : ℝ) < q → lhsConst ≤ B * Real.sqrt D * (1 / (T : ℝ) * (1 / (a - 1)))) ∧
     (q < 1 - m ^ (-2 : ℝ) →
        lhsConst ≤ B * Real.sqrt D * (2 ^ (1 - a) / (1 - a)) * (T : ℝ) ^ (-a)) ∧
     (q = 1 - m ^ (-2 : ℝ) → lhsConst ≤ B * Real.sqrt D * (Real.log ((T : ℝ) + 1) / T))) ∧
    (2 ≤ T →
      (1 - m ^ (-2 : ℝ) < q → lhsInv ≤ B * Real.sqrt D * (cInv / T * (1 / (a - 1)))) ∧
      (q < 1 - m ^ (-2 : ℝ) →
        lhsInv ≤ B * Real.sqrt D * cInv * (2 ^ (1 - a) / (1 - a)) * (T : ℝ) ^ (-a)) ∧
      (q = 1 - m ^ (-2 : ℝ) →
        lhsInv ≤ B * Real.sqrt D * (cInv * Real.log ((T : ℝ) + 1) / T))) ∧
    ((1 - m ^ (-2 : ℝ) < q → lhsDim ≤ B * Real.sqrt D * (1 / Real.sqrt T * (1 / (a - 1)))) ∧
     (q < 1 - m ^ (-2 : ℝ) →
        lhsDim ≤ B * Real.sqrt D * (2 ^ (1 - a) / (1 - a)) * (T : ℝ) ^ (1 / 2 - a)) ∧
     (q = 1 - m ^ (-2 : ℝ) →
        lhsDim ≤ B * Real.sqrt D * (Real.log ((T : ℝ) + 1) / Real.sqrt T))) := by
  intro Nseq αdim αconst γ_inv B q a xDim xConst lhsConst lhsInv lhsDim cInv
  have hBD : 0 ≤ B * Real.sqrt D := boundedOpConst_mul_sqrt_nonneg hSne hL hgrowth xref
  have hq₀ : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have hr_base : ∀ (αseq γ : ℕ → ℝ) (hγ_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t)
      (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t),
      let xIt := fun t s ↦ popovX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ j s) (fun u i ↦ ω u i s) (x₀ s) t
      ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
        B * Real.sqrt D *
          (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
            ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ (Nseq t)) :=
    fun αseq γ hγ_nn hγ_sum ↦ (ratio_bound_of_weighted_sum hT hBD
      (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _) hγ_nn hγ_sum
      (popov_infeas_transfer (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
        hMg_pos hbd hSne hdiam hFhat_meas hL hgrowth hxRef hT αseq γ Nseq hγ_nn hγ_sum
        hm₀ hx₀_meas hx₀_mem ξ ω hξ_meas hω_meas hω_indep hc_pos hq_lt hc_reg)).2
  have hC_sum : 0 < ∑ _k ∈ Finset.Icc 1 T, (1 : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr hT
  have hbC := hr_base αconst (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hC_sum
  have hcwC : ∀ s, weightedAvg T (fun _ ↦ (1 : ℝ)) (fun t ↦ xConst t s) =
      (T : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 T, xConst k s := fun s ↦
    weightedAvg_const hT one_ne_zero _
  change ∫ s, infeasTerm (feasibleSet Y g) F
      (weightedAvg T (fun _ ↦ (1 : ℝ)) (fun t ↦ xConst t s))
      (projectedWeightedAvg (feasibleSet Y g) T (fun _ ↦ (1 : ℝ)) (fun t ↦ xConst t s)) ∂P ≤ _
    at hbC
  simp_rw [hcwC] at hbC
  have hlogC := log_branches_of_ratio_div_T hT hBD zero_le_one hq₀ hq_lt hm
    (const_max_div_sum_eq zero_lt_one hT).le hbC
  have hα_pos : ∀ k, 0 < αdim k := fun k ↦ div_pos hαbar (Real.sqrt_pos.mpr (by positivity))
  have hbD := hr_base αdim αdim (fun k _ ↦ (hα_pos k).le)
    (Finset.sum_pos (fun k _ ↦ hα_pos k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩)
  have hlogD := log_branches_of_ratio_div_sqrt hT hBD hq₀ hq_lt hm
    (popov_normal_weight_ratio_le hαbar hT) hbD
  have hcInv_nn : 0 ≤ cInv := by
    have hlt : (2 / 3 : ℝ) < Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [cInv]; positivity
  refine ⟨?_, fun hT2 ↦ ?_, hlogD⟩
  · dsimp only [lhsConst, a]
    simpa only [mul_one, one_mul] using hlogC
  · have hγ_pos : ∀ k, 0 < γ_inv k := fun k ↦ inv_pos.mpr (hα_pos k)
    have hbI := hr_base αdim γ_inv (fun k _ ↦ (hγ_pos k).le)
      (Finset.sum_pos (fun k _ ↦ hγ_pos k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩)
    have hrat : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ_inv /
          (∑ t ∈ Finset.Icc 1 T, γ_inv t) ≤ cInv / T :=
      (invSqrt_inv_weight_ratio_le hαbar hT2).trans_eq (by dsimp [cInv]; field_simp)
    exact log_branches_of_ratio_div_T hT hBD hcInv_nn hq₀ hq_lt hm hrat hbI

/-- Logarithmic sample-size schedule infeasibility bounds (Section 6 remark, `main.tex` line 1392:
*"Similar rates also hold for the modified Korpelevich method"*) for Algorithm 1 with
`N_k = ⌈log_m (k + 1)⌉` (`1 < m`) and `a = log(1/(1-q)) / (2 log m)`:
- (1) inverse-averaged step size `γ_k = (cappedStep αbar c_step k)⁻¹` (`2 ≤ T`): `O(1/T)` for
  `a > 1`, `O(T^(-a))` for `a < 1`, `O(log(T+1)/T)` for `a = 1`;
- (2) uncapped diminishing step size `α_k = αbar / √(k + 1)` with `γ_k = α_k`: `O(1/√T)` for
  `a > 1`, `O(T^(1/2 - a))` for `a < 1`, `O(log(T+1)/√T)` for `a = 1`. -/
theorem korpelevich_log_schedule_infeas {Y : Set H}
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
    {F : H → H} {Fhat : H → Ξ → H} {L M m : ℝ} (hFhat_meas : Measurable (Function.uncurry Fhat))
    (hL : 0 < L) (hm : 1 < m) (hgrowth : ∀ u ∈ Y, ∀ v ∈ Y, ‖F u - F v‖ ≤ L * ‖u - v‖ + M)
    {xref : H} (hxRef : xref ∈ Y) {T : ℕ} (hT : 1 ≤ T)
    (hm₀ : m₀ ≤ mΩ) {x₀ : Ω → H} (hx₀_meas : Measurable[m₀] x₀) (hx₀_mem : ∀ s, x₀ s ∈ Y)
    (ξ₁ ξ₂ : ℕ → Ω → Ξ) (ω : ℕ → ℕ → Ω → α)
    (hξ₁_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₁ j))
    (hξ₂_meas : ∀ j ∈ Finset.Icc 1 T, Measurable (ξ₂ j))
    (hω_meas : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), Measurable (ω t i))
    (hω_indep : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)),
        Indep (mα.comap (ω t i))
          (feasFilt (korFiltV m₀ ξ₁ ξ₂ ω
            (fun t ↦ Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)) (t - 1))
            (ω t) (i - 1)) P)
    (hc_pos : 0 < c) (hq_lt : β * (2 - β) / (c * M_g ^ 2) < 1)
    (hc_reg : ∀ t ∈ Finset.Icc 1 T,
      ∀ i ∈ Finset.Icc 1 (Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)), ∀ x ∈ Y,
        Metric.infDist x (feasibleSet Y g) ^ 2 ≤ c * ∫ s, (max (g (ω t i s) x) 0) ^ 2 ∂P) :
    let Nseq : ℕ → ℕ := fun t ↦ Nat.ceil (Real.log ((t : ℝ) + 1) / Real.log m)
    let c_step : ℝ := Real.sqrt (1 - w₄) / (Real.sqrt 2 * L)
    let αcap : ℕ → ℝ := cappedStep αbar c_step
    let γ_cap_inv : ℕ → ℝ := fun k ↦ (αcap k)⁻¹
    let αdim : ℕ → ℝ := fun k ↦ αbar / Real.sqrt ((k : ℝ) + 1)
    let B : ℝ := boundedOpConst F L M D xref
    let q : ℝ := β * (2 - β) / (c * M_g ^ 2)
    let a : ℝ := Real.log (1 / (1 - q)) / (2 * Real.log m)
    let xCap : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αcap Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    let xDim : ℕ → Ω → H := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αdim Nseq
      (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
    let lhsCapInv : ℝ := ∫ s, infeasTerm (feasibleSet Y g) F
      (weightedAvg T γ_cap_inv (fun t ↦ xCap t s))
      (projectedWeightedAvg (feasibleSet Y g) T γ_cap_inv (fun t ↦ xCap t s)) ∂P
    let lhsDim : ℝ := ∫ s, infeasTerm (feasibleSet Y g) F
      (weightedAvg T αdim (fun t ↦ xDim t s))
      (projectedWeightedAvg (feasibleSet Y g) T αdim (fun t ↦ xDim t s)) ∂P
    let cCap : ℝ := Real.sqrt 2 / (Real.sqrt (3 / 2) - 2 / 3)
    (2 ≤ T →
      (1 - m ^ (-2 : ℝ) < q → lhsCapInv ≤ B * Real.sqrt D * (cCap / T * (1 / (a - 1)))) ∧
      (q < 1 - m ^ (-2 : ℝ) →
        lhsCapInv ≤ B * Real.sqrt D * cCap * (2 ^ (1 - a) / (1 - a)) * (T : ℝ) ^ (-a)) ∧
      (q = 1 - m ^ (-2 : ℝ) →
        lhsCapInv ≤ B * Real.sqrt D * (cCap * Real.log ((T : ℝ) + 1) / T))) ∧
    ((1 - m ^ (-2 : ℝ) < q → lhsDim ≤ B * Real.sqrt D * (1 / Real.sqrt T * (1 / (a - 1)))) ∧
     (q < 1 - m ^ (-2 : ℝ) →
        lhsDim ≤ B * Real.sqrt D * (2 ^ (1 - a) / (1 - a)) * (T : ℝ) ^ (1 / 2 - a)) ∧
     (q = 1 - m ^ (-2 : ℝ) →
        lhsDim ≤ B * Real.sqrt D * (Real.log ((T : ℝ) + 1) / Real.sqrt T))) := by
  intro Nseq c_step αcap γ_cap_inv αdim B q a xCap xDim lhsCapInv lhsDim cCap
  have hBD : 0 ≤ B * Real.sqrt D := boundedOpConst_mul_sqrt_nonneg hSne hL.le hgrowth xref
  have hq₀ : 0 < q :=
    div_pos (mul_pos hβ₀ (sub_pos.mpr hβ₂)) (mul_pos hc_pos (sq_pos_of_pos hMg_pos))
  have hr_base : ∀ (αseq γ : ℕ → ℝ) (hγ_nn : ∀ t ∈ Finset.Icc 1 T, 0 ≤ γ t)
      (hγ_sum : 0 < ∑ t ∈ Finset.Icc 1 T, γ t),
      let xIt := fun t s ↦ korpelevichX Y g subgradSel d₀ β Fhat αseq Nseq
        (fun j ↦ ξ₁ j s) (fun j ↦ ξ₂ j s) (fun u i ↦ ω u i s) (x₀ s) t
      ∫ s, infeasTerm (feasibleSet Y g) F (weightedAvg T γ (fun t ↦ xIt t s))
          (projectedWeightedAvg (feasibleSet Y g) T γ (fun t ↦ xIt t s)) ∂P ≤
        B * Real.sqrt D *
          (((Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ / ∑ t ∈ Finset.Icc 1 T, γ t) *
            ∑ t ∈ Finset.Icc 1 T, (Real.sqrt (1 - q)) ^ (Nseq t)) :=
    fun αseq γ hγ_nn hγ_sum ↦ (ratio_bound_of_weighted_sum hT hBD
      (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _) hγ_nn hγ_sum
      (kor_infeas_transfer (P := P) hYcl hYconv d₀ hβ₀ hβ₂ hg_meas hsel_meas hgcont hgconv hsel
        hMg_pos hbd hSne hdiam hFhat_meas hL.le hgrowth hxRef hT αseq γ Nseq hγ_nn
        hγ_sum hm₀ hx₀_meas hx₀_mem ξ₁ ξ₂ ω hξ₁_meas hξ₂_meas hω_meas hω_indep hc_pos hq_lt
        hc_reg)).2
  have hc_step_pos : 0 < c_step := div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hw₄₁)) (by positivity)
  have hαdim_pos : ∀ k, 0 < αdim k := fun k ↦ div_pos hαbar (Real.sqrt_pos.mpr (by positivity))
  have hbD := hr_base αdim αdim (fun k _ ↦ (hαdim_pos k).le)
    (Finset.sum_pos (fun k _ ↦ hαdim_pos k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩)
  have hcCap_nn : 0 ≤ cCap := by
    have hlt : (2 / 3 : ℝ) < Real.sqrt (3 / 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [cCap]; positivity
  refine ⟨fun hT2 ↦ ?_,
    log_branches_of_ratio_div_sqrt hT hBD hq₀ hq_lt hm (popov_normal_weight_ratio_le hαbar hT) hbD⟩
  have hγ_pos : ∀ k, 0 < γ_cap_inv k := fun k ↦ inv_pos.mpr (cappedStep_pos hαbar hc_step_pos k)
  have hbI := hr_base αcap γ_cap_inv (fun k _ ↦ (hγ_pos k).le)
    (Finset.sum_pos (fun k _ ↦ hγ_pos k) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩)
  have hrat : (Finset.Icc 1 T).sup' (Finset.nonempty_Icc.mpr hT) γ_cap_inv /
        (∑ t ∈ Finset.Icc 1 T, γ_cap_inv t) ≤ cCap / T := by
    change _ ≤ Real.sqrt 2 / (Real.sqrt (3 / 2) - 2 / 3) / T
    exact inv_cappedStep_max_div_sum_le_div hαbar hc_step_pos hT2
  exact log_branches_of_ratio_div_T hT hBD hcCap_nn hq₀ hq_lt hm hrat hbI

end PopovConvergenceRates

end

end Papers.arxiv_2509_12613
