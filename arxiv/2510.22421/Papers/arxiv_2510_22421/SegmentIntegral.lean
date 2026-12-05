module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2510_22421.Defs

/-!
# Line-Segment Regularity and Integral Equivalence (`arXiv:2510.22421`)

Formalizes segment-wise Lipschitz continuity, interval integrability, ray continuity, and
Appendix B Lemma B.5 (`\label{lemma:reform_integration}`, `\eqref{eq:reform_integration}`)
characterizing `α`-symmetric `(L₀, L₁)`-Lipschitz operators via path integrals.

## Main declarations

- `Papers.arxiv_2510_22421.IsAlphaSymL0L1.lipschitzOn_line`
- `Papers.arxiv_2510_22421.IsAlphaSymL0L1.continuousOn_segment`
- `Papers.arxiv_2510_22421.IsAlphaSymL0L1.intervalIntegrable_line`
- `Papers.arxiv_2510_22421.IsAlphaSymL0L1.continuous_line`
- `Papers.arxiv_2510_22421.IsAlphaSymL0L1On.lipschitzOn_line`
- `Papers.arxiv_2510_22421.IsAlphaSymL0L1On.continuousOn_segment`
- `Papers.arxiv_2510_22421.isAlphaSymL0L1_iff_integral`: `\label{lemma:reform_integration}`.

## Source correspondence

- Appendix B, `\label{lemma:reform_integration}` (`\eqref{eq:reform_integration}`):
  `isAlphaSymL0L1_iff_integral` and segment regularity helpers.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter MeasureTheory Set
open scoped InnerProductSpace

section SegmentIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Restriction of an `α`-symmetric `(L₀, L₁)`-Lipschitz operator on a convex set `S` along a
line segment `θ ↦ θ • x + (1 - θ) • y` with endpoints `x, y ∈ S` is Lipschitz on `[0, 1]`. -/
theorem IsAlphaSymL0L1On.lipschitzOn_line {α L₀ L₁ : ℝ} {S : Set E} {F : E → E}
    (h : IsAlphaSymL0L1On α L₀ L₁ S F) (hconv : Convex ℝ S) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) :
    ∃ C ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F (s • x + (1 - s) • y) - F (t • x + (1 - t) • y)‖ ≤ C * |s - t| := by
  obtain ⟨θ₀, _, hθ₀_max, _⟩ := h.2.2.2.2 x hx y hy
  set M : ℝ := ‖F (θ₀ • x + (1 - θ₀) • y)‖
  set C : ℝ := (L₀ + L₁ * M ^ α) * ‖x - y‖
  have hC : 0 ≤ C := mul_nonneg (add_nonneg h.L₀_nonneg
    (mul_nonneg h.L₁_nonneg (Real.rpow_nonneg (norm_nonneg _) _))) (norm_nonneg _)
  refine ⟨C, hC, fun s hs t ht ↦ ?_⟩
  have hpt_mem : ∀ r ∈ Icc (0 : ℝ) 1, r • x + (1 - r) • y ∈ S := fun r hr ↦ by
    simpa [add_comm] using hconv hy hx (sub_nonneg.mpr hr.2) hr.1 (by ring)
  obtain ⟨τ₀, hτ₀_mem, _, hbound⟩ := h.2.2.2.2
    (s • x + (1 - s) • y) (hpt_mem s hs) (t • x + (1 - t) • y) (hpt_mem t ht)
  set u : ℝ := τ₀ * s + (1 - τ₀) * t
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · nlinarith [hτ₀_mem.1, hτ₀_mem.2, hs.1, ht.1]
    · nlinarith [hτ₀_mem.1, hτ₀_mem.2, hs.2, ht.2]
  have hu_eq : τ₀ • (s • x + (1 - s) • y) + (1 - τ₀) • (t • x + (1 - t) • y) =
      u • x + (1 - u) • y := by
    simp only [u]
    module
  have hnorm_le_M : ‖F (u • x + (1 - u) • y)‖ ≤ M := hθ₀_max u hu_mem
  have hrpow_le : ‖F (u • x + (1 - u) • y)‖ ^ α ≤ M ^ α :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm_le_M h.alpha_pos.le
  have hsub : (s • x + (1 - s) • y) - (t • x + (1 - t) • y) = (s - t) • (x - y) := by module
  rw [hu_eq, hsub, norm_smul, Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  have hmono_coeff : L₀ + L₁ * ‖F (u • x + (1 - u) • y)‖ ^ α ≤ L₀ + L₁ * M ^ α :=
    add_le_add_right (mul_le_mul_of_nonneg_left hrpow_le h.L₁_nonneg) L₀
  calc (L₀ + L₁ * ‖F (u • x + (1 - u) • y)‖ ^ α) * (|s - t| * ‖x - y‖)
      ≤ (L₀ + L₁ * M ^ α) * (|s - t| * ‖x - y‖) :=
        mul_le_mul_of_nonneg_right hmono_coeff (by positivity)
    _ = C * |s - t| := by simp only [C]; ring

/-- Continuity of `θ ↦ F (θ • x + (1 - θ) • y)` on `[0, 1]` for any `IsAlphaSymL0L1On` operator on
a convex set `S`. -/
theorem IsAlphaSymL0L1On.continuousOn_segment {α L₀ L₁ : ℝ} {S : Set E} {F : E → E}
    (h : IsAlphaSymL0L1On α L₀ L₁ S F) (hconv : Convex ℝ S) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) :
    ContinuousOn (fun θ : ℝ ↦ F (θ • x + (1 - θ) • y)) (Icc 0 1) := by
  obtain ⟨C, _, hLip⟩ := h.lipschitzOn_line hconv hx hy
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun s hs hdist ↦ ?_⟩
  have h1 := hLip s hs t ht
  rw [dist_eq_norm]
  rw [Real.dist_eq] at hdist
  have hC1 : 0 < C + 1 := by linarith
  calc ‖F (s • x + (1 - s) • y) - F (t • x + (1 - t) • y)‖
      ≤ C * |s - t| := h1
    _ ≤ (C + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hdist hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- Restriction of an `α`-symmetric `(L₀, L₁)`-Lipschitz operator along a line segment
`t ↦ t • x + (1 - t) • y` is Lipschitz on `[0, 1]`. -/
theorem IsAlphaSymL0L1.lipschitzOn_line {α L₀ L₁ : ℝ} {F : E → E} (h : IsAlphaSymL0L1 α L₀ L₁ F)
    (x y : E) :
    ∃ C ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F (s • x + (1 - s) • y) - F (t • x + (1 - t) • y)‖ ≤ C * |s - t| :=
  (isAlphaSymL0L1On_univ_iff.mpr h).lipschitzOn_line convex_univ (mem_univ x) (mem_univ y)

/-- Continuity of `θ ↦ F (θ • x + (1 - θ) • y)` on `[0, 1]` for any `IsAlphaSymL0L1` operator. -/
theorem IsAlphaSymL0L1.continuousOn_segment {α L₀ L₁ : ℝ} {F : E → E}
    (h : IsAlphaSymL0L1 α L₀ L₁ F) (x y : E) :
    ContinuousOn (fun θ : ℝ ↦ F (θ • x + (1 - θ) • y)) (Icc 0 1) :=
  (isAlphaSymL0L1On_univ_iff.mpr h).continuousOn_segment convex_univ (mem_univ x) (mem_univ y)

/-- Interval integrability of `θ ↦ ‖F (θ • x + (1 - θ) • y)‖ ^ α` on `[0, 1]`. -/
theorem IsAlphaSymL0L1.intervalIntegrable_line {α L₀ L₁ : ℝ} {F : E → E}
    (h : IsAlphaSymL0L1 α L₀ L₁ F) (x y : E) :
    IntervalIntegrable (fun θ : ℝ ↦ ‖F (θ • x + (1 - θ) • y)‖ ^ α) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  exact ((h.continuousOn_segment x y).norm).rpow_const fun _ _ ↦ Or.inr h.alpha_pos.le

/-- Any `IsAlphaSymL0L1` operator is continuous along every affine ray `t ↦ x + t • v`. -/
theorem IsAlphaSymL0L1.continuous_line {α L₀ L₁ : ℝ} {F : E → E}
    (h : IsAlphaSymL0L1 α L₀ L₁ F) (x v : E) :
    Continuous (fun t : ℝ ↦ F (x + t • v)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hcont := h.continuousOn_segment (x + (t₀ + 1) • v) (x + (t₀ - 1) • v) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  rw [Metric.continuousWithinAt_iff] at hcont
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε
  refine ⟨min (1 / 2) (2 * δ), lt_min (by norm_num) (by linarith), fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht
  set θ : ℝ := (t - t₀ + 1) / 2
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := by
    have habs : |t - t₀| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have h1 := (abs_lt.mp habs).1
    have h2 := (abs_lt.mp habs).2
    refine ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
  have hθ_dist : dist θ (1 / 2 : ℝ) < δ := by
    rw [Real.dist_eq]
    have hrew : θ - 1 / 2 = (t - t₀) / 2 := by dsimp only [θ]; ring
    rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs : |t - t₀| < 2 * δ := lt_of_lt_of_le ht (min_le_right _ _)
    linarith
  have hspec := hδ hθ_mem hθ_dist
  have heq1 : θ • (x + (t₀ + 1) • v) + (1 - θ) • (x + (t₀ - 1) • v) = x + t • v := by
    simp only [θ]
    module
  have heq2 : (1 / 2 : ℝ) • (x + (t₀ + 1) • v) + (1 - (1 / 2 : ℝ)) • (x + (t₀ - 1) • v) =
      x + t₀ • v := by
    module
  rwa [heq1, heq2] at hspec

private lemma norm_sub_le_sum_range_succ {E' : Type*} [SeminormedAddCommGroup E'] (g : ℕ → E')
    (n : ℕ) : ‖g n - g 0‖ ≤ ∑ i ∈ Finset.range n, ‖g (i + 1) - g i‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc ‖g (k + 1) - g 0‖ = ‖(g (k + 1) - g k) + (g k - g 0)‖ := by abel_nf
      _ ≤ ‖g (k + 1) - g k‖ + ‖g k - g 0‖ := norm_add_le _ _
      _ ≤ (∑ i ∈ Finset.range k, ‖g (i + 1) - g i‖) + ‖g (k + 1) - g k‖ := by linarith

private lemma sum_range_integral_eq {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1)
    {M : ℕ} (hM : 0 < M) :
    ∑ i ∈ Finset.range M, ∫ θ in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M), φ θ =
      ∫ θ in (0 : ℝ)..1, φ θ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpart : ∀ k ≤ M,
      ∑ i ∈ Finset.range k, ∫ θ in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M), φ θ =
        ∫ θ in (0 : ℝ)..((k : ℝ) / M), φ θ := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hk)]
      have hm_mem : (m : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
          div_le_one_of_le₀ (by exact_mod_cast (Nat.le_of_succ_le hk)) hM_pos.le⟩
      have hm1_mem : ((m + 1 : ℕ) : ℝ) / M ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le,
          div_le_one_of_le₀ (by exact_mod_cast hk) hM_pos.le⟩
      have hint1 : IntervalIntegrable φ volume 0 ((m : ℝ) / M) :=
        hφ.mono_set (by
          rw [uIcc_of_le zero_le_one, uIcc_of_le hm_mem.1]
          exact Icc_subset_Icc_right hm_mem.2)
      have hint2 : IntervalIntegrable φ volume ((m : ℝ) / M) (((m + 1 : ℕ) : ℝ) / M) :=
        hφ.mono_set (by
          rw [uIcc_of_le zero_le_one,
            uIcc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hM_pos.le)]
          exact Icc_subset_Icc hm_mem.1 hm1_mem.2)
      exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  simpa [hM_pos.ne'] using hpart M le_rfl

/-- Equivalent integral formulation of `IsAlphaSymL0L1` when `F` is continuous along segments:
`‖F x - F y‖ ≤ (L₀ + L₁ * ∫ θ in 0..1, ‖F (θ • x + (1 - θ) • y)‖ ^ α) * ‖x - y‖`. -/
theorem isAlphaSymL0L1_iff_integral {α L₀ L₁ : ℝ} {F : E → E}
    (hcont : ∀ x y : E, ContinuousOn (fun θ : ℝ ↦ F (θ • x + (1 - θ) • y)) (Icc 0 1)) :
    IsAlphaSymL0L1 α L₀ L₁ F ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ x y : E,
          ‖F x - F y‖ ≤
            (L₀ + L₁ * ∫ θ in (0 : ℝ)..1, ‖F (θ • x + (1 - θ) • y)‖ ^ α) * ‖x - y‖ := by
  constructor
  · intro h
    refine ⟨h.alpha_pos, h.alpha_le_one, h.L₀_nonneg, h.L₁_nonneg, fun x y ↦ ?_⟩
    set φ : ℝ → ℝ := fun θ ↦ ‖F (θ • x + (1 - θ) • y)‖ ^ α
    have hφ_cont : ContinuousOn φ (Icc 0 1) :=
      ((hcont x y).norm).rpow_const fun _ _ ↦ Or.inr h.alpha_pos.le
    have hφ_int : IntervalIntegrable φ volume 0 1 :=
      hφ_cont.intervalIntegrable_of_Icc zero_le_one
    have heps : ∀ ε > 0, ‖F x - F y‖ ≤
        (L₀ + L₁ * ((∫ θ in (0 : ℝ)..1, φ θ) + ε)) * ‖x - y‖ := by
      intro ε hε
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      have hM_pos : 0 < M := by
        by_contra h0
        have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
        rw [hM0, Nat.cast_zero] at hM
        linarith [div_pos one_pos hδ_pos]
      have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hinv_lt : (1 : ℝ) / M < δ := by
        rw [div_lt_iff₀ hM_real]
        rw [div_lt_iff₀ hδ_pos] at hM
        linarith
      let pt : ℕ → E := fun i ↦ ((i : ℝ) / M) • x + (1 - (i : ℝ) / M) • y
      have hpt_0 : pt 0 = y := by simp [pt]
      have hpt_M : pt M = x := by simp [pt, hM_real.ne']
      have hstep : ∀ i ∈ Finset.range M,
          ‖F (pt (i + 1)) - F (pt i)‖ ≤
            (L₀ * (1 / (M : ℝ)) +
              L₁ * ∫ θ in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M), (φ θ + ε)) * ‖x - y‖ := by
        intro i hi
        have hi_lt : i < M := Finset.mem_range.mp hi
        have hi_mem : (i : ℝ) / M ∈ Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (Nat.cast_nonneg _) hM_real.le, div_le_one_of_le₀ ?_ hM_real.le⟩
          exact_mod_cast hi_lt.le
        have hi1_mem : ((i + 1 : ℕ) : ℝ) / M ∈ Icc (0 : ℝ) 1 := by
          refine ⟨div_nonneg (Nat.cast_nonneg _) hM_real.le, div_le_one_of_le₀ ?_ hM_real.le⟩
          exact_mod_cast Nat.succ_le_of_lt hi_lt
        have hle_ab : (i : ℝ) / M ≤ ((i + 1 : ℕ) : ℝ) / M := by
          refine div_le_div_of_nonneg_right ?_ hM_real.le
          exact_mod_cast Nat.le_succ i
        obtain ⟨τ₀, hτ₀_mem, _, hbound⟩ := h.2.2.2.2 (pt (i + 1)) (pt i)
        set u : ℝ := τ₀ * (((i + 1 : ℕ) : ℝ) / M) + (1 - τ₀) * ((i : ℝ) / M)
        have hu_mem : u ∈ Icc ((i : ℝ) / M) (((i + 1 : ℕ) : ℝ) / M) := by
          refine ⟨?_, ?_⟩
          · dsimp only [u]; nlinarith [hτ₀_mem.1, hτ₀_mem.2, hle_ab]
          · dsimp only [u]; nlinarith [hτ₀_mem.1, hτ₀_mem.2, hle_ab]
        have hu_01 : u ∈ Icc (0 : ℝ) 1 :=
          ⟨hi_mem.1.trans hu_mem.1, hu_mem.2.trans hi1_mem.2⟩
        have hu_eq : τ₀ • pt (i + 1) + (1 - τ₀) • pt i = u • x + (1 - u) • y := by
          simp only [pt, u]
          module
        have hsub : pt (i + 1) - pt i = ((1 : ℝ) / M) • (x - y) := by
          simp only [pt, Nat.cast_succ]
          have hcoef : ((i : ℝ) + 1) / M - (i : ℝ) / M = 1 / M := by ring
          calc ((((i : ℝ) + 1) / M) • x + (1 - ((i : ℝ) + 1) / M) • y) -
                (((i : ℝ) / M) • x + (1 - (i : ℝ) / M) • y)
              = (((i : ℝ) + 1) / M - (i : ℝ) / M) • (x - y) := by module
            _ = (1 / (M : ℝ)) • (x - y) := by rw [hcoef]
        rw [hu_eq, hsub, norm_smul,
          Real.norm_of_nonneg (div_nonneg zero_le_one hM_real.le)] at hbound
        have hφ_le_int : (φ u) * (1 / (M : ℝ)) ≤
            ∫ θ in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M), (φ θ + ε) := by
          have hlen : ((i + 1 : ℕ) : ℝ) / M - (i : ℝ) / M = 1 / M := by
            rw [Nat.cast_succ]; ring
          have hconst_int : ∫ _ in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M), φ u =
              φ u * (1 / (M : ℝ)) := by
            rw [intervalIntegral.integral_const, hlen, smul_eq_mul, mul_comm]
          rw [← hconst_int]
          have hsub_int : IntervalIntegrable φ volume ((i : ℝ) / M) (((i + 1 : ℕ) : ℝ) / M) :=
            hφ_int.mono_set (by
              rw [uIcc_of_le zero_le_one, uIcc_of_le hle_ab]
              exact Icc_subset_Icc hi_mem.1 hi1_mem.2)
          refine intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const
            (hsub_int.add intervalIntegrable_const) fun θ hθ ↦ ?_
          have hθ_01 : θ ∈ Icc (0 : ℝ) 1 := ⟨hi_mem.1.trans hθ.1, hθ.2.trans hi1_mem.2⟩
          have hdist_uθ : dist u θ < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : u - θ ≤ (((i + 1 : ℕ) : ℝ) / M) - ((i : ℝ) / M) :=
              sub_le_sub hu_mem.2 hθ.1
            have h2 : ((i : ℝ) / M) - (((i + 1 : ℕ) : ℝ) / M) ≤ u - θ :=
              sub_le_sub hu_mem.1 hθ.2
            rw [Nat.cast_succ] at h1 h2
            have h3 : ((i : ℝ) + 1) / M - (i : ℝ) / M = 1 / M := by ring
            have h4 : (i : ℝ) / M - ((i : ℝ) + 1) / M = -(1 / M) := by ring
            rw [h3] at h1
            rw [h4] at h2
            exact ⟨by linarith, by linarith⟩
          have huc_pt := hδ u hu_01 θ hθ_01 hdist_uθ
          rw [Real.dist_eq] at huc_pt
          linarith [(abs_lt.mp huc_pt).2]
        have hstep_alg :
            (L₀ + L₁ * φ u) * ((1 / (M : ℝ)) * ‖x - y‖) =
              (L₀ * (1 / (M : ℝ)) + L₁ * (φ u * (1 / (M : ℝ)))) * ‖x - y‖ := by
          ring
        refine hbound.trans ?_
        calc (L₀ + L₁ * φ u) * (1 / (M : ℝ) * ‖x - y‖)
            = (L₀ * (1 / (M : ℝ)) + L₁ * (φ u * (1 / (M : ℝ)))) * ‖x - y‖ := hstep_alg
          _ ≤ (L₀ * (1 / (M : ℝ)) +
                L₁ * ∫ θ in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M), (φ θ + ε)) * ‖x - y‖ := by
              gcongr
              exact h.L₁_nonneg
      have htri : ‖F x - F y‖ ≤ ∑ i ∈ Finset.range M, ‖F (pt (i + 1)) - F (pt i)‖ := by
        simpa [hpt_M, hpt_0] using norm_sub_le_sum_range_succ (fun i ↦ F (pt i)) M
      have hsum := Finset.sum_le_sum hstep
      have hsum_eq :
          ∑ i ∈ Finset.range M,
            (L₀ * (1 / (M : ℝ)) +
              L₁ * ∫ θ in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M), (φ θ + ε)) * ‖x - y‖ =
            (L₀ + L₁ * ((∫ θ in (0 : ℝ)..1, φ θ) + ε)) * ‖x - y‖ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.mul_sum]
        have hsum_int :
            ∑ i ∈ Finset.range M, ∫ θ in ((i : ℝ) / M)..(((i + 1 : ℕ) : ℝ) / M), (φ θ + ε) =
              (∫ θ in (0 : ℝ)..1, φ θ) + ε := by
          have hadd := sum_range_integral_eq (φ := fun θ ↦ φ θ + ε)
            (hφ_int.add intervalIntegrable_const) hM_pos
          rw [hadd, intervalIntegral.integral_add hφ_int intervalIntegrable_const]
          simp
        have hM_mul : (M : ℝ) * (L₀ * (1 / (M : ℝ))) = L₀ := by field_simp [hM_real.ne']
        rw [hM_mul, hsum_int]
      exact htri.trans (hsum.trans_eq hsum_eq)
    have hle_lim : ∀ ε > 0, ‖F x - F y‖ ≤
        (L₀ + L₁ * ∫ θ in (0 : ℝ)..1, φ θ) * ‖x - y‖ + L₁ * ‖x - y‖ * ε := fun ε hε ↦ by
      linarith [heps ε hε]
    have hnonneg : 0 ≤ L₁ * ‖x - y‖ := mul_nonneg h.L₁_nonneg (norm_nonneg _)
    by_cases h0 : L₁ * ‖x - y‖ = 0
    · have h1 := hle_lim 1 one_pos
      linarith
    · have hpos : 0 < L₁ * ‖x - y‖ := lt_of_le_of_ne hnonneg (Ne.symm h0)
      by_contra hlt
      push Not at hlt
      set diff := ‖F x - F y‖ - (L₀ + L₁ * ∫ θ in (0 : ℝ)..1, φ θ) * ‖x - y‖
      have hdiff_pos : 0 < diff := sub_pos.mpr hlt
      have hbad := hle_lim (diff / (2 * (L₁ * ‖x - y‖))) (div_pos hdiff_pos (by positivity))
      have hmul : L₁ * ‖x - y‖ * (diff / (2 * (L₁ * ‖x - y‖))) = diff / 2 := by
        have hpos_ne : L₁ * ‖x - y‖ ≠ 0 := hpos.ne'
        rw [mul_div_assoc', mul_comm 2 (L₁ * ‖x - y‖), mul_div_mul_left diff 2 hpos_ne]
      linarith
  · intro ⟨hα0, hα1, hL₀, hL₁, hint⟩
    refine ⟨hα0, hα1, hL₀, hL₁, fun x y ↦ ?_⟩
    have hnorm_cont : ContinuousOn (fun θ : ℝ ↦ ‖F (θ • x + (1 - θ) • y)‖) (Icc 0 1) :=
      (hcont x y).norm
    obtain ⟨θ₀, hθ₀_mem, hθ₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hnorm_cont
    refine ⟨θ₀, hθ₀_mem, fun θ hθ ↦ hθ₀_max hθ, (hint x y).trans ?_⟩
    have hφ_int : IntervalIntegrable (fun θ : ℝ ↦ ‖F (θ • x + (1 - θ) • y)‖ ^ α) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        (hnorm_cont.rpow_const fun _ _ ↦ Or.inr hα0.le)
    have hconst_le :
        ∫ θ in (0 : ℝ)..1, ‖F (θ • x + (1 - θ) • y)‖ ^ α ≤
          ‖F (θ₀ • x + (1 - θ₀) • y)‖ ^ α := by
      have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one hφ_int
        intervalIntegrable_const fun θ hθ ↦
          Real.rpow_le_rpow (norm_nonneg _) (hθ₀_max hθ) hα0.le
      simpa using hmono
    exact mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_left hconst_le hL₁) L₀) (norm_nonneg _)

end SegmentIntegral

end Papers.arxiv_2510_22421
