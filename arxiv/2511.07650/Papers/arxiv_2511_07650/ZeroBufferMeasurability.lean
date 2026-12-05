module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingrui Wang, Prakash Chakraborty, "Fluid
   Limits for Time-Varying Many-Server Loss Systems via Discontinuous Volterra Equations",
   arXiv:2511.07650v2, https://arxiv.org/abs/2511.07650v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07650.ZeroBufferQueue

import Mathlib.MeasureTheory.Function.Floor
import Papers.arxiv_2511_07650.MarkedCountingHelpers

/-!
# Zero-Buffer Loss Queue Measurability and Adaptedness

Establishes measurability and adaptedness for the zero-buffer $M_t/G/c_n/c_n$ queue simulator
(`Papers.arxiv_2511_07650.ZeroBufferQueue`):

- Recursive measurability of `zeroBufferAdmit` (`measurable_zeroBufferAdmit`).
- Adaptedness identity `zeroBufferLeftCount_eq_restrict`: `N_{u-}` depends only on initial data,
  arrivals in `(0, u]`, and service times of customers arriving in `(0, u]`.
- Truncated fixed-range `zeroBufferLeftCountIic`, equality `zeroBufferLeftCount_eq_Iic` on `Iic T`,
  and joint `(t, ω)` measurability `measurable_zeroBufferLeftCountIic_prod`.
- Fixed-`u` measurability `measurable_zeroBufferLeftCount_at`, pathwise time measurability
  `measurable_zeroBufferLeftCount_time`, and fixed-`t` measurability
  `measurable_zeroBufferOutputs_at` of `B_t`, `C_t`, and `L_t`.

## Main declarations

- `Papers.arxiv_2511_07650.zeroBufferLeftCountIic`
- `Papers.arxiv_2511_07650.measurable_zeroBufferAdmit`
- `Papers.arxiv_2511_07650.zeroBufferLeftCount_eq_restrict`
- `Papers.arxiv_2511_07650.zeroBufferLeftCount_eq_Iic`
- `Papers.arxiv_2511_07650.measurable_zeroBufferLeftCount_at`
- `Papers.arxiv_2511_07650.measurable_zeroBufferLeftCountIic_prod`
- `Papers.arxiv_2511_07650.measurable_zeroBufferLeftCount_time`
- `Papers.arxiv_2511_07650.measurable_zeroBufferOutputs_at`

## Source correspondence

- `queue_loss_v2.tex` (`arXiv:2511.07650v2`):
  - Section 3.2: filtration `\mathcal{F}_t^n` measurability and predictability of
    `1_{\{N_{u-}^n < c_n\}}` and `\bar{B}_t^n, \bar{C}_t^n, \bar{L}_t^n` (`\label{eq:fix-t}`,
    `\label{eq:bar-L-*}`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_07650

section MeasurabilityAndAdaptedness

/-- Fixed-range `T`-truncated version of `zeroBufferLeftCount`: agrees with
`zeroBufferLeftCount cap N0 V0 μ V t` for all `t ≤ T` (`0 ≤ T`) when `μ` is orderly. -/
def zeroBufferLeftCountIic (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (T t : ℝ) : ℕ :=
  (∑ k ∈ Finset.range N0, if t ≤ V0 k then (1 : ℕ) else 0) +
    ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 T)⌋₊,
      if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < t ∧
          zeroBufferAdmit cap N0 V0 μ V i = true ∧ t ≤ (countingJumpTime μ i).toReal + V i
      then 1 else 0

/-- Defining equation for `zeroBufferLeftCountIic`. -/
theorem zeroBufferLeftCountIic_def (cap N0 : ℕ) (V0 : ℕ → ℝ) (μ : Measure ℝ) (V : ℕ → ℝ)
    (T t : ℝ) :
    zeroBufferLeftCountIic cap N0 V0 μ V T t =
      (∑ k ∈ Finset.range N0, if t ≤ V0 k then (1 : ℕ) else 0) +
        ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 T)⌋₊,
          if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < t ∧
              zeroBufferAdmit cap N0 V0 μ V i = true ∧ t ≤ (countingJumpTime μ i).toReal + V i
          then 1 else 0 := rfl

private lemma jump_range_trunc_eq' {μ : Measure ℝ}
    (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (f : ℕ → ℕ)
    (hf : ∀ i, ⌊μ.real (Ioc 0 s)⌋₊ ≤ i → f i = 0) :
    ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 t)⌋₊, f i =
      ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 s)⌋₊, f i := by
  have hle : ⌊μ.real (Ioc 0 s)⌋₊ ≤ ⌊μ.real (Ioc 0 t)⌋₊ :=
    Nat.floor_mono (measureReal_mono (Ioc_subset_Ioc_right hst) (hfin t (hs.trans hst)).ne)
  rw [← Finset.sum_subset (Finset.range_mono hle) fun i _ hi ↦ ?_]
  rw [Finset.mem_range, not_lt] at hi
  exact hf i hi

/-- Measurability of `zeroBufferAdmit cap ... i` with respect to `(N0, V0, μ, V)`. -/
theorem measurable_zeroBufferAdmit (cap : ℕ) (i : ℕ) :
    Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
      zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 i := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have heq : (fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 i) = fun p ↦
        if countingJumpTime p.2.2.1 i = ∞ then false
        else decide ((∑ k ∈ Finset.range p.1,
            if (countingJumpTime p.2.2.1 i).toReal ≤ p.2.1 k then (1 : ℕ) else 0) +
          (∑ j ∈ Finset.range i,
            if zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 j = true ∧
                (countingJumpTime p.2.2.1 i).toReal ≤
                  (countingJumpTime p.2.2.1 j).toReal + p.2.2.2 j
            then (1 : ℕ) else 0) < cap) := by
      ext p; exact zeroBufferAdmit_eq cap p.1 p.2.1 p.2.2.1 p.2.2.2 i
    rw [heq]
    have hTi : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        countingJumpTime p.2.2.1 i :=
      (measurable_countingJumpTime i).comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have hTr : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        (countingJumpTime p.2.2.1 i).toReal :=
      ENNReal.measurable_toReal.comp hTi
    have hinit_m : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        ∑ k ∈ Finset.range p.1,
          if (countingJumpTime p.2.2.1 i).toReal ≤ p.2.1 k then (1 : ℕ) else 0 := by
      intro s hs
      have hset : (fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
          ∑ k ∈ Finset.range p.1,
            if (countingJumpTime p.2.2.1 i).toReal ≤ p.2.1 k then (1 : ℕ) else 0) ⁻¹' s =
          ⋃ n : ℕ, {p | p.1 = n} ∩ {p | (∑ k ∈ Finset.range n,
            if (countingJumpTime p.2.2.1 i).toReal ≤ p.2.1 k then (1 : ℕ) else 0) ∈ s} := by
        ext p; simp
      rw [hset]
      refine MeasurableSet.iUnion fun n ↦
        (measurableSet_eq_fun measurable_fst measurable_const).inter ?_
      have hsum_n : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
          ∑ k ∈ Finset.range n,
            if (countingJumpTime p.2.2.1 i).toReal ≤ p.2.1 k then (1 : ℕ) else 0 := by
        refine Finset.measurable_sum _ fun k _ ↦ ?_
        have hV0k : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦ p.2.1 k :=
          (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
        exact Measurable.ite (measurableSet_le hTr hV0k) measurable_const measurable_const
      exact hsum_n hs
    have hnew_m : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        ∑ j ∈ Finset.range i,
          if zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 j = true ∧
              (countingJumpTime p.2.2.1 i).toReal ≤
                (countingJumpTime p.2.2.1 j).toReal + p.2.2.2 j
          then (1 : ℕ) else 0 := by
      refine Finset.measurable_sum _ fun j hj ↦ ?_
      have hj_lt : j < i := Finset.mem_range.mp hj
      have hTj : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
          (countingJumpTime p.2.2.1 j).toReal :=
        ENNReal.measurable_toReal.comp ((measurable_countingJumpTime j).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      have hVj : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦ p.2.2.2 j :=
        (measurable_pi_apply j).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hcond : MeasurableSet {p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) |
          zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 j = true ∧
            (countingJumpTime p.2.2.1 i).toReal ≤
              (countingJumpTime p.2.2.1 j).toReal + p.2.2.2 j} :=
        (measurableSet_eq_fun (ih j hj_lt) measurable_const).inter
          (measurableSet_le hTr (hTj.add hVj))
      exact Measurable.ite hcond measurable_const measurable_const
    have hdec : Measurable (fun m : ℕ ↦ decide (m < cap)) := Measurable.of_discrete
    have hlt_cap : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        decide ((∑ k ∈ Finset.range p.1,
            if (countingJumpTime p.2.2.1 i).toReal ≤ p.2.1 k then (1 : ℕ) else 0) +
          (∑ j ∈ Finset.range i,
            if zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 j = true ∧
                (countingJumpTime p.2.2.1 i).toReal ≤
                  (countingJumpTime p.2.2.1 j).toReal + p.2.2.2 j
            then (1 : ℕ) else 0) < cap) :=
      hdec.comp (hinit_m.add hnew_m)
    exact Measurable.ite (measurableSet_eq_fun hTi measurable_const) measurable_const hlt_cap

/-- Adaptedness identity for `zeroBufferLeftCount`: at time `u ≥ 0` and for orderly `μ`,
`zeroBufferLeftCount cap N0 V0 μ V u` agrees with evaluating `zeroBufferLeftCount` on
`(μ.restrict (Ioc 0 u), fun i ↦ if i < ⌊μ.real (Ioc 0 u)⌋₊ then V i else 0)`. -/
theorem zeroBufferLeftCount_eq_restrict (cap N0 : ℕ) (V0 : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (V : ℕ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    zeroBufferLeftCount cap N0 V0 μ V u =
      zeroBufferLeftCount cap N0 V0 (μ.restrict (Ioc 0 u))
        (fun i ↦ if i < ⌊μ.real (Ioc 0 u)⌋₊ then V i else 0) u := by
  let μ' := μ.restrict (Ioc 0 u)
  let V' : ℕ → ℝ := fun i ↦ if i < ⌊μ.real (Ioc 0 u)⌋₊ then V i else 0
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl hu
  have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
  simp only [hq0, zero_add] at hshift
  have hreal_eq : μ'.real (Ioc 0 u) = μ.real (Ioc 0 u) := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc, inter_self, measureReal_def]
  have hadmit_eq : ∀ i < ⌊μ.real (Ioc 0 u)⌋₊,
      zeroBufferAdmit cap N0 V0 μ V i = zeroBufferAdmit cap N0 V0 μ' V' i := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rw [zeroBufferAdmit_eq, zeroBufferAdmit_eq, hshift.1 i hi]
      dsimp only
      congr 1
      have hsub : ∀ j ∈ Finset.range i,
          (if zeroBufferAdmit cap N0 V0 μ V j ∧
              (countingJumpTime μ i).toReal ≤ (countingJumpTime μ j).toReal + V j then (1 : ℕ)
            else 0) =
            if zeroBufferAdmit cap N0 V0 μ' V' j ∧
                (countingJumpTime μ i).toReal ≤ (countingJumpTime μ' j).toReal + V' j then 1
            else 0 := by
        intro j hj
        have hji : j < i := Finset.mem_range.mp hj
        have hju : j < ⌊μ.real (Ioc 0 u)⌋₊ := hji.trans hi
        rw [ih j hji hju, hshift.1 j hju]
        dsimp only [V']
        simp [hju]
      rw [Finset.sum_congr rfl hsub]
  rw [zeroBufferLeftCount_def, zeroBufferLeftCount_def, max_eq_left hu, hreal_eq]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiu : i < ⌊μ.real (Ioc 0 u)⌋₊ := Finset.mem_range.mp hi
  rw [hshift.1 i hiu, hadmit_eq i hiu]
  dsimp only [μ', V']
  simp [hiu]

/-- For any `t ≤ T` (`0 ≤ T`) and orderly `μ`, `zeroBufferLeftCount cap N0 V0 μ V t` equals
`zeroBufferLeftCountIic cap N0 V0 μ V T t`. -/
theorem zeroBufferLeftCount_eq_Iic (cap N0 : ℕ) (V0 : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (V : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ≤ T) :
    zeroBufferLeftCount cap N0 V0 μ V t = zeroBufferLeftCountIic cap N0 V0 μ V T t := by
  rw [zeroBufferLeftCount_def, zeroBufferLeftCountIic_def]
  congr 1
  have hle : max t 0 ≤ T := max_le ht hT
  refine (jump_range_trunc_eq' hfin (le_max_right t 0) hle
    (fun i ↦ if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < t ∧
        zeroBufferAdmit cap N0 V0 μ V i = true ∧ t ≤ (countingJumpTime μ i).toReal + V i
      then 1 else 0) fun i hi ↦ ?_).symm
  have hshift := restrict_Ioc_shift_jumpTimes hint hfin le_rfl (le_max_right t 0)
  have hq0 : ⌊μ.real (Ioc 0 0)⌋₊ = 0 := by simp
  simp only [hq0, zero_add] at hshift
  have hnot : ¬ (countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < t ∧
      zeroBufferAdmit cap N0 V0 μ V i = true ∧ t ≤ (countingJumpTime μ i).toReal + V i) := by
    rintro ⟨hfi, hlt, _⟩
    have hmem := (hshift.2 i).mp ⟨hfi,
      ENNReal.toReal_pos (countingJumpTime_pos hfin i).ne' hfi,
      hlt.le.trans (le_max_left t 0)⟩
    exact hi.not_gt hmem.2
  simp [hnot]

/-- Fixed-`u` measurability of `(N0, V0, μ, V) ↦ zeroBufferLeftCount cap N0 V0 μ V u`. -/
theorem measurable_zeroBufferLeftCount_at (cap : ℕ) (u : ℝ) :
    Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
      zeroBufferLeftCount cap p.1 p.2.1 p.2.2.1 p.2.2.2 u := by
  let K : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) → ℕ :=
    fun p ↦ ⌊p.2.2.1.real (Ioc 0 (max u 0))⌋₊
  have hK : Measurable K :=
    Nat.measurable_floor.comp ((measurable_measure_real measurableSet_Ioc).comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hinit_m : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
      ∑ k ∈ Finset.range p.1, if u ≤ p.2.1 k then (1 : ℕ) else 0 := by
    intro s hs
    have hset : (fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        ∑ k ∈ Finset.range p.1, if u ≤ p.2.1 k then (1 : ℕ) else 0) ⁻¹' s =
        ⋃ n : ℕ, {p | p.1 = n} ∩
          {p | (∑ k ∈ Finset.range n, if u ≤ p.2.1 k then (1 : ℕ) else 0) ∈ s} := by
      ext p; simp
    rw [hset]
    refine MeasurableSet.iUnion fun n ↦
      (measurableSet_eq_fun measurable_fst measurable_const).inter ?_
    have hm : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        ∑ k ∈ Finset.range n, if u ≤ p.2.1 k then (1 : ℕ) else 0 :=
      Finset.measurable_sum _ fun k _ ↦ Measurable.ite
        (measurableSet_le measurable_const
          ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))
        measurable_const measurable_const
    exact hm hs
  have hnew_m : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
      ∑ i ∈ Finset.range (K p),
        if countingJumpTime p.2.2.1 i ≠ ∞ ∧ (countingJumpTime p.2.2.1 i).toReal < u ∧
            zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 i = true ∧
            u ≤ (countingJumpTime p.2.2.1 i).toReal + p.2.2.2 i
        then (1 : ℕ) else 0 := by
    intro s hs
    have hset : (fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        ∑ i ∈ Finset.range (K p),
          if countingJumpTime p.2.2.1 i ≠ ∞ ∧ (countingJumpTime p.2.2.1 i).toReal < u ∧
              zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 i = true ∧
              u ≤ (countingJumpTime p.2.2.1 i).toReal + p.2.2.2 i
          then (1 : ℕ) else 0) ⁻¹' s =
        ⋃ n : ℕ, {p | K p = n} ∩ {p | (∑ i ∈ Finset.range n,
          if countingJumpTime p.2.2.1 i ≠ ∞ ∧ (countingJumpTime p.2.2.1 i).toReal < u ∧
              zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 i = true ∧
              u ≤ (countingJumpTime p.2.2.1 i).toReal + p.2.2.2 i
          then (1 : ℕ) else 0) ∈ s} := by
      ext p; simp
    rw [hset]
    refine MeasurableSet.iUnion fun n ↦ (hK (measurableSet_singleton n)).inter ?_
    have hm : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
        ∑ i ∈ Finset.range n,
          if countingJumpTime p.2.2.1 i ≠ ∞ ∧ (countingJumpTime p.2.2.1 i).toReal < u ∧
              zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 i = true ∧
              u ≤ (countingJumpTime p.2.2.1 i).toReal + p.2.2.2 i
          then (1 : ℕ) else 0 := by
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hTi : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
          countingJumpTime p.2.2.1 i :=
        (measurable_countingJumpTime i).comp (measurable_fst.comp (measurable_snd.comp
          measurable_snd))
      have hTr : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦
          (countingJumpTime p.2.2.1 i).toReal :=
        ENNReal.measurable_toReal.comp hTi
      have hVi : Measurable fun p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) ↦ p.2.2.2 i :=
        (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hcond : MeasurableSet {p : ℕ × (ℕ → ℝ) × Measure ℝ × (ℕ → ℝ) |
          countingJumpTime p.2.2.1 i ≠ ∞ ∧ (countingJumpTime p.2.2.1 i).toReal < u ∧
            zeroBufferAdmit cap p.1 p.2.1 p.2.2.1 p.2.2.2 i = true ∧
            u ≤ (countingJumpTime p.2.2.1 i).toReal + p.2.2.2 i} :=
        (measurableSet_eq_fun hTi measurable_const).compl.inter
          ((measurableSet_lt hTr measurable_const).inter
            ((measurableSet_eq_fun (measurable_zeroBufferAdmit cap i) measurable_const).inter
              (measurableSet_le measurable_const (hTr.add hVi))))
      exact Measurable.ite hcond measurable_const measurable_const
    exact hm hs
  exact hinit_m.add hnew_m

/-- Joint `(t, ω)` measurability of `zeroBufferLeftCountIic ... T t`. -/
theorem measurable_zeroBufferLeftCountIic_prod {Ω : Type*} [MeasurableSpace Ω] (cap : ℕ)
    {N0 : Ω → ℕ} (hN0 : Measurable N0) {V0 : ℕ → Ω → ℝ} (hV0 : ∀ k, Measurable (V0 k))
    {A : Ω → Measure ℝ} (hA : Measurable A) {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (T : ℝ) :
    Measurable fun q : ℝ × Ω ↦
      zeroBufferLeftCountIic cap (N0 q.2) (fun k ↦ V0 k q.2) (A q.2) (fun j ↦ V j q.2) T q.1 := by
  have hstate : Measurable fun ω : Ω ↦ (N0 ω, (fun k ↦ V0 k ω), A ω, (fun j ↦ V j ω)) :=
    hN0.prodMk ((measurable_pi_iff.mpr hV0).prodMk (hA.prodMk (measurable_pi_iff.mpr hV)))
  have hinit_m : Measurable fun q : ℝ × Ω ↦
      ∑ k ∈ Finset.range (N0 q.2), if q.1 ≤ V0 k q.2 then (1 : ℕ) else 0 := by
    intro s hs
    have hset : (fun q : ℝ × Ω ↦
        ∑ k ∈ Finset.range (N0 q.2), if q.1 ≤ V0 k q.2 then (1 : ℕ) else 0) ⁻¹' s =
        ⋃ n : ℕ, {q | N0 q.2 = n} ∩
          {q | (∑ k ∈ Finset.range n, if q.1 ≤ V0 k q.2 then (1 : ℕ) else 0) ∈ s} := by
      ext q; simp
    rw [hset]
    refine MeasurableSet.iUnion fun n ↦
      (measurableSet_eq_fun (hN0.comp measurable_snd) measurable_const).inter ?_
    have hm : Measurable fun q : ℝ × Ω ↦
        ∑ k ∈ Finset.range n, if q.1 ≤ V0 k q.2 then (1 : ℕ) else 0 :=
      Finset.measurable_sum _ fun k _ ↦ Measurable.ite
        (measurableSet_le measurable_fst ((hV0 k).comp measurable_snd))
        measurable_const measurable_const
    exact hm hs
  have hK_m : Measurable fun q : ℝ × Ω ↦ ⌊(A q.2).real (Ioc 0 T)⌋₊ :=
    Nat.measurable_floor.comp ((measurable_measure_real measurableSet_Ioc).comp
      (hA.comp measurable_snd))
  have hnew_m : Measurable fun q : ℝ × Ω ↦
      ∑ i ∈ Finset.range ⌊(A q.2).real (Ioc 0 T)⌋₊,
        if countingJumpTime (A q.2) i ≠ ∞ ∧ (countingJumpTime (A q.2) i).toReal < q.1 ∧
            zeroBufferAdmit cap (N0 q.2) (fun k ↦ V0 k q.2) (A q.2) (fun j ↦ V j q.2) i =
              true ∧
            q.1 ≤ (countingJumpTime (A q.2) i).toReal + V i q.2
        then (1 : ℕ) else 0 := by
    intro s hs
    have hset : (fun q : ℝ × Ω ↦
        ∑ i ∈ Finset.range ⌊(A q.2).real (Ioc 0 T)⌋₊,
          if countingJumpTime (A q.2) i ≠ ∞ ∧ (countingJumpTime (A q.2) i).toReal < q.1 ∧
              zeroBufferAdmit cap (N0 q.2) (fun k ↦ V0 k q.2) (A q.2) (fun j ↦ V j q.2) i =
                true ∧
              q.1 ≤ (countingJumpTime (A q.2) i).toReal + V i q.2
          then (1 : ℕ) else 0) ⁻¹' s =
        ⋃ n : ℕ, {q | ⌊(A q.2).real (Ioc 0 T)⌋₊ = n} ∩
          {q | (∑ i ∈ Finset.range n,
            if countingJumpTime (A q.2) i ≠ ∞ ∧ (countingJumpTime (A q.2) i).toReal < q.1 ∧
                zeroBufferAdmit cap (N0 q.2) (fun k ↦ V0 k q.2) (A q.2) (fun j ↦ V j q.2) i =
                  true ∧
                q.1 ≤ (countingJumpTime (A q.2) i).toReal + V i q.2
            then (1 : ℕ) else 0) ∈ s} := by
      ext q; simp
    rw [hset]
    refine MeasurableSet.iUnion fun n ↦ (hK_m (measurableSet_singleton n)).inter ?_
    have hm : Measurable fun q : ℝ × Ω ↦
        ∑ i ∈ Finset.range n,
          if countingJumpTime (A q.2) i ≠ ∞ ∧ (countingJumpTime (A q.2) i).toReal < q.1 ∧
              zeroBufferAdmit cap (N0 q.2) (fun k ↦ V0 k q.2) (A q.2) (fun j ↦ V j q.2) i =
                true ∧
              q.1 ≤ (countingJumpTime (A q.2) i).toReal + V i q.2
          then (1 : ℕ) else 0 := by
      refine Finset.measurable_sum _ fun i _ ↦ ?_
      have hTi : Measurable fun q : ℝ × Ω ↦ countingJumpTime (A q.2) i :=
        (measurable_countingJumpTime i).comp (hA.comp measurable_snd)
      have hTr : Measurable fun q : ℝ × Ω ↦ (countingJumpTime (A q.2) i).toReal :=
        ENNReal.measurable_toReal.comp hTi
      have hadm : Measurable fun q : ℝ × Ω ↦
          zeroBufferAdmit cap (N0 q.2) (fun k ↦ V0 k q.2) (A q.2) (fun j ↦ V j q.2) i :=
        (measurable_zeroBufferAdmit cap i).comp (hstate.comp measurable_snd)
      have hcond : MeasurableSet {q : ℝ × Ω |
          countingJumpTime (A q.2) i ≠ ∞ ∧ (countingJumpTime (A q.2) i).toReal < q.1 ∧
            zeroBufferAdmit cap (N0 q.2) (fun k ↦ V0 k q.2) (A q.2) (fun j ↦ V j q.2) i =
              true ∧
            q.1 ≤ (countingJumpTime (A q.2) i).toReal + V i q.2} :=
        (measurableSet_eq_fun hTi measurable_const).compl.inter
          ((measurableSet_lt hTr measurable_fst).inter
            ((measurableSet_eq_fun hadm measurable_const).inter
              (measurableSet_le measurable_fst (hTr.add ((hV i).comp measurable_snd)))))
      exact Measurable.ite hcond measurable_const measurable_const
    exact hm hs
  exact hinit_m.add hnew_m

/-- Time measurability `u ↦ zeroBufferLeftCount cap N0 V0 μ V u` for any orderly measure `μ`. -/
theorem measurable_zeroBufferLeftCount_time (cap N0 : ℕ) (V0 : ℕ → ℝ) {μ : Measure ℝ}
    (hint : (μ.restrict (Ioi 0)).IsIntegerValued) (hfin : ∀ T ≥ 0, μ (Ioc 0 T) < ∞)
    (V : ℕ → ℝ) :
    Measurable fun u ↦ zeroBufferLeftCount cap N0 V0 μ V u := by
  intro s hs
  have hset : (fun u ↦ zeroBufferLeftCount cap N0 V0 μ V u) ⁻¹' s =
      ⋃ N : ℕ, Iic (N : ℝ) ∩
        ((fun u ↦ zeroBufferLeftCountIic cap N0 V0 μ V (N : ℝ) u) ⁻¹' s) := by
    ext u
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_Iic]
    constructor
    · intro hu
      obtain ⟨N, hN⟩ := exists_nat_ge u
      refine ⟨N, hN, ?_⟩
      rwa [← zeroBufferLeftCount_eq_Iic cap N0 V0 hint hfin V (Nat.cast_nonneg N) hN]
    · rintro ⟨N, hN, hu⟩
      rwa [zeroBufferLeftCount_eq_Iic cap N0 V0 hint hfin V (Nat.cast_nonneg N) hN]
  rw [hset]
  refine MeasurableSet.iUnion fun N ↦ measurableSet_Iic.inter ?_
  have hIic : Measurable fun u ↦ zeroBufferLeftCountIic cap N0 V0 μ V (N : ℝ) u := by
    have hinit : Measurable fun u : ℝ ↦ ∑ k ∈ Finset.range N0, if u ≤ V0 k then (1 : ℕ) else 0 :=
      Finset.measurable_sum _ fun k _ ↦ Measurable.ite (measurableSet_le measurable_id
        measurable_const) measurable_const measurable_const
    have hnew : Measurable fun u : ℝ ↦ ∑ i ∈ Finset.range ⌊μ.real (Ioc 0 (N : ℝ))⌋₊,
        if countingJumpTime μ i ≠ ∞ ∧ (countingJumpTime μ i).toReal < u ∧
            zeroBufferAdmit cap N0 V0 μ V i = true ∧ u ≤ (countingJumpTime μ i).toReal + V i
        then (1 : ℕ) else 0 := by
      refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
      by_cases h1 : countingJumpTime μ i ≠ ∞ <;>
        by_cases h2 : zeroBufferAdmit cap N0 V0 μ V i = true
      · simp only [h1, ne_eq, not_false_eq_true, h2, true_and]
        exact (measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_le measurable_id measurable_const)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    exact hinit.add hnew
  exact hIic hs

private lemma measurable_zeroBufferFinsetSum_at {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Measure ℝ} (hA : Measurable A) (t : ℝ) (f : ℕ → Ω → ℕ)
    (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω ↦
      ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 (max t 0))⌋₊, f i ω := by
  have hK : Measurable fun ω ↦ ⌊(A ω).real (Ioc 0 (max t 0))⌋₊ :=
    Nat.measurable_floor.comp ((measurable_measure_real measurableSet_Ioc).comp hA)
  intro s hs
  have hset : (fun ω ↦ ∑ i ∈ Finset.range ⌊(A ω).real (Ioc 0 (max t 0))⌋₊, f i ω) ⁻¹' s =
      ⋃ n : ℕ, {ω | ⌊(A ω).real (Ioc 0 (max t 0))⌋₊ = n} ∩
        {ω | (∑ i ∈ Finset.range n, f i ω) ∈ s} := by
    ext ω; simp
  rw [hset]
  exact MeasurableSet.iUnion fun n ↦ (hK (measurableSet_singleton n)).inter
    ((Finset.measurable_sum _ fun i _ ↦ hf i) hs)

/-- Fixed-`t` measurability of `ω ↦ zeroBufferAdmitted ... t`, `zeroBufferDepartedNew ... t`, and
`zeroBufferBlocked ... t`. -/
theorem measurable_zeroBufferOutputs_at {Ω : Type*} [MeasurableSpace Ω] (cap : ℕ)
    {N0 : Ω → ℕ} (hN0 : Measurable N0) {V0 : ℕ → Ω → ℝ} (hV0 : ∀ k, Measurable (V0 k))
    {A : Ω → Measure ℝ} (hA : Measurable A) {V : ℕ → Ω → ℝ} (hV : ∀ i, Measurable (V i))
    (t : ℝ) :
    Measurable (fun ω ↦ zeroBufferAdmitted cap (N0 ω) (fun k ↦ V0 k ω) (A ω)
        (fun i ↦ V i ω) t) ∧
      Measurable (fun ω ↦ zeroBufferDepartedNew cap (N0 ω) (fun k ↦ V0 k ω) (A ω)
        (fun i ↦ V i ω) t) ∧
      Measurable (fun ω ↦ zeroBufferBlocked cap (N0 ω) (fun k ↦ V0 k ω) (A ω)
        (fun i ↦ V i ω) t) := by
  have hstate : Measurable fun ω : Ω ↦ (N0 ω, (fun k ↦ V0 k ω), A ω, (fun j ↦ V j ω)) :=
    hN0.prodMk ((measurable_pi_iff.mpr hV0).prodMk (hA.prodMk (measurable_pi_iff.mpr hV)))
  have hTi (i : ℕ) : Measurable fun ω ↦ countingJumpTime (A ω) i :=
    (measurable_countingJumpTime i).comp hA
  have hTr (i : ℕ) : Measurable fun ω ↦ (countingJumpTime (A ω) i).toReal :=
    ENNReal.measurable_toReal.comp (hTi i)
  have hadm (i : ℕ) : Measurable fun ω ↦
      zeroBufferAdmit cap (N0 ω) (fun k ↦ V0 k ω) (A ω) (fun j ↦ V j ω) i :=
    (measurable_zeroBufferAdmit cap i).comp hstate
  refine ⟨?_, ?_, ?_⟩
  · refine measurable_zeroBufferFinsetSum_at hA t _ fun i ↦ Measurable.ite ?_
      measurable_const measurable_const
    exact (measurableSet_eq_fun (hTi i) measurable_const).compl.inter
      ((measurableSet_le (hTr i) measurable_const).inter
        (measurableSet_eq_fun (hadm i) measurable_const))
  · refine measurable_zeroBufferFinsetSum_at hA t _ fun i ↦ Measurable.ite ?_
      measurable_const measurable_const
    exact (measurableSet_eq_fun (hTi i) measurable_const).compl.inter
      ((measurableSet_le (hTr i) measurable_const).inter
        ((measurableSet_eq_fun (hadm i) measurable_const).inter
          (measurableSet_le ((hTr i).add (hV i)) measurable_const)))
  · refine measurable_zeroBufferFinsetSum_at hA t _ fun i ↦ Measurable.ite ?_
      measurable_const measurable_const
    exact (measurableSet_eq_fun (hTi i) measurable_const).compl.inter
      ((measurableSet_le (hTr i) measurable_const).inter
        (measurableSet_eq_fun (hadm i) measurable_const))

end MeasurabilityAndAdaptedness

end Papers.arxiv_2511_07650
