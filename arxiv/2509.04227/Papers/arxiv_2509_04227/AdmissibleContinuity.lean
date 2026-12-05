module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.DimensionFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity of Hole-Subshift Dimension on Admissible Pairs and Reduction to `W`

This module proves joint continuity of `(q₀, q₁, a, b) ↦ holeDim q₀ q₁ a b` on
`admissiblePairs`, continuity in the bases `(q₀, q₁)`, and the reduction
of continuity on `0{0,1}^∞ × 1{0,1}^∞` to points of `admissiblePairs`,
corresponding to Section 3 of Lu, Steiner, and Zou (`arXiv:2509.04227`).

## Main declarations

* `continuousOn_holeDim_admissiblePairs_joint`, `continuousOn_holeDim_admissiblePairs`,
  `continuousOn_holeDim_bases`, `continuousWithinAt_of_joint`.
* `continuousOn_holeDim_joint_of_admissiblePairs`,
  `continuousOn_holeDim_of_continuousWithinAt_admissiblePairs`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  - : `continuousOn_holeDim_of_continuousWithinAt_admissiblePairs`,
    `continuousOn_holeDim_joint_of_admissiblePairs`.
  - : `continuousOn_holeDim_admissiblePairs`,
    `continuousOn_holeDim_admissiblePairs_joint`.
  - : `continuousOn_holeDim_bases`.

## Formalization Notes

* In `uniquehd.tex` line 954, the hypothesis is printed as
  `Let \ba \in 0{0,1}^\infty, \bb \in 0{0,1}^\infty`. This is a typographical slip for
  `\bb \in 1{0,1}^\infty`, matching the domain `0{0,1}^\infty × 1{0,1}^\infty` of `d_{q_0, q_1}`
  defined on line 235 and the reduction to `(\ell(\ba, \bb), r(\ba, \bb)) \in W` used on line 959.
* In `uniquehd.tex` line 711 (proof of ), `\tilde{K}_{\ba, \bb}(t)` is stated to
  be strictly monotonically increasing for `t ≥ s`; strict monotonicity holds when `s > 0`
  (`kneadingScaled_strictMono_of_pos`), while for `s = 0` weak monotonicity
  (`kneadingScaled_mono_of_ge`) holds and suffices everywhere in the proof.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 1. Joint continuity on `admissiblePairs` and continuity in the bases -/

/-- Pointwise joint continuity of `(q₀, q₁, a, b, t) ↦ kneadingScaled q₀ q₁ a b t` at any point
with `1 < q₀`, `1 < q₁`, and `0 < t`. -/
private theorem continuousAt_kneadingScaled_joint {q₀ q₁ t : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (ht : 0 < t) (a b : ℕ → Fin 2) :
    ContinuousAt
      (fun z : (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) × ℝ ↦
        kneadingScaled z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2)
      ((q₀, q₁, a, b), t) := by
  let g : (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) × ℝ → ℝ × ℝ × (ℕ → Fin 2) :=
    fun z ↦ (z.1.1 ^ z.2, z.1.2.1 ^ z.2, z.1.2.2.2)
  let h : (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) × ℝ → ℝ × ℝ × (ℕ → Fin 2) :=
    fun z ↦ (z.1.1 ^ z.2, z.1.2.1 ^ z.2, z.1.2.2.1)
  have hc_q₀ : ContinuousAt (fun z : (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) × ℝ ↦ z.1.1)
      ((q₀, q₁, a, b), t) := (continuous_fst.comp continuous_fst).continuousAt
  have hc_q₁ : ContinuousAt (fun z : (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) × ℝ ↦ z.1.2.1)
      ((q₀, q₁, a, b), t) := ((continuous_fst.comp continuous_snd).comp continuous_fst).continuousAt
  have hc_a : ContinuousAt (fun z : (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) × ℝ ↦ z.1.2.2.1)
      ((q₀, q₁, a, b), t) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp continuous_fst).continuousAt
  have hc_b : ContinuousAt (fun z : (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) × ℝ ↦ z.1.2.2.2)
      ((q₀, q₁, a, b), t) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).comp continuous_fst).continuousAt
  have hr₀ : ContinuousAt (fun z : (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) × ℝ ↦ z.1.1 ^ z.2)
      ((q₀, q₁, a, b), t) :=
    hc_q₀.rpow continuous_snd.continuousAt (.inl (zero_lt_one.trans hq₀).ne')
  have hr₁ : ContinuousAt (fun z : (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) × ℝ ↦ z.1.2.1 ^ z.2)
      ((q₀, q₁, a, b), t) :=
    hc_q₁.rpow continuous_snd.continuousAt (.inl (zero_lt_one.trans hq₁).ne')
  have hg : ContinuousAt g ((q₀, q₁, a, b), t) := hr₀.prodMk (hr₁.prodMk hc_b)
  have hh : ContinuousAt h ((q₀, q₁, a, b), t) := hr₀.prodMk (hr₁.prodMk hc_a)
  have hopen_db : IsOpen {u : ℝ × ℝ × (ℕ → Fin 2) | 1 < u.1 ∧ 1 < u.2.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
  have hb : ContinuousAt
      (fun z ↦ doubleBaseEval (g z).1 (g z).2.1 (g z).2.2) ((q₀, q₁, a, b), t) :=
    (continuousOn_doubleBaseEval.continuousAt
      (hopen_db.mem_nhds ⟨Real.one_lt_rpow hq₀ ht, Real.one_lt_rpow hq₁ ht⟩)).comp hg
  have ha : ContinuousAt
      (fun z ↦ doubleBaseEval (h z).1 (h z).2.1 (h z).2.2) ((q₀, q₁, a, b), t) :=
    (continuousOn_doubleBaseEval.continuousAt
      (hopen_db.mem_nhds ⟨Real.one_lt_rpow hq₀ ht, Real.one_lt_rpow hq₁ ht⟩)).comp hh
  change ContinuousAt (fun z ↦ (doubleBaseEval (g z).1 (g z).2.1 (g z).2.2 -
    doubleBaseEval (h z).1 (h z).2.1 (h z).2.2) * (z.1.2.1 ^ z.2 - 1)) ((q₀, q₁, a, b), t)
  exact (hb.sub ha).mul (hr₁.sub continuousAt_const)

/-- Uniform large-`t` positivity of `kneadingScaled`: for `1 < q_min`, `q_min ≤ q₀`, `q_min ≤ q₁`,
`a 0 = 0`, `b 0 = 1`, and `Real.log 2 / Real.log q_min + 1 ≤ t`, we have
`0 < kneadingScaled q₀ q₁ a b t`. -/
private theorem kneadingScaled_pos_of_ge_log_two {q_min q₀ q₁ : ℝ} (hq_min : 1 < q_min)
    (hq₀ : q_min ≤ q₀) (hq₁ : q_min ≤ q₁) {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1)
    {t : ℝ} (ht : Real.log 2 / Real.log q_min + 1 ≤ t) :
    0 < kneadingScaled q₀ q₁ a b t := by
  have hlog : 0 < Real.log q_min := Real.log_pos hq_min
  have ht_pos : 0 < t := lt_of_lt_of_le
    (add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg one_le_two) hlog.le) zero_lt_one) ht
  have hlt_t : Real.log 2 / Real.log q_min < t := (lt_add_one _).trans_le ht
  have h2_lt_qmin : 2 < q_min ^ t := by
    rw [div_lt_iff₀ hlog] at hlt_t
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq_min), ← Real.exp_log two_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hq₀t_gt2 : 2 < q₀ ^ t :=
    h2_lt_qmin.trans_le (Real.rpow_le_rpow (zero_lt_one.trans hq_min).le hq₀ ht_pos.le)
  have hq₁t_gt2 : 2 < q₁ ^ t :=
    h2_lt_qmin.trans_le (Real.rpow_le_rpow (zero_lt_one.trans hq_min).le hq₁ ht_pos.le)
  have hq₀1 : 1 < q₀ := hq_min.trans_le hq₀
  have hq₁1 : 1 < q₁ := hq_min.trans_le hq₁
  have hq₀t : 1 < q₀ ^ t := by linarith
  have hq₁t : 1 < q₁ ^ t := by linarith
  rw [kneadingScaled_pos_iff hq₁1 a b ht_pos]
  have ha_le : doubleBaseEval (q₀ ^ t) (q₁ ^ t) a ≤ 1 / (q₀ ^ t * (q₁ ^ t - 1)) := by
    rw [doubleBaseEval_eq_step hq₀t hq₁t a, ha0]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
    rw [mul_comm (q₀ ^ t), ← div_div]
    exact div_le_div_of_nonneg_right (doubleBaseEval_le hq₀t hq₁t _) (by positivity)
  have hb_ge : 1 / (q₁ ^ t) ≤ doubleBaseEval (q₀ ^ t) (q₁ ^ t) b := by
    rw [doubleBaseEval_eq_step hq₀t hq₁t b, hb0]
    simp only [Fin.val_one, Nat.cast_one, baseVal_one]
    exact div_le_div_of_nonneg_right
      (by linarith [doubleBaseEval_nonneg hq₀t hq₁t (shift 1 b)]) (by positivity)
  refine ha_le.trans_lt (lt_of_lt_of_le ?_ hb_ge)
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  nlinarith

/-- Joint continuity of `(q₀, q₁, a, b) ↦ weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)` on
`{p | 1 < p.1 ∧ 1 < p.2.1 ∧ (p.2.2.1, p.2.2.2) ∈ admissiblePairs}`. -/
theorem continuousOn_weightedSubshiftDim_admissiblePairs_joint :
    ContinuousOn
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦
        weightedSubshiftDim (baseInv p.1 p.2.1) (holeShift p.2.2.1 p.2.2.2))
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ (p.2.2.1, p.2.2.2) ∈ admissiblePairs} := by
  let W_joint : Set (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) :=
    {p | 1 < p.1 ∧ 1 < p.2.1 ∧ (p.2.2.1, p.2.2.2) ∈ admissiblePairs}
  rintro ⟨q₀, q₁, a, b⟩ ⟨hq₀, hq₁, hW⟩
  dsimp only at hq₀ hq₁ hW
  obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
  set s := weightedSubshiftDim (baseInv q₀ q₁) (holeShift a b)
  have hs0 : 0 ≤ s := weightedSubshiftDim_nonneg (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁) _
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set q_min := (1 + min q₀ q₁) / 2
  have hq_min1 : 1 < q_min := by simp [q_min]; linarith [lt_min hq₀ hq₁]
  have hq_min_q₀ : q_min < q₀ := by simp [q_min]; linarith [min_le_left q₀ q₁, lt_min hq₀ hq₁]
  have hq_min_q₁ : q_min < q₁ := by simp [q_min]; linarith [min_le_right q₀ q₁, lt_min hq₀ hq₁]
  set T₀ := max (s + ε) (Real.log 2 / Real.log q_min + 1)
  have hsε_pos : 0 < s + ε := by linarith
  have hcpct_pos : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      ∀ t ∈ Icc (s + ε) T₀, 0 < kneadingScaled p.1 p.2.1 p.2.2.1 p.2.2.2 t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have ht_pos : 0 < t := hsε_pos.trans_le ht.1
    exact (continuousAt_kneadingScaled_joint hq₀ hq₁ ht_pos a b).eventually
      (isOpen_Ioi.mem_nhds (kneadingScaled_pos_of_gt hq₀ hq₁ hW
        (max_lt ht_pos (by linarith [ht.1]))))
  have hU_base : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      q_min < p.1 ∧ q_min < p.2.1 :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))).mem_nhds
      ⟨hq_min_q₀, hq_min_q₁⟩
  have hU_upper : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      p ∈ W_joint →
        weightedSubshiftDim (baseInv p.1 p.2.1) (holeShift p.2.2.1 p.2.2.2) < s + ε := by
    filter_upwards [hcpct_pos, hU_base] with p hp_cpct hp_base ⟨hpq₀, hpq₁, hp_adm⟩
    obtain ⟨hpa0, hpb0, _, _⟩ := mem_admissiblePairs_iff.mp hp_adm
    by_contra! hs'_ge
    set s' := weightedSubshiftDim (baseInv p.1 p.2.1) (holeShift p.2.2.1 p.2.2.2)
    have hzero : kneadingScaled p.1 p.2.1 p.2.2.1 p.2.2.2 s' = 0 :=
      kneadingScaled_eq_zero_of_pos hpq₀ hpq₁ hp_adm (hsε_pos.trans_le hs'_ge)
    have hpos_s' : 0 < kneadingScaled p.1 p.2.1 p.2.2.1 p.2.2.2 s' := by
      rcases le_or_gt s' T₀ with hle_T₀ | hgt_T₀
      · exact hp_cpct s' ⟨hs'_ge, hle_T₀⟩
      · exact kneadingScaled_pos_of_ge_log_two hq_min1 hp_base.1.le hp_base.2.le hpa0 hpb0
          ((le_max_right _ _).trans hgt_T₀.le)
    linarith
  have hU_lower : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      p ∈ W_joint →
        s - ε < weightedSubshiftDim (baseInv p.1 p.2.1) (holeShift p.2.2.1 p.2.2.2) := by
    rcases hs0.eq_or_lt with hs_zero | hs_pos
    · refine Eventually.of_forall fun p hpW ↦ ?_
      have hs'_nn := weightedSubshiftDim_nonneg (baseInv_pos hpW.1 hpW.2.1)
        (baseInv_lt_one hpW.1 hpW.2.1) (holeShift p.2.2.1 p.2.2.2)
      linarith
    · obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hne_eval⟩ :=
        exists_doubleBaseEval_rpow_sub_ne hq₀ hq₁ ha0 hb0 hs_pos hε
      have hδ_s : δ < s := hδ_lt.trans_le (min_le_left _ _)
      have hδ_ε : δ < ε := hδ_lt.trans_le (min_le_right _ _)
      have ht₁_pos : 0 < s - δ := sub_pos.mpr hδ_s
      have hK_ne : kneadingScaled q₀ q₁ a b (s - δ) ≠ 0 :=
        mt (kneadingScaled_eq_zero_iff hq₁ a b ht₁_pos).mp hne_eval
      have hcont_at_t₁ : ContinuousAt
          (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦
            kneadingScaled p.1 p.2.1 p.2.2.1 p.2.2.2 (s - δ))
          (q₀, q₁, a, b) :=
        (continuousAt_kneadingScaled_joint hq₀ hq₁ ht₁_pos a b).comp
          (f := fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ (p, s - δ))
          (continuous_id.prodMk continuous_const).continuousAt
      rcases lt_or_gt_of_ne hK_ne with hK_neg | hK_pos
      · filter_upwards [hcont_at_t₁.eventually (isOpen_Iio.mem_nhds hK_neg), hcpct_pos] with
          p hp_neg hp_cpct ⟨hpq₀, hpq₁, hp_adm⟩
        have hp_pos_hi : 0 < kneadingScaled p.1 p.2.1 p.2.2.1 p.2.2.2 (s + ε) :=
          hp_cpct (s + ε) ⟨le_rfl, le_max_left _ _⟩
        obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc (by linarith : s - δ ≤ s + ε)
          ((continuousOn_kneadingScaled_Ioi hpq₀ hpq₁ p.2.2.1 p.2.2.2).mono fun t ht ↦
            ht₁_pos.trans_le ht.1) ⟨hp_neg.le, hp_pos_hi.le⟩
        have ht₀_gt : s - δ < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h ↦ by
          rw [← h] at ht₀_zero; linarith
        have heval_eq : doubleBaseEval (p.1 ^ t₀) (p.2.1 ^ t₀) p.2.2.1 =
            doubleBaseEval (p.1 ^ t₀) (p.2.1 ^ t₀) p.2.2.2 :=
          (kneadingScaled_eq_zero_iff hpq₁ p.2.2.1 p.2.2.2 (ht₁_pos.trans ht₀_gt)).mp ht₀_zero
        have hgr := isGreatest_root_of_exists_rpow_eq hpq₀ hpq₁ hp_adm
          ⟨t₀, ht₁_pos.trans ht₀_gt, heval_eq⟩
        linarith [hgr.2.2 ⟨ht₁_pos.trans ht₀_gt, heval_eq⟩]
      · have hK_s : kneadingScaled q₀ q₁ a b s = 0 :=
          kneadingScaled_eq_zero_of_pos hq₀ hq₁ hW hs_pos
        have hcont_at_s : ContinuousAt
            (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦
              kneadingScaled p.1 p.2.1 p.2.2.1 p.2.2.2 s)
            (q₀, q₁, a, b) :=
          (continuousAt_kneadingScaled_joint hq₀ hq₁ hs_pos a b).comp
            (f := fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ (p, s))
            (continuous_id.prodMk continuous_const).continuousAt
        have hev_t₁ := hcont_at_t₁.eventually (isOpen_Ioi.mem_nhds (half_lt_self hK_pos))
        have hev_s := hcont_at_s.eventually (isOpen_Iio.mem_nhds
          (show kneadingScaled q₀ q₁ a b s < kneadingScaled q₀ q₁ a b (s - δ) / 2 by
            rw [hK_s]; exact half_pos hK_pos))
        filter_upwards [hev_t₁, hev_s] with p hp_t₁ hp_s ⟨hpq₀, hpq₁, hp_adm⟩
        have hs'_gt : s - δ < weightedSubshiftDim (baseInv p.1 p.2.1)
            (holeShift p.2.2.1 p.2.2.2) := by
          by_contra! hs'_le
          linarith [kneadingScaled_mono_of_ge hpq₀ hpq₁ hp_adm ht₁_pos hs'_le
            (by linarith : s - δ ≤ s)]
        linarith
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hU_upper, hU_lower] with p hup hlo hpW
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlo hpW], by linarith [hup hpW]⟩

/-- **Joint continuity of `holeDim` on `admissiblePairs`**:
`(q₀, q₁, a, b) ↦ holeDim q₀ q₁ a b` is jointly continuous on
`{p | 1 < p.1 ∧ 1 < p.2.1 ∧ (p.2.2.1, p.2.2.2) ∈ admissiblePairs}`. -/
theorem continuousOn_holeDim_admissiblePairs_joint :
    ContinuousOn
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ (p.2.2.1, p.2.2.2) ∈ admissiblePairs} := by
  have hmin : ContinuousOn
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦
        min 1 (weightedSubshiftDim (baseInv p.1 p.2.1) (holeShift p.2.2.1 p.2.2.2)))
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ (p.2.2.1, p.2.2.2) ∈ admissiblePairs} :=
    continuousOn_const.inf continuousOn_weightedSubshiftDim_admissiblePairs_joint
  refine hmin.congr fun p ⟨hq₀, hq₁, hW⟩ ↦ ?_
  obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
  exact holeDim_eq_min_one_weightedSubshiftDim hq₀ hq₁ ha0 hb0

/-- **Continuity of `holeDim` on `admissiblePairs`**: for fixed bases `1 < q₀, 1 < q₁`, the
Hausdorff dimension map `(a, b) ↦ holeDim q₀ q₁ a b` is continuous on `admissiblePairs`. -/
theorem continuousOn_holeDim_admissiblePairs {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ContinuousOn (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      admissiblePairs := by
  intro ab hab
  let g : (ℕ → Fin 2) × (ℕ → Fin 2) → ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) :=
    fun x ↦ (q₀, q₁, x)
  have hg : Continuous g :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact ContinuousWithinAt.comp
    (g := fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
    (f := g) (continuousOn_holeDim_admissiblePairs_joint (q₀, q₁, ab) ⟨hq₀, hq₁, hab⟩)
    hg.continuousWithinAt fun _ hx ↦ ⟨hq₀, hq₁, hx⟩

/-- **Continuity of `holeDim` in the bases `(q₀, q₁)`**: for any `a 0 = 0` and `b 0 = 1`, the map
`(q₀, q₁) ↦ holeDim q₀ q₁ a b` is continuous on `{q : ℝ × ℝ | 1 < q.1 ∧ 1 < q.2}`. -/
theorem continuousOn_holeDim_bases {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    ContinuousOn (fun q : ℝ × ℝ ↦ holeDim q.1 q.2 a b) {q | 1 < q.1 ∧ 1 < q.2} := by
  have hW : (leftExt a b, rightExt a b) ∈ admissiblePairs :=
    leftExt_rightExt_mem_admissiblePairs ha0 hb0
  let g : ℝ × ℝ → ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) :=
    fun q ↦ (q.1, q.2, leftExt a b, rightExt a b)
  have hg : Continuous g :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hcont : ContinuousOn
      (fun q : ℝ × ℝ ↦ holeDim q.1 q.2 (leftExt a b) (rightExt a b))
      {q | 1 < q.1 ∧ 1 < q.2} := fun q hq ↦
    ContinuousWithinAt.comp
      (g := fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      (f := g)
      (continuousOn_holeDim_admissiblePairs_joint (q.1, q.2, leftExt a b, rightExt a b)
        ⟨hq.1, hq.2, hW⟩)
      hg.continuousWithinAt fun _ hq' ↦ ⟨hq'.1, hq'.2, hW⟩
  exact hcont.congr fun q _ ↦ (holeDim_leftExt_rightExt q.1 q.2 a b).symm

/-- Fixed-base specialization helper: joint continuity within `S_joint` at `(q₀, q₁, a, b)` implies
fixed-base continuity within `{ab | ab.1 0 = 0 ∧ ab.2 0 = 1}` at `(a, b)`. -/
theorem continuousWithinAt_of_joint {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2}
    (h : ContinuousWithinAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
      (q₀, q₁, a, b)) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (a, b) := by
  let g : (ℕ → Fin 2) × (ℕ → Fin 2) → ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) :=
    fun ab ↦ (q₀, q₁, ab)
  have hg : Continuous g :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact ContinuousWithinAt.comp (g := fun p ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2) (f := g) h
    hg.continuousWithinAt fun _ hab ↦ ⟨hq₀, hq₁, hab.1, hab.2⟩

/-! ### 2. Reduction to `admissiblePairs` -/

/-- **Joint reduction of `holeDim` continuity to `admissiblePairs`**: if `holeDim` is jointly
continuous within `{p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}` at every point whose
endpoint pair belongs to `admissiblePairs`, then `holeDim` is jointly continuous on all of
`{p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}`. -/
theorem continuousOn_holeDim_joint_of_admissiblePairs
    (hW_cont : ∀ q₀ q₁ : ℝ, 1 < q₀ → 1 < q₁ → ∀ a b : ℕ → Fin 2, (a, b) ∈ admissiblePairs →
      ContinuousWithinAt
        (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
        {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
        (q₀, q₁, a, b)) :
    ContinuousOn
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1} := by
  let S_joint : Set (ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2)) :=
    {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
  rintro ⟨q₀, q₁, a, b⟩ ⟨hq₀, hq₁, ha0, hb0⟩
  dsimp only at hq₀ hq₁ ha0 hb0
  by_cases ha : a ∈ holeShift a b
  · by_cases hb : b ∈ holeShift a b
    · exact hW_cont q₀ q₁ hq₀ hq₁ a b ⟨ha0, hb0, ha, hb⟩
    · have hb_eq : holeShift a b = holeShift a (rightExt a b) :=
        (eventually_holeShift_eq_rightExt hb).self_of_nhds
      have hW_r : (a, rightExt a b) ∈ admissiblePairs :=
        ⟨ha0, rightExt_zero_of_one hb0, hb_eq ▸ ha, hb_eq ▸ rightExt_mem_holeShift a b⟩
      let proj : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) → ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) :=
        fun p ↦ (p.1, p.2.1, p.2.2.1, rightExt a b)
      have hproj_cont : Continuous proj :=
        continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (((continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk continuous_const))
      have hcomp : ContinuousWithinAt
          (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦
            holeDim p.1 p.2.1 p.2.2.1 (rightExt a b)) S_joint (q₀, q₁, a, b) :=
        ContinuousWithinAt.comp (g := fun p ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2) (f := proj)
          (hW_cont q₀ q₁ hq₀ hq₁ a (rightExt a b) hW_r) hproj_cont.continuousWithinAt
          fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, rightExt_zero_of_one hb0⟩
      refine hcomp.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
        (((continuous_snd.comp continuous_snd).continuousAt
          (x := (q₀, q₁, a, b))).eventually (eventually_holeShift_eq_rightExt hb) |>.mono
            fun p (hp : holeShift p.2.2.1 p.2.2.2 = holeShift p.2.2.1 (rightExt a b)) ↦ by
              change holeDim p.1 p.2.1 p.2.2.1 p.2.2.2 = holeDim p.1 p.2.1 p.2.2.1 (rightExt a b)
              rw [holeDim_def, holeDim_def, hp])) (by
                change holeDim q₀ q₁ a b = holeDim q₀ q₁ a (rightExt a b)
                rw [holeDim_def, holeDim_def, hb_eq])
  · by_cases hb : b ∈ holeShift a b
    · have ha_eq : holeShift a b = holeShift (leftExt a b) b :=
        (eventually_holeShift_eq_leftExt ha).self_of_nhds
      have hW_l : (leftExt a b, b) ∈ admissiblePairs :=
        ⟨leftExt_zero_of_zero ha0, hb0, ha_eq ▸ leftExt_mem_holeShift a b, ha_eq ▸ hb⟩
      let proj : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) → ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) :=
        fun p ↦ (p.1, p.2.1, leftExt a b, p.2.2.2)
      have hproj_cont : Continuous proj :=
        continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      have hcomp : ContinuousWithinAt
          (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦
            holeDim p.1 p.2.1 (leftExt a b) p.2.2.2) S_joint (q₀, q₁, a, b) :=
        ContinuousWithinAt.comp (g := fun p ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2) (f := proj)
          (hW_cont q₀ q₁ hq₀ hq₁ (leftExt a b) b hW_l) hproj_cont.continuousWithinAt
          fun p hp ↦ ⟨hp.1, hp.2.1, leftExt_zero_of_zero ha0, hp.2.2.2⟩
      refine hcomp.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
        (((continuous_snd.comp continuous_snd).continuousAt
          (x := (q₀, q₁, a, b))).eventually (eventually_holeShift_eq_leftExt ha) |>.mono
            fun p (hp : holeShift p.2.2.1 p.2.2.2 = holeShift (leftExt a b) p.2.2.2) ↦ by
              change holeDim p.1 p.2.1 p.2.2.1 p.2.2.2 = holeDim p.1 p.2.1 (leftExt a b) p.2.2.2
              rw [holeDim_def, holeDim_def, hp])) (by
                change holeDim q₀ q₁ a b = holeDim q₀ q₁ (leftExt a b) b
                rw [holeDim_def, holeDim_def, ha_eq])
    · let qproj : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) → ℝ × ℝ := fun p ↦ (p.1, p.2.1)
      have hqproj : Continuous qproj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
      have hbase_cont : ContinuousWithinAt
          (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 a b)
          S_joint (q₀, q₁, a, b) :=
        ContinuousWithinAt.comp (g := fun q : ℝ × ℝ ↦ holeDim q.1 q.2 a b) (f := qproj)
          ((continuousOn_holeDim_bases ha0 hb0) (q₀, q₁) ⟨hq₀, hq₁⟩)
          hqproj.continuousWithinAt fun _ hp ↦ ⟨hp.1, hp.2.1⟩
      refine hbase_cont.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
        (((continuous_snd.comp continuous_snd).continuousAt
          (x := (q₀, q₁, a, b))).eventually (eventually_holeShift_eq_of_notMem ha hb) |>.mono
            fun p (hp : holeShift p.2.2.1 p.2.2.2 = holeShift a b) ↦ by
              change holeDim p.1 p.2.1 p.2.2.1 p.2.2.2 = holeDim p.1 p.2.1 a b
              rw [holeDim_def, holeDim_def, hp])) rfl

/-- **Reduction of fixed-base `holeDim` continuity to `admissiblePairs`**: for fixed bases
`1 < q₀, 1 < q₁`, if `(a, b) ↦ holeDim q₀ q₁ a b` is continuous within
`{ab | ab.1 0 = 0 ∧ ab.2 0 = 1}` at every `(a, b) ∈ admissiblePairs`, then it is continuous on all
of `{ab | ab.1 0 = 0 ∧ ab.2 0 = 1}`. -/
theorem continuousOn_holeDim_of_continuousWithinAt_admissiblePairs {q₀ q₁ : ℝ}
    (hW_cont : ∀ a b : ℕ → Fin 2, (a, b) ∈ admissiblePairs →
      ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
        {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (a, b)) :
    ContinuousOn (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} := by
  let S_ab : Set ((ℕ → Fin 2) × (ℕ → Fin 2)) := {ab | ab.1 0 = 0 ∧ ab.2 0 = 1}
  rintro ⟨a, b⟩ ⟨ha0, hb0⟩
  dsimp only at ha0 hb0
  by_cases ha : a ∈ holeShift a b
  · by_cases hb : b ∈ holeShift a b
    · exact hW_cont a b ⟨ha0, hb0, ha, hb⟩
    · have hb_eq : holeShift a b = holeShift a (rightExt a b) :=
        (eventually_holeShift_eq_rightExt hb).self_of_nhds
      have hW_r : (a, rightExt a b) ∈ admissiblePairs :=
        ⟨ha0, rightExt_zero_of_one hb0, hb_eq ▸ ha, hb_eq ▸ rightExt_mem_holeShift a b⟩
      have hcomp : ContinuousWithinAt
          (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 (rightExt a b)) S_ab (a, b) :=
        ContinuousWithinAt.comp (g := fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
          (f := fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ (ab.1, rightExt a b))
          (hW_cont a (rightExt a b) hW_r)
          (continuous_fst.prodMk continuous_const).continuousWithinAt
          (fun ab hab ↦ ⟨hab.1, rightExt_zero_of_one hb0⟩)
      refine hcomp.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
        ((eventually_holeShift_eq_rightExt hb).mono fun ab hab ↦ by
          change holeDim q₀ q₁ ab.1 ab.2 = holeDim q₀ q₁ ab.1 (rightExt a b)
          rw [holeDim_def, holeDim_def, hab])) (by
            change holeDim q₀ q₁ a b = holeDim q₀ q₁ a (rightExt a b)
            rw [holeDim_def, holeDim_def, hb_eq])
  · by_cases hb : b ∈ holeShift a b
    · have ha_eq : holeShift a b = holeShift (leftExt a b) b :=
        (eventually_holeShift_eq_leftExt ha).self_of_nhds
      have hW_l : (leftExt a b, b) ∈ admissiblePairs :=
        ⟨leftExt_zero_of_zero ha0, hb0, ha_eq ▸ leftExt_mem_holeShift a b, ha_eq ▸ hb⟩
      have hcomp : ContinuousWithinAt
          (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ (leftExt a b) ab.2) S_ab (a, b) :=
        ContinuousWithinAt.comp (g := fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
          (f := fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ (leftExt a b, ab.2))
          (hW_cont (leftExt a b) b hW_l)
          (continuous_const.prodMk continuous_snd).continuousWithinAt
          (fun ab hab ↦ ⟨leftExt_zero_of_zero ha0, hab.2⟩)
      refine hcomp.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
        ((eventually_holeShift_eq_leftExt ha).mono fun ab hab ↦ by
          change holeDim q₀ q₁ ab.1 ab.2 = holeDim q₀ q₁ (leftExt a b) ab.2
          rw [holeDim_def, holeDim_def, hab])) (by
            change holeDim q₀ q₁ a b = holeDim q₀ q₁ (leftExt a b) b
            rw [holeDim_def, holeDim_def, ha_eq])
    · exact continuousWithinAt_const.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
        ((eventually_holeShift_eq_of_notMem ha hb).mono fun ab hab ↦ by
          change holeDim q₀ q₁ ab.1 ab.2 = holeDim q₀ q₁ a b
          rw [holeDim_def, holeDim_def, hab])) rfl

end Papers.arxiv_2509_04227
