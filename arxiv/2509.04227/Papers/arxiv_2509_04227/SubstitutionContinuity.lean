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

public import Papers.arxiv_2509_04227.AdmissibleContinuity
public import Papers.arxiv_2509_04227.RenormTogether

/-!
# Joint Continuity of Hausdorff Dimension and Entropy for Binary Hole Subshifts

This module establishes the substitution bracketing criterion, outer
`admissiblePairs` approximation, continuity in the non-overlapping and
overlapping shift renormalization regimes, and
the main joint and fixed-base continuity theorems for `holeDim` and
`holeEntropy` in Lu, Steiner, and Zou (`arXiv:2509.04227`).

## Main declarations

* `continuousWithinAt_holeDim_joint_of_subst_sandwich`,
  `continuousWithinAt_holeDim_of_subst_sandwich`.
* `continuousAt_leftExt_rightExt_of_admissible_outer`,
  `continuousWithinAt_holeDim_joint_of_admissible_outer`,
  `continuousWithinAt_holeDim_of_admissible_outer`.
* `continuousWithinAt_holeDim_joint_of_nontogether`,
  `continuousWithinAt_holeDim_of_nontogether`.
* `continuousWithinAt_holeDim_joint_of_together`,
  `continuousWithinAt_holeDim_of_together`.
* `continuousOn_holeDim_joint`, `continuousOn_holeDim`,
  `continuousOn_holeEntropy`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  - : `continuousWithinAt_holeDim_of_subst_sandwich`,
    `continuousWithinAt_holeDim_joint_of_subst_sandwich`.
  - : `continuousAt_leftExt_rightExt_of_admissible_outer`,
    `continuousWithinAt_holeDim_of_admissible_outer`,
    `continuousWithinAt_holeDim_joint_of_admissible_outer`.
  - : `continuousWithinAt_holeDim_of_nontogether`,
    `continuousWithinAt_holeDim_joint_of_nontogether`.
  - : `continuousWithinAt_holeDim_of_together`,
    `continuousWithinAt_holeDim_joint_of_together`.
  - : `continuousOn_holeDim`, `continuousOn_holeDim_joint`,
    `continuousOn_holeEntropy`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory PiNat Set SymbolicDynamics.FullShift
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_04227

/-! ### 3. Substitution bracketing and outer `W`-approximation -/

/-- Uniform full-shift substitution dimension decay: for any `1 < q_min` and `0 < η`, there exists
`L : ℕ` such that for every `q₀ ≥ q_min`, `q₁ ≥ q_min`, and every binary substitution `φ` with
`L ≤ (φ.evalWord [0, 1]).length`,
`holeDim q₀ q₁ (φ.evalSeq (prependWord [0] oneSeq)) (φ.evalSeq (prependWord [1] zeroSeq)) -
  holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ≤ η`. -/
private theorem exists_subst_holeDim_diff_le {q_min η : ℝ} (hq_min : 1 < q_min) (hη : 0 < η) :
    ∃ L : ℕ, ∀ {q₀ q₁ : ℝ}, q_min ≤ q₀ → q_min ≤ q₁ → ∀ φ : BinSubst,
      L ≤ (φ.evalWord [0, 1]).length →
      holeDim q₀ q₁ (φ.evalSeq (prependWord [0] oneSeq)) (φ.evalSeq (prependWord [1] zeroSeq)) -
        holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ≤ η := by
  have hq_min_pos : 0 < q_min := zero_lt_one.trans hq_min
  have hr_lt1 : q_min ^ (-η) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq_min (neg_lt_zero.mpr hη)
  have hr_pos : 0 < q_min ^ (-η) := Real.rpow_pos_of_pos hq_min_pos _
  have htend : Tendsto (fun M : ℕ ↦ (q_min ^ (-η)) ^ M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
  obtain ⟨M, hM_lt⟩ := (htend.eventually (gt_mem_nhds (sub_pos.mpr hr_lt1))).exists
  refine ⟨2 * max 1 M, fun {q₀ q₁} hq₀_ge hq₁_ge φ hlen ↦ ?_⟩
  have hq₀ : 1 < q₀ := hq_min.trans_le hq₀_ge
  have hq₁ : 1 < q₁ := hq_min.trans_le hq₁_ge
  have ha01 : prependWord [0] oneSeq 0 = 0 := by rw [prependWord_apply_of_lt (by simp)]; rfl
  have hb10 : prependWord [1] zeroSeq 0 = 1 := by rw [prependWord_apply_of_lt (by simp)]; rfl
  have hdiff_le := (holeDim_evalSeq_sub_le hq₀ hq₁ φ ha01 hb10).trans
    (toReal_dimH_image_evalSeq_le_holeDim hq₀ hq₁ φ _ _)
  set Q₀ := doubleBaseSubstBase q₀ q₁ φ.w0
  set Q₁ := doubleBaseSubstBase q₀ q₁ φ.w1
  have hw0_ne : φ.w0 ≠ [] := by simpa [φ.word_def] using φ.word_ne_nil 0
  have hw1_ne : φ.w1 ≠ [] := by simpa [φ.word_def] using φ.word_ne_nil 1
  have hQ₀ : 1 < Q₀ := one_lt_doubleBaseSubstBase hq₀ hq₁ hw0_ne
  have hQ₁ : 1 < Q₁ := one_lt_doubleBaseSubstBase hq₀ hq₁ hw1_ne
  refine hdiff_le.trans ((holeDim_le_weightedSubshiftDim hQ₀ hQ₁ _ _).trans ?_)
  rw [holeShift_prependWord_0_oneSeq_1_zeroSeq]
  set s := weightedSubshiftDim (baseInv Q₀ Q₁) (univ : Set (ℕ → Fin 2))
  have hs_eq : Q₀ ^ (-s) + Q₁ ^ (-s) = 1 := (weightedSubshiftDim_baseInv_univ_iff hQ₀ hQ₁).mp rfl
  have hQ_bound : ∀ w : List (Fin 2),
      (doubleBaseSubstBase q₀ q₁ w) ^ (-η) ≤ (q_min ^ (-η)) ^ w.length := fun w ↦ by
    have hw_pos : 0 < wordWeight (baseInv q₀ q₁) w := wordWeight_pos (baseInv_pos hq₀ hq₁) w
    have hw_le : wordWeight (baseInv q₀ q₁) w ≤ (q_min⁻¹) ^ w.length := by
      calc wordWeight (baseInv q₀ q₁) w
          ≤ (Finset.univ.sup' Finset.univ_nonempty (baseInv q₀ q₁)) ^ w.length :=
            wordWeight_le_pow_sup (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) w
        _ ≤ (q_min⁻¹) ^ w.length := by
            refine pow_le_pow_left₀
              ((baseInv_pos hq₀ hq₁ 0).le.trans (Finset.le_sup' _ (Finset.mem_univ 0)))
              ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_) _
            fin_cases i
            · exact inv_anti₀ hq_min_pos hq₀_ge
            · exact inv_anti₀ hq_min_pos hq₁_ge
    calc (doubleBaseSubstBase q₀ q₁ w) ^ (-η)
        = (wordWeight (baseInv q₀ q₁) w) ^ η := by
          rw [doubleBaseSubstBase_def, Real.inv_rpow hw_pos.le, Real.rpow_neg hw_pos.le, inv_inv]
      _ ≤ ((q_min⁻¹) ^ w.length) ^ η := Real.rpow_le_rpow hw_pos.le hw_le hη.le
      _ = (q_min ^ (-η)) ^ w.length := by
          rw [← Real.rpow_natCast (q_min ^ (-η)), ← Real.rpow_mul hq_min_pos.le,
            ← Real.rpow_natCast (q_min⁻¹), ← Real.rpow_mul (inv_nonneg.mpr hq_min_pos.le),
            Real.inv_rpow hq_min_pos.le, ← Real.rpow_neg hq_min_pos.le]
          congr 1; ring
  have hlen_sum : 2 * max 1 M ≤ φ.w0.length + φ.w1.length := by
    simpa [BinSubst.evalWord_cons, BinSubst.evalWord_nil, BinSubst.word_zero, BinSubst.word_one]
      using hlen
  have hw0_pos : 1 ≤ φ.w0.length := List.length_pos_of_ne_nil hw0_ne
  have hw1_pos : 1 ≤ φ.w1.length := List.length_pos_of_ne_nil hw1_ne
  have hsum_lt1 : Q₀ ^ (-η) + Q₁ ^ (-η) < 1 := by
    rcases le_or_gt (max 1 M) φ.w0.length with hw0_ge | hw0_lt
    · have hp0 := pow_le_pow_of_le_one hr_pos.le hr_lt1.le ((le_max_right 1 M).trans hw0_ge)
      have hp1 : (q_min ^ (-η)) ^ φ.w1.length ≤ q_min ^ (-η) := by
        simpa using pow_le_pow_of_le_one hr_pos.le hr_lt1.le hw1_pos
      linarith [hQ_bound φ.w0, hQ_bound φ.w1]
    · have hw1_ge : max 1 M ≤ φ.w1.length := by omega
      have hp0 : (q_min ^ (-η)) ^ φ.w0.length ≤ q_min ^ (-η) := by
        simpa using pow_le_pow_of_le_one hr_pos.le hr_lt1.le hw0_pos
      have hp1 := pow_le_pow_of_le_one hr_pos.le hr_lt1.le ((le_max_right 1 M).trans hw1_ge)
      linarith [hQ_bound φ.w0, hQ_bound φ.w1]
  by_contra! hgt_η
  linarith [Real.rpow_le_rpow_of_exponent_le hQ₀.le (show -s ≤ -η by linarith),
    Real.rpow_le_rpow_of_exponent_le hQ₁.le (show -s ≤ -η by linarith)]

/-- Pointwise sandwich bound for a single binary substitution `φ`: whenever
`φ(0^∞) ≼ a' ≼ φ(01^∞)` and `φ(10^∞) ≼ b' ≼ φ(1^∞)`, `holeDim q₀ q₁ a' b'` lies between
`holeDim q₀ q₁ (φ(0^∞)) (φ(1^∞))` and `holeDim q₀ q₁ (φ(01^∞)) (φ(10^∞))`. -/
private theorem holeDim_sandwich_of_subst (q₀ q₁ : ℝ) (φ : BinSubst) {a' b' : ℕ → Fin 2}
    (ha_lo : toLex (φ.evalSeq zeroSeq) ≤ toLex a')
    (ha_hi : toLex a' ≤ toLex (φ.evalSeq (prependWord [0] oneSeq)))
    (hb_lo : toLex (φ.evalSeq (prependWord [1] zeroSeq)) ≤ toLex b')
    (hb_hi : toLex b' ≤ toLex (φ.evalSeq oneSeq)) :
    holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ≤ holeDim q₀ q₁ a' b' ∧
      holeDim q₀ q₁ a' b' ≤
        holeDim q₀ q₁ (φ.evalSeq (prependWord [0] oneSeq))
          (φ.evalSeq (prependWord [1] zeroSeq)) :=
  ⟨holeDim_mono (holeShift_mono ha_lo hb_hi), holeDim_mono (holeShift_mono ha_hi hb_lo)⟩

/-- Uniform local sandwich estimate for a single substitution `φ` with
`L ≤ (φ.evalWord [0, 1]).length`: for `(q₀, q₁, a, b)` with `φ(0^∞) ≺ a ≼ φ(01^∞)` and
`φ(10^∞) ≺ b ≺ φ(1^∞)`, eventually for `p` near `(q₀, q₁, a, b)`, every `p` satisfying
`p.2.2.1 ≼ φ(01^∞)` satisfies
`dist (holeDim p.1 p.2.1 p.2.2.1 p.2.2.2) (holeDim q₀ q₁ a b) < ε`. -/
private theorem eventually_dist_holeDim_lt_of_subst_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {a b : ℕ → Fin 2} {ε : ℝ} (hε : 0 < ε) (φ : BinSubst)
    (hdiff : ∀ {q'₀ q'₁ : ℝ}, (1 + min q₀ q₁) / 2 ≤ q'₀ → (1 + min q₀ q₁) / 2 ≤ q'₁ →
      holeDim q'₀ q'₁ (φ.evalSeq (prependWord [0] oneSeq)) (φ.evalSeq (prependWord [1] zeroSeq)) -
        holeDim q'₀ q'₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) ≤ ε / 4)
    (ha_lo : toLex (φ.evalSeq zeroSeq) < toLex a)
    (ha_hi : toLex a ≤ toLex (φ.evalSeq (prependWord [0] oneSeq)))
    (hb_lo : toLex (φ.evalSeq (prependWord [1] zeroSeq)) < toLex b)
    (hb_hi : toLex b < toLex (φ.evalSeq oneSeq)) :
    ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      toLex p.2.2.1 ≤ toLex (φ.evalSeq (prependWord [0] oneSeq)) →
      dist (holeDim p.1 p.2.1 p.2.2.1 p.2.2.2) (holeDim q₀ q₁ a b) < ε := by
  set q_min := (1 + min q₀ q₁) / 2
  have hq_min_q₀ : q_min < q₀ := by simp [q_min]; linarith [min_le_left q₀ q₁, lt_min hq₀ hq₁]
  have hq_min_q₁ : q_min < q₁ := by simp [q_min]; linarith [min_le_right q₀ q₁, lt_min hq₀ hq₁]
  have h0_zero : φ.evalSeq zeroSeq 0 = 0 := by simp
  have h1_one : φ.evalSeq oneSeq 0 = 1 := by simp
  have hev_base : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      dist (holeDim p.1 p.2.1 (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq))
        (holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq)) < ε / 4 := by
    have hcont_q : ContinuousAt
        (fun q : ℝ × ℝ ↦ holeDim q.1 q.2 (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq)) (q₀, q₁) :=
      (continuousOn_holeDim_bases h0_zero h1_one).continuousAt
        (((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hq₀, hq₁⟩)
    have hnhds := Metric.tendsto_nhds.mp hcont_q (ε / 4) (by linarith)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnhds
    rcases hnhds with ⟨U, hU, V, hV, hUV⟩
    have hc0 : Continuous (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.1) := continuous_fst
    have hc1 : Continuous (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.1) :=
      continuous_fst.comp continuous_snd
    filter_upwards [hc0.continuousAt.preimage_mem_nhds hU,
      hc1.continuousAt.preimage_mem_nhds hV] with p hp0 hp1
    exact hUV hp0 hp1
  have hev_qmin : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      q_min < p.1 ∧ q_min < p.2.1 := by
    have hc0 : Continuous (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.1) := continuous_fst
    have hc1 : Continuous (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.1) :=
      continuous_fst.comp continuous_snd
    exact Filter.Eventually.and
      ((hc0.continuousAt (x := (q₀, q₁, a, b))).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hq_min_q₀))
      ((hc1.continuousAt (x := (q₀, q₁, a, b))).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hq_min_q₁))
  have hev_a_lo : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      toLex (φ.evalSeq zeroSeq) < toLex p.2.2.1 := by
    have hc : Continuous (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_Ioi_toLex _).mem_nhds ha_lo)
  have hev_b : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      toLex (φ.evalSeq (prependWord [1] zeroSeq)) < toLex p.2.2.2 ∧
        toLex p.2.2.2 < toLex (φ.evalSeq oneSeq) := by
    have hc : Continuous (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_lexOpenInterval _ _).mem_nhds ⟨hb_lo, hb_hi⟩)
  filter_upwards [hev_base, hev_qmin, hev_a_lo, hev_b] with p hp_base hp_qmin hp_a_lo hp_b hp_a_hi
  obtain ⟨h0_le_ab, hab_le_1⟩ :=
    holeDim_sandwich_of_subst q₀ q₁ φ ha_lo.le ha_hi hb_lo.le hb_hi.le
  obtain ⟨h0_le_p, hp_le_1⟩ :=
    holeDim_sandwich_of_subst p.1 p.2.1 φ hp_a_lo.le hp_a_hi hp_b.1.le hp_b.2.le
  have hdiff_ab := hdiff hq_min_q₀.le hq_min_q₁.le
  have hdiff_p := hdiff hp_qmin.1.le hp_qmin.2.le
  rw [Real.dist_eq, abs_lt] at hp_base ⊢
  constructor <;> linarith [hp_base.1, hp_base.2]

/-- **Joint continuity from strict substitution bracketing**: if `1 < q₀, 1 < q₁` and for every
`L : ℕ` there exists `φ : BinSubst` with `L ≤ (φ.evalWord [0, 1]).length` and
`φ(0^∞) ≺ a ≺ φ(01^∞)`, `φ(10^∞) ≺ b ≺ φ(1^∞)`, then `holeDim` is jointly continuous within
`S_joint` at `(q₀, q₁, a, b)`. -/
theorem continuousWithinAt_holeDim_joint_of_exists_subst_sandwich {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {a b : ℕ → Fin 2}
    (hbr : ∀ L : ℕ, ∃ φ : BinSubst, L ≤ (φ.evalWord [0, 1]).length ∧
      toLex (φ.evalSeq zeroSeq) < toLex a ∧
      toLex a < toLex (φ.evalSeq (prependWord [0] oneSeq)) ∧
      toLex (φ.evalSeq (prependWord [1] zeroSeq)) < toLex b ∧
      toLex b < toLex (φ.evalSeq oneSeq)) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
      (q₀, q₁, a, b) := by
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  set q_min := (1 + min q₀ q₁) / 2
  have hq_min1 : 1 < q_min := by simp [q_min]; linarith [lt_min hq₀ hq₁]
  obtain ⟨L, hL_diff⟩ := exists_subst_holeDim_diff_le hq_min1 (by linarith : 0 < ε / 4)
  obtain ⟨φ, hφ_len, ha_lo, ha_hi, hb_lo, hb_hi⟩ := hbr L
  have hev := eventually_dist_holeDim_lt_of_subst_one hq₀ hq₁ hε φ
    (fun h0 h1 ↦ hL_diff h0 h1 φ hφ_len) ha_lo ha_hi.le hb_lo hb_hi
  have hc_p1 : Continuous fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hev_a_hi : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
      toLex p.2.2.1 < toLex (φ.evalSeq (prependWord [0] oneSeq)) :=
    ((isOpen_Iio_toLex _).preimage hc_p1).mem_nhds ha_hi
  filter_upwards [hev, hev_a_hi] with p hp hp_hi
  exact hp hp_hi.le

/-- **Joint continuity from a sequence of bracketing substitutions**: if `1 < q₀, 1 < q₁` and a
sequence `φ : ℕ → BinSubst` has `Tendsto (fun k ↦ ((φ k).evalWord [0, 1]).length) atTop atTop`
and brackets `φ_k(0^∞) ≺ a ≺ φ_k(01^∞)` and `φ_k(10^∞) ≺ b ≺ φ_k(1^∞)` for all `k`, then
`holeDim` is jointly continuous within `{p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}`
at `(q₀, q₁, a, b)`. -/
theorem continuousWithinAt_holeDim_joint_of_subst_sandwich {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {a b : ℕ → Fin 2} (φ : ℕ → BinSubst)
    (hlen : Tendsto (fun k ↦ ((φ k).evalWord [0, 1]).length) atTop atTop)
    (hbr : ∀ k, toLex ((φ k).evalSeq zeroSeq) < toLex a ∧
      toLex a < toLex ((φ k).evalSeq (prependWord [0] oneSeq)) ∧
      toLex ((φ k).evalSeq (prependWord [1] zeroSeq)) < toLex b ∧
      toLex b < toLex ((φ k).evalSeq oneSeq)) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
      (q₀, q₁, a, b) :=
  continuousWithinAt_holeDim_joint_of_exists_subst_sandwich hq₀ hq₁ fun L ↦ by
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp hlen L).exists
    exact ⟨φ k, hk, hbr k⟩

/-- **Continuity from a sequence of bracketing substitutions**: for `1 < q₀, 1 < q₁`, if
`φ : ℕ → BinSubst` has unbounded `((φ k).evalWord [0, 1]).length` and brackets
`φ_k(0^∞) ≺ a ≺ φ_k(01^∞)`, `φ_k(10^∞) ≺ b ≺ φ_k(1^∞)` for all `k`, then
`(a', b') ↦ holeDim q₀ q₁ a' b'` is continuous within `{ab | ab.1 0 = 0 ∧ ab.2 0 = 1}` at
`(a, b)`. -/
theorem continuousWithinAt_holeDim_of_subst_sandwich {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (φ : ℕ → BinSubst)
    (hlen : ¬ BddAbove (range fun k ↦ ((φ k).evalWord [0, 1]).length))
    (hbr : ∀ k, toLex ((φ k).evalSeq zeroSeq) < toLex a ∧
      toLex a < toLex ((φ k).evalSeq (prependWord [0] oneSeq)) ∧
      toLex ((φ k).evalSeq (prependWord [1] zeroSeq)) < toLex b ∧
      toLex b < toLex ((φ k).evalSeq oneSeq)) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (a, b) := by
  have hex : ∀ L : ℕ, ∃ ψ : BinSubst, L ≤ (ψ.evalWord [0, 1]).length ∧
      toLex (ψ.evalSeq zeroSeq) < toLex a ∧
      toLex a < toLex (ψ.evalSeq (prependWord [0] oneSeq)) ∧
      toLex (ψ.evalSeq (prependWord [1] zeroSeq)) < toLex b ∧
      toLex b < toLex (ψ.evalSeq oneSeq) := fun L ↦ by
    rw [not_bddAbove_iff] at hlen
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hlen L
    exact ⟨φ k, hk.le, hbr k⟩
  exact continuousWithinAt_of_joint hq₀ hq₁
    (continuousWithinAt_holeDim_joint_of_exists_subst_sandwich hq₀ hq₁ hex)

/-- **Continuity of `(leftExt, rightExt)` from outer admissible approximations**: if
`(a, b) ∈ admissiblePairs` and every neighborhood of `(a, b)` contains `(a', b') ∈ admissiblePairs`
with `a' ≺ a` and `b ≺ b'`, then `p ↦ (leftExt p.1 p.2, rightExt p.1 p.2)` is continuous at
`(a, b)`. -/
theorem continuousAt_leftExt_rightExt_of_admissible_outer {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs)
    (houter : ∀ U ∈ 𝓝 (a, b),
      ∃ p ∈ U ∩ admissiblePairs, toLex p.1 < toLex a ∧ toLex b < toLex p.2) :
    ContinuousAt (fun p : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ (leftExt p.1 p.2, rightExt p.1 p.2))
      (a, b) := by
  obtain ⟨_, _, ha_mem, hb_mem⟩ := mem_admissiblePairs_iff.mp hW
  have hl_eq : leftExt a b = a := leftExt_eq_self_iff.mpr ha_mem
  have hr_eq : rightExt a b = b := rightExt_eq_self_iff.mpr hb_mem
  have h1 : ContinuousAt (fun p : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ leftExt p.1 p.2) (a, b) := by
    rw [ContinuousAt, hl_eq, tendsto_pi_nhds]; intro n
    have hcyl : wordCylinder (prefixList a (n + 1)) ∈ 𝓝 a :=
      (isOpen_wordCylinder _).mem_nhds
        (mem_wordCylinder_iff.mpr fun i hi ↦ (getElem_prefixList a (n + 1) i hi).symm)
    obtain ⟨⟨a', b'⟩, ⟨⟨ha'_cyl, _⟩, hW'⟩, ha'_lt, hb'_gt⟩ :=
      houter (wordCylinder (prefixList a (n + 1)) ×ˢ univ) (prod_mem_nhds hcyl univ_mem)
    obtain ⟨_, _, ha'_mem, _⟩ := mem_admissiblePairs_iff.mp hW'
    have hU : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
        p.1 ∈ wordCylinder (prefixList a (n + 1)) ∧ toLex a' < toLex p.1 ∧
          toLex p.2 < toLex b' :=
      Filter.Eventually.and (continuous_fst.continuousAt.eventually hcyl)
        (Filter.Eventually.and
          (continuous_fst.continuousAt.eventually ((isOpen_Ioi_toLex a').mem_nhds ha'_lt))
          (continuous_snd.continuousAt.eventually ((isOpen_Iio_toLex b').mem_nhds hb'_gt)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU] with p ⟨hp1_cyl, ha'_lt_p1, hp2_lt_b'⟩
    have hl_pre := prefix_eq_of_toLex_le_of_prefix_eq
      (le_toLex_leftExt ((holeShift_mono ha'_lt_p1.le hp2_lt_b'.le) ha'_mem) ha'_lt_p1.le)
      (toLex_leftExt_le p.1 p.2) (fun j hj ↦
        (mem_wordCylinder_iff.mp ha'_cyl j (by rw [length_prefixList]; exact hj)).trans
          (mem_wordCylinder_iff.mp hp1_cyl j (by rw [length_prefixList]; exact hj)).symm)
      n (by omega)
    exact ((mem_wordCylinder_iff.mp ha'_cyl n (by simp)).trans
      (getElem_prefixList a (n + 1) n _)).symm.trans hl_pre.symm
  have h2 : ContinuousAt (fun p : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ rightExt p.1 p.2) (a, b) := by
    rw [ContinuousAt, hr_eq, tendsto_pi_nhds]; intro n
    have hcyl : wordCylinder (prefixList b (n + 1)) ∈ 𝓝 b :=
      (isOpen_wordCylinder _).mem_nhds
        (mem_wordCylinder_iff.mpr fun i hi ↦ (getElem_prefixList b (n + 1) i hi).symm)
    obtain ⟨⟨a', b'⟩, ⟨⟨_, hb'_cyl⟩, hW'⟩, ha'_lt, hb'_gt⟩ :=
      houter (univ ×ˢ wordCylinder (prefixList b (n + 1))) (prod_mem_nhds univ_mem hcyl)
    obtain ⟨_, _, _, hb'_mem⟩ := mem_admissiblePairs_iff.mp hW'
    have hU : ∀ᶠ p : (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (a, b),
        p.2 ∈ wordCylinder (prefixList b (n + 1)) ∧ toLex a' < toLex p.1 ∧ toLex p.2 < toLex b' :=
      Filter.Eventually.and (continuous_snd.continuousAt.eventually hcyl)
        (Filter.Eventually.and
          (continuous_fst.continuousAt.eventually ((isOpen_Ioi_toLex a').mem_nhds ha'_lt))
          (continuous_snd.continuousAt.eventually ((isOpen_Iio_toLex b').mem_nhds hb'_gt)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU] with p ⟨hp2_cyl, ha'_lt_p1, hp2_lt_b'⟩
    have hr_pre := prefix_eq_of_toLex_le_of_prefix_eq (toLex_le_rightExt p.1 p.2)
      (toLex_rightExt_le ((holeShift_mono ha'_lt_p1.le hp2_lt_b'.le) hb'_mem) hp2_lt_b'.le)
      (fun j hj ↦ (mem_wordCylinder_iff.mp hp2_cyl j (by rw [length_prefixList]; exact hj)).trans
        (mem_wordCylinder_iff.mp hb'_cyl j (by rw [length_prefixList]; exact hj)).symm)
      n (by omega)
    exact ((mem_wordCylinder_iff.mp hp2_cyl n (by simp)).trans
      (getElem_prefixList b (n + 1) n _)).symm.trans hr_pre.symm
  exact h1.prodMk h2

/-- **Joint continuity from outer `W`-approximation**: if `(a, b) ∈ admissiblePairs`, `1 < q₀`,
`1 < q₁`, and every neighborhood of `(a, b)` contains `(a', b') ∈ admissiblePairs` with `a' ≺ a`
and `b ≺ b'`, then `holeDim` is jointly continuous within `S_joint` at `(q₀, q₁, a, b)`. -/
theorem continuousWithinAt_holeDim_joint_of_admissible_outer {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (houter : ∀ U ∈ 𝓝 (a, b),
      ∃ p ∈ U ∩ admissiblePairs, toLex p.1 < toLex a ∧ toLex b < toLex p.2) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
      (q₀, q₁, a, b) := by
  obtain ⟨_, _, ha_mem, hb_mem⟩ := mem_admissiblePairs_iff.mp hW
  let extMap : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) → ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) :=
    fun p ↦ (p.1, p.2.1, leftExt p.2.2.1 p.2.2.2, rightExt p.2.2.1 p.2.2.2)
  have hext_at : ContinuousAt extMap (q₀, q₁, a, b) :=
    continuous_fst.continuousAt.prodMk
      ((continuous_fst.comp continuous_snd).continuousAt.prodMk
        (ContinuousAt.comp
          (g := fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ (leftExt ab.1 ab.2, rightExt ab.1 ab.2))
          (f := fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.2)
          (continuousAt_leftExt_rightExt_of_admissible_outer hW houter)
          (continuous_snd.comp continuous_snd).continuousAt))
  have hext_eq : extMap (q₀, q₁, a, b) = (q₀, q₁, a, b) := by
    simp [extMap, leftExt_eq_self_iff.mpr ha_mem, rightExt_eq_self_iff.mpr hb_mem]
  have hcomp : ContinuousWithinAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦
        holeDim p.1 p.2.1 (leftExt p.2.2.1 p.2.2.2) (rightExt p.2.2.1 p.2.2.2))
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
      (q₀, q₁, a, b) := by
    have hW_at := continuousOn_holeDim_admissiblePairs_joint (extMap (q₀, q₁, a, b))
      (hext_eq.symm ▸ ⟨hq₀, hq₁, hW⟩)
    exact ContinuousWithinAt.comp (g := fun p ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2) (f := extMap)
      hW_at hext_at.continuousWithinAt fun p hp ↦
      ⟨hp.1, hp.2.1, leftExt_rightExt_mem_admissiblePairs hp.2.2.1 hp.2.2.2⟩
  exact hcomp.congr (fun p _ ↦ (holeDim_leftExt_rightExt p.1 p.2.1 p.2.2.1 p.2.2.2).symm)
    (holeDim_leftExt_rightExt q₀ q₁ a b).symm

/-- **Continuity from outer `W`-approximation**: for `1 < q₀, 1 < q₁` and
`(a, b) ∈ admissiblePairs`, if every neighborhood of `(a, b)` contains `(a', b') ∈ admissiblePairs`
with `a' ≺ a` and `b ≺ b'`, then `(a', b') ↦ holeDim q₀ q₁ a' b'` is continuous within
`{ab | ab.1 0 = 0 ∧ ab.2 0 = 1}` at `(a, b)`. -/
theorem continuousWithinAt_holeDim_of_admissible_outer {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (houter : ∀ U ∈ 𝓝 (a, b),
      ∃ p ∈ U ∩ admissiblePairs, toLex p.1 < toLex a ∧ toLex b < toLex p.2) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (a, b) :=
  continuousWithinAt_of_joint hq₀ hq₁
    (continuousWithinAt_holeDim_joint_of_admissible_outer hq₀ hq₁ hW houter)

/-! ### 4. Non-overlapping and overlapping renormalization continuity -/

/-- Degenerate-endpoint local vanishing of `holeDim`: if `a 0 = 0, b 0 = 1` and either `a 1 = 0` or
`b 1 = 1`, then `holeDim` vanishes identically in a neighborhood of `(q₀, q₁, a, b)` within
`{p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}`, hence is jointly continuous there. -/
private theorem continuousWithinAt_holeDim_joint_of_degenerate {q₀ q₁ : ℝ}
    {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) (hdeg : a 1 = 0 ∨ b 1 = 1) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
      (q₀, q₁, a, b) := by
  rcases hdeg with ha1 | hb1
  · have hzero_at : holeDim q₀ q₁ a b = 0 := by
      rw [holeDim_def, holeShift_eq_zeroSeq_of_zero_zero ha0 ha1 hb0,
        ((countable_holeShift_zeroSeq hb0).image _).dimH_zero, ENNReal.toReal_zero]
    have hev := ((continuous_snd.comp continuous_snd).continuousAt
      (x := (q₀, q₁, a, b))).eventually (eventually_holeShift_eq_zeroSeq ha0 ha1 hb0)
    have hev_b0 : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        p.2.2.2 0 = 1 :=
      ((continuous_apply 0).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousAt
        (x := (q₀, q₁, a, b)).preimage_mem_nhds
        ((isOpen_discrete ({1} : Set (Fin 2))).mem_nhds (by simpa using hb0))
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds ?_) hzero_at
    filter_upwards [hev, hev_b0] with p hp hpb0
    have hp' : holeShift p.2.2.1 p.2.2.2 = holeShift zeroSeq p.2.2.2 := hp
    rw [holeDim_def, hp', ((countable_holeShift_zeroSeq hpb0).image _).dimH_zero,
      ENNReal.toReal_zero]
  · have hzero_at : holeDim q₀ q₁ a b = 0 := by
      rw [holeDim_def, holeShift_eq_oneSeq_of_one_one ha0 hb0 hb1,
        ((countable_holeShift_oneSeq ha0).image _).dimH_zero, ENNReal.toReal_zero]
    have hev := ((continuous_snd.comp continuous_snd).continuousAt
      (x := (q₀, q₁, a, b))).eventually (eventually_holeShift_eq_oneSeq ha0 hb0 hb1)
    have hev_a0 : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        p.2.2.1 0 = 0 :=
      ((continuous_apply 0).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).continuousAt
        (x := (q₀, q₁, a, b)).preimage_mem_nhds
        ((isOpen_discrete ({0} : Set (Fin 2))).mem_nhds (by simpa using ha0))
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_eventually_nhds ?_) hzero_at
    filter_upwards [hev, hev_a0] with p hp hpa0
    have hp' : holeShift p.2.2.1 p.2.2.2 = holeShift p.2.2.1 oneSeq := hp
    rw [holeDim_def, hp', ((countable_holeShift_oneSeq hpa0).image _).dimH_zero,
      ENNReal.toReal_zero]

/-- **Joint continuity in the non-overlapping shift regime**: for `1 < q₀, 1 < q₁` and
`(a, b) ∈ admissiblePairs` with `shift m a ≠ b` and `shift m b ≠ a` for all `m ≥ 1`, `holeDim` is
jointly continuous within `{p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}` at
`(q₀, q₁, a, b)`. -/
theorem continuousWithinAt_holeDim_joint_of_nontogether {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) (hsh_b : ∀ m ≥ 1, shift m b ≠ a) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
      (q₀, q₁, a, b) := by
  obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
  rcases nontogether_renorm_dichotomy hW hsh_a hsh_b with ha1 | hb1 | houter | hbr
  · exact continuousWithinAt_holeDim_joint_of_degenerate ha0 hb0 (.inl ha1)
  · exact continuousWithinAt_holeDim_joint_of_degenerate ha0 hb0 (.inr hb1)
  · exact continuousWithinAt_holeDim_joint_of_admissible_outer hq₀ hq₁ hW houter
  · exact continuousWithinAt_holeDim_joint_of_exists_subst_sandwich hq₀ hq₁ hbr

/-- **Continuity in the non-overlapping shift regime**: for `1 < q₀, 1 < q₁` and
`(a, b) ∈ admissiblePairs` with `shift m a ≠ b` and `shift m b ≠ a` for all `m ≥ 1`,
`(a', b') ↦ holeDim q₀ q₁ a' b'` is continuous within `{ab | ab.1 0 = 0 ∧ ab.2 0 = 1}` at
`(a, b)`. -/
theorem continuousWithinAt_holeDim_of_nontogether {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hsh_a : ∀ m ≥ 1, shift m a ≠ b) (hsh_b : ∀ m ≥ 1, shift m b ≠ a) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (a, b) :=
  continuousWithinAt_of_joint hq₀ hq₁
    (continuousWithinAt_holeDim_joint_of_nontogether hq₀ hq₁ hW hsh_a hsh_b)

/-- Cylinder neighborhood basis helper on `ℕ → Fin 2`: every neighborhood of `x` contains
`wordCylinder (prefixList x N)` for some `N : ℕ`. -/
private theorem exists_wordCylinder_subset_of_mem_nhds {x : ℕ → Fin 2} {U : Set (ℕ → Fin 2)}
    (hU : U ∈ 𝓝 x) : ∃ N : ℕ, wordCylinder (prefixList x N) ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨I, t, ht_nhds, hsub⟩
  let N := I.sup id + 1
  refine ⟨N, fun y hy ↦ hsub fun i hi ↦ ?_⟩
  have hi_lt : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hyi : y i = x i := (mem_wordCylinder_iff.mp hy i (by simpa using hi_lt)).trans
    (getElem_prefixList x N i _)
  rw [hyi]; exact mem_of_mem_nhds (ht_nhds i)

/-- Continuity of `prependWord w` on `ℕ → Fin 2`. -/
private theorem continuous_prependWord (w : List (Fin 2)) : Continuous (prependWord w) := by
  refine continuous_pi fun n ↦ ?_
  rcases lt_or_ge n w.length with hn | hn
  · have hconst : (fun z : ℕ → Fin 2 ↦ prependWord w z n) = fun _ ↦ w[n] :=
      funext fun z ↦ prependWord_apply_of_lt hn
    rw [hconst]; exact continuous_const
  · have hproj : (fun z : ℕ → Fin 2 ↦ prependWord w z n) = fun z ↦ z (n - w.length) :=
      funext fun z ↦ prependWord_apply_of_le hn
    rw [hproj]; exact continuous_apply (n - w.length)

/-- One-sided overlapping shift continuity core: if `(a, b) ∈ admissiblePairs`, `a 1 = 1`,
`∀ i ≥ 1, shift i a ≠ b`, and `m ≥ 1` is minimal with `shift m b = a`, then `holeDim` is jointly
continuous within `S_joint` at `(q₀, q₁, a, b)` for all `1 < q₀, 1 < q₁`. -/
private theorem continuousWithinAt_holeDim_joint_of_together_onesided {q₀ q₁ : ℝ} (hq₀ : 1 < q₀)
    (hq₁ : 1 < q₁) {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1)
    (hsh_a : ∀ i ≥ 1, shift i a ≠ b) {m : ℕ} (hm : 1 ≤ m) (hshb : shift m b = a)
    (hmin : ∀ j, 1 ≤ j → j < m → shift j b ≠ a) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
      (q₀, q₁, a, b) := by
  obtain ⟨ha0, hb0, ha_mem, _⟩ := mem_admissiblePairs_iff.mp hW
  obtain ⟨K₀, hK₀⟩ := exists_togetherSubst_rightExt_dichotomy hW ha1 hsh_a hm hshb hmin
  set P := periodicWord (prefixList b m)
  have hP_eq : ∀ k, (togetherSubst a b m k).evalSeq oneSeq = P := fun k ↦ by
    rw [(togetherSubst a b m k).evalSeq_oneSeq, togetherSubst_w1 hW ha1 hsh_a hm k]
  have hP_gt_b : toLex b < toLex P := by
    have hne : prefixList b m ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [toLex_lt_periodicWord_iff hne]
    conv_lhs => rw [← prependWord_prefixList_shift b m]
    rw [toLex_prependWord_lt_iff, hshb]
    exact toLex_lt_of_zero_one ha0 hb0
  have haP_adm : (a, P) ∈ admissiblePairs := by
    have hmk : m < renormIdx a b K₀ := (hK₀ K₀ le_rfl).1
    have hW_φ := togetherSubst_mem_admissiblePairs hW ha1 hsh_a hm hshb hmin hmk
    rw [hP_eq K₀] at hW_φ
    obtain ⟨_, hP0, _, hP_mem_φ⟩ := mem_admissiblePairs_iff.mp hW_φ
    have hP_mem_a : P ∈ holeShift a P :=
      holeShift_mono (toLex_togetherSubst_le hW ha1 hsh_a hm hshb K₀) le_rfl hP_mem_φ
    have ha_mem_aP : a ∈ holeShift a P := by
      by_contra ha_not
      have hdiff : a ∈ holeShift a b \ holeShift a P := ⟨ha_mem, ha_not⟩
      have hmem_u := holeShift_sdiff_periodicWord_prefixList_subset hW hm hshb hdiff
      rw [mem_iUnion] at hmem_u
      rcases hmem_u with ⟨w, hw⟩
      rw [mem_singleton_iff] at hw
      rcases w with _ | ⟨c, w⟩
      · rw [prependWord_nil] at hw; rw [hw, hb0] at ha0; exact one_ne_zero ha0
      · have hsh : shift (c :: w).length a = b := by
          conv_lhs => rw [hw, shift_length_prependWord]
        exact hsh_a (c :: w).length (by simp) hsh
    exact ⟨ha0, hP0, ha_mem_aP, hP_mem_a⟩
  have hdim_aP : holeDim q₀ q₁ a P = holeDim q₀ q₁ a b := by
    refine le_antisymm (holeDim_mono (holeShift_mono le_rfl hP_gt_b.le)) ?_
    have hcov : holeShift a b ⊆ holeShift a P ∪ ⋃ w : List (Fin 2), {prependWord w b} :=
      fun x hx ↦ by
        by_cases hx' : x ∈ holeShift a P
        · exact .inl hx'
        · exact .inr (holeShift_sdiff_periodicWord_prefixList_subset hW hm hshb ⟨hx, hx'⟩)
    have hc_tail : (doubleBaseEval q₀ q₁ '' ⋃ w : List (Fin 2), {prependWord w b}).Countable :=
      (countable_iUnion fun _ ↦ countable_singleton _).image _
    have hdimH_le : dimH (doubleBaseEval q₀ q₁ '' holeShift a b) ≤
        dimH (doubleBaseEval q₀ q₁ '' holeShift a P) := by
      calc dimH (doubleBaseEval q₀ q₁ '' holeShift a b)
          ≤ dimH (doubleBaseEval q₀ q₁ ''
              (holeShift a P ∪ ⋃ w : List (Fin 2), {prependWord w b})) :=
            dimH_mono (image_mono hcov)
        _ = max (dimH (doubleBaseEval q₀ q₁ '' holeShift a P))
              (dimH (doubleBaseEval q₀ q₁ '' ⋃ w : List (Fin 2), {prependWord w b})) := by
            rw [image_union, dimH_union]
        _ = dimH (doubleBaseEval q₀ q₁ '' holeShift a P) := by
            rw [hc_tail.dimH_zero, max_eq_left zero_le]
    exact ENNReal.toReal_mono (dimH_real_ne_top _) hdimH_le
  have hright_branch : ∀ ε > 0, ∃ k₁ ≥ K₀, ∀ k ≥ k₁,
      ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        1 < p.1 ∧ 1 < p.2.1 →
        toLex ((togetherSubst a b m k).evalSeq (prependWord [0] oneSeq)) ≤ toLex p.2.2.1 →
        dist (holeDim p.1 p.2.1 p.2.2.1 p.2.2.2) (holeDim q₀ q₁ a b) < ε := by
    intro ε hε
    have hcont1 := Metric.tendsto_nhds.mp
      (continuousOn_holeDim_admissiblePairs_joint (q₀, q₁, a, b) ⟨hq₀, hq₁, hW⟩) ε hε
    have hcont2 := Metric.tendsto_nhds.mp
      (continuousOn_holeDim_admissiblePairs_joint (q₀, q₁, a, P) ⟨hq₀, hq₁, haP_adm⟩) ε hε
    rw [eventually_nhdsWithin_iff] at hcont1 hcont2
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hcont1 hcont2
    rcases hcont1 with ⟨Uq1, hUq1, V1, hV1, hspec1⟩
    rcases hcont2 with ⟨Uq2, hUq2, V2, hV2, hspec2⟩
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hV1 hV2
    rcases hV1 with ⟨Uq1_1, hUq1_1, Uab1, hUab1, hspec_V1⟩
    rcases hV2 with ⟨Uq1_2, hUq1_2, Uab2, hUab2, hspec_V2⟩
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hUab1 hUab2
    rcases hUab1 with ⟨Ua1, hUa1, Ub1, hUb1, hspec_Uab1⟩
    rcases hUab2 with ⟨Ua2, hUa2, Ub2, hUb2, hspec_Uab2⟩
    have hP_in_Ub2 : Ub2 P := hUb2.self_of_nhds
    have hprep_b : prependWord (prefixList b m) a = b := by
      rw [← hshb]; exact prependWord_prefixList_shift b m
    have hUa_comb :
        {z : ℕ → Fin 2 | Ua1 z ∧ Ua2 z ∧ Ub1 (prependWord (prefixList b m) z)} ∈ 𝓝 a := by
      have hUb1_pre : ∀ᶠ z in 𝓝 a, Ub1 (prependWord (prefixList b m) z) := by
        have hc := (continuous_prependWord (prefixList b m)).continuousAt (x := a)
        exact hc.eventually (show ∀ᶠ y in 𝓝 (prependWord (prefixList b m) a), Ub1 y by
          simpa [hprep_b] using hUb1)
      filter_upwards [hUa1, hUa2, hUb1_pre] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨Na, hNa_sub⟩ := exists_wordCylinder_subset_of_mem_nhds hUa_comb
    obtain ⟨Nb, hNb_sub⟩ := exists_wordCylinder_subset_of_mem_nhds hUb1
    let N := max Na Nb
    refine ⟨max K₀ (N + 1), le_max_left _ _, fun k hk ↦ ?_⟩
    have hk_K₀ : K₀ ≤ k := (le_max_left K₀ (N + 1)).trans hk
    have hN_lt_nk : N < renormIdx a b k := by
      have := add_one_le_renormIdx hW ha1 hsh_a k
      have hk_N : N + 1 ≤ k := (le_max_right K₀ (N + 1)).trans hk
      omega
    have hev_dich : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        toLex ((togetherSubst a b m k).evalSeq (prependWord [0] oneSeq)) ≤ toLex p.2.2.1 →
        toLex p.2.2.2 ≤ toLex ((togetherSubst a b m k).evalSeq oneSeq) →
        (toLex ((togetherSubst a b m k).evalSeq (prependWord [0] oneSeq)) ≤
            toLex (leftExt p.2.2.1 p.2.2.2) ∧
          toLex (leftExt p.2.2.1 p.2.2.2) ≤ toLex p.2.2.1) ∧
        ((toLex p.2.2.2 ≤ toLex (rightExt p.2.2.1 p.2.2.2) ∧
            toLex (rightExt p.2.2.1 p.2.2.2) ≤
              toLex (prependWord (prefixList b m) (leftExt p.2.2.1 p.2.2.2))) ∨
          (toLex (prependWord (prefixList b m) (leftExt p.2.2.1 p.2.2.2)) < toLex p.2.2.2 ∧
            rightExt p.2.2.1 p.2.2.2 = (togetherSubst a b m k).evalSeq oneSeq)) :=
      ((continuous_snd.comp continuous_snd).continuousAt
        (x := (q₀, q₁, a, b))).eventually (hK₀ k hk_K₀).2
    have hev_q0 : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        Uq1 p.1 ∧ Uq2 p.1 :=
      continuous_fst.continuousAt.eventually (Filter.Eventually.and hUq1 hUq2)
    have hev_q1 : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        Uq1_1 p.2.1 ∧ Uq1_2 p.2.1 :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually
        (Filter.Eventually.and hUq1_1 hUq1_2)
    have hev_p1_cyl : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        p.2.2.1 ∈ wordCylinder (prefixList a (max 1 N)) :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually
        ((isOpen_wordCylinder _).mem_nhds
          (mem_wordCylinder_iff.mpr fun i hi ↦ (getElem_prefixList a (max 1 N) i hi).symm))
    have hev_p2_cyl : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        p.2.2.2 ∈ wordCylinder (prefixList b (max 1 N)) ∧ toLex p.2.2.2 < toLex P := by
      have hc2 : Continuous (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.2.2) :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      have h1 : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
          p.2.2.2 ∈ wordCylinder (prefixList b (max 1 N)) :=
        hc2.continuousAt.eventually ((isOpen_wordCylinder _).mem_nhds
          (mem_wordCylinder_iff.mpr fun i hi ↦ (getElem_prefixList b (max 1 N) i hi).symm))
      have h2 : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
          toLex p.2.2.2 < toLex P :=
        hc2.continuousAt.preimage_mem_nhds ((isOpen_Iio_toLex P).mem_nhds hP_gt_b)
      exact h1.and h2
    filter_upwards [hev_dich, hev_q0, hev_q1, hev_p1_cyl, hev_p2_cyl] with p hp_dich hp_q0 hp_q1
      hp1_cyl ⟨hp2_cyl, hp2_lt_P⟩ hp_qgt hp1_ge
    have hp2_le : toLex p.2.2.2 ≤ toLex ((togetherSubst a b m k).evalSeq oneSeq) := by
      rw [hP_eq k]; exact hp2_lt_P.le
    obtain ⟨⟨hA_le_L, hL_le_p1⟩, hcases⟩ := hp_dich hp1_ge hp2_le
    set L := leftExt p.2.2.1 p.2.2.2
    set R := rightExt p.2.2.1 p.2.2.2
    have hpa0 : p.2.2.1 0 = 0 :=
      (mem_wordCylinder_iff.mp hp1_cyl 0 (by simp)).trans
        ((getElem_prefixList a (max 1 N) 0 _).trans ha0)
    have hpb0 : p.2.2.2 0 = 1 :=
      (mem_wordCylinder_iff.mp hp2_cyl 0 (by simp)).trans
        ((getElem_prefixList b (max 1 N) 0 _).trans hb0)
    have hLR_adm : (L, R) ∈ admissiblePairs := leftExt_rightExt_mem_admissiblePairs hpa0 hpb0
    have hL_pre : ∀ j < N, L j = a j := fun j hj ↦ by
      have hpre := prefix_eq_of_toLex_le_of_prefix_eq (n := N) hA_le_L hL_le_p1 fun s hs ↦ by
        have hs_nk : s < renormIdx a b k := hs.trans hN_lt_nk
        have hs_m : s < max 1 N := hs.trans_le (le_max_right 1 N)
        rw [(togetherSubst a b m k).evalSeq_prependWord, BinSubst.evalWord_singleton,
          BinSubst.word_zero, togetherSubst_w0 hW ha1 hsh_a hm k,
          prependWord_apply_of_lt (by simpa using hs_nk), getElem_prefixList]
        exact ((mem_wordCylinder_iff.mp hp1_cyl s (by simpa using hs_m)).trans
          (getElem_prefixList a (max 1 N) s _)).symm
      exact (hpre j hj).trans (by
        have hj_nk : j < renormIdx a b k := hj.trans hN_lt_nk
        rw [(togetherSubst a b m k).evalSeq_prependWord, BinSubst.evalWord_singleton,
          BinSubst.word_zero, togetherSubst_w0 hW ha1 hsh_a hm k,
          prependWord_apply_of_lt (by simpa using hj_nk), getElem_prefixList])
    have hL_cyl_Na : L ∈ wordCylinder (prefixList a Na) :=
      mem_wordCylinder_iff.mpr fun j hj ↦ by
        have hj' : j < Na := by simpa using hj
        rw [getElem_prefixList, hL_pre j (hj'.trans_le (le_max_left Na Nb))]
    obtain ⟨hL_in_Ua1, hL_in_Ua2, _⟩ := hNa_sub hL_cyl_Na
    have hdim_lr : holeDim p.1 p.2.1 p.2.2.1 p.2.2.2 = holeDim p.1 p.2.1 L R :=
      (holeDim_leftExt_rightExt p.1 p.2.1 p.2.2.1 p.2.2.2).symm
    rw [hdim_lr]
    rcases hcases with ⟨hp2_le_R, hR_le_prepL⟩ | ⟨_, hR_eq_P⟩
    · have hR_cyl_Nb : R ∈ wordCylinder (prefixList b Nb) := by
        refine mem_wordCylinder_iff.mpr fun j hj ↦ ?_
        have hj_Nb : j < Nb := by simpa using hj
        have hj_N : j < N := hj_Nb.trans_le (le_max_right Na Nb)
        have hpre_R := prefix_eq_of_toLex_le_of_prefix_eq (n := Nb) hp2_le_R hR_le_prepL
          fun s hs ↦ by
            have hs_N : s < N := hs.trans_le (le_max_right Na Nb)
            have hs_mN : s < max 1 N := hs_N.trans_le (le_max_right 1 N)
            have hp2_s : p.2.2.2 s = b s :=
              (mem_wordCylinder_iff.mp hp2_cyl s (by simpa using hs_mN)).trans
                (getElem_prefixList b (max 1 N) s _)
            have hprep_s : prependWord (prefixList b m) L s = b s := by
              conv_rhs => rw [← hprep_b]
              rcases lt_or_ge s m with hsm | hsm
              · rw [prependWord_apply_of_lt (by simpa using hsm),
                  prependWord_apply_of_lt (by simpa using hsm)]
              · rw [prependWord_apply_of_le (by simpa using hsm),
                  prependWord_apply_of_le (by simpa using hsm), length_prefixList,
                  hL_pre (s - m) (by omega)]
            exact hp2_s.trans hprep_s.symm
        rw [getElem_prefixList, hpre_R j hj_Nb]
        exact (mem_wordCylinder_iff.mp hp2_cyl j
          (by simpa using hj_N.trans_le (le_max_right 1 N))).trans
          (getElem_prefixList b (max 1 N) j _)
      have hR_in_Ub1 : Ub1 R := hNb_sub hR_cyl_Nb
      exact hspec1 hp_q0.1 (hspec_V1 hp_q1.1 (hspec_Uab1 hL_in_Ua1 hR_in_Ub1))
        ⟨hp_qgt.1, hp_qgt.2, hLR_adm⟩
    · have hR_P' : R = P := hR_eq_P.trans (hP_eq k)
      have hLP_adm : (L, P) ∈ admissiblePairs := hR_P' ▸ hLR_adm
      have hsub := hspec2 hp_q0.2 (hspec_V2 hp_q1.2 (hspec_Uab2 hL_in_Ua2 hP_in_Ub2))
        ⟨hp_qgt.1, hp_qgt.2, hLP_adm⟩
      change dist (holeDim p.1 p.2.1 L P) (holeDim q₀ q₁ a P) < ε at hsub
      rw [hR_P']
      rwa [hdim_aP] at hsub
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k₁, hk₁_ge, hk₁_spec⟩ := hright_branch ε hε
  by_cases hne : ∀ k : ℕ, (togetherSubst a b m k).evalSeq (prependWord [0] oneSeq) ≠ a
  · have hlt_a : toLex ((togetherSubst a b m k₁).evalSeq (prependWord [0] oneSeq)) < toLex a :=
      lt_of_le_of_ne (toLex_togetherSubst_le hW ha1 hsh_a hm hshb k₁)
        (mt toLex_inj.mp (hne k₁))
    have hc_p1 : Continuous fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hev_lt : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        toLex ((togetherSubst a b m k₁).evalSeq (prependWord [0] oneSeq)) < toLex p.2.2.1 :=
      ((isOpen_Ioi_toLex _).preimage hc_p1).mem_nhds hlt_a
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hk₁_spec k₁ le_rfl, hev_lt] with p hp_right hp_lt hp_mem
    exact hp_right ⟨hp_mem.1, hp_mem.2.1⟩ hp_lt.le
  · push Not at hne
    rcases hne with ⟨k₂, hk₂_eq⟩
    have hsh_P_of_ge : ∀ k ≥ k₂,
        (togetherSubst a b m k).evalSeq (prependWord [0] oneSeq) = a := by
      have hsh_k₂ : shift (renormIdx a b k₂) a = P := by
        have h1 := congrArg (shift (prefixList a (renormIdx a b k₂)).length) hk₂_eq
        rw [(togetherSubst a b m k₂).evalSeq_prependWord, BinSubst.evalWord_singleton,
          BinSubst.word_zero, togetherSubst_w0 hW ha1 hsh_a hm k₂, hP_eq k₂,
          shift_length_prependWord] at h1
        simpa using h1.symm
      have hstep : ∀ k, shift (renormIdx a b k) a = P →
          shift (renormIdx a b (k + 1)) a = P := fun k hk_sh ↦ by
        have hsucc := renormIdx_lt_succ hW ha1 hsh_a k
        have hsub_le : renormIdx a b (k + 1) - renormIdx a b k ≤ m :=
          renormIdx_sub_le_of_shift_eq hW ha1 hsh_a hm hshb k
        have hne_lt : ¬ renormIdx a b (k + 1) - renormIdx a b k < m := fun hlt ↦ by
          have ha_at : a (renormIdx a b (k + 1)) =
              P (renormIdx a b (k + 1) - renormIdx a b k) := by
            rw [← hk_sh, shift_apply, Nat.add_sub_of_le hsucc.1.le]
          have hb_at : b (renormIdx a b (k + 1) - renormIdx a b k) =
              P (renormIdx a b (k + 1) - renormIdx a b k) := by
            dsimp only [P]
            rw [periodicWord_apply_of_lt (by simpa using hlt), getElem_prefixList]
          have ha1' : a (renormIdx a b (k + 1)) = 1 :=
            apply_renormIdx_eq_one hW ha1 hsh_a (k + 1)
          have hb0' : b (renormIdx a b (k + 1) - renormIdx a b k) = 0 := hsucc.2.2.1
          rw [ha_at, ← hb_at, hb0'] at ha1'
          exact zero_ne_one ha1'
        have heq_m : renormIdx a b (k + 1) = renormIdx a b k + m := by omega
        rw [heq_m, shift_add, hk_sh]
        simpa [P] using shift_length_periodicWord (prefixList b m)
      have hind : ∀ t, shift (renormIdx a b (k₂ + t)) a = P := fun t ↦ by
        induction t with
        | zero => simpa using hsh_k₂
        | succ t ih => exact hstep (k₂ + t) ih
      intro k hk
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [(togetherSubst a b m (k₂ + t)).evalSeq_prependWord, BinSubst.evalWord_singleton,
        BinSubst.word_zero, togetherSubst_w0 hW ha1 hsh_a hm (k₂ + t), hP_eq (k₂ + t), ← hind t]
      exact prependWord_prefixList_shift a (renormIdx a b (k₂ + t))
    set q_min := (1 + min q₀ q₁) / 2
    have hq_min1 : 1 < q_min := by simp [q_min]; linarith [lt_min hq₀ hq₁]
    obtain ⟨L, hL_diff⟩ := exists_subst_holeDim_diff_le hq_min1 (by linarith : 0 < ε / 4)
    let k_big := max k₁ (max k₂ L)
    have hk_big_k₁ : k₁ ≤ k_big := le_max_left _ _
    have hk_big_k₂ : k₂ ≤ k_big := (le_max_left k₂ L).trans (le_max_right _ _)
    have hk_big_L : L ≤ k_big := (le_max_right k₂ L).trans (le_max_right _ _)
    set φ := togetherSubst a b m k_big
    have hφ_len : L ≤ (φ.evalWord [0, 1]).length := by
      have h1 : renormIdx a b k_big ≤ φ.w0.length := by
        rw [togetherSubst_w0 hW ha1 hsh_a hm k_big, length_prefixList]
      have h2 : k_big + 1 ≤ renormIdx a b k_big := add_one_le_renormIdx hW ha1 hsh_a k_big
      have h3 : φ.w0.length ≤ (φ.evalWord [0, 1]).length := by
        simp [BinSubst.evalWord_cons, BinSubst.evalWord_nil, BinSubst.word_zero, BinSubst.word_one]
      omega
    have ha_eq_φ : φ.evalSeq (prependWord [0] oneSeq) = a := hsh_P_of_ge k_big hk_big_k₂
    have hφ_0_lt_a : toLex (φ.evalSeq zeroSeq) < toLex a := by
      rw [← ha_eq_φ, BinSubst.toLex_evalSeq_lt_iff]
      refine toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ ?_) ?_
      · obtain rfl : j = 0 := by omega
        rw [zeroSeq_apply, prependWord_apply_of_lt (by simp)]; rfl
      · rw [zeroSeq_apply, prependWord_apply_of_le (by simp)]; decide
    have hφ_10_lt_b : toLex (φ.evalSeq (prependWord [1] zeroSeq)) < toLex b := by
      rw [φ.evalSeq_prependWord, BinSubst.evalWord_singleton, BinSubst.word_one,
        togetherSubst_w1 hW ha1 hsh_a hm k_big]
      have hprep_b : b = prependWord (prefixList b m) a := by
        rw [← hshb]; exact (prependWord_prefixList_shift b m).symm
      conv_rhs => rw [hprep_b]
      rw [toLex_prependWord_lt_iff]
      simpa [φ.evalSeq_zeroSeq, togetherSubst_w0 hW ha1 hsh_a hm k_big] using hφ_0_lt_a
    have hev_left := eventually_dist_holeDim_lt_of_subst_one hq₀ hq₁ hε φ
      (fun h0 h1 ↦ hL_diff h0 h1 φ hφ_len) hφ_0_lt_a (by rw [ha_eq_φ]) hφ_10_lt_b
      (by rw [hP_eq k_big]; exact hP_gt_b)
    have hev_right := hk₁_spec k_big hk_big_k₁
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hev_left, hev_right] with p hp_left hp_right hp_mem
    rcases le_total (toLex a) (toLex p.2.2.1) with ha_le_p1 | hp1_le_a
    · exact hp_right ⟨hp_mem.1, hp_mem.2.1⟩ (by rw [ha_eq_φ]; exact ha_le_p1)
    · exact hp_left (by rw [ha_eq_φ]; exact hp1_le_a)

/-- **Joint continuity in the overlapping shift regime**: for `1 < q₀, 1 < q₁` and
`(a, b) ∈ admissiblePairs` with `(∃ m ≥ 1, shift m a = b) ∨ (∃ m ≥ 1, shift m b = a)`,
`holeDim` is jointly continuous within
`{p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}` at `(q₀, q₁, a, b)`. -/
theorem continuousWithinAt_holeDim_joint_of_together {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hover : (∃ m ≥ 1, shift m a = b) ∨ (∃ m ≥ 1, shift m b = a)) :
    ContinuousWithinAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
      (q₀, q₁, a, b) := by
  obtain ⟨ha0, hb0, _, _⟩ := mem_admissiblePairs_iff.mp hW
  rcases together_renorm_dichotomy hW hover with
    ha1 | hb1 | ⟨φ, rfl, rfl, ha_lt, hb_gt⟩ |
      ⟨ha1, hsh_a, m, hm, hshb, hmin⟩ | ⟨hfb1, hsh_fb, m, hm, hsha, hmin⟩
  · exact continuousWithinAt_holeDim_joint_of_degenerate ha0 hb0 (.inl ha1)
  · exact continuousWithinAt_holeDim_joint_of_degenerate ha0 hb0 (.inr hb1)
  · -- Mutual shift case: `holeDim p.1 p.2.1 p.2.2.1 p.2.2.2 = holeDim p.1 p.2.1 (φ(0^∞)) (φ(1^∞))`
    -- on an open neighborhood of `(q₀, q₁, φ((01)^∞), φ((10)^∞))`.
    have h0_lt_01 : toLex (φ.evalSeq zeroSeq) < toLex (φ.evalSeq (periodicWord [0, 1])) := by
      rw [BinSubst.toLex_evalSeq_lt_iff]
      refine toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ ?_) ?_
      · obtain rfl : j = 0 := by omega
        rw [zeroSeq_apply, periodicWord_apply_of_lt (by simp)]; rfl
      · rw [zeroSeq_apply, periodicWord_apply_of_lt (by simp)]; decide
    have h10_lt_1 : toLex (φ.evalSeq (periodicWord [1, 0])) < toLex (φ.evalSeq oneSeq) := by
      rw [BinSubst.toLex_evalSeq_lt_iff]
      refine toLex_lt_of_prefix_eq (k := 1) (fun j hj ↦ ?_) ?_
      · obtain rfl : j = 0 := by omega
        rw [oneSeq_apply, periodicWord_apply_of_lt (by simp)]; rfl
      · rw [oneSeq_apply, periodicWord_apply_of_lt (by simp)]; decide
    have h0_zero : φ.evalSeq zeroSeq 0 = 0 := by simp
    have h1_one : φ.evalSeq oneSeq 0 = 1 := by simp
    let qproj : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) → ℝ × ℝ := fun p ↦ (p.1, p.2.1)
    have hqproj : Continuous qproj := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hbase_cont : ContinuousWithinAt
        (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦
          holeDim p.1 p.2.1 (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq))
        {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}
        (q₀, q₁, φ.evalSeq (periodicWord [0, 1]), φ.evalSeq (periodicWord [1, 0])) :=
      ContinuousWithinAt.comp
        (g := fun q : ℝ × ℝ ↦ holeDim q.1 q.2 (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq))
        (f := qproj) ((continuousOn_holeDim_bases h0_zero h1_one) (q₀, q₁) ⟨hq₀, hq₁⟩)
        hqproj.continuousWithinAt fun _ hp ↦ ⟨hp.1, hp.2.1⟩
    have hc_p1 : Continuous fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hc_p2 : Continuous fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ p.2.2.2 :=
      continuous_snd.comp (continuous_snd.comp continuous_snd)
    have hev_a : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in
        𝓝 (q₀, q₁, φ.evalSeq (periodicWord [0, 1]), φ.evalSeq (periodicWord [1, 0])),
        toLex (φ.evalSeq zeroSeq) < toLex p.2.2.1 ∧
          toLex p.2.2.1 < toLex (φ.evalSeq (prependWord [0, 1, 1] zeroSeq)) :=
      ((isOpen_lexOpenInterval _ _).preimage hc_p1).mem_nhds ⟨h0_lt_01, ha_lt⟩
    have hev_b : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in
        𝓝 (q₀, q₁, φ.evalSeq (periodicWord [0, 1]), φ.evalSeq (periodicWord [1, 0])),
        toLex (φ.evalSeq (prependWord [1, 0, 0] oneSeq)) < toLex p.2.2.2 ∧
          toLex p.2.2.2 < toLex (φ.evalSeq oneSeq) :=
      ((isOpen_lexOpenInterval _ _).preimage hc_p2).mem_nhds ⟨hb_gt, h10_lt_1⟩
    have hev_eq : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in
        𝓝[ {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1} ]
          (q₀, q₁, φ.evalSeq (periodicWord [0, 1]), φ.evalSeq (periodicWord [1, 0])),
        holeDim p.1 p.2.1 p.2.2.1 p.2.2.2 =
          holeDim p.1 p.2.1 (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hev_a, hev_b] with p hp_a hp_b hp_mem
      have ha0_011 : prependWord [0, 1, 1] zeroSeq 0 = 0 := by
        rw [prependWord_apply_of_lt (by simp)]; rfl
      have hb0_100 : prependWord [1, 0, 0] oneSeq 0 = 1 := by
        rw [prependWord_apply_of_lt (by simp)]; rfl
      have hent_011 : holeEntropy (prependWord [0, 1, 1] zeroSeq)
          (prependWord [1, 0, 0] oneSeq) = 0 :=
        holeEntropy_eq_zero_of_countable_of_zero_one ha0_011 hb0_100
          countable_holeShift_prependWord_011_100
      have hdim_eq_011 : holeDim p.1 p.2.1 (φ.evalSeq (prependWord [0, 1, 1] zeroSeq))
          (φ.evalSeq (prependWord [1, 0, 0] oneSeq)) =
          holeDim p.1 p.2.1 (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) :=
        holeDim_evalSeq_eq_of_holeEntropy_eq_zero hp_mem.1 hp_mem.2.1 φ ha0_011 hb0_100 hent_011
      refine le_antisymm ?_ (holeDim_mono (holeShift_mono hp_a.1.le hp_b.2.le))
      calc holeDim p.1 p.2.1 p.2.2.1 p.2.2.2
          ≤ holeDim p.1 p.2.1 (φ.evalSeq (prependWord [0, 1, 1] zeroSeq))
              (φ.evalSeq (prependWord [1, 0, 0] oneSeq)) :=
            holeDim_mono (holeShift_mono hp_a.2.le hp_b.1.le)
        _ = holeDim p.1 p.2.1 (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) := hdim_eq_011
    have hself : holeDim q₀ q₁ (φ.evalSeq (periodicWord [0, 1])) (φ.evalSeq (periodicWord [1, 0])) =
        holeDim q₀ q₁ (φ.evalSeq zeroSeq) (φ.evalSeq oneSeq) := by
      have ha0_01 : periodicWord [0, 1] 0 = 0 := rfl
      have hb0_10 : periodicWord [1, 0] 0 = 1 := rfl
      have hent_01 : holeEntropy (periodicWord [0, 1]) (periodicWord [1, 0]) = 0 :=
        holeEntropy_eq_zero_of_countable_of_zero_one ha0_01 hb0_10
          countable_holeShift_periodicWord_01_10
      exact holeDim_evalSeq_eq_of_holeEntropy_eq_zero hq₀ hq₁ φ ha0_01 hb0_10 hent_01
    exact hbase_cont.congr_of_eventuallyEq hev_eq hself
  · exact continuousWithinAt_holeDim_joint_of_together_onesided hq₀ hq₁ hW ha1 hsh_a hm hshb hmin
  · have hW_flip : (flipSeq b, flipSeq a) ∈ admissiblePairs :=
      flipSeq_mem_admissiblePairs_iff.mpr hW
    have hcont_flip := continuousWithinAt_holeDim_joint_of_together_onesided hq₁ hq₀ hW_flip
      hfb1 hsh_fb hm hsha hmin
    let swapMap : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) → ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) :=
      fun p ↦ (p.2.1, p.1, flipSeq p.2.2.2, flipSeq p.2.2.1)
    have hswap_cont : Continuous swapMap :=
      (continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk
          ((continuous_flipSeq.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))).prodMk
            (continuous_flipSeq.comp
              (continuous_fst.comp (continuous_snd.comp continuous_snd)))))
    have hcomp : ContinuousWithinAt
        (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦
          holeDim p.2.1 p.1 (flipSeq p.2.2.2) (flipSeq p.2.2.1))
        {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1} (q₀, q₁, a, b) :=
      ContinuousWithinAt.comp
        (g := fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
        (f := swapMap) hcont_flip hswap_cont.continuousWithinAt fun p hp ↦ by
        refine ⟨hp.2.1, hp.1, ?_, ?_⟩
        · simp [swapMap, flipSeq_apply, flipBit_def, hp.2.2.2]
        · simp [swapMap, flipSeq_apply, flipBit_def, hp.2.2.1]
    have hev_gt1 : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) in 𝓝 (q₀, q₁, a, b),
        1 < p.1 ∧ 1 < p.2.1 :=
      Filter.Eventually.and (continuous_fst.continuousAt.eventually (isOpen_Ioi.mem_nhds hq₀))
        ((continuous_fst.comp continuous_snd).continuousAt.eventually (isOpen_Ioi.mem_nhds hq₁))
    refine hcomp.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds
      (hev_gt1.mono fun p hp ↦ (holeDim_flipSeq hp.1 hp.2 p.2.2.1 p.2.2.2).symm))
      (holeDim_flipSeq hq₀ hq₁ a b).symm

/-- **Continuity in the overlapping shift regime**: for `1 < q₀, 1 < q₁` and
`(a, b) ∈ admissiblePairs` with `(∃ m ≥ 1, shift m a = b) ∨ (∃ m ≥ 1, shift m b = a)`,
`(a', b') ↦ holeDim q₀ q₁ a' b'` is continuous within `{ab | ab.1 0 = 0 ∧ ab.2 0 = 1}` at
`(a, b)`. -/
theorem continuousWithinAt_holeDim_of_together {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (hover : (∃ m ≥ 1, shift m a = b) ∨ (∃ m ≥ 1, shift m b = a)) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (a, b) :=
  continuousWithinAt_of_joint hq₀ hq₁
    (continuousWithinAt_holeDim_joint_of_together hq₀ hq₁ hW hover)

/-! ### 5. Main joint and fixed-base continuity theorems for dimension and entropy -/

/-- **Main joint continuity theorem for `holeDim`**:
`(q₀, q₁, a, b) ↦ holeDim q₀ q₁ a b` is jointly continuous on
`{p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1}`. -/
theorem continuousOn_holeDim_joint :
    ContinuousOn
      (fun p : ℝ × ℝ × (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim p.1 p.2.1 p.2.2.1 p.2.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1 ∧ p.2.2.1 0 = 0 ∧ p.2.2.2 0 = 1} := by
  refine continuousOn_holeDim_joint_of_admissiblePairs fun q₀ q₁ hq₀ hq₁ a b hW ↦ ?_
  by_cases hover : (∃ m ≥ 1, shift m a = b) ∨ (∃ m ≥ 1, shift m b = a)
  · exact continuousWithinAt_holeDim_joint_of_together hq₀ hq₁ hW hover
  · push Not at hover
    exact continuousWithinAt_holeDim_joint_of_nontogether hq₀ hq₁ hW hover.1 hover.2

/-- **Main continuity theorem for `holeDim`**: for fixed bases `1 < q₀, 1 < q₁`, the map
`(a, b) ↦ holeDim q₀ q₁ a b` is continuous on `{ab | ab.1 0 = 0 ∧ ab.2 0 = 1}`. -/
theorem continuousOn_holeDim {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ContinuousOn (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} := by
  intro ⟨a, b⟩ ⟨ha0, hb0⟩
  exact continuousWithinAt_of_joint hq₀ hq₁
    (continuousOn_holeDim_joint (q₀, q₁, a, b) ⟨hq₀, hq₁, ha0, hb0⟩)

/-- Local identity `holeEntropy a b = holeDim (Real.exp 1) (Real.exp 1) a b` for `a 0 = 0`,
`b 0 = 1`. -/
private theorem holeEntropy_eq_holeDim_exp_one_aux {a b : ℕ → Fin 2} (ha0 : a 0 = 0)
    (hb0 : b 0 = 1) : holeEntropy a b = holeDim (Real.exp 1) (Real.exp 1) a b := by
  have he_gt1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hW : (leftExt a b, rightExt a b) ∈ admissiblePairs :=
    leftExt_rightExt_mem_admissiblePairs ha0 hb0
  rw [← holeEntropy_leftExt_rightExt a b, ← holeDim_leftExt_rightExt (Real.exp 1) (Real.exp 1) a b]
  set a' := leftExt a b
  set b' := rightExt a b
  have hdim_eq := holeDim_eq_min_one_maxRoot he_gt1 he_gt1 hW
  have hent_eq := holeEntropy_eq_log_maxRoot hW
  have hmaxRoot_eq : kneadingMaxRoot (Real.exp 1) (Real.exp 1) a' b' = holeEntropy a' b' := by
    rw [kneadingMaxRoot_eq_weightedSubshiftDim he_gt1 he_gt1 hW]
    by_cases h0 : holeEntropy a' b' = 0
    · rw [h0]
      exact (weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero he_gt1 he_gt1 a' b').mpr
        h0
    · have hent_pos : 0 < holeEntropy a' b' :=
        lt_of_le_of_ne (holeEntropy_nonneg a' b') (Ne.symm h0)
      have hW_pos : 0 < weightedSubshiftDim (baseInv (Real.exp 1) (Real.exp 1))
          (holeShift a' b') := by
        by_contra! hle
        have hweq0 :
            weightedSubshiftDim (baseInv (Real.exp 1) (Real.exp 1)) (holeShift a' b') = 0 :=
          le_antisymm hle (weightedSubshiftDim_nonneg
            (baseInv_pos he_gt1 he_gt1) (baseInv_lt_one he_gt1 he_gt1) _)
        rw [weightedSubshiftDim_holeShift_eq_zero_iff_holeEntropy_eq_zero he_gt1 he_gt1 a' b']
          at hweq0
        exact h0 hweq0
      have he_rpow : ∀ t : ℝ, Real.exp 1 ^ t = Real.exp t := fun t ↦ by
        rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
      have hgr_e := isGreatest_root_of_weightedSubshiftDim_pos he_gt1 he_gt1 hW hW_pos
      have hβ_eq : doubleBaseEval (Real.exp (weightedSubshiftDim
          (baseInv (Real.exp 1) (Real.exp 1)) (holeShift a' b')))
          (Real.exp (weightedSubshiftDim (baseInv (Real.exp 1) (Real.exp 1)) (holeShift a' b')))
          a' = doubleBaseEval (Real.exp (weightedSubshiftDim
          (baseInv (Real.exp 1) (Real.exp 1)) (holeShift a' b')))
          (Real.exp (weightedSubshiftDim (baseInv (Real.exp 1) (Real.exp 1)) (holeShift a' b')))
          b' := by
        rw [← he_rpow]; exact hgr_e.1.2
      have hgr_β := (holeEntropy_and_holeDim_of_exists_eq he_gt1 he_gt1 hW
        ⟨Real.exp (weightedSubshiftDim (baseInv (Real.exp 1) (Real.exp 1)) (holeShift a' b')),
          Real.one_lt_exp_iff.mpr hW_pos, hβ_eq⟩).2.2.1
      have heq := le_antisymm (hgr_β.2 ⟨Real.one_lt_exp_iff.mpr hW_pos, hβ_eq⟩) (by
        rw [kneadingEqualBaseMaxRoot_eq_exp_holeEntropy hW, Real.exp_le_exp]
        exact hgr_e.2 ⟨hent_pos, by
          rw [he_rpow, ← kneadingEqualBaseMaxRoot_eq_exp_holeEntropy hW]; exact hgr_β.1.2⟩)
      rwa [kneadingEqualBaseMaxRoot_eq_exp_holeEntropy hW, Real.exp_eq_exp] at heq
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]; linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hent_lt1 : holeEntropy a' b' < 1 := (holeEntropy_le_log_two a' b').trans_lt hlog2_lt1
  rw [hdim_eq, hmaxRoot_eq, min_eq_right hent_lt1.le]

/-- **Continuity of topological entropy**: the map `(a, b) ↦ holeEntropy a b` is continuous on
`{ab | ab.1 0 = 0 ∧ ab.2 0 = 1}`. -/
theorem continuousOn_holeEntropy :
    ContinuousOn (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeEntropy ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} := by
  have he_gt1 : 1 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  exact (continuousOn_holeDim he_gt1 he_gt1).congr fun ab hab ↦
    holeEntropy_eq_holeDim_exp_one_aux hab.1 hab.2

end Papers.arxiv_2509_04227
