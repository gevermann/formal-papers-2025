module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. V. Logachov, O. M. Logachova, A. A. Yambartsev, K. A. Zaykov, "Limit theorems for the Wiener
process with resetting", arXiv:2512.06325 (v1), https://arxiv.org/abs/2512.06325. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2512.06325/README.md. -/

public import PaperLib.Probability.LargeDeviations.InverseContraction
public import Papers.arxiv_2512_06325.LocalLDPLower

import Mathlib.Data.Finset.Sort
import TauCeti.Data.EReal.Operations

/-!
# Trajectory Regularity and Finite-Excursion Separation for the Local LDP Upper Bound (§3.1.2)

This module establishes the trajectory regularity and finite-excursion Cameron–Martin separation
theorems underlying Section 3.1.2 of `wr1.tex` (`arXiv:2512.06325v1`, lines 534–649):

1. Uniform equicontinuity moduli on compact subsets of $C([0, 1], \mathbb{R})$
   (`exists_equicontinuous_modulus_of_isCompact`).
2. Boundary condition $f(0) = 0$ and jump-to-zero property ($f(t^*) = 0$ at every discontinuity
   $t^*$) for any càdlàg limit trajectory approximated by good rescaled resetting trajectories
   (`cadlag_zero_and_jump_zero_of_good_trajectories`).
3. Separation of Brownian and Poisson actions (`\eqref{28.04.8}`–`\eqref{28.04.3}`) on any finite
   sorted family of closed excursion subintervals $[a_j, b_j] \subseteq M_f^\pm$, producing a
   Cameron–Martin trajectory $w_*$ matching $f$'s increments on every $[a_j, b_j]$ with
   $\hat{I}(w_*) \le C - r \sum_j (b_j - a_j)$ (`finite_intervals_cameronMartin_witness`).

## Main declarations

- `Papers.«arxiv-2512.06325».exists_equicontinuous_modulus_of_isCompact`: uniform equicontinuity
  modulus on compact subsets of $C([0, 1], \mathbb{R})$.
- `Papers.«arxiv-2512.06325».cadlag_zero_and_jump_zero_of_good_trajectories`: forces $f(0) = 0$ and
  $f(t^*) = 0$ at discontinuities.
- `Papers.«arxiv-2512.06325».finite_intervals_cameronMartin_witness`: equations
  `\eqref{28.04.2}`–`\eqref{28.04.3}` on finite sorted closed subintervals of `nonzeroIoo f`.
- `Papers.«arxiv-2512.06325».sort_disjoint_excursion_finset`: monotone endpoint ordering for finite
  families of pairwise-disjoint excursion intervals.

## Source correspondence

- `wr1.tex` (`arXiv:2512.06325v1`):
  - Section 3.1.2, boundary & jump-to-zero regularity (lines 540–544):
    `cadlag_zero_and_jump_zero_of_good_trajectories`.
  - Section 3.1.2, equations `(28.04.8)`–`(28.04.3)` (lines 563–641):
    `finite_intervals_cameronMartin_witness`.
-/

public section

namespace Papers.arxiv_2512_06325

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

/-! ### Compactness and Trajectory Helpers for Section 3.1.2 -/

theorem exists_equicontinuous_modulus_of_isCompact {K : Set C(unitInterval, ℝ)}
    (hK : IsCompact K) {γ : ℝ} (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ w ∈ K, ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ η → |w s - w t| ≤ γ := by
  obtain ⟨centers, hfin, hcov⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (γ / 3) (by positivity)
  have hunif : ∀ c : C(unitInterval, ℝ), ∃ δ : ℝ, 0 < δ ∧
      ∀ s t : unitInterval, dist s t < δ → |c s - c t| < γ / 3 := fun c ↦
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous c.continuous)
      (γ / 3) (by positivity)
  choose δ_fn hδ_pos hδ_mod using hunif
  let s_fin : Finset C(unitInterval, ℝ) := hfin.toFinset
  have hpos_min : ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ s_fin, δ ≤ δ_fn c := by
    rcases s_fin.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, zero_lt_one, fun _ hc ↦ absurd hc (hempty ▸ Finset.notMem_empty _)⟩
    · exact ⟨s_fin.inf' hne δ_fn, (Finset.lt_inf'_iff hne).mpr fun c _ ↦ hδ_pos c,
        fun c hc ↦ Finset.inf'_le δ_fn hc⟩
  obtain ⟨δ, hδ, hδ_le⟩ := hpos_min
  refine ⟨δ / 2, half_pos hδ, fun w hw s t hst ↦ ?_⟩
  obtain ⟨c, hc_mem, hdist_wc⟩ := Set.mem_iUnion₂.mp (hcov hw)
  have hc_fin : c ∈ s_fin := hfin.mem_toFinset.mpr hc_mem
  have hst_lt : dist s t < δ_fn c :=
    (show dist s t ≤ δ / 2 from hst).trans_lt ((half_lt_self hδ).trans_le (hδ_le c hc_fin))
  have hcs := hδ_mod c s t hst_lt
  have hwc_s : |w s - c s| < γ / 3 :=
    (ContinuousMap.dist_apply_le_dist s).trans_lt (Metric.mem_ball.mp hdist_wc)
  have hwc_t : |c t - w t| < γ / 3 := by
    rw [abs_sub_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt (Metric.mem_ball.mp hdist_wc)
  calc |w s - w t|
      = |(w s - c s) + (c s - c t) + (c t - w t)| := by ring_nf
    _ ≤ |w s - c s| + |c s - c t| + |c t - w t| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ γ / 3 + γ / 3 + γ / 3 := add_le_add (add_le_add hwc_s.le hcs.le) hwc_t.le
    _ = γ := by ring

private lemma continuousAt_of_tendsto_nhdsLT_nhdsGT {f : unitInterval → ℝ} {t : unitInterval}
    (hlt : Tendsto f (𝓝[<] t) (𝓝 (f t))) (hgt : Tendsto f (𝓝[>] t) (𝓝 (f t))) :
    ContinuousAt f t := by
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlt ε hε
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hgt ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs ↦ ?_⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact hb₁ hst (hs.trans_le (min_le_left _ _))
  · simp [hε]
  · exact hb₂ hts (hs.trans_le (min_le_right _ _))

theorem exists_witness_of_neg_le_limsup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : ℝ} {E : ℕ → Set Ω}
    (h : (-C : EReal) ≤ limsup (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (P (E n))) atTop) :
    ∃ (n : ℕ) (ω : Ω), 1 ≤ n ∧ ω ∈ E n := by
  by_contra hnone
  push Not at hnone
  have hbot : (fun n : ℕ ↦
      ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) * ENNReal.log (P (E n))) =ᶠ[atTop]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hemp : E n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω ↦ hnone n ω hn
    rw [invSpeed_mul_log_eq_of_pos hnpos, hemp, measure_empty, ENNReal.log_zero]
    exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hnpos))
  rw [limsup_congr hbot, limsup_const_bot] at h
  exact not_le_of_gt (EReal.bot_lt_coe (-C)) h

private lemma integral_Ioo_le_dist_cadlagToLpOne (g f : CadlagUnitInterval) {a b c : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (_hc_nn : 0 ≤ c)
    (hpt : ∀ (x : ℝ) (hx : x ∈ Set.Ioo a b),
      c ≤ |g ⟨x, ha0.trans hx.1.le, hx.2.le.trans hb1⟩ -
        f ⟨x, ha0.trans hx.1.le, hx.2.le.trans hb1⟩|) :
    c * (b - a) ≤ dist (cadlagToLpOne g) (cadlagToLpOne f) := by
  rw [dist_lpOne_eq_integral_abs_sub]
  have hsub : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦ ⟨ha0.trans hx.1.le, hx.2.le.trans hb1⟩
  have hint_fn : IntegrableOn
      (fun x : ℝ ↦ |((cadlagToLpOne g : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
        ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x|) (Set.Icc (0 : ℝ) 1) volume :=
    ((memLp_one_iff_integrable.mp (Lp.memLp _)).sub
      (memLp_one_iff_integrable.mp (Lp.memLp _))).abs
  have hmono_set : ∫ x in Set.Ioo a b,
      |((cadlagToLpOne g : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
        ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x| ≤
      ∫ x in Set.Icc (0 : ℝ) 1,
        |((cadlagToLpOne g : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
          ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x| :=
    setIntegral_mono_set hint_fn (.of_forall fun _ ↦ abs_nonneg _) (.of_forall hsub)
  refine le_trans ?_ hmono_set
  have hae : ∀ᵐ x ∂volume.restrict (Set.Ioo a b),
      c ≤ |((cadlagToLpOne g : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
        ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x| := by
    have hg_ae : ∀ᵐ x ∂volume.restrict (Set.Ioo a b),
        ((cadlagToLpOne g : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x = g (clampUnit x) :=
      ae_restrict_of_ae_restrict_of_subset hsub (cadlagToLpOne_coeFn g)
    have hf_ae : ∀ᵐ x ∂volume.restrict (Set.Ioo a b),
        ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x = f (clampUnit x) :=
      ae_restrict_of_ae_restrict_of_subset hsub (cadlagToLpOne_coeFn f)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_ae, hf_ae] with x hx hg_x hf_x
    rw [hg_x, hf_x, clampUnit_of_mem (hsub hx)]
    exact hpt x hx
  calc c * (b - a)
      = ∫ _ in Set.Ioo a b, c := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul, mul_comm]
    _ ≤ ∫ x in Set.Ioo a b,
          |((cadlagToLpOne g : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
            ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x| :=
        integral_mono_ae (integrableOn_const (hs := measure_Ioo_lt_top.ne))
          (hint_fn.mono_set hsub) hae

theorem rescaledLastResetTime_self_le_of_ge {Ω : Type*} {ν : ℝ≥0 → Ω → ℕ} {ω : Ω}
    (hmono : Monotone (fun s : ℝ≥0 ↦ ν s ω)) (hrc : IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    {n : ℕ} (hn : 1 ≤ n) {b s : unitInterval}
    (hge : (rescaledLastResetTime ν n ω b : ℝ) ≤ s.1) :
    rescaledLastResetTime ν n ω b ≤ rescaledLastResetTime ν n ω s := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  change (rescaledLastResetTime ν n ω b : ℝ) ≤ (rescaledLastResetTime ν n ω s : ℝ)
  rw [rescaledLastResetTime_coe hmono hrc n b] at hge ⊢
  rw [rescaledLastResetTime_coe hmono hrc n s]
  let T_b : ℝ≥0 := ⟨(n : ℝ) * b.1, mul_nonneg hnpos.le b.2.1⟩
  let T_s : ℝ≥0 := ⟨(n : ℝ) * s.1, mul_nonneg hnpos.le s.2.1⟩
  let T_star : ℝ≥0 := lastResetTime ν T_b ω
  have hT_le : T_star ≤ T_s := by
    change (T_star : ℝ) ≤ (n : ℝ) * s.1
    have hmul := mul_le_mul_of_nonneg_left hge hnpos.le
    rwa [mul_inv_cancel_left₀ hnpos.ne'] at hmul
  have hidemp : lastResetTime ν T_star ω = T_star :=
    lastResetTime_eq_of_nu_eq (nu_lastResetTime_eq hmono hrc T_b)
  have hmono_step : T_star ≤ lastResetTime ν T_s ω :=
    hidemp ▸ monotone_lastResetTime hmono hrc hT_le
  exact mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr hmono_step) (inv_nonneg.mpr hnpos.le)

/-! ### Sublemma U2: Boundary and Jump-to-Zero Regularity from Good Trajectories -/

theorem cadlag_zero_and_jump_zero_of_good_trajectories {Ω : Type*}
    {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ}
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν_mono : ∀ ω, Monotone (fun s : ℝ≥0 ↦ ν s ω))
    (hν_rc : ∀ ω, IsRightContinuous (fun s : ℝ≥0 ↦ ν s ω))
    {K₀ : Set C(unitInterval, ℝ)} (hK0_comp : IsCompact K₀)
    {f : CadlagUnitInterval} (hf_cont1 : ContinuousAt f 1)
    (hwit : ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (ω : Ω), 1 ≤ n ∧
      rescaledBrownianPath B hB_cont n ω ∈ K₀ ∧
      dist (cadlagToLpOne (rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω))
        (cadlagToLpOne f) < ε) :
    f 0 = 0 ∧ ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0 := by
  have hf0 : f 0 = 0 := by
    by_contra hne0
    let δ : ℝ := |f 0| / 3
    have hδ : 0 < δ := div_pos (abs_pos.mpr hne0) (by norm_num)
    obtain ⟨η₁, hη₁, hball0⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp
        (f.isCadlag.tendsto_nhdsGT (zero_lt_one : (0 : unitInterval) < 1)) δ hδ
    obtain ⟨η₂, hη₂, hequi⟩ := exists_equicontinuous_modulus_of_isCompact hK0_comp hδ
    let η : ℝ := min (1 / 2) (min (η₁ / 2) η₂)
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (half_pos hη₁) hη₂)
    have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
    obtain ⟨n, ω, _, hwK, hdist⟩ := hwit (δ * η / 2) (by positivity)
    have hge : δ * η ≤
        dist (cadlagToLpOne (rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω))
          (cadlagToLpOne f) := by
      rw [← sub_zero η]
      refine integral_Ioo_le_dist_cadlagToLpOne _ f le_rfl hη_pos hη_le1 hδ.le fun x hx ↦ ?_
      let s : unitInterval := ⟨x, hx.1.le, hx.2.le.trans hη_le1⟩
      let τs : unitInterval := rescaledLastResetTime ν n ω s
      have hτ_le_s : (τs : ℝ) ≤ x := by
        rw [rescaledLastResetTime_coe (hν_mono ω) (hν_rc ω) n s]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [hx.1.le]
        · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          have hle : (lastResetTime ν ⟨(n : ℝ) * x, mul_nonneg hnpos.le hx.1.le⟩ ω : ℝ) ≤
              (n : ℝ) * x :=
            lastResetTime_le_self (hν_mono ω) (hν_rc ω) _
          calc (n : ℝ)⁻¹ * (lastResetTime ν ⟨(n : ℝ) * x, mul_nonneg hnpos.le hx.1.le⟩ ω : ℝ)
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * x) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnpos.le)
            _ = x := inv_mul_cancel_left₀ hnpos.ne' x
      have hdiff_s : |s.1 - (τs : ℝ)| ≤ η₂ := by
        rw [abs_of_nonneg (sub_nonneg.mpr ( hτ_le_s))]
        have h1 : x < η₂ := hx.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        linarith [τs.2.1]
      have hξ_le : |rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω s| ≤ δ :=
        hequi _ hwK s τs hdiff_s
      have hfs_near : |f s - f 0| < δ := by
        have hs0 : (0 : unitInterval) < s := Subtype.coe_lt_coe.mp hx.1
        have hds0 : dist s 0 < η₁ := by
          change |x - 0| < η₁
          rw [sub_zero, abs_of_pos hx.1]
          exact hx.2.trans_le ((min_le_right _ _).trans
            ((min_le_left _ _).trans (half_lt_self hη₁).le))
        rw [← Real.dist_eq]
        exact hball0 hs0 hds0
      have hfs_ge : 2 * δ ≤ |f s| := by
        have htri := abs_sub_abs_le_abs_sub (f 0) (f s)
        rw [abs_sub_comm] at htri
        dsimp only [δ] at hfs_near ⊢
        linarith
      have htri2 := abs_sub_abs_le_abs_sub (f s)
        (rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω s)
      rw [abs_sub_comm] at htri2
      linarith
    linarith [mul_pos hδ hη_pos]
  refine ⟨hf0, fun t hnc ↦ ?_⟩
  rcases eq_or_lt_of_le (show (0 : unitInterval) ≤ t from t.2.1) with rfl | ht0
  · exact hf0
  · rcases eq_or_lt_of_le (show t ≤ (1 : unitInterval) from t.2.2) with rfl | ht1
    · exact absurd hf_cont1 hnc
    · by_contra hft_ne
      obtain ⟨L, hL_tend⟩ := f.isCadlag.exists_tendsto_nhdsLT ht0
      have hR_tend := f.isCadlag.tendsto_nhdsGT ht1
      have hL_ne : L ≠ f t := fun hEq ↦
        hnc (continuousAt_of_tendsto_nhdsLT_nhdsGT (hEq ▸ hL_tend) hR_tend)
      let γ : ℝ := min (|f t| / 4) (|L - f t| / 4)
      have hγ : 0 < γ :=
        lt_min (div_pos (abs_pos.mpr hft_ne) (by norm_num))
          (div_pos (abs_pos.mpr (sub_ne_zero.mpr hL_ne)) (by norm_num))
      obtain ⟨η_L, hη_L, hbL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL_tend γ hγ
      obtain ⟨η_R, hη_R, hbR⟩ := Metric.tendsto_nhdsWithin_nhds.mp hR_tend γ hγ
      obtain ⟨η_K, hη_K, hequi⟩ := exists_equicontinuous_modulus_of_isCompact hK0_comp hγ
      have ht0R : 0 < t.1 := Subtype.coe_lt_coe.mpr ht0
      have ht1R : t.1 < 1 := Subtype.coe_lt_coe.mpr ht1
      let η : ℝ := min (min (t.1 / 2) ((1 - t.1) / 2))
        (min (min (η_L / 2) (η_R / 2)) (η_K / 2))
      have hη : 0 < η := lt_min (lt_min (half_pos ht0R) (half_pos (sub_pos.mpr ht1R)))
        (lt_min (lt_min (half_pos hη_L) (half_pos hη_R)) (half_pos hη_K))
      have hη_t0 : η ≤ t.1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hη_t1 : η ≤ (1 - t.1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hη_leL : η < η_L := ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hη_L)
      have hη_leR : η < η_R := ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hη_R)
      have h2η_K : 2 * η ≤ η_K := by
        have hle : η ≤ η_K / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      obtain ⟨n, ω, hn1, hwK, hdist⟩ := hwit (γ * η / 4) (by positivity)
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      let τ := rescaledLastResetTime ν n ω
      let ξ_ω := rescaledWienerResetting B ν hB_cont hν_mono hν_rc n ω
      let w_ω := rescaledBrownianPath B hB_cont n ω
      let t_mid : unitInterval := ⟨t.1 + η / 2, by linarith, by linarith⟩
      rcases lt_or_ge (t.1 - η) (τ t_mid : ℝ) with hrec | hold
      · -- Case A: recent reset after `t - η`; `|ξ_ω| ≤ γ` on `(t + η/2, t + η)` while `|f| ≥ 3γ`
        have hge : 2 * γ * (t.1 + η - (t.1 + η / 2)) ≤
            dist (cadlagToLpOne ξ_ω) (cadlagToLpOne f) := by
          refine integral_Ioo_le_dist_cadlagToLpOne ξ_ω f (by linarith) (by linarith)
            (by linarith) (by positivity) fun x hx ↦ ?_
          let s : unitInterval := ⟨x, by linarith [hx.1], by linarith [hx.2]⟩
          have hts : t_mid ≤ s := Subtype.coe_le_coe.mp hx.1.le
          have hτ_ge : (τ t_mid : ℝ) ≤ (τ s : ℝ) :=
            Subtype.coe_le_coe.mpr (monotone_rescaledLastResetTime (hν_mono ω) (hν_rc ω) n hts)
          have hτ_le_x : (τ s : ℝ) ≤ x := by
            rw [rescaledLastResetTime_coe (hν_mono ω) (hν_rc ω) n s]
            have hle : (lastResetTime ν ⟨(n : ℝ) * x, mul_nonneg hnpos.le (by linarith [hx.1])⟩
                ω : ℝ) ≤ (n : ℝ) * x :=
              lastResetTime_le_self (hν_mono ω) (hν_rc ω) _
            calc (n : ℝ)⁻¹ *
                  (lastResetTime ν ⟨(n : ℝ) * x, mul_nonneg hnpos.le (by linarith [hx.1])⟩ ω : ℝ)
                ≤ (n : ℝ)⁻¹ * ((n : ℝ) * x) :=
                  mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnpos.le)
              _ = x := inv_mul_cancel_left₀ hnpos.ne' x
          have hξ_s : |ξ_ω s| ≤ γ :=
            hequi _ hwK s (τ s) (by rw [abs_of_nonneg (by linarith)]; linarith [hx.2])
          have hfs_near : |f s - f t| < γ := by
            have hgt_t : t < s := Subtype.coe_lt_coe.mp (by linarith [hx.1])
            have hds : dist s t < η_R := by
              change |x - t.1| < η_R
              rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
            rw [← Real.dist_eq]
            exact hbR hgt_t hds
          have hfs_ge : 3 * γ ≤ |f s| := by
            have htri := abs_sub_abs_le_abs_sub (f t) (f s)
            rw [abs_sub_comm] at htri
            have h4 : 4 * γ ≤ |f t| := by
              have : γ ≤ |f t| / 4 := min_le_left _ _; linarith
            linarith
          have htri2 := abs_sub_abs_le_abs_sub (f s) (ξ_ω s)
          rw [abs_sub_comm] at htri2
          linarith
        have hge' : γ * η ≤ dist (cadlagToLpOne ξ_ω) (cadlagToLpOne f) := by
          calc γ * η = 2 * γ * (t.1 + η - (t.1 + η / 2)) := by ring
            _ ≤ dist (cadlagToLpOne ξ_ω) (cadlagToLpOne f) := hge
        linarith [mul_pos hγ hη]
      · -- Case B: no reset in `(n(t - η), n(t + η/2)]`; `τ` is constant on `[t - η, t + η/2]`
        have hnu_const : ∀ (y : ℝ) (hy : y ∈ Set.Icc (t.1 - η) (t.1 + η / 2)),
            ν ⟨(n : ℝ) * y, mul_nonneg hnpos.le (by linarith [hy.1])⟩ ω =
              ν ⟨(n : ℝ) * (t.1 - η), mul_nonneg hnpos.le (by linarith)⟩ ω := by
          intro y hy
          rw [rescaledLastResetTime_coe (hν_mono ω) (hν_rc ω) n t_mid] at hold
          have hmul := mul_le_mul_of_nonneg_left hold hnpos.le
          rw [mul_inv_cancel_left₀ hnpos.ne'] at hmul
          have hlast_le : lastResetTime ν
              ⟨(n : ℝ) * (t.1 + η / 2), mul_nonneg hnpos.le (by linarith)⟩ ω ≤
              ⟨(n : ℝ) * (t.1 - η), mul_nonneg hnpos.le (by linarith)⟩ := hmul
          have hnu_end := (lastResetTime_le_iff (hν_mono ω) (hν_rc ω) _ _).mp hlast_le
          refine le_antisymm ?_
            (hν_mono ω (Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left hy.1 hnpos.le)))
          exact (hν_mono ω (Subtype.coe_le_coe.mp
            (mul_le_mul_of_nonneg_left hy.2 hnpos.le))).trans hnu_end
        have hτ_const : ∀ s : unitInterval, s.1 ∈ Set.Icc (t.1 - η) (t.1 + η / 2) →
            τ s = τ ⟨t.1 - η, by linarith, by linarith⟩ := by
          intro s hs
          ext
          rw [rescaledLastResetTime_coe (hν_mono ω) (hν_rc ω) n s,
            rescaledLastResetTime_coe (hν_mono ω) (hν_rc ω) n _]
          rw [lastResetTime_eq_of_nu_eq (hnu_const s.1 hs)]
        -- Compare integrals on `Ioo (t - η/2) t` and `Ioo t (t + η/2)`
        let g_err (x : ℝ) : ℝ := |ξ_ω (clampUnit x) - f (clampUnit x)|
        have hg_int : IntegrableOn g_err (Set.Icc (0 : ℝ) 1) volume := by
          have hm1 := (memLp_extendClamp ξ_ω 1).integrable le_rfl
          have hm2 := (memLp_extendClamp f 1).integrable le_rfl
          exact (hm1.sub hm2).abs
        have hdist_eq : dist (cadlagToLpOne ξ_ω) (cadlagToLpOne f) =
            ∫ x in Set.Icc (0 : ℝ) 1, g_err x := by
          rw [dist_lpOne_eq_integral_abs_sub]
          refine integral_congr_ae ?_
          filter_upwards [cadlagToLpOne_coeFn ξ_ω, cadlagToLpOne_coeFn f] with x h1 h2
          rw [h1, h2]
        have hdisj_LR : Disjoint (Set.Ioo (t.1 - η / 2) t.1) (Set.Ioo t.1 (t.1 + η / 2)) :=
          Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
        have hsub_LR : Set.Ioo (t.1 - η / 2) t.1 ∪ Set.Ioo t.1 (t.1 + η / 2) ⊆
            Set.Icc (0 : ℝ) 1 := by
          rintro x (hx | hx) <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hsum_le : (∫ x in Set.Ioo (t.1 - η / 2) t.1, g_err x) +
            (∫ x in Set.Ioo t.1 (t.1 + η / 2), g_err x) ≤
            dist (cadlagToLpOne ξ_ω) (cadlagToLpOne f) := by
          rw [hdist_eq, ← setIntegral_union hdisj_LR measurableSet_Ioo
            (hg_int.mono_set fun x hx ↦ hsub_LR (Or.inl hx))
            (hg_int.mono_set fun x hx ↦ hsub_LR (Or.inr hx))]
          exact setIntegral_mono_set hg_int (.of_forall fun _ ↦ abs_nonneg _)
            (.of_forall hsub_LR)
        have hg_shift_int :
            IntegrableOn (fun x ↦ g_err (x + η / 2)) (Set.Ioo (t.1 - η / 2) t.1) volume :=
          (((integrable_indicator_iff measurableSet_Icc).mpr hg_int).comp_add_right
            (η / 2)).integrableOn.congr_fun
            (fun x hx ↦ by
              have hx_in : x + η / 2 ∈ Set.Icc (0 : ℝ) 1 :=
                ⟨by linarith [hx.1], by linarith [hx.2]⟩
              exact Set.indicator_of_mem hx_in g_err)
            measurableSet_Ioo
        have hshift : ∫ x in Set.Ioo t.1 (t.1 + η / 2), g_err x =
            ∫ x in Set.Ioo (t.1 - η / 2) t.1, g_err (x + η / 2) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith : t.1 ≤ t.1 + η / 2),
            ← intervalIntegral.integral_of_le (by linarith : t.1 - η / 2 ≤ t.1),
            intervalIntegral.integral_comp_add_right (fun x ↦ g_err x) (η / 2)]
          congr 1; ring
        rw [hshift, ← integral_add (hg_int.mono_set fun x hx ↦ hsub_LR (Or.inl hx)) hg_shift_int]
          at hsum_le
        have hpt_lb : ∀ x ∈ Set.Ioo (t.1 - η / 2) t.1, γ ≤ g_err x + g_err (x + η / 2) := by
          intro x hx
          have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hx2Icc : x + η / 2 ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by linarith [hx.1], by linarith [hx.2]⟩
          let s₁ : unitInterval := ⟨x, hxIcc⟩
          let s₂ : unitInterval := ⟨x + η / 2, hx2Icc⟩
          have hs1_coe : (s₁ : ℝ) = x := rfl
          have hs2_coe : (s₂ : ℝ) = x + η / 2 := rfl
          have hτ1 := hτ_const s₁ ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hτ2 := hτ_const s₂ ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hξ_diff : |ξ_ω s₂ - ξ_ω s₁| ≤ γ := by
            have heq_w : ξ_ω s₂ - ξ_ω s₁ = w_ω s₂ - w_ω s₁ := by
              change (w_ω s₂ - w_ω (τ s₂)) - (w_ω s₁ - w_ω (τ s₁)) = _
              rw [hτ1, hτ2]; ring
            rw [heq_w]
            exact hequi _ hwK s₂ s₁ (by
              change |(x + η / 2) - x| ≤ η_K
              rw [add_sub_cancel_left, abs_of_pos (half_pos hη)]; linarith)
          have hf1_near : |f s₁ - L| < γ := by
            have hlt_t : s₁ < t := Subtype.coe_lt_coe.mp hx.2
            have hds1 : dist s₁ t < η_L := by
              change |x - t.1| < η_L
              rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.1]
            rw [← Real.dist_eq]
            exact hbL hlt_t hds1
          have hf2_near : |f s₂ - f t| < γ := by
            have hgt_t : t < s₂ := Subtype.coe_lt_coe.mp (by linarith [hx.1])
            have hds2 : dist s₂ t < η_R := by
              change |(x + η / 2) - t.1| < η_R
              rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
            rw [← Real.dist_eq]
            exact hbR hgt_t hds2
          have hf_jump : 2 * γ ≤ |f s₂ - f s₁| := by
            have h4 : 4 * γ ≤ |L - f t| := by
              have : γ ≤ |L - f t| / 4 := min_le_right _ _; linarith
            have ht1' := abs_sub_le L (f s₁) (f t)
            have ht2' := abs_sub_le (f s₁) (f s₂) (f t)
            rw [abs_sub_comm L (f s₁), abs_sub_comm (f s₁) (f s₂)] at *
            linarith
          dsimp only [g_err]
          rw [clampUnit_of_mem hxIcc, clampUnit_of_mem hx2Icc]
          have htri_all : |f s₂ - f s₁| ≤
              |ξ_ω s₁ - f s₁| + |ξ_ω s₂ - f s₂| + |ξ_ω s₂ - ξ_ω s₁| := by
            calc |f s₂ - f s₁|
                = |(f s₂ - ξ_ω s₂) + (ξ_ω s₁ - f s₁) + (ξ_ω s₂ - ξ_ω s₁)| := by ring_nf
              _ ≤ |(f s₂ - ξ_ω s₂) + (ξ_ω s₁ - f s₁)| + |ξ_ω s₂ - ξ_ω s₁| := abs_add_le _ _
              _ ≤ |f s₂ - ξ_ω s₂| + |ξ_ω s₁ - f s₁| + |ξ_ω s₂ - ξ_ω s₁| :=
                  add_le_add (abs_add_le _ _) le_rfl
              _ = |ξ_ω s₁ - f s₁| + |ξ_ω s₂ - f s₂| + |ξ_ω s₂ - ξ_ω s₁| := by
                  rw [abs_sub_comm (f s₂) (ξ_ω s₂)]; ring
          linarith
        have hint_lb : γ * (η / 2) ≤ ∫ x in Set.Ioo (t.1 - η / 2) t.1,
            (g_err x + g_err (x + η / 2)) := by
          have hconst_eq : γ * (η / 2) = ∫ _ in Set.Ioo (t.1 - η / 2) t.1, γ := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
          rw [hconst_eq]
          exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            ((hg_int.mono_set fun x hx ↦ hsub_LR (Or.inl hx)).add hg_shift_int)
            measurableSet_Ioo hpt_lb
        have hge' : γ * η / 2 ≤ dist (cadlagToLpOne ξ_ω) (cadlagToLpOne f) := by
          calc γ * η / 2 = γ * (η / 2) := by ring
            _ ≤ _ := hint_lb.trans hsum_le
        linarith [mul_pos hγ hη]

/-! ### Sublemma U3: Finite Sorted Closed Excursion Subintervals -/

private lemma continuous_on_ZeroIntegral_eq_zero {h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn h (Set.Icc a b))
    (hint : ∫ x in Set.Icc a b, |h x| = 0) :
    ∀ x ∈ Set.Icc a b, h x = 0 := by
  intro x₀ hx₀
  by_contra hne
  have hpos : 0 < |h x₀| := abs_pos.mpr hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont.abs x₀ hx₀ (|h x₀| / 2) (half_pos hpos)
  let L : ℝ := max a (x₀ - δ / 2)
  let R : ℝ := min b (x₀ + δ / 2)
  have hLR : L < R := by
    dsimp only [L, R]
    exact max_lt_iff.mpr
      ⟨lt_min hab (by linarith [hx₀.1]), lt_min (by linarith [hx₀.2]) (by linarith)⟩
  have hsub : Set.Icc L R ⊆ Set.Icc a b :=
    fun x hx ↦ ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
  have hge_on : ∀ x ∈ Set.Icc L R, |h x₀| / 2 ≤ |h x| := fun x hx ↦ by
    have hdx : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a (x₀ - δ / 2)).trans hx.1],
        by linarith [hx.2.trans (min_le_right b (x₀ + δ / 2))]⟩
    have hd := hball x (hsub hx) hdx
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hint_pos : 0 < ∫ x in Set.Icc a b, |h x| := by
    have hint_ab : IntegrableOn (fun x ↦ |h x|) (Set.Icc a b) volume :=
      hcont.abs.integrableOn_Icc
    calc 0 < (|h x₀| / 2) * (R - L) := mul_pos (half_pos hpos) (sub_pos.mpr hLR)
      _ = ∫ _ in Set.Icc L R, (|h x₀| / 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hLR.le), smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Set.Icc L R, |h x| :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            (hint_ab.mono_set hsub) measurableSet_Icc hge_on
      _ ≤ ∫ x in Set.Icc a b, |h x| :=
          setIntegral_mono_set hint_ab (.of_forall fun _ ↦ abs_nonneg _) (.of_forall hsub)
  linarith

theorem finite_intervals_cameronMartin_witness {Ω : Type*} [MeasurableSpace Ω]
    {r : ℝ≥0} {B : ℝ≥0 → Ω → ℝ} {ν : ℝ≥0 → Ω → ℕ} {P : Measure Ω}
    (hB : IsPreBrownianReal B P) (hB_meas : ∀ u : ℝ≥0, Measurable (B u))
    (hB_cont : ∀ ω, Continuous (B · ω))
    (hν : IsPoissonProcess r ν P)
    (hindep : IndepFun (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ ν t ω) P)
    {K₀ : Set C(unitInterval, ℝ)} (hK0_comp : IsCompact K₀)
    {C : ℝ} (hC : 0 ≤ C) {f : CadlagUnitInterval}
    (_hf0 : f 0 = 0) (hjump : ∀ t : unitInterval, ¬ ContinuousAt f t → f t = 0)
    (hU_K0 : ∀ ε : ℝ, 0 < ε → (-C : EReal) ≤
      limsup (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log (P ({ω | rescaledBrownianPath B hB_cont n ω ∈ K₀} ∩
            {ω | dist (cadlagToLpOne
              (rescaledWienerResetting B ν hB_cont hν.monotone hν.right_continuous n ω))
                (cadlagToLpOne f) < ε}))) atTop)
    {m : ℕ} {a b : Fin m → ℝ}
    (hab : ∀ j : Fin m, a j < b j)
    (hsub_U : ∀ j : Fin m, Set.Icc (a j) (b j) ⊆ nonzeroIoo f)
    (hord : ∀ {i j : Fin m}, i < j → b i < a j) :
    (r : ℝ) * ∑ j : Fin m, (b j - a j) ≤ C ∧
      ∃ w_star : C(unitInterval, ℝ),
        cameronMartinRate w_star ≤ ENNReal.ofReal (C - (r : ℝ) * ∑ j : Fin m, (b j - a j)) ∧
        ∀ j : Fin m, ∀ s : unitInterval, s.1 ∈ Set.Icc (a j) (b j) →
          f s - f ⟨a j, (nonzeroIoo_subset_Ioo f (hsub_U j ⟨le_rfl, (hab j).le⟩)).1.le,
            (nonzeroIoo_subset_Ioo f (hsub_U j ⟨le_rfl, (hab j).le⟩)).2.le⟩ =
            w_star s - w_star ⟨a j, (nonzeroIoo_subset_Ioo f (hsub_U j ⟨le_rfl, (hab j).le⟩)).1.le,
              (nonzeroIoo_subset_Ioo f (hsub_U j ⟨le_rfl, (hab j).le⟩)).2.le⟩ := by
  have := hν.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨by simp [hC], 0, by simp, fun j ↦ Fin.elim0 j⟩
  have hne_m : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm_pos⟩⟩
  have hopen := isOpen_nonzeroIoo hjump
  have ha0 (j : Fin m) : 0 < a j := (nonzeroIoo_subset_Ioo f (hsub_U j ⟨le_rfl, (hab j).le⟩)).1
  have hb1 (j : Fin m) : b j < 1 := (nonzeroIoo_subset_Ioo f (hsub_U j ⟨(hab j).le, le_rfl⟩)).2
  have hex_ext : ∀ j : Fin m, ∃ η_j : ℝ, 0 < η_j ∧ Set.Icc (a j) (b j + η_j) ⊆ nonzeroIoo f := by
    intro j
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen (b j) (hsub_U j ⟨(hab j).le, le_rfl⟩)
    refine ⟨ρ / 2, half_pos hρ, fun x hx ↦ ?_⟩
    rcases le_or_gt x (b j) with hle | hgt
    · exact hsub_U j ⟨hx.1, hle⟩
    · refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      linarith [hx.2]
  choose η_open hη_open hIcc_ext using hex_ext
  let η₀ : ℝ := Finset.univ.inf' hne_m η_open
  have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff hne_m).mpr fun j _ ↦ hη_open j
  have hIcc_η₀ (j : Fin m) : Set.Icc (a j) (b j + η₀) ⊆ nonzeroIoo f := fun x hx ↦
    hIcc_ext j ⟨hx.1,
      hx.2.trans (add_le_add (le_refl (b j)) (Finset.inf'_le η_open (Finset.mem_univ j)))⟩
  have hcont_clamp : Continuous clampUnit :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id))
      (fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have hcont_f_on : ∀ {S : Set ℝ}, S ⊆ nonzeroIoo f →
      ContinuousOn (fun x : ℝ ↦ f (clampUnit x)) S := by
    intro S hS x hx
    have hxU := hS hx
    have hxIoo := nonzeroIoo_subset_Ioo f hxU
    let xPt : unitInterval := ⟨x, hxIoo.1.le, hxIoo.2.le⟩
    have hcont_pt : ContinuousAt f xPt := by
      by_contra hnc; exact hxU.2 (hjump _ hnc)
    have hcl_eq : clampUnit x = xPt := clampUnit_of_mem ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hcont_comp : ContinuousAt (fun y : ℝ ↦ f (clampUnit y)) x :=
      (hcl_eq ▸ hcont_pt).comp hcont_clamp.continuousAt
    exact hcont_comp.continuousWithinAt
  have hex_min : ∀ j : Fin m, ∃ δ_j : ℝ, 0 < δ_j ∧
      ∀ x ∈ Set.Icc (a j) (b j + η₀), 2 * δ_j ≤ |f (clampUnit x)| := by
    intro j
    obtain ⟨x_m, hxm_in, hxm_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨a j, le_rfl, (hab j).le.trans (by linarith)⟩ (hcont_f_on (hIcc_η₀ j)).abs
    have hxmU := hIcc_η₀ j hxm_in
    have hxmIcc : x_m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(nonzeroIoo_subset_Ioo f hxmU).1.le, (nonzeroIoo_subset_Ioo f hxmU).2.le⟩
    have hpos : 0 < |f (clampUnit x_m)| := by
      rw [clampUnit_of_mem hxmIcc]
      exact abs_pos.mpr hxmU.2
    refine ⟨|f (clampUnit x_m)| / 2, half_pos hpos, fun x hx ↦ ?_⟩
    have hle : |f (clampUnit x_m)| ≤ |f (clampUnit x)| := hxm_min hx
    linarith
  choose δ_j hδ_j h2δ_j using hex_min
  let δ : ℝ := Finset.univ.inf' hne_m δ_j
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne_m).mpr fun j _ ↦ hδ_j j
  have h2δ (j : Fin m) (x : ℝ) (hx : x ∈ Set.Icc (a j) (b j + η₀)) :
      2 * δ ≤ |f (clampUnit x)| :=
    (mul_le_mul_of_nonneg_left (Finset.inf'_le δ_j (Finset.mem_univ j)) zero_le_two).trans
      (h2δ_j j x hx)
  obtain ⟨η_K, hη_K, hequi⟩ := exists_equicontinuous_modulus_of_isCompact hK0_comp hδ
  let η : ℝ := min η₀ η_K
  have hη : 0 < η := lt_min hη₀ hη_K
  obtain ⟨B_K, hBK_pos, hBK⟩ := hK0_comp.isBounded.exists_pos_norm_le
  -- Define the Lipschitz integral discrepancy functional `Φ j (w, c)`
  let Φ (j : Fin m) (p : C(unitInterval, ℝ) × ℝ) : ℝ :=
    ∫ x in Set.Icc (a j) (b j), |p.1 (clampUnit x) - p.2 - f (clampUnit x)|
  have hΦ_cont (j : Fin m) : Continuous (Φ j) := by
    refine (LipschitzWith.of_dist_le_mul (K := 2) fun p₁ p₂ ↦ ?_).continuous
    dsimp only [Φ]
    have hint (p : C(unitInterval, ℝ) × ℝ) :
        IntegrableOn (fun x : ℝ ↦ |p.1 (clampUnit x) - p.2 - f (clampUnit x)|)
          (Set.Icc (a j) (b j)) volume :=
      (((p.1.continuous.comp hcont_clamp).continuousOn.sub continuousOn_const).sub
        (hcont_f_on (hsub_U j))).abs.integrableOn_Icc
    rw [Real.dist_eq, ← integral_sub (hint p₁) (hint p₂)]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∀ x ∈ Set.Icc (a j) (b j),
        |(|p₁.1 (clampUnit x) - p₁.2 - f (clampUnit x)| -
          |p₂.1 (clampUnit x) - p₂.2 - f (clampUnit x)|)| ≤ 2 * dist p₁ p₂ := by
      intro x _
      have h1 := abs_abs_sub_abs_le (p₁.1 (clampUnit x) - p₁.2 - f (clampUnit x))
        (p₂.1 (clampUnit x) - p₂.2 - f (clampUnit x))
      have h2 : |(p₁.1 (clampUnit x) - p₁.2 - f (clampUnit x)) -
          (p₂.1 (clampUnit x) - p₂.2 - f (clampUnit x))| ≤
          |p₁.1 (clampUnit x) - p₂.1 (clampUnit x)| + |p₁.2 - p₂.2| := by
        calc |(p₁.1 (clampUnit x) - p₁.2 - f (clampUnit x)) -
              (p₂.1 (clampUnit x) - p₂.2 - f (clampUnit x))|
            = |(p₁.1 (clampUnit x) - p₂.1 (clampUnit x)) - (p₁.2 - p₂.2)| := by ring_nf
          _ ≤ |p₁.1 (clampUnit x) - p₂.1 (clampUnit x)| + |p₁.2 - p₂.2| := abs_sub _ _
      have hd1 : |p₁.1 (clampUnit x) - p₂.1 (clampUnit x)| ≤ dist p₁ p₂ :=
        (ContinuousMap.dist_apply_le_dist _).trans (le_max_left (dist p₁.1 p₂.1) (dist p₁.2 p₂.2))
      have hd2 : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := le_max_right (dist p₁.1 p₂.1) (dist p₁.2 p₂.2)
      linarith
    calc ∫ x in Set.Icc (a j) (b j),
          |(|p₁.1 (clampUnit x) - p₁.2 - f (clampUnit x)| -
            |p₂.1 (clampUnit x) - p₂.2 - f (clampUnit x)|)|
        ≤ ∫ _ in Set.Icc (a j) (b j), (2 * dist p₁ p₂) :=
          setIntegral_mono_on ((hint p₁).sub (hint p₂)).abs
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
      _ = (b j - a j) * (2 * dist p₁ p₂) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr (hab j).le), smul_eq_mul]
      _ ≤ 1 * (2 * dist p₁ p₂) :=
          mul_le_mul_of_nonneg_right (by linarith [ha0 j, hb1 j]) (by positivity)
      _ = (2 : ℝ≥0) * dist p₁ p₂ := by push_cast; ring
  -- Poisson no-reset event `B_pois n` and its exact probability
  let tA (n : ℕ) (j : Fin m) : ℝ≥0 := ⟨(n : ℝ) * a j, mul_nonneg (Nat.cast_nonneg n) (ha0 j).le⟩
  let tB (n : ℕ) (j : Fin m) : ℝ≥0 :=
    ⟨(n : ℝ) * b j, mul_nonneg (Nat.cast_nonneg n) ((ha0 j).le.trans (hab j).le)⟩
  let B_pois (n : ℕ) : Set Ω := ⋂ j : Fin m, {ω | ν (tB n j) ω - ν (tA n j) ω = 0}
  have hB_comap (n : ℕ) :
      MeasurableSet[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ ν t ω) MeasurableSpace.pi]
        (B_pois n) :=
    MeasurableSet.iInter fun j ↦
      measurableSet_comap_nu_sub (tB n j) (tA n j) (measurableSet_singleton 0)
  let S_len : ℝ := ∑ j : Fin m, (b j - a j)
  have hS_len_pos : 0 < S_len :=
    Finset.sum_pos (fun j _ ↦ sub_pos.mpr (hab j)) hne_m
  have hP_Bpois (n : ℕ) :
      P (B_pois n) = ENNReal.ofReal (Real.exp (-(n : ℝ) * (r : ℝ) * S_len)) := by
    let T : Fin (2 * m + 1) → ℝ≥0 := fun idx ↦
      if idx.1 = 0 then 0
      else
        let q := (idx.1 - 1) / 2
        let rem := (idx.1 - 1) % 2
        if hq : q < m then
          if rem = 0 then tA n ⟨q, hq⟩ else tB n ⟨q, hq⟩
        else 0
    have hT_0 : T ⟨0, Nat.zero_lt_succ _⟩ = 0 := by simp [T]
    have hT_1 (j : Fin m) : T ⟨2 * j.1 + 1, by omega⟩ = tA n j := by simp [T, j.2]
    have hT_2 (j : Fin m) : T ⟨2 * j.1 + 2, by omega⟩ = tB n j := by
      have hq : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp [T, hq, j.2]
    have hT_mono : Monotone T := by
      refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
      rcases eq_or_ne i.1 0 with hi0 | hi_pos
      · have hi_eq : i.castSucc = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi0
        rw [hi_eq, hT_0]; exact zero_le
      · let q := (i.1 - 1) / 2
        let rem := (i.1 - 1) % 2
        have hi_eq : i.1 - 1 = 2 * q + rem := by dsimp only [q, rem]; omega
        have hq_lt : q < m := by have := i.2; omega
        rcases (show rem = 0 ∨ rem = 1 by dsimp only [rem]; omega) with hr0 | hr1
        · have hc : i.castSucc = ⟨2 * q + 1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_castSucc]; omega)
          have hs : i.succ = ⟨2 * q + 2, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
          rw [hc, hs, hT_1 ⟨q, hq_lt⟩, hT_2 ⟨q, hq_lt⟩]
          exact Subtype.coe_le_coe.mp
            (mul_le_mul_of_nonneg_left (hab ⟨q, hq_lt⟩).le (Nat.cast_nonneg n))
        · have hq1_lt : q + 1 < m := by have := i.2; omega
          have hc : i.castSucc = ⟨2 * q + 2, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_castSucc]; omega)
          have hs : i.succ = ⟨2 * (q + 1) + 1, by omega⟩ := Fin.ext (by simp [Fin.val_succ]; omega)
          rw [hc, hs, hT_2 ⟨q, hq_lt⟩, hT_1 ⟨q + 1, hq1_lt⟩]
          exact Subtype.coe_le_coe.mp
            (mul_le_mul_of_nonneg_left
              (hord (show (⟨q, hq_lt⟩ : Fin m) < ⟨q + 1, hq1_lt⟩ from Nat.lt_succ_self q)).le
              (Nat.cast_nonneg n))
    have hind_T := hν.hasIndepIncrements (2 * m) T hT_mono
    let idx1 (j : Fin m) : Fin (2 * m) := ⟨2 * j.1 + 1, by omega⟩
    have hinj1 : Function.Injective idx1 := fun i₁ i₂ h ↦ by
      have hv := congrArg Fin.val h; dsimp only [idx1] at hv; exact Fin.ext (by omega)
    let S1 : Finset (Fin (2 * m)) := Finset.univ.image idx1
    have hidx_ev (j : Fin m) :
        (fun ω ↦ ν (T (idx1 j).succ) ω - ν (T (idx1 j).castSucc) ω) ⁻¹' ({0} : Set ℕ) =
          {ω | ν (tB n j) ω - ν (tA n j) ω = 0} := by
      have hc : (idx1 j).castSucc = ⟨2 * j.1 + 1, by omega⟩ := rfl
      have hs : (idx1 j).succ = ⟨2 * j.1 + 2, by omega⟩ := Fin.ext (by simp [idx1])
      rw [hc, hs, hT_1 j, hT_2 j]; rfl
    have hB_eq : B_pois n = ⋂ i ∈ S1,
        (fun ω ↦ ν (T i.succ) ω - ν (T i.castSucc) ω) ⁻¹' ({0} : Set ℕ) := by
      ext ω
      simp only [B_pois, S1, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_iInter]
      exact ⟨fun h i ⟨j, hj⟩ ↦ by subst hj; rw [hidx_ev j]; exact h j,
        fun h j ↦ by have hj := h (idx1 j) ⟨j, rfl⟩; rwa [hidx_ev j] at hj⟩
    rw [hB_eq, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind_T S1
      (sets := fun _ ↦ {0}) (fun _ _ ↦ measurableSet_singleton 0),
      Finset.prod_image (fun x _ y _ h ↦ hinj1 h)]
    have hterm (j : Fin m) :
        P ((fun ω ↦ ν (T (idx1 j).succ) ω - ν (T (idx1 j).castSucc) ω) ⁻¹' ({0} : Set ℕ)) =
          ENNReal.ofReal (Real.exp (-(r : ℝ) * (n : ℝ) * (b j - a j))) := by
      rw [hidx_ev j]
      have hst : tA n j ≤ tB n j :=
        Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left (hab j).le (Nat.cast_nonneg n))
      have hlaw : P ((fun ω ↦ ν (tB n j) ω - ν (tA n j) ω) ⁻¹' ({0} : Set ℕ)) =
          poissonMeasure (r * (tB n j - tA n j)) {0} :=
        (hν.hasLaw_sub hst).measure_eq (measurableSet_singleton 0)
      have htA_coe : (tA n j : ℝ) = (n : ℝ) * a j := rfl
      have htB_coe : (tB n j : ℝ) = (n : ℝ) * b j := rfl
      change P ((fun ω ↦ ν (tB n j) ω - ν (tA n j) ω) ⁻¹' ({0} : Set ℕ)) = _
      rw [hlaw, ProbabilityTheory.poissonMeasure_singleton]
      congr 1
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
        NNReal.coe_mul, NNReal.coe_sub hst, htA_coe, htB_coe]
      congr 1; ring
    simp_rw [hterm]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
    congr 2
    dsimp only [S_len]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- Closed compact target set `F_ε` for `0 < ε < δ * η`
  let F_set (ε : ℝ) : Set C(unitInterval, ℝ) :=
    ⋂ j : Fin m, Prod.fst '' {p : C(unitInterval, ℝ) × ℝ |
      p.1 ∈ K₀ ∧ p.2 ∈ Set.Icc (-B_K) B_K ∧ Φ j p ≤ ε}
  have hF_comp (ε : ℝ) : IsCompact (F_set ε) := by
    have h1 (j : Fin m) : IsCompact (Prod.fst '' {p : C(unitInterval, ℝ) × ℝ |
        p.1 ∈ K₀ ∧ p.2 ∈ Set.Icc (-B_K) B_K ∧ Φ j p ≤ ε}) := by
      have hsub_prod : {p : C(unitInterval, ℝ) × ℝ |
          p.1 ∈ K₀ ∧ p.2 ∈ Set.Icc (-B_K) B_K ∧ Φ j p ≤ ε} =
          (K₀ ×ˢ Set.Icc (-B_K) B_K) ∩ {p | Φ j p ≤ ε} := by
        ext ⟨w, c⟩; simp [and_assoc]
      rw [hsub_prod]
      exact ((hK0_comp.prod isCompact_Icc).inter_right
        (isClosed_le (hΦ_cont j) continuous_const)).image continuous_fst
    have hsub_K0 : F_set ε ⊆ K₀ := fun w hw ↦ by
      obtain ⟨p, hp, rfl⟩ := Set.mem_iInter.mp hw ⟨0, hm_pos⟩
      exact hp.1
    exact hK0_comp.of_isClosed_subset (isClosed_iInter fun j ↦ (h1 j).isClosed) hsub_K0
  -- Key inclusion for `0 < ε < δ * η` and `n ≥ 1`
  have hincl (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < δ * η) (n : ℕ) (hn1 : 1 ≤ n) :
      ({ω | rescaledBrownianPath B hB_cont n ω ∈ K₀} ∩
        {ω | dist (cadlagToLpOne
          (rescaledWienerResetting B ν hB_cont hν.monotone hν.right_continuous n ω))
            (cadlagToLpOne f) < ε}) ⊆
        (rescaledBrownianPath B hB_cont n ⁻¹' F_set ε) ∩ B_pois n := by
    rintro ω ⟨hwK, hdist⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let w_ω := rescaledBrownianPath B hB_cont n ω
    let ξ_ω := rescaledWienerResetting B ν hB_cont hν.monotone hν.right_continuous n ω
    let τ := rescaledLastResetTime ν n ω
    have hno_reset : ∀ j : Fin m, ν (tB n j) ω - ν (tA n j) ω = 0 := by
      intro j
      by_contra hne0
      have hlt_nu : ν (tA n j) ω < ν (tB n j) ω := by omega
      let bPt : unitInterval := ⟨b j, (ha0 j).le.trans (hab j).le, (hb1 j).le⟩
      have ha_lt_τ : a j < (τ bPt : ℝ) := by
        rw [rescaledLastResetTime_coe (hν.monotone ω) (hν.right_continuous ω) n bPt]
        have hlt_last : tA n j < lastResetTime ν (tB n j) ω :=
          (lt_lastResetTime_iff (hν.monotone ω) (hν.right_continuous ω) _ _).mpr hlt_nu
        have hltR : (n : ℝ) * a j < (lastResetTime ν (tB n j) ω : ℝ) := hlt_last
        calc a j = (n : ℝ)⁻¹ * ((n : ℝ) * a j) := (inv_mul_cancel_left₀ hnpos.ne' (a j)).symm
          _ < (n : ℝ)⁻¹ * (lastResetTime ν (tB n j) ω : ℝ) :=
              mul_lt_mul_of_pos_left hltR (inv_pos.mpr hnpos)
      have hτ_le_b : (τ bPt : ℝ) ≤ b j := by
        rw [rescaledLastResetTime_coe (hν.monotone ω) (hν.right_continuous ω) n bPt]
        have hle_last : (lastResetTime ν (tB n j) ω : ℝ) ≤ (n : ℝ) * b j :=
          lastResetTime_le_self (hν.monotone ω) (hν.right_continuous ω) _
        calc (n : ℝ)⁻¹ * (lastResetTime ν (tB n j) ω : ℝ)
            ≤ (n : ℝ)⁻¹ * ((n : ℝ) * b j) :=
              mul_le_mul_of_nonneg_left hle_last (inv_nonneg.mpr hnpos.le)
          _ = b j := inv_mul_cancel_left₀ hnpos.ne' (b j)
      have hb_η_le1 : (τ bPt : ℝ) + η ≤ 1 := by
        have hb_η0_lt1 : b j + η₀ < 1 :=
          (nonzeroIoo_subset_Ioo f (hIcc_η₀ j ⟨by linarith [hab j], le_rfl⟩)).2
        linarith [min_le_left η₀ η_K]
      have hge_dist : δ * ((τ bPt : ℝ) + η - (τ bPt : ℝ)) ≤
          dist (cadlagToLpOne ξ_ω) (cadlagToLpOne f) := by
        refine integral_Ioo_le_dist_cadlagToLpOne ξ_ω f (τ bPt).2.1 (by linarith) hb_η_le1 hδ.le
          fun x hx ↦ ?_
        let s : unitInterval := ⟨x, (τ bPt).2.1.trans hx.1.le, hx.2.le.trans hb_η_le1⟩
        have hτb_le_τs : (τ bPt : ℝ) ≤ (τ s : ℝ) :=
          Subtype.coe_le_coe.mpr (rescaledLastResetTime_self_le_of_ge
            (hν.monotone ω) (hν.right_continuous ω) hn1 hx.1.le)
        have hτs_le_x : (τ s : ℝ) ≤ x := by
          rw [rescaledLastResetTime_coe (hν.monotone ω) (hν.right_continuous ω) n s]
          have hle_s : (lastResetTime ν ⟨(n : ℝ) * x, mul_nonneg hnpos.le s.2.1⟩ ω : ℝ) ≤
              (n : ℝ) * x :=
            lastResetTime_le_self (hν.monotone ω) (hν.right_continuous ω) _
          calc (n : ℝ)⁻¹ * (lastResetTime ν ⟨(n : ℝ) * x, mul_nonneg hnpos.le s.2.1⟩ ω : ℝ)
              ≤ (n : ℝ)⁻¹ * ((n : ℝ) * x) :=
                mul_le_mul_of_nonneg_left hle_s (inv_nonneg.mpr hnpos.le)
            _ = x := inv_mul_cancel_left₀ hnpos.ne' x
        have hξ_s : |ξ_ω s| ≤ δ := hequi _ hwK s (τ s) (by
          rw [abs_of_nonneg (sub_nonneg.mpr hτs_le_x)]
          linarith [hx.2, min_le_right η₀ η_K])
        have hx_ext : x ∈ Set.Icc (a j) (b j + η₀) :=
          ⟨by linarith [hx.1], by linarith [hx.2, min_le_left η₀ η_K]⟩
        have hfs_ge : 2 * δ ≤ |f s| := by
          have hcl : clampUnit x = s := clampUnit_of_mem s.2
          simpa only [hcl] using h2δ j x hx_ext
        have htri := abs_sub_abs_le_abs_sub (f s) (ξ_ω s)
        rw [abs_sub_comm] at htri
        linarith
      have hge' : δ * η ≤ dist (cadlagToLpOne ξ_ω) (cadlagToLpOne f) := by
        calc δ * η = δ * ((τ bPt : ℝ) + η - (τ bPt : ℝ)) := by ring
          _ ≤ _ := hge_dist
      have hdist' : dist (cadlagToLpOne ξ_ω) (cadlagToLpOne f) < ε := hdist
      linarith
    refine ⟨Set.mem_iInter.mpr fun j ↦ ?_, Set.mem_iInter.mpr hno_reset⟩
    let aPt : unitInterval := ⟨a j, (ha0 j).le, (hab j).le.trans (hb1 j).le⟩
    let c_j : ℝ := w_ω (τ aPt)
    have hc_mem : c_j ∈ Set.Icc (-B_K) B_K :=
      abs_le.mp ((w_ω.norm_coe_le_norm (τ aPt)).trans (hBK _ hwK))
    refine ⟨(w_ω, c_j), ⟨hwK, hc_mem, ?_⟩, rfl⟩
    dsimp only [Φ]
    have hτ_eq_on : ∀ x ∈ Set.Icc (a j) (b j),
        ξ_ω (clampUnit x) = w_ω (clampUnit x) - c_j := by
      intro x hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨(ha0 j).le.trans hx.1, hx.2.trans (hb1 j).le⟩
      rw [clampUnit_of_mem hxIcc]
      change w_ω ⟨x, hxIcc⟩ - w_ω (τ ⟨x, hxIcc⟩) = w_ω ⟨x, hxIcc⟩ - w_ω (τ aPt)
      congr 2
      ext
      rw [rescaledLastResetTime_coe (hν.monotone ω) (hν.right_continuous ω) n ⟨x, hxIcc⟩,
        rescaledLastResetTime_coe (hν.monotone ω) (hν.right_continuous ω) n aPt]
      congr 1
      refine congrArg Subtype.val (lastResetTime_eq_of_nu_eq (le_antisymm ?_ ?_))
      · exact (hν.monotone ω (Subtype.coe_le_coe.mp
          (mul_le_mul_of_nonneg_left hx.2 hnpos.le))).trans
            (Nat.sub_eq_zero_iff_le.mp (hno_reset j))
      · exact hν.monotone ω (Subtype.coe_le_coe.mp (mul_le_mul_of_nonneg_left hx.1 hnpos.le))
    have hcongr_j : ∫ x in Set.Icc (a j) (b j), |w_ω (clampUnit x) - c_j - f (clampUnit x)| =
        ∫ x in Set.Icc (a j) (b j),
          |((cadlagToLpOne ξ_ω : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
            ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x| := by
      have hsub_ab : Set.Icc (a j) (b j) ⊆ Set.Icc (0 : ℝ) 1 :=
        fun x hx ↦ ⟨(ha0 j).le.trans hx.1, hx.2.trans (hb1 j).le⟩
      have h1 := ae_restrict_of_ae_restrict_of_subset hsub_ab (cadlagToLpOne_coeFn ξ_ω)
      have h2 := ae_restrict_of_ae_restrict_of_subset hsub_ab (cadlagToLpOne_coeFn f)
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, h1, h2] with x hx hξx hfx
      rw [hξx, hfx, hτ_eq_on x hx]
    rw [hcongr_j]
    have hsub_ab : Set.Icc (a j) (b j) ⊆ Set.Icc (0 : ℝ) 1 :=
      fun x hx ↦ ⟨(ha0 j).le.trans hx.1, hx.2.trans (hb1 j).le⟩
    have hint_all : IntegrableOn
        (fun x : ℝ ↦ |((cadlagToLpOne ξ_ω : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x -
          ((cadlagToLpOne f : Lp ℝ 1 unitLebesgue) : ℝ → ℝ) x|) (Set.Icc (0 : ℝ) 1) volume :=
      ((memLp_one_iff_integrable.mp (Lp.memLp _)).sub
        (memLp_one_iff_integrable.mp (Lp.memLp _))).abs
    refine (setIntegral_mono_set hint_all (.of_forall fun _ ↦ abs_nonneg _)
      (.of_forall hsub_ab)).trans ?_
    rw [← dist_lpOne_eq_integral_abs_sub]
    exact hdist.le
  -- Combine with Schilder's upper bound on `F_set ε`
  have hLDP_B := hasLDP_rescaledBrownian_continuous hB hB_meas hB_cont
  have hbound_ε (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < δ * η) :
      ((-C : ℝ) : EReal) ≤ -((⨅ w ∈ F_set ε, cameronMartinRate w : ℝ≥0∞) : EReal) +
        ((-((r : ℝ) * S_len) : ℝ) : EReal) := by
    have hub_B := hLDP_B.upper_bound (F_set ε) (hF_comp ε).isClosed
    have hle_seq : ∀ᶠ n : ℕ in atTop,
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log (P ({ω | rescaledBrownianPath B hB_cont n ω ∈ K₀} ∩
            {ω | dist (cadlagToLpOne
              (rescaledWienerResetting B ν hB_cont hν.monotone hν.right_continuous n ω))
                (cadlagToLpOne f) < ε})) ≤
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log ((P.map (rescaledBrownianPath B hB_cont n)) (F_set ε)) +
        ((-((r : ℝ) * S_len) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hm_F := (hF_comp ε).isClosed.measurableSet
      have hprob_le : P ({ω | rescaledBrownianPath B hB_cont n ω ∈ K₀} ∩
          {ω | dist (cadlagToLpOne
            (rescaledWienerResetting B ν hB_cont hν.monotone hν.right_continuous n ω))
              (cadlagToLpOne f) < ε}) ≤
          ((P.map (rescaledBrownianPath B hB_cont n)) (F_set ε)) * P (B_pois n) := by
        rw [Measure.map_apply (measurable_rescaledBrownianPath hB_meas hB_cont n) hm_F,
          ← indepFun_rescaledBrownianPath_nu_measure_inter hB_cont hindep n hm_F (hB_comap n)]
        exact measure_mono (hincl ε hε hε_lt n hn1)
      have h1 := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hprob_le)
        (EReal.coe_nonneg.mpr (NNReal.coe_nonneg (invSpeed (fun k : ℕ ↦ (k : ℝ)) n)))
      refine h1.trans ?_
      rw [hP_Bpois n]
      set p_B : ℝ≥0∞ := (P.map (rescaledBrownianPath B hB_cont n)) (F_set ε)
      have hexp_pos : 0 < Real.exp (-(n : ℝ) * (r : ℝ) * S_len) := Real.exp_pos _
      rcases eq_or_ne p_B 0 with hp0 | hp_pos
      · rw [invSpeed_mul_log_eq_of_pos hnpos, hp0, zero_mul, ENNReal.log_zero,
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hnpos))]
        exact bot_le
      · have hp_top : p_B ≠ ⊤ := measure_ne_top _ _
        have hq_pos : ENNReal.ofReal (Real.exp (-(n : ℝ) * (r : ℝ) * S_len)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hexp_pos).ne'
        rw [invSpeed_mul_log_eq_of_pos hnpos, invSpeed_mul_log_eq_of_pos hnpos,
          ENNReal.log_pos_real (mul_ne_zero hp_pos hq_pos)
            (ENNReal.mul_ne_top hp_top ENNReal.ofReal_ne_top),
          ENNReal.log_pos_real hp_pos hp_top, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hexp_pos.le,
          Real.log_mul (ENNReal.toReal_pos hp_pos hp_top).ne' hexp_pos.ne', Real.log_exp,
          ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        refine le_of_eq (EReal.coe_eq_coe_iff.mpr ?_)
        field_simp [hnpos.ne']
    have hlim_le := (hU_K0 ε hε).trans (limsup_le_limsup hle_seq)
    have hconst_add : limsup (fun n : ℕ ↦
        ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
          ENNReal.log ((P.map (rescaledBrownianPath B hB_cont n)) (F_set ε)) +
        ((-((r : ℝ) * S_len) : ℝ) : EReal)) atTop ≤
        limsup (fun n : ℕ ↦
          ((invSpeed (fun k : ℕ ↦ (k : ℝ)) n : ℝ) : EReal) *
            ENNReal.log ((P.map (rescaledBrownianPath B hB_cont n)) (F_set ε))) atTop +
          ((-((r : ℝ) * S_len) : ℝ) : EReal) := by
      refine (EReal.limsup_add_le ?_ ?_).trans_eq (by rw [limsup_const])
      · exact Or.inr (by rw [limsup_const]; exact EReal.coe_ne_top _)
      · exact Or.inr (by rw [limsup_const]; exact EReal.coe_ne_bot _)
    exact (hlim_le.trans hconst_add).trans (add_le_add hub_B le_rfl)
  -- Deduce `(r : ℝ) * S_len ≤ C`
  have hpen_le_C : (r : ℝ) * S_len ≤ C := by
    have hb := hbound_ε (δ * η / 2) (by positivity) (by linarith [mul_pos hδ hη])
    have hnonpos : -((⨅ w ∈ F_set (δ * η / 2), cameronMartinRate w : ℝ≥0∞) : EReal) ≤ 0 := by
      simp [EReal.coe_ennreal_nonneg]
    have hle : ((-C : ℝ) : EReal) ≤ (0 : EReal) + ((-((r : ℝ) * S_len) : ℝ) : EReal) :=
      hb.trans (add_le_add hnonpos le_rfl)
    rw [zero_add, EReal.coe_le_coe_iff] at hle
    linarith
  refine ⟨hpen_le_C, ?_⟩
  -- Extract minimizing sequence `w_k ∈ F_set ε_k` and pass to sequential limit `w_star`
  let ε_seq (k : ℕ) : ℝ := min (δ * η / 2) (1 / ((k : ℝ) + 2))
  have hε_pos (k : ℕ) : 0 < ε_seq k := lt_min (by positivity) (by positivity)
  have hε_lt (k : ℕ) : ε_seq k < δ * η :=
    (min_le_left _ _).trans_lt (half_lt_self (mul_pos hδ hη))
  have hex_wk : ∀ k : ℕ, ∃ (w : C(unitInterval, ℝ)) (c : Fin m → ℝ),
      w ∈ K₀ ∧ (∀ j : Fin m, c j ∈ Set.Icc (-B_K) B_K) ∧
      (∀ j : Fin m, Φ j (w, c j) ≤ ε_seq k) ∧
      cameronMartinRate w ≤ ENNReal.ofReal (C - (r : ℝ) * S_len + 1 / ((k : ℝ) + 1)) := by
    intro k
    have hb := hbound_ε (ε_seq k) (hε_pos k) (hε_lt k)
    have hinf_le : (⨅ w ∈ F_set (ε_seq k), cameronMartinRate w) ≤
        ENNReal.ofReal (C - (r : ℝ) * S_len) := by
      by_contra hgt
      have hlt_e : ENNReal.ofReal (C - (r : ℝ) * S_len) <
          ⨅ w ∈ F_set (ε_seq k), cameronMartinRate w := not_le.mp hgt
      have hneg_lt : -((⨅ w ∈ F_set (ε_seq k), cameronMartinRate w : ℝ≥0∞) : EReal) <
          ((-(C - (r : ℝ) * S_len) : ℝ) : EReal) := by
        have h1 := EReal.neg_lt_neg_iff.mpr (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hlt_e)
        rwa [EReal.coe_ennreal_ofReal, max_eq_left (by linarith), ← EReal.coe_neg] at h1
      have hsum_lt : -((⨅ w ∈ F_set (ε_seq k), cameronMartinRate w : ℝ≥0∞) : EReal) +
          ((-((r : ℝ) * S_len) : ℝ) : EReal) < ((-C : ℝ) : EReal) := by
        have hsum_eq : ((-(C - (r : ℝ) * S_len) : ℝ) : EReal) +
            ((-((r : ℝ) * S_len) : ℝ) : EReal) = ((-C : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
        rw [← hsum_eq]
        exact EReal.add_lt_add_right_coe hneg_lt (-((r : ℝ) * S_len))
      exact not_lt_of_ge hb hsum_lt
    have hlt_step : (⨅ w ∈ F_set (ε_seq k), cameronMartinRate w) <
        ENNReal.ofReal (C - (r : ℝ) * S_len + 1 / ((k : ℝ) + 1)) :=
      hinf_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
    obtain ⟨w, hlt1⟩ := iInf_lt_iff.mp hlt_step
    obtain ⟨hwF, hw_cm⟩ := iInf_lt_iff.mp hlt1
    have hmem_all : ∀ j : Fin m, ∃ c ∈ Set.Icc (-B_K) B_K, w ∈ K₀ ∧ Φ j (w, c) ≤ ε_seq k := by
      intro j
      obtain ⟨⟨w', c⟩, ⟨hw'K, hc_in, hΦ_le⟩, heq⟩ := Set.mem_iInter.mp hwF j
      dsimp only at heq
      subst heq
      exact ⟨c, hc_in, hw'K, hΦ_le⟩
    choose c hc_in hwK_j hΦ_j using hmem_all
    exact ⟨w, c, hwK_j ⟨0, hm_pos⟩, hc_in, hΦ_j, hw_cm.le⟩
  choose w_seq c_seq hw_K0 hc_box hΦ_seq hcm_seq using hex_wk
  have hcomp_prod : IsCompact (K₀ ×ˢ (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-B_K) B_K)) :=
    hK0_comp.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem_prod (k : ℕ) : (w_seq k, c_seq k) ∈
      K₀ ×ˢ (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-B_K) B_K) :=
    ⟨hw_K0 k, fun j _ ↦ hc_box k j⟩
  obtain ⟨⟨w_star, c_star⟩, ⟨hw_star_K0, _⟩, φ, hφ_mono, hφ_tend⟩ :=
    hcomp_prod.isSeqCompact hmem_prod
  have hw_tend : Tendsto (fun k ↦ w_seq (φ k)) atTop (𝓝 w_star) :=
    (continuous_fst.tendsto _).comp hφ_tend
  have hc_tend (j : Fin m) : Tendsto (fun k ↦ c_seq (φ k) j) atTop (𝓝 (c_star j)) :=
    ((continuous_apply j).tendsto _).comp ((continuous_snd.tendsto _).comp hφ_tend)
  have hε_tend0 : Tendsto (fun k ↦ ε_seq (φ k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hε_pos (φ k)).le) (fun k ↦ min_le_right _ _) ?_
    have hdiv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by dsimp only [Function.comp_apply, one_div]; push_cast; ring_nf
    exact hdiv.comp hφ_mono.tendsto_atTop
  -- Lower semicontinuity of `cameronMartinRate` gives the rate bound on `w_star`
  have hcm_star : cameronMartinRate w_star ≤ ENNReal.ofReal (C - (r : ℝ) * S_len) := by
    have hlsc := isGoodRateFunction_cameronMartinRate.lowerSemicontinuous
    refine le_of_forall_lt_imp_le_of_dense fun α hα ↦ ?_
    have hev_gt : ∀ᶠ k : ℕ in atTop, α < cameronMartinRate (w_seq (φ k)) :=
      hw_tend.eventually (hlsc.isOpen_preimage α |>.mem_nhds hα)
    have hlim_rhs : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (C - (r : ℝ) * S_len + 1 / (((φ k : ℕ) : ℝ) + 1))) atTop
        (𝓝 (ENNReal.ofReal (C - (r : ℝ) * S_len))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun k : ℕ ↦ 1 / (((k : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add (h1.comp hφ_mono.tendsto_atTop)
    exact ge_of_tendsto hlim_rhs (hev_gt.mono fun k hk ↦ hk.le.trans (hcm_seq (φ k)))
  refine ⟨w_star, hcm_star, fun j s hs ↦ ?_⟩
  -- `Φ j (w_star, c_star j) = 0`, hence `w_star s - c_star j - f s = 0` on `[a j, b j]`
  have hΦ_zero : Φ j (w_star, c_star j) = 0 := by
    have hΦ_tend : Tendsto (fun k ↦ Φ j (w_seq (φ k), c_seq (φ k) j)) atTop
        (𝓝 (Φ j (w_star, c_star j))) :=
      ((hΦ_cont j).tendsto _).comp (hw_tend.prodMk_nhds (hc_tend j))
    have hle0 : Φ j (w_star, c_star j) ≤ 0 :=
      le_of_tendsto_of_tendsto hΦ_tend hε_tend0
        (Eventually.of_forall fun k ↦ hΦ_seq (φ k) j)
    have hge0 : 0 ≤ Φ j (w_star, c_star j) :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
    exact le_antisymm hle0 hge0
  have hcont_diff : ContinuousOn
      (fun x : ℝ ↦ w_star (clampUnit x) - c_star j - f (clampUnit x)) (Set.Icc (a j) (b j)) :=
    (((w_star.continuous.comp hcont_clamp).continuousOn.sub continuousOn_const).sub
      (hcont_f_on (hsub_U j)))
  have hzero_on := continuous_on_ZeroIntegral_eq_zero (hab j) hcont_diff hΦ_zero
  let aPt : unitInterval :=
    ⟨a j, (nonzeroIoo_subset_Ioo f (hsub_U j ⟨le_rfl, (hab j).le⟩)).1.le,
      (nonzeroIoo_subset_Ioo f (hsub_U j ⟨le_rfl, (hab j).le⟩)).2.le⟩
  have h_s := hzero_on s.1 hs
  have h_a := hzero_on (a j) ⟨le_rfl, (hab j).le⟩
  rw [clampUnit_of_mem s.2] at h_s
  rw [clampUnit_of_mem aPt.2] at h_a
  linarith

/-! ### Sublemma U4: Countable Exhaustion & Excursion-Bridge Representation -/

theorem sort_disjoint_excursion_finset (S : Finset (ℝ × ℝ)) (hS : S.Nonempty)
    (hprop : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1)
    (hdisj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → Disjoint (Set.Ioo p₁.1 p₁.2) (Set.Ioo p₂.1 p₂.2)) :
    ∃ (m : ℕ) (_ : 0 < m) (A B : Fin m → ℝ),
      (∀ j : Fin m, (A j, B j) ∈ S) ∧
      (∀ p ∈ S, ∃ j : Fin m, A j = p.1 ∧ B j = p.2) ∧
      (∀ j : Fin m, 0 ≤ A j ∧ A j < B j ∧ B j ≤ 1) ∧
      (∀ {i j : Fin m}, i < j → B i ≤ A j) := by
  have hfst_inj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := by
    intro p₁ hp₁ p₂ hp₂ heq_fst
    by_contra hne
    have hd := hdisj p₁ hp₁ p₂ hp₂ hne
    let mid : ℝ := (p₁.1 + min p₁.2 p₂.2) / 2
    have hmin : p₁.1 < min p₁.2 p₂.2 :=
      lt_min (hprop p₁ hp₁).2.1 (heq_fst ▸ (hprop p₂ hp₂).2.1)
    have hm1 : mid ∈ Set.Ioo p₁.1 p₁.2 :=
      ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_left p₁.2 p₂.2]⟩
    have hm2 : mid ∈ Set.Ioo p₂.1 p₂.2 :=
      ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_right p₁.2 p₂.2]⟩
    exact Set.disjoint_left.mp hd hm1 hm2
  let S_fst : Finset ℝ := S.image Prod.fst
  let m : ℕ := S_fst.card
  have hm_pos : 0 < m := by
    rw [show m = S.card from Finset.card_image_of_injOn hfst_inj]
    exact Finset.card_pos.mpr hS
  let a_emb : Fin m ↪o ℝ := S_fst.orderEmbOfFin rfl
  let A : Fin m → ℝ := fun j ↦ a_emb j
  have hA_mem (j : Fin m) : ∃ p ∈ S, p.1 = A j :=
    Finset.mem_image.mp (S_fst.orderEmbOfFin_mem rfl j)
  let p_of (j : Fin m) : ℝ × ℝ := (hA_mem j).choose
  have hp_mem (j : Fin m) : p_of j ∈ S := (hA_mem j).choose_spec.1
  have hp_fst (j : Fin m) : (p_of j).1 = A j := (hA_mem j).choose_spec.2
  let B : Fin m → ℝ := fun j ↦ (p_of j).2
  have hAB_mem (j : Fin m) : (A j, B j) ∈ S := by
    have heq : (A j, B j) = p_of j := Prod.ext (hp_fst j).symm rfl
    rw [heq]; exact hp_mem j
  refine ⟨m, hm_pos, A, B, hAB_mem, fun p hp ↦ ?_, fun j ↦ hprop _ (hAB_mem j),
    fun {i j} hij ↦ ?_⟩
  · have hp_in : p.1 ∈ S_fst := Finset.mem_image_of_mem Prod.fst hp
    obtain ⟨j, hj⟩ :=
      Set.mem_range.mp ((Finset.range_orderEmbOfFin S_fst rfl) ▸ Finset.mem_coe.mpr hp_in)
    have heq_p : p_of j = p := hfst_inj (hp_mem j) hp ((hp_fst j).trans hj)
    exact ⟨j, hj, congrArg Prod.snd heq_p⟩
  · have hAi_lt : A i < A j := a_emb.strictMono hij
    have hne_p : (A i, B i) ≠ (A j, B j) := fun h ↦ hAi_lt.ne (congrArg Prod.fst h)
    have hd := hdisj _ (hAB_mem i) _ (hAB_mem j) hne_p
    dsimp only at hd
    by_contra hgt
    have hlt_Bi : A j < B i := not_le.mp hgt
    let mid : ℝ := (A j + min (B i) (B j)) / 2
    have hmin : A j < min (B i) (B j) := lt_min hlt_Bi (hprop _ (hAB_mem j)).2.1
    have hm1 : mid ∈ Set.Ioo (A i) (B i) :=
      ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_left (B i) (B j)]⟩
    have hm2 : mid ∈ Set.Ioo (A j) (B j) :=
      ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith [min_le_right (B i) (B j)]⟩
    exact Set.disjoint_left.mp hd hm1 hm2

end Papers.arxiv_2512_06325
