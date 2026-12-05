module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461 (v1), https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2511_18461.OUConvergence

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Uniform-in-$\alpha$ Backward Tail Tightness and Exponential Tail Convergence

Formalizes the uniform-in-$\alpha$ backward growth envelope, backward tail tightness, exponential
weight-ratio tightness, and convergence in probability of weighted exponential and linear
tail integrals supporting Theorem 4.3 (`\label{th:3-4.3}`, `\label{3-4.25}`, `\label{3-4.25a}`) of
Wu and Shu (`arXiv:2511.18461v1`).

## Source correspondence

- `inertial_manifolds251010.tex` (`arXiv:2511.18461v1`):
  - Theorem 4.3 tail estimates (`\label{3-4.25}`, `\label{3-4.25a}`, lines 966--987):
    `exists_uniform_backward_envelope`, `uniform_tight_sup_ouLevy_div_abs_Iic`,
    `uniform_tight_sup_integral_ouLevy_div_abs_Iic`, `uniform_tight_sup_exp_abs_weight_ratio`,
    `uniform_tight_sup_exp_weight_ratio`, `tight_sup_exp_weight_ratio`,
    `integrableOn_exp_mul_ou_diff_rpow`, `tendstoInMeasure_integral_exp_mul_abs_exp_sub_one_rpow`,
    `tendstoInMeasure_integral_exp_mul_abs_sub_rpow`,
    `tendstoInMeasure_integral_exp_mul_abs_exp_sub_one`,
    `tendstoInMeasure_integral_exp_mul_abs_sub`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2511_18461

/-! ### 1. Uniform-in-$\alpha$ Backward Tail Tightness -/

section UniformTightness

private lemma rpow_add_le_of_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · simp [Real.zero_rpow hp_pos.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rcases eq_or_lt_of_le hp0 with rfl | hp_pos
    · simp
    · simp [Real.zero_rpow hp_pos.ne']
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have h1 := Real.self_le_rpow_of_le_one (div_nonneg ha hab_pos.le)
    ((div_le_one hab_pos).mpr (by linarith)) hp1
  have h2 := Real.self_le_rpow_of_le_one (div_nonneg hb hab_pos.le)
    ((div_le_one hab_pos).mpr (by linarith)) hp1
  have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
    have : a / (a + b) + b / (a + b) = 1 := by field_simp
    linarith
  rw [Real.div_rpow ha hab_pos.le, Real.div_rpow hb hab_pos.le, ← add_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hab_pos p)] at hsum
  linarith

/-- Uniform-in-$\alpha \in [7/4, 2)$ backward growth envelope: for every $\eta > 0$, there exist
$C > 0$ and measurable events $E_\alpha \subseteq \Omega_\alpha^{\mathrm{temp}} \cap
\Omega_2^{\mathrm{temp}}$ with $\mathbb{P}(E_\alpha^c) < \eta$ on which $|z_s^\alpha|$, $|z_s|$,
$|\int_s^0 z_r^\alpha\,dr|$, and $|\int_s^0 z_r\,dr|$ are all bounded by $C(1 + |s|^{3/4})$ for
every $s \le 0$. -/
theorem exists_uniform_backward_envelope {η : ℝ} (hη : 0 < η) :
    ∃ C > 0, ∃ E : ℝ → Set LevySampleSpace,
      ∀ α ∈ Ico ((7 : ℝ) / 4) 2,
        MeasurableSet (E α) ∧
        E α ⊆ levyTemperedSet α ∩ brownianTemperedSet ∧
        levyProbMeasure (E α)ᶜ < ENNReal.ofReal η ∧
        ∀ ωπ ∈ E α, ∀ s : ℝ, s ≤ 0 →
          |ouLevy α (levyShift α s ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
          |ouBrownian (brownianShift s ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
          |∫ r in s..(0 : ℝ), ouLevy α (levyShift α r ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) ∧
          |∫ r in s..(0 : ℝ), ouBrownian (brownianShift r ωπ)| ≤
            C * (1 + |s| ^ ((3 : ℝ) / 4)) := by
  let Wset (M : ℕ) : Set C(ℝ, ℝ) :=
    {ω | ∀ u : ℝ, |ω u| ≤ (M : ℝ) * (1 + |u| ^ ((3 : ℝ) / 5))}
  have hW_meas (M : ℕ) : MeasurableSet (Wset M) := by
    have heq : Wset M = ⋂ u : ℝ,
        {ω : C(ℝ, ℝ) | |ω u| ≤ (M : ℝ) * (1 + |u| ^ ((3 : ℝ) / 5))} := by
      ext ω; simp [Wset]
    rw [heq]
    exact (isClosed_iInter fun u ↦ isClosed_le (continuous_abs.comp (continuous_eval_const u))
      continuous_const).measurableSet
  have hW_mono : Monotone Wset := fun m n hmn ω hω u ↦
    (hω u).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (by positivity))
  have hW_ae : ∀ᵐ ω ∂twoSidedWienerMeasure, ω ∈ ⋃ M : ℕ, Wset M := by
    filter_upwards [ae_sublinear_twoSidedWienerMeasure (γ := (3 : ℝ) / 5) (by norm_num)] with ω hω
    rw [cocompact_eq_atBot_atTop, tendsto_sup] at hω
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hω.2 1 one_pos)
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hω.1 1 one_pos)
    let R : ℝ := max (max R₁ (-R₂)) 1
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).image ω.continuous.abs
      |>.isBounded.subset_closedBall 0
    refine mem_iUnion.mpr ⟨⌈max (max B 0) 1⌉₊, fun u ↦ ?_⟩
    have hM_ge1 : (1 : ℝ) ≤ (⌈max (max B 0) 1⌉₊ : ℝ) := le_trans (le_max_right _ _) (Nat.le_ceil _)
    have hM_geB : B ≤ (⌈max (max B 0) 1⌉₊ : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_ceil _)
    by_cases hu : |u| ≤ R
    · have hleB : |ω u| ≤ B := by
        simpa [Metric.mem_closedBall, Real.dist_eq, abs_of_nonneg (abs_nonneg _)] using
          hB ⟨u, abs_le.mp hu, rfl⟩
      nlinarith [Real.rpow_nonneg (abs_nonneg u) ((3 : ℝ) / 5)]
    · push Not at hu
      have hdiv_eq : |ω u / |u| ^ ((3 : ℝ) / 5)| = |ω u| / |u| ^ ((3 : ℝ) / 5) := by
        rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
      have hdiv : |ω u| / |u| ^ ((3 : ℝ) / 5) < 1 := by
        rcases le_total 0 u with hup | hun
        · have huR : R₁ ≤ u := by
            rw [abs_of_nonneg hup] at hu
            linarith [le_trans (le_max_left R₁ (-R₂)) (le_max_left _ (1 : ℝ))]
          have h := hR₁ u huR; rwa [Real.dist_eq, sub_zero, hdiv_eq] at h
        · have huR : u ≤ R₂ := by
            rw [abs_of_nonpos hun] at hu
            linarith [le_trans (le_max_right R₁ (-R₂)) (le_max_left _ (1 : ℝ))]
          have h := hR₂ u huR; rwa [Real.dist_eq, sub_zero, hdiv_eq] at h
      have hu_pos : 0 < |u| ^ ((3 : ℝ) / 5) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hu.le) _
      have hle : |ω u| ≤ |u| ^ ((3 : ℝ) / 5) := ((div_lt_one hu_pos).mp hdiv).le
      nlinarith
  have hW_lim : Tendsto (fun M : ℕ ↦ twoSidedWienerMeasure (Wset M)ᶜ) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := twoSidedWienerMeasure)
      (fun M ↦ (hW_meas M).nullMeasurableSet.compl)
      (fun _ _ h ↦ compl_subset_compl.mpr (hW_mono h)) ⟨0, measure_ne_top _ _⟩
    have hzero : twoSidedWienerMeasure (⋂ M : ℕ, (Wset M)ᶜ) = 0 := by
      rw [← compl_iUnion]; exact ae_iff.mp hW_ae
    rwa [hzero] at hlim
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (hW_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη))))
  let M : ℕ := max M₀ 1
  have hM_prob : twoSidedWienerMeasure (Wset M)ᶜ < ENNReal.ofReal (η / 2) :=
    hM₀ M (le_max_left _ _)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right M₀ 1
  let r : ℝ := (2 : ℝ) ^ (-(3 : ℝ) / 32)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have htail_geom : Tendsto (fun K : ℕ ↦ 2 * r ^ K / (1 - r)) atTop (𝓝 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).const_mul (2 : ℝ)).div_const (1 - r)
  obtain ⟨K, hK_lt⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htail_geom (η / 2) (half_pos hη))
  have hK_bound : 2 * r ^ K / (1 - r) < η / 2 := by
    have h := hK_lt K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (by positivity) (sub_pos.mpr hr_lt1))] at h
    exact h
  let Sset (α : ℝ) : Set (Measure (ℝ × ℝ)) :=
    ⋂ k : ℕ, {π | -coupledSubordinator α (-(2 : ℝ) ^ (k + K)) π ≤
      ((2 : ℝ) ^ (k + K)) ^ ((5 : ℝ) / 4)}
  have hS_meas (α : ℝ) : MeasurableSet (Sset α) :=
    MeasurableSet.iInter fun k ↦ measurableSet_le
      (measurable_uncurry_coupledSubordinator.comp
        ((measurable_const (a := (α, -(2 : ℝ) ^ (k + K)))).prodMk measurable_id)).neg
      measurable_const
  have hS_prob (α : ℝ) (hα : α ∈ Ico ((7 : ℝ) / 4) 2) :
      prmMeasure (Sset α)ᶜ < ENNReal.ofReal (η / 2) := by
    have hα1 : 1 < α := by linarith [hα.1]
    have hcompl : (Sset α)ᶜ = ⋃ k : ℕ, {π | ((2 : ℝ) ^ (k + K)) ^ ((5 : ℝ) / 4) <
        -coupledSubordinator α (-(2 : ℝ) ^ (k + K)) π} := by ext π; simp [Sset]
    have hterm (k : ℕ) : prmMeasure {π | ((2 : ℝ) ^ (k + K)) ^ ((5 : ℝ) / 4) <
        -coupledSubordinator α (-(2 : ℝ) ^ (k + K)) π} ≤ ENNReal.ofReal (2 * r ^ (k + K)) := by
      refine (measure_mono (Set.ofPred_subset_ofPred.mpr fun _ ↦ le_of_lt)).trans ?_
      have ht_pos : (0 : ℝ) < (2 : ℝ) ^ (k + K) := by positivity
      have ht_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + K) := one_le_pow₀ one_le_two
      refine (prmMeasure_neg_coupledSubordinator_ge_le hα1 hα.2 ht_pos.le (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.rpow_mul ht_pos.le, mul_assoc (2 : ℝ),
        ← Real.rpow_one_add' ht_pos.le (by linarith [hα.1] : 1 + 5 / 4 * (-α / 2) ≠ 0)]
      have h1 := Real.rpow_le_rpow_of_exponent_le ht_ge1
        (by linarith [hα.1] : 1 + 5 / 4 * (-α / 2) ≤ -3 / 32)
      have h2 : ((2 : ℝ) ^ (k + K)) ^ (-(3 : ℝ) / 32) = r ^ (k + K) := by
        dsimp only [r]
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(3 : ℝ) / 32)), ← Real.rpow_mul two_pos.le, mul_comm]
      nlinarith
    have hsum_le : prmMeasure (Sset α)ᶜ ≤ ENNReal.ofReal (2 * r ^ K / (1 - r)) := by
      rw [hcompl]
      calc prmMeasure (⋃ k : ℕ, _)
          ≤ ∑' k : ℕ, prmMeasure _ := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * r ^ (k + K)) := tsum_le_tsum hterm
        _ = ENNReal.ofReal (∑' k : ℕ, 2 * r ^ (k + K)) := by
            have hsumm : Summable (fun k : ℕ ↦ 2 * r ^ (k + K)) :=
              ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left (2 * r ^ K)).congr
                fun k ↦ by rw [pow_add]; ring
            exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm).symm
        _ = ENNReal.ofReal (2 * r ^ K / (1 - r)) := by
            congr 1
            rw [show (fun k : ℕ ↦ 2 * r ^ (k + K)) = fun k ↦ (2 * r ^ K) * r ^ k by
              ext k; rw [pow_add]; ring, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt1]
            ring
    exact lt_of_le_of_lt hsum_le ((ENNReal.ofReal_lt_ofReal_iff (half_pos hη)).mpr hK_bound)
  let D : ℝ := max (((2 : ℝ) ^ (K + 1)) ^ ((5 : ℝ) / 4)) 4
  have hD_ge4 : 4 ≤ D := le_max_right _ _
  have hD_pos : 0 < D := by linarith
  let C₀ : ℝ := (M : ℝ) * (2 + D ^ ((3 : ℝ) / 5))
  have hC₀_pos : 0 < C₀ := by positivity
  let C : ℝ := 9 * C₀
  let E (α : ℝ) : Set LevySampleSpace :=
    (Wset M ×ˢ Sset α) ∩ (levyTemperedSet α ∩ brownianTemperedSet)
  refine ⟨C, by positivity, E, fun α hα ↦ ?_⟩
  have hα1 : 1 < α := by linarith [hα.1]
  have hE_meas : MeasurableSet (E α) :=
    ((hW_meas M).prod (hS_meas α)).inter
      ((measurableSet_levyTemperedSet α).inter measurableSet_brownianTemperedSet)
  have hE_prob : levyProbMeasure (E α)ᶜ < ENNReal.ofReal η := by
    have hsub : (E α)ᶜ ⊆ ((Wset M)ᶜ ×ˢ univ) ∪ (univ ×ˢ (Sset α)ᶜ) ∪
        ((levyTemperedSet α)ᶜ ∪ brownianTemperedSetᶜ) := by
      intro ωπ hω
      by_cases hL : ωπ ∈ levyTemperedSet α
      · by_cases hB : ωπ ∈ brownianTemperedSet
        · by_cases hW : ωπ.1 ∈ Wset M
          · by_cases hS : ωπ.2 ∈ Sset α
            · exact (hω ⟨⟨hW, hS⟩, ⟨hL, hB⟩⟩).elim
            · exact Or.inl (Or.inr ⟨trivial, hS⟩)
          · exact Or.inl (Or.inl ⟨hW, trivial⟩)
        · exact Or.inr (Or.inr hB)
      · exact Or.inr (Or.inl hL)
    calc levyProbMeasure (E α)ᶜ
        ≤ levyProbMeasure (((Wset M)ᶜ ×ˢ univ) ∪ (univ ×ˢ (Sset α)ᶜ)) +
            (levyProbMeasure (levyTemperedSet α)ᶜ + levyProbMeasure brownianTemperedSetᶜ) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add_right (measure_union_le _ _) _))
      _ ≤ twoSidedWienerMeasure (Wset M)ᶜ + prmMeasure (Sset α)ᶜ := by
          rw [levyProbMeasure_compl_levyTemperedSet hα1 hα.2,
            levyProbMeasure_compl_brownianTemperedSet, add_zero, add_zero, levyProbMeasure_def]
          refine (measure_union_le ((Wset M)ᶜ ×ˢ univ) (univ ×ˢ (Sset α)ᶜ)).trans_eq ?_
          simp [Measure.prod_prod]
      _ < ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
          ENNReal.add_lt_add hM_prob (hS_prob α hα)
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
  refine ⟨hE_meas, inter_subset_right, hE_prob, fun ωπ hωπ s hs ↦ ?_⟩
  rcases hωπ with ⟨⟨hW, hS⟩, ⟨hL, hB⟩⟩
  have hS_bound (u : ℝ) (hu : u ≤ 0) :
      |coupledSubordinator α u ωπ.2| ≤ D * (1 + |u| ^ ((5 : ℝ) / 4)) := by
    have hSn : coupledSubordinator α u ωπ.2 ≤ 0 := by
      simpa only [coupledSubordinator_zero] using monotone_coupledSubordinator α ωπ.2 hu
    rw [abs_of_nonpos hSn]
    by_cases huK : -u ≤ (2 : ℝ) ^ (K + 1)
    · have h1 := mem_iInter.mp hS 1
      simp only [mem_ofPred_eq, show (1 : ℕ) + K = K + 1 by omega] at h1
      have hmono := monotone_coupledSubordinator α ωπ.2 (by linarith : -(2 : ℝ) ^ (K + 1) ≤ u)
      have hD1 : ((2 : ℝ) ^ (K + 1)) ^ ((5 : ℝ) / 4) ≤ D := le_max_left _ _
      nlinarith [Real.rpow_nonneg (abs_nonneg u) ((5 : ℝ) / 4)]
    · push Not at huK
      obtain ⟨n, hKn, hn1, hn2⟩ := exists_dyadic_bracket huK.le
      have hk1 := mem_iInter.mp hS (n - K + 1)
      simp only [mem_ofPred_eq, show n - K + 1 + K = n + 1 by omega] at hk1
      have hmono := monotone_coupledSubordinator α ωπ.2 (by linarith : -(2 : ℝ) ^ (n + 1) ≤ u)
      dsimp only at hmono
      have hpow : ((2 : ℝ) ^ (n + 1)) ^ ((5 : ℝ) / 4) =
          (2 : ℝ) ^ ((5 : ℝ) / 4) * ((2 : ℝ) ^ n) ^ ((5 : ℝ) / 4) := by
        rw [pow_succ', Real.mul_rpow two_pos.le (by positivity)]
      have h2le4 : (2 : ℝ) ^ ((5 : ℝ) / 4) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (5 : ℝ) / 4 ≤ 2)).trans
          (by norm_num)
      have hle_u : ((2 : ℝ) ^ n) ^ ((5 : ℝ) / 4) ≤ |u| ^ ((5 : ℝ) / 4) := by
        rw [abs_of_nonpos hu]; exact Real.rpow_le_rpow (by positivity) hn1 (by norm_num)
      calc -coupledSubordinator α u ωπ.2
          ≤ -coupledSubordinator α (-(2 : ℝ) ^ (n + 1)) ωπ.2 := neg_le_neg hmono
        _ ≤ ((2 : ℝ) ^ (n + 1)) ^ ((5 : ℝ) / 4) := hk1
        _ = (2 : ℝ) ^ ((5 : ℝ) / 4) * ((2 : ℝ) ^ n) ^ ((5 : ℝ) / 4) := hpow
        _ ≤ 4 * |u| ^ ((5 : ℝ) / 4) :=
            mul_le_mul h2le4 hle_u (by positivity) (by norm_num)
        _ ≤ D * (1 + |u| ^ ((5 : ℝ) / 4)) := by
            nlinarith [Real.rpow_nonneg (abs_nonneg u) ((5 : ℝ) / 4)]
  have hL_bound (u : ℝ) (hu : u ≤ 0) :
      |subordinatedBrownian α u ωπ| ≤ C₀ * (1 + |u| ^ ((3 : ℝ) / 4)) := by
    rw [subordinatedBrownian_def]
    have h1 := hW (coupledSubordinator α u ωπ.2)
    have h2 : |coupledSubordinator α u ωπ.2| ^ ((3 : ℝ) / 5) ≤
        D ^ ((3 : ℝ) / 5) * (1 + |u| ^ ((3 : ℝ) / 4)) := by
      calc |coupledSubordinator α u ωπ.2| ^ ((3 : ℝ) / 5)
          ≤ (D * (1 + |u| ^ ((5 : ℝ) / 4))) ^ ((3 : ℝ) / 5) :=
            Real.rpow_le_rpow (abs_nonneg _) (hS_bound u hu) (by norm_num)
        _ = D ^ ((3 : ℝ) / 5) * (1 + |u| ^ ((5 : ℝ) / 4)) ^ ((3 : ℝ) / 5) :=
            Real.mul_rpow hD_pos.le (by positivity)
        _ ≤ D ^ ((3 : ℝ) / 5) *
              ((1 : ℝ) ^ ((3 : ℝ) / 5) + (|u| ^ ((5 : ℝ) / 4)) ^ ((3 : ℝ) / 5)) :=
            mul_le_mul_of_nonneg_left (rpow_add_le_of_le_one zero_le_one
              (Real.rpow_nonneg (abs_nonneg u) _) (by norm_num) (by norm_num)) (by positivity)
        _ = D ^ ((3 : ℝ) / 5) * (1 + |u| ^ ((3 : ℝ) / 4)) := by
            rw [Real.one_rpow, ← Real.rpow_mul (abs_nonneg u)]; norm_num
    dsimp only [C₀]; nlinarith [Real.rpow_nonneg (abs_nonneg u) ((3 : ℝ) / 4)]
  have hB_bound (u : ℝ) : |brownianCoord u ωπ| ≤ C₀ * (1 + |u| ^ ((3 : ℝ) / 4)) := by
    rw [brownianCoord_def]
    have h1 := hW u
    have h2 : |u| ^ ((3 : ℝ) / 5) ≤ 1 + |u| ^ ((3 : ℝ) / 4) := by
      rcases le_or_gt |u| 1 with hle | hgt
      · linarith [Real.rpow_le_one (abs_nonneg u) hle (by norm_num : (0 : ℝ) ≤ 3 / 5),
          Real.rpow_nonneg (abs_nonneg u) ((3 : ℝ) / 4)]
      · linarith [Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num : (3 : ℝ) / 5 ≤ 3 / 4)]
    have hD35 : 0 ≤ D ^ ((3 : ℝ) / 5) := by positivity
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hrpow_nn : 0 ≤ |u| ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (abs_nonneg u) ((3 : ℝ) / 4)
    calc |ωπ.1 u| ≤ (M : ℝ) * (1 + |u| ^ ((3 : ℝ) / 5)) := h1
      _ ≤ (M : ℝ) * (1 + (1 + |u| ^ ((3 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left (by linarith) hM_nn
      _ ≤ (M : ℝ) * 2 * (1 + |u| ^ ((3 : ℝ) / 4)) := by nlinarith
      _ ≤ C₀ * (1 + |u| ^ ((3 : ℝ) / 4)) := by
          dsimp only [C₀]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) hM_nn) (by positivity)
  have hconv_bound {f : ℝ → ℝ} (hf : ∀ u ≤ 0, |f u| ≤ C₀ * (1 + |u| ^ ((3 : ℝ) / 4)))
      {t : ℝ} (ht : t ≤ 0)
      (hint : IntegrableOn (fun r : ℝ ↦ Real.exp r * f (t + r)) (Iic (0 : ℝ))) :
      |f t - ∫ r in Iic (0 : ℝ), Real.exp r * f (t + r)| ≤ 4 * C₀ * (1 + |t| ^ ((3 : ℝ) / 4)) := by
    have hdom : IntegrableOn (fun r : ℝ ↦
        C₀ * ((2 + |t| ^ ((3 : ℝ) / 4)) * Real.exp r + (-r) * Real.exp r)) (Iic (0 : ℝ)) :=
      ((integrableOn_exp_Iic_zero.const_mul _).add integrableOn_neg_mul_exp_Iic_zero).const_mul _
    have hint_le : |∫ r in Iic (0 : ℝ), Real.exp r * f (t + r)| ≤
        3 * C₀ * (1 + |t| ^ ((3 : ℝ) / 4)) := by
      calc |∫ r in Iic (0 : ℝ), Real.exp r * f (t + r)|
          ≤ ∫ r in Iic (0 : ℝ), ‖Real.exp r * f (t + r)‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun r ↦ Real.exp r * f (t + r))
        _ ≤ ∫ r in Iic (0 : ℝ),
              C₀ * ((2 + |t| ^ ((3 : ℝ) / 4)) * Real.exp r + (-r) * Real.exp r) := by
            refine setIntegral_mono_on hint.norm hdom measurableSet_Iic fun r (hr : r ≤ 0) ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos r)]
            have htr : |t + r| = |t| + |r| := by
              rw [abs_of_nonpos (by linarith), abs_of_nonpos ht, abs_of_nonpos hr]; ring
            have hrpow : |t + r| ^ ((3 : ℝ) / 4) ≤ |t| ^ ((3 : ℝ) / 4) + (1 + (-r)) := by
              rw [htr]
              have h1 := rpow_add_le_of_le_one (abs_nonneg t) (abs_nonneg r)
                (by norm_num) (by norm_num : (3 : ℝ) / 4 ≤ 1)
              have h2 : |r| ^ ((3 : ℝ) / 4) ≤ 1 + (-r) := by
                rw [abs_of_nonpos hr]
                rcases le_or_gt (-r) 1 with hle | hgt
                · linarith [Real.rpow_le_one (by linarith) hle (by norm_num : (0 : ℝ) ≤ 3 / 4)]
                · have h3 := Real.rpow_le_rpow_of_exponent_le hgt.le (by norm_num : (3 : ℝ) / 4 ≤ 1)
                  rw [Real.rpow_one] at h3; linarith
              linarith
            calc Real.exp r * |f (t + r)|
                ≤ Real.exp r * (C₀ * (1 + |t + r| ^ ((3 : ℝ) / 4))) :=
                  mul_le_mul_of_nonneg_left (hf (t + r) (by linarith)) (Real.exp_pos r).le
              _ ≤ Real.exp r * (C₀ * (1 + (|t| ^ ((3 : ℝ) / 4) + (1 + (-r))))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le) (Real.exp_pos r).le
              _ = C₀ * ((2 + |t| ^ ((3 : ℝ) / 4)) * Real.exp r + (-r) * Real.exp r) := by ring
        _ = C₀ * (3 + |t| ^ ((3 : ℝ) / 4)) := by
            rw [integral_const_mul, integral_add (integrableOn_exp_Iic_zero.const_mul _)
              integrableOn_neg_mul_exp_Iic_zero, integral_const_mul, integral_exp_Iic_zero,
              integral_neg_mul_exp_Iic_zero]; ring
        _ ≤ 3 * C₀ * (1 + |t| ^ ((3 : ℝ) / 4)) := by
            nlinarith [Real.rpow_nonneg (abs_nonneg t) ((3 : ℝ) / 4)]
    linarith [abs_sub (f t) (∫ r in Iic (0 : ℝ), Real.exp r * f (t + r)), hf t ht]
  have hzL (t : ℝ) (ht : t ≤ 0) :
      |ouLevy α (levyShift α t ωπ)| ≤ 4 * C₀ * (1 + |t| ^ ((3 : ℝ) / 4)) := by
    rw [ouLevy_levyShift hα1 hα.2 hL t]
    exact hconv_bound hL_bound ht (integrableOn_exp_mul_subordinatedBrownian hL t)
  have hzB (t : ℝ) (ht : t ≤ 0) :
      |ouBrownian (brownianShift t ωπ)| ≤ 4 * C₀ * (1 + |t| ^ ((3 : ℝ) / 4)) := by
    rw [ouBrownian_brownianShift hB t]
    exact hconv_bound (fun u _ ↦ hB_bound u) ht (integrableOn_exp_mul_brownianCoord hB t)
  have hzL0 : |ouLevy α ωπ| ≤ 4 * C₀ := by
    simpa [levyShift_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)] using hzL 0 le_rfl
  have hzB0 : |ouBrownian ωπ| ≤ 4 * C₀ := by
    simpa [brownianShift_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)] using hzB 0 le_rfl
  have hintL :
      |∫ r in s..(0 : ℝ), ouLevy α (levyShift α r ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) := by
    have hlang := ouLevy_langevin hα1 hα.2 hL s
    rw [intervalIntegral.integral_symm s 0] at hlang
    have heq : ∫ r in s..(0 : ℝ), ouLevy α (levyShift α r ωπ) =
        ouLevy α (levyShift α s ωπ) - ouLevy α ωπ - subordinatedBrownian α s ωπ := by linarith
    rw [heq]
    have h4C₀ : 0 ≤ 4 * C₀ * |s| ^ ((3 : ℝ) / 4) := by positivity
    dsimp only [C]
    linarith [abs_sub (ouLevy α (levyShift α s ωπ) - ouLevy α ωπ) (subordinatedBrownian α s ωπ),
      abs_sub (ouLevy α (levyShift α s ωπ)) (ouLevy α ωπ), hzL0, hzL s hs, hL_bound s hs, h4C₀]
  have hintB :
      |∫ r in s..(0 : ℝ), ouBrownian (brownianShift r ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) := by
    have hlang := ouBrownian_langevin hB s
    rw [intervalIntegral.integral_symm s 0] at hlang
    have heq : ∫ r in s..(0 : ℝ), ouBrownian (brownianShift r ωπ) =
        ouBrownian (brownianShift s ωπ) - ouBrownian ωπ - brownianCoord s ωπ := by linarith
    rw [heq]
    have h4C₀ : 0 ≤ 4 * C₀ * |s| ^ ((3 : ℝ) / 4) := by positivity
    dsimp only [C]
    linarith [abs_sub (ouBrownian (brownianShift s ωπ) - ouBrownian ωπ) (brownianCoord s ωπ),
      abs_sub (ouBrownian (brownianShift s ωπ)) (ouBrownian ωπ),
      hzB0, hzB s hs, hB_bound s, h4C₀]
  exact ⟨by dsimp only [C]; nlinarith [hzL s hs, Real.rpow_nonneg (abs_nonneg s) ((3 : ℝ) / 4)],
    by dsimp only [C]; nlinarith [hzB s hs, Real.rpow_nonneg (abs_nonneg s) ((3 : ℝ) / 4)],
    hintL, hintB⟩

private lemma sup_div_abs_le_of_envelope {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ∀ s ≤ 0, |f s| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4))) :
    sSup ((fun s ↦ |f s| / |s|) '' Iic (-max 1 ((2 * C / ε + 1) ^ (4 : ℕ)))) ≤ ε := by
  let R : ℝ := max 1 ((2 * C / ε + 1) ^ (4 : ℕ))
  refine csSup_le (Nonempty.image _ ⟨-R, le_rfl⟩) ?_
  rintro _ ⟨s, (hs : s ≤ -R), rfl⟩
  have hR1 : 1 ≤ R := le_max_left _ _
  have hs_np : s ≤ 0 := by linarith
  have hs_abs : R ≤ |s| := by rw [abs_of_nonpos hs_np]; linarith
  have hs1 : 1 ≤ |s| := le_trans hR1 hs_abs
  have hpow : |s| ^ ((3 : ℝ) / 4) * |s| ^ ((1 : ℝ) / 4) = |s| := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h14 : 2 * C / ε + 1 ≤ |s| ^ ((1 : ℝ) / 4) := by
    have hbase : (2 * C / ε + 1) ^ (4 : ℝ) ≤ |s| := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact le_trans (le_max_right _ _) hs_abs
    calc 2 * C / ε + 1 = ((2 * C / ε + 1) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ |s| ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  have h1_le : (1 : ℝ) ≤ |s| ^ ((3 : ℝ) / 4) := Real.one_le_rpow hs1 (by norm_num)
  have h2C : 2 * C ≤ ε * |s| ^ ((1 : ℝ) / 4) := by
    have hdiv : 2 * C / ε ≤ |s| ^ ((1 : ℝ) / 4) := by linarith
    have := (div_le_iff₀ hε).mp hdiv
    linarith
  calc |f s| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)) := hf s hs_np
    _ ≤ 2 * C * |s| ^ ((3 : ℝ) / 4) := by nlinarith
    _ ≤ ε * |s| ^ ((1 : ℝ) / 4) * |s| ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h2C (by positivity)
    _ = ε * |s| := by rw [mul_assoc, mul_comm (|s| ^ ((1 : ℝ) / 4)), hpow]

/-- Uniform-in-$\alpha \in [7/4, 2)$ backward tail tightness of
$\sup_{s \le -R} |z(\theta_s^\alpha \omega_{\ell^\alpha})| / |s|$. -/
theorem uniform_tight_sup_ouLevy_div_abs_Iic {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ R ≥ (1 : ℝ), ∀ α ∈ Ico ((7 : ℝ) / 4) 2,
      levyProbMeasure {ωπ | ε < sSup ((fun s ↦
        |ouLevy α (levyShift α s ωπ)| / |s|) '' Iic (-R))} < ENNReal.ofReal η := by
  obtain ⟨C, hC_pos, E, hE⟩ := exists_uniform_backward_envelope hη
  refine ⟨max 1 ((2 * C / ε + 1) ^ (4 : ℕ)), le_max_left _ _, fun α hα ↦ ?_⟩
  obtain ⟨_, _, hprob, hbd⟩ := hE α hα
  have hsub : {ωπ | ε < sSup ((fun s ↦ |ouLevy α (levyShift α s ωπ)| / |s|) ''
      Iic (-max 1 ((2 * C / ε + 1) ^ (4 : ℕ))))} ⊆ (E α)ᶜ :=
    fun ωπ hω hmem ↦ not_lt_of_ge
      (sup_div_abs_le_of_envelope hC_pos hε fun s hs ↦ (hbd ωπ hmem s hs).1) hω
  exact lt_of_le_of_lt (measure_mono hsub) hprob

/-- Uniform-in-$\alpha \in [7/4, 2)$ backward tail tightness of
$\sup_{s \le -R} |\int_s^0 z(\theta_r^\alpha \omega_{\ell^\alpha})\,dr| / |s|$. -/
theorem uniform_tight_sup_integral_ouLevy_div_abs_Iic {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ R ≥ (1 : ℝ), ∀ α ∈ Ico ((7 : ℝ) / 4) 2,
      levyProbMeasure {ωπ | ε < sSup ((fun s ↦
        |∫ r in s..(0 : ℝ), ouLevy α (levyShift α r ωπ)| / |s|) '' Iic (-R))} <
      ENNReal.ofReal η := by
  obtain ⟨C, hC_pos, E, hE⟩ := exists_uniform_backward_envelope hη
  refine ⟨max 1 ((2 * C / ε + 1) ^ (4 : ℕ)), le_max_left _ _, fun α hα ↦ ?_⟩
  obtain ⟨_, _, hprob, hbd⟩ := hE α hα
  have hsub : {ωπ | ε < sSup ((fun s ↦ |∫ r in s..(0 : ℝ), ouLevy α (levyShift α r ωπ)| / |s|) ''
      Iic (-max 1 ((2 * C / ε + 1) ^ (4 : ℕ))))} ⊆ (E α)ᶜ :=
    fun ωπ hω hmem ↦ not_lt_of_ge
      (sup_div_abs_le_of_envelope hC_pos hε fun s hs ↦ (hbd ωπ hmem s hs).2.2.1) hω
  exact lt_of_le_of_lt (measure_mono hsub) hprob

private lemma exp_abs_weight_le_of_envelope {α δ C : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hδ : 0 < δ) (hC : 0 < C) {ωπ : LevySampleSpace} (hL : ωπ ∈ levyTemperedSet α)
    (hB : ωπ ∈ brownianTemperedSet)
    (hbdL : ∀ s ≤ 0,
      |∫ r in s..(0 : ℝ), ouLevy α (levyShift α r ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)))
    (hbdB : ∀ s ≤ 0,
      |∫ r in s..(0 : ℝ), ouBrownian (brownianShift r ωπ)| ≤ C * (1 + |s| ^ ((3 : ℝ) / 4)))
    {s : ℝ} (hs : s ≤ 0) :
    Real.exp (δ * s + |∫ r in s..(0 : ℝ),
        (ouLevy α (levyShift α r ωπ) - ouBrownian (brownianShift r ωπ))|) ≤
      Real.exp (2 * C * (1 + (max 1 ((4 * C / δ) ^ (4 : ℕ))) ^ ((3 : ℝ) / 4))) := by
  let S₀ : ℝ := max 1 ((4 * C / δ) ^ (4 : ℕ))
  refine Real.exp_le_exp.mpr ?_
  have hintL : IntervalIntegrable (fun r ↦ ouLevy α (levyShift α r ωπ)) volume s 0 := by
    have hcad := isCadlag_ouLevy_shift hα1 hα2 hL
    have hm := (measurable_uncurry_ouLevy_shift α).comp
      (measurable_id.prodMk (measurable_const (a := ωπ)))
    obtain ⟨B, hB_bd⟩ := (isBounded_image_of_isCadlag_of_isCompact hcad
      (s := uIcc s 0) isCompact_uIcc).subset_closedBall 0
    exact (intervalIntegrable_const (c := B)).mono_fun' hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_uIoc fun r hr ↦ by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hB_bd ⟨r, Ioc_subset_Icc_self hr, rfl⟩)
  rw [intervalIntegral.integral_sub hintL ((continuous_ouBrownian_shift hB).intervalIntegrable s 0)]
  have hdiff : |(∫ r in s..(0 : ℝ), ouLevy α (levyShift α r ωπ)) -
      (∫ r in s..(0 : ℝ), ouBrownian (brownianShift r ωπ))| ≤
      2 * C * (1 + |s| ^ ((3 : ℝ) / 4)) := by
    have := abs_sub (∫ r in s..(0 : ℝ), ouLevy α (levyShift α r ωπ))
      (∫ r in s..(0 : ℝ), ouBrownian (brownianShift r ωπ))
    linarith [hbdL s hs, hbdB s hs]
  have hs_np : δ * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le hs
  have hs_eq : δ * s = -(δ * |s|) := by rw [abs_of_nonpos hs]; ring
  rcases le_or_gt |s| S₀ with hleS | hgtS
  · have h1 := Real.rpow_le_rpow (abs_nonneg s) hleS (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 : 2 * C * |s| ^ ((3 : ℝ) / 4) ≤ 2 * C * S₀ ^ ((3 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  · have hbase : (4 * C / δ) ^ (4 : ℝ) ≤ |s| := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact le_trans (le_max_right _ _) hgtS.le
    have h14 : 4 * C / δ ≤ |s| ^ ((1 : ℝ) / 4) := by
      calc 4 * C / δ = ((4 * C / δ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ |s| ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
    have h4C : 4 * C ≤ δ * |s| ^ ((1 : ℝ) / 4) := by
      have := (div_le_iff₀ hδ).mp h14; linarith
    have hpow : |s| ^ ((3 : ℝ) / 4) * |s| ^ ((1 : ℝ) / 4) = |s| := by
      rw [← Real.rpow_add (lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hgtS.le)]
      norm_num
    have hlin : 2 * C * |s| ^ ((3 : ℝ) / 4) ≤ δ * |s| := by
      have h4 := mul_le_mul_of_nonneg_right h4C (Real.rpow_nonneg (abs_nonneg s) ((3 : ℝ) / 4))
      have hmul : δ * |s| ^ ((1 : ℝ) / 4) * |s| ^ ((3 : ℝ) / 4) = δ * |s| := by
        rw [mul_assoc, mul_comm (|s| ^ ((1 : ℝ) / 4)), hpow]
      have h2le4 : 2 * C * |s| ^ ((3 : ℝ) / 4) ≤ 4 * C * |s| ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg s) ((3 : ℝ) / 4))
      linarith
    have hS0_nn : 0 ≤ S₀ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
    have hS0 : 2 * C ≤ 2 * C * (1 + S₀ ^ ((3 : ℝ) / 4)) := by
      rw [mul_add, mul_one]
      exact le_add_of_le_of_nonneg le_rfl (mul_nonneg (by positivity) hS0_nn)
    linarith

/-- Uniform-in-$\alpha \in [7/4, 2)$ tightness in probability of the symmetric exponential weight
ratio $\sup_{s \le 0} \exp\bigl(\delta s + |\int_s^0 (z_r^\alpha - z_r)\,dr|\bigr)$. -/
theorem uniform_tight_sup_exp_abs_weight_ratio {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ M > 0, ∀ α ∈ Ico ((7 : ℝ) / 4) 2,
      levyProbMeasure {ωπ | M < sSup ((fun s ↦ Real.exp (δ * s +
        |∫ r in s..(0 : ℝ), (ouLevy α (levyShift α r ωπ) - ouBrownian (brownianShift r ωπ))|)) ''
          Iic (0 : ℝ))} < ENNReal.ofReal η := by
  obtain ⟨C, hC_pos, E, hE⟩ := exists_uniform_backward_envelope hη
  let M : ℝ := Real.exp (2 * C * (1 + (max 1 ((4 * C / δ) ^ (4 : ℕ))) ^ ((3 : ℝ) / 4)))
  refine ⟨M, Real.exp_pos _, fun α hα ↦ ?_⟩
  obtain ⟨_, hsub_temp, hprob, hbd⟩ := hE α hα
  have hsub : {ωπ | M < sSup ((fun s ↦ Real.exp (δ * s +
      |∫ r in s..(0 : ℝ), (ouLevy α (levyShift α r ωπ) - ouBrownian (brownianShift r ωπ))|)) ''
        Iic (0 : ℝ))} ⊆ (E α)ᶜ := by
    intro ωπ hω hmem
    simp only [mem_ofPred_eq] at hω
    refine not_lt_of_ge (csSup_le (Nonempty.image _ ⟨0, le_rfl⟩) ?_) hω
    rintro _ ⟨s, hs, rfl⟩
    exact exp_abs_weight_le_of_envelope (by linarith [hα.1]) hα.2 hδ hC_pos
      (hsub_temp hmem).1 (hsub_temp hmem).2 (fun u hu ↦ (hbd ωπ hmem u hu).2.2.1)
      (fun u hu ↦ (hbd ωπ hmem u hu).2.2.2) hs
  exact lt_of_le_of_lt (measure_mono hsub) hprob

/-- Uniform-in-$\alpha \in [7/4, 2)$ tightness in probability of the exponential weight ratio
$\sup_{s \le 0} \exp\bigl(\delta s + \int_s^0 (z_r^\alpha - z_r)\,dr\bigr)$. -/
theorem uniform_tight_sup_exp_weight_ratio {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ M > 0, ∀ α ∈ Ico ((7 : ℝ) / 4) 2,
      levyProbMeasure {ωπ | M < sSup ((fun s ↦ Real.exp (δ * s +
        ∫ r in s..(0 : ℝ), (ouLevy α (levyShift α r ωπ) - ouBrownian (brownianShift r ωπ)))) ''
          Iic (0 : ℝ))} < ENNReal.ofReal η := by
  obtain ⟨C, hC_pos, E, hE⟩ := exists_uniform_backward_envelope hη
  let M : ℝ := Real.exp (2 * C * (1 + (max 1 ((4 * C / δ) ^ (4 : ℕ))) ^ ((3 : ℝ) / 4)))
  refine ⟨M, Real.exp_pos _, fun α hα ↦ ?_⟩
  obtain ⟨_, hsub_temp, hprob, hbd⟩ := hE α hα
  have hsub : {ωπ | M < sSup ((fun s ↦ Real.exp (δ * s +
      ∫ r in s..(0 : ℝ), (ouLevy α (levyShift α r ωπ) - ouBrownian (brownianShift r ωπ)))) ''
        Iic (0 : ℝ))} ⊆ (E α)ᶜ := by
    intro ωπ hω hmem
    simp only [mem_ofPred_eq] at hω
    refine not_lt_of_ge (csSup_le (Nonempty.image _ ⟨0, le_rfl⟩) ?_) hω
    rintro _ ⟨s, hs, rfl⟩
    exact (Real.exp_le_exp.mpr (add_le_add_right (le_abs_self _) _)).trans
      (exp_abs_weight_le_of_envelope (by linarith [hα.1]) hα.2 hδ hC_pos
        (hsub_temp hmem).1 (hsub_temp hmem).2 (fun u hu ↦ (hbd ωπ hmem u hu).2.2.1)
        (fun u hu ↦ (hbd ωπ hmem u hu).2.2.2) hs)
  exact lt_of_le_of_lt (measure_mono hsub) hprob

/-- Tightness in probability as $\alpha \to 2^-$ of the exponential weight ratio on
$(-\infty, 0]$. -/
theorem tight_sup_exp_weight_ratio {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ M > 0, ∀ᶠ α in 𝓝[<] 2,
      levyProbMeasure {ωπ | M < sSup ((fun s ↦ Real.exp (δ * s +
        ∫ r in s..(0 : ℝ), (ouLevy α (levyShift α r ωπ) - ouBrownian (brownianShift r ωπ)))) ''
          Iic (0 : ℝ))} < ENNReal.ofReal η := by
  obtain ⟨M, hM_pos, hbd⟩ := uniform_tight_sup_exp_weight_ratio hδ hη
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (7 : ℝ) / 4 < 2)] with α hα
  exact hbd α hα

end UniformTightness

/-! ### 2. Convergence in Probability of Weighted Exponential Tail Integrals -/

section ExponentialTailConvergence

/-- For $\omega_\pi \in \Omega_\alpha^{\mathrm{temp}} \cap \Omega_2^{\mathrm{temp}}$, $\delta > 0$,
and $q \ge 1$, the weighted exponential-difference and linear-difference integrands are integrable
on $(-\infty, 0]$. -/
theorem integrableOn_exp_mul_ou_diff_rpow {α δ q : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hδ : 0 < δ) (hq : 1 ≤ q) {ωπ : LevySampleSpace} (hL : ωπ ∈ levyTemperedSet α)
    (hB : ωπ ∈ brownianTemperedSet) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (q * δ * s) *
      |Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q)
      (Iic (0 : ℝ)) ∧
    IntegrableOn (fun s : ℝ ↦ Real.exp (q * δ * s) *
      |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q)
      (Iic (0 : ℝ)) := by
  have hm_diff : Measurable (fun s : ℝ ↦
      ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) :=
    ((measurable_uncurry_ouLevy_shift α).comp (measurable_id.prodMk measurable_const)).sub
      (measurable_uncurry_ouBrownian_shift.comp (measurable_id.prodMk measurable_const))
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp (ouLevy_tendsto_div_abs_atBot hα1 hα2 hL) (δ / 4) (by positivity))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp (ouBrownian_tendsto_div_abs_atBot hB) (δ / 4) (by positivity))
  let R : ℝ := max (max (-R₁) (-R₂)) 1
  have hcad := (isCadlag_ouLevy_shift hα1 hα2 hL).continuous_comp₂
    (continuous_ouBrownian_shift hB).isCadlag continuous_sub
  obtain ⟨K, hK⟩ := (isBounded_image_of_isCadlag_of_isCompact hcad (s := Icc (-R) 0)
    isCompact_Icc).subset_closedBall 0
  have hK_nn : 0 ≤ K := by
    have h0 : |ouLevy α (levyShift α 0 ωπ) - ouBrownian (brownianShift 0 ωπ)| ≤ K := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using
        hK ⟨0, ⟨by linarith [le_max_right (max (-R₁) (-R₂)) (1 : ℝ)], le_rfl⟩, rfl⟩
    linarith [abs_nonneg (ouLevy α (levyShift α 0 ωπ) - ouBrownian (brownianShift 0 ωπ))]
  have hdom_int : IntegrableOn (fun s : ℝ ↦
      ((2 : ℝ) * Real.exp K) ^ q * Real.exp ((q * δ / 2) * s)) (Iic (0 : ℝ)) := by
    have h := (integral_exp_mul_Iic (R := (0 : ℝ)) (a := q * δ / 2) (by positivity)).1
    rw [neg_zero] at h; exact h.const_mul _
  have hbound_all (s : ℝ) (hs : s ≤ 0) :
      Real.exp (q * δ * s) *
        |Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q ≤
        ((2 : ℝ) * Real.exp K) ^ q * Real.exp ((q * δ / 2) * s) ∧
      Real.exp (q * δ * s) *
        |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q ≤
        ((2 : ℝ) * Real.exp K) ^ q * Real.exp ((q * δ / 2) * s) := by
    set d := ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)
    have hbound_d : |d| ≤ K + (δ / 2) * (-s) := by
      by_cases hsR : -R ≤ s
      · have h2 : |d| ≤ K := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hK ⟨s, ⟨hsR, hs⟩, rfl⟩
        nlinarith
      · push Not at hsR
        have h1 := hR₁ s (by linarith [le_trans (le_max_left (-R₁) (-R₂)) (le_max_left _ (1 : ℝ))])
        have h2 := hR₂ s (by linarith [le_trans (le_max_right (-R₁) (-R₂)) (le_max_left _ (1 : ℝ))])
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))] at h1 h2
        have hsp : 0 < |s| := by
          rw [abs_of_nonpos hs]; linarith [le_max_right (max (-R₁) (-R₂)) (1 : ℝ)]
        have hL1 := (div_lt_iff₀ hsp).mp h1; have hB1 := (div_lt_iff₀ hsp).mp h2
        rw [abs_of_nonpos hs] at hL1 hB1
        linarith [abs_sub (ouLevy α (levyShift α s ωπ)) (ouBrownian (brownianShift s ωπ))]
    have hexp_d : |Real.exp d - 1| ≤ 2 * Real.exp K * Real.exp ((δ / 2) * (-s)) := by
      have h1 : Real.exp d ≤ Real.exp (K + (δ / 2) * (-s)) :=
        Real.exp_le_exp.mpr ((le_abs_self d).trans hbound_d)
      have h2 : (1 : ℝ) ≤ Real.exp (K + (δ / 2) * (-s)) := Real.one_le_exp (by nlinarith)
      rw [Real.exp_add] at h1 h2
      have htri := abs_sub (Real.exp d) 1
      rw [abs_of_pos (Real.exp_pos d), abs_one] at htri; linarith
    have hlin_d : |d| ≤ 2 * Real.exp K * Real.exp ((δ / 2) * (-s)) := by
      have h1 : K + (δ / 2) * (-s) ≤ Real.exp (K + (δ / 2) * (-s)) := by
        linarith [Real.add_one_le_exp (K + (δ / 2) * (-s))]
      rw [Real.exp_add] at h1; nlinarith [Real.exp_pos K, Real.exp_pos ((δ / 2) * (-s))]
    have hcombine {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 2 * Real.exp K * Real.exp ((δ / 2) * (-s))) :
        Real.exp (q * δ * s) * v ^ q ≤ ((2 : ℝ) * Real.exp K) ^ q * Real.exp ((q * δ / 2) * s) := by
      calc Real.exp (q * δ * s) * v ^ q
          ≤ Real.exp (q * δ * s) * (2 * Real.exp K * Real.exp ((δ / 2) * (-s))) ^ q :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv0 hv (by linarith)) (Real.exp_pos _).le
        _ = (2 * Real.exp K) ^ q * (Real.exp (q * δ * s) * Real.exp ((δ / 2) * (-s) * q)) := by
            rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]; ring
        _ = ((2 : ℝ) * Real.exp K) ^ q * Real.exp ((q * δ / 2) * s) := by
            rw [← Real.exp_add]; congr 2; ring
    exact ⟨hcombine (abs_nonneg _) hexp_d, hcombine (abs_nonneg _) hlin_d⟩
  refine ⟨hdom_int.mono' (((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).mul ((continuous_abs.measurable.comp
      ((Real.continuous_exp.measurable.comp hm_diff).sub measurable_const)).pow_const
        q)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Iic fun s hs ↦ by
        rw [Real.norm_of_nonneg
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) q))]
        exact (hbound_all s hs).1),
    hdom_int.mono' (((Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id)).mul
      ((continuous_abs.measurable.comp hm_diff).pow_const q)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Iic fun s hs ↦ by
        rw [Real.norm_of_nonneg
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) q))]
        exact (hbound_all s hs).2)⟩

private lemma tendsto_prob_integral_exp_mul_sum_rpow_ge {δ q ε : ℝ} (hδ : 0 < δ) (hq : 1 ≤ q)
    (hε : 0 < ε) :
    Tendsto (fun α ↦ levyProbMeasure {ωπ | ε ≤ ∫ s in Iic (0 : ℝ), Real.exp (q * δ * s) *
      (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
        |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q)})
      (𝓝[<] 2) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η_enn hη_enn
  obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ η_enn := by
    by_cases htop : η_enn = ∞
    · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
    · exact ⟨η_enn.toReal, ENNReal.toReal_pos hη_enn.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  obtain ⟨C, hC_pos, E, hE⟩ := exists_uniform_backward_envelope (half_pos hη_pos)
  let R₀ : ℝ := max 1 ((8 * C / δ) ^ (4 : ℕ))
  have htail_lim : Tendsto (fun R : ℝ ↦
      ((2 : ℝ) ^ q + 1) * (Real.exp (-(q * δ / 2) * R) / (q * δ / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ Real.exp (-(q * δ / 2) * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by nlinarith : -(q * δ / 2) < 0) tendsto_id)
    simpa using (h1.div_const (q * δ / 2)).const_mul ((2 : ℝ) ^ q + 1)
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htail_lim (ε / 2) (half_pos hε))
  let R : ℝ := max R₀ R₁
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_left _ _))
  have hR_tail : ((2 : ℝ) ^ q + 1) * (Real.exp (-(q * δ / 2) * R) / (q * δ / 2)) < ε / 2 := by
    have h := hR₁ R (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h; exact h
  let ρ : ℝ := min 1 ((ε / (4 * R * ((Real.exp 1) ^ q + 1))) ^ (1 / q))
  have hρ_pos : 0 < ρ := lt_min one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hρ_bound : R * ((Real.exp 1) ^ q + 1) * ρ ^ q ≤ ε / 4 := by
    have h1 : ρ ^ q ≤ ε / (4 * R * ((Real.exp 1) ^ q + 1)) := by
      calc ρ ^ q ≤ ((ε / (4 * R * ((Real.exp 1) ^ q + 1))) ^ (1 / q)) ^ q :=
            Real.rpow_le_rpow hρ_pos.le (min_le_right _ _) (by linarith)
        _ = ε / (4 * R * ((Real.exp 1) ^ q + 1)) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R * ((Real.exp 1) ^ q + 1) by positivity)
    have hsimp : R * ((Real.exp 1) ^ q + 1) * (ε / (4 * R * ((Real.exp 1) ^ q + 1))) = ε / 4 := by
      have : R * ((Real.exp 1) ^ q + 1) ≠ 0 := by positivity
      field_simp
    linarith
  have hprob_sup := (tendsto_prob_sup_ouLevy_sub_ouBrownian_ge hR_pos hρ_pos).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη_pos)))
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (7 : ℝ) / 4 < 2), hprob_sup] with α hα hsup_small
  obtain ⟨_, hsub_temp, hE_prob, hbd⟩ := hE α hα
  have hα1 : 1 < α := by linarith [hα.1]
  have hsub : {ωπ | ε ≤ ∫ s in Iic (0 : ℝ), Real.exp (q * δ * s) *
      (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
        |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q)} ⊆
      (E α)ᶜ ∪ {ωπ | ρ ≤ ouDiffSup α R ωπ} := by
    intro ωπ hω
    by_cases hmem : ωπ ∈ E α
    · right; by_contra hlt_mem
      have hlt : ouDiffSup α R ωπ < ρ := not_le.mp hlt_mem
      have hL := (hsub_temp hmem).1; have hB := (hsub_temp hmem).2
      have hints := integrableOn_exp_mul_ou_diff_rpow hα1 hα.2 hδ hq hL hB
      have hint_sum : IntegrableOn (fun s : ℝ ↦ Real.exp (q * δ * s) *
          (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
            |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q))
          (Iic (0 : ℝ)) :=
        (hints.1.add hints.2).congr_fun (fun s _ ↦ by simp [mul_add]) measurableSet_Iic
      have hsplit : ∫ s in Iic (0 : ℝ), Real.exp (q * δ * s) *
            (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
              |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q) =
          (∫ s in Iic (-R), Real.exp (q * δ * s) *
            (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
              |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q)) +
          ∫ s in Ioc (-R) 0, Real.exp (q * δ * s) *
            (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
              |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q) := by
        rw [← Iic_union_Ioc_eq_Iic (by linarith : -R ≤ 0),
          setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            (hint_sum.mono_set (Iic_subset_Iic.mpr (by linarith)))
            (hint_sum.mono_set Ioc_subset_Iic_self)]
      have hexp_iic := integral_exp_mul_Iic (R := R) (a := q * δ / 2) (by positivity)
      have htail_le : ∫ s in Iic (-R), Real.exp (q * δ * s) *
            (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
              |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q) ≤
          ((2 : ℝ) ^ q + 1) * (Real.exp (-(q * δ / 2) * R) / (q * δ / 2)) := by
        calc ∫ s in Iic (-R), _
            ≤ ∫ s in Iic (-R), ((2 : ℝ) ^ q + 1) * Real.exp ((q * δ / 2) * s) := by
              refine setIntegral_mono_on (hint_sum.mono_set (Iic_subset_Iic.mpr (by linarith)))
                (hexp_iic.1.const_mul _) measurableSet_Iic fun s (hs : s ≤ -R) ↦ ?_
              set d := ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)
              have hs_abs : R ≤ |s| := by rw [abs_of_nonpos (by linarith)]; linarith
              have hs1 : 1 ≤ |s| := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs_abs
              have hd_le : |d| ≤ (δ / 2) * (-s) := by
                have hbase : (8 * C / δ) ^ (4 : ℝ) ≤ |s| := by
                  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                  exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs_abs
                have h14 : 8 * C / δ ≤ |s| ^ ((1 : ℝ) / 4) := by
                  calc 8 * C / δ = ((8 * C / δ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
                        rw [← Real.rpow_mul (by positivity)]; norm_num
                    _ ≤ |s| ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) hbase (by norm_num)
                have h8C : 8 * C ≤ δ * |s| ^ ((1 : ℝ) / 4) := by
                  have := (div_le_iff₀ hδ).mp h14; linarith
                have hpow : |s| ^ ((3 : ℝ) / 4) * |s| ^ ((1 : ℝ) / 4) = -s := by
                  rw [← Real.rpow_add (by linarith), show (3 : ℝ) / 4 + 1 / 4 = 1 by norm_num,
                    Real.rpow_one, abs_of_nonpos (by linarith)]
                have h1_le : (1 : ℝ) ≤ |s| ^ ((3 : ℝ) / 4) := Real.one_le_rpow hs1 (by norm_num)
                have := mul_le_mul_of_nonneg_right h8C
                  (Real.rpow_nonneg (abs_nonneg s) ((3 : ℝ) / 4))
                have hmul : δ * |s| ^ ((1 : ℝ) / 4) * |s| ^ ((3 : ℝ) / 4) = δ * (-s) := by
                  rw [mul_assoc, mul_comm (|s| ^ ((1 : ℝ) / 4)), hpow]
                have htri := abs_sub (ouLevy α (levyShift α s ωπ)) (ouBrownian (brownianShift s ωπ))
                nlinarith [(hbd ωπ hmem s (by linarith)).1, (hbd ωπ hmem s (by linarith)).2.1]
              have hexp1 : |Real.exp d - 1| ≤ 2 * Real.exp ((δ / 2) * (-s)) := by
                have h1 := Real.exp_le_exp.mpr ((le_abs_self d).trans hd_le)
                have h2 : (1 : ℝ) ≤ Real.exp ((δ / 2) * (-s)) := Real.one_le_exp (by nlinarith)
                have htri := abs_sub (Real.exp d) 1
                rw [abs_of_pos (Real.exp_pos d), abs_one] at htri; linarith
              have hlin1 : |d| ≤ Real.exp ((δ / 2) * (-s)) := by
                linarith [Real.add_one_le_exp ((δ / 2) * (-s))]
              have hp1 : |Real.exp d - 1| ^ q ≤ (2 : ℝ) ^ q * Real.exp ((δ / 2) * (-s) * q) := by
                calc |Real.exp d - 1| ^ q ≤ (2 * Real.exp ((δ / 2) * (-s))) ^ q :=
                      Real.rpow_le_rpow (abs_nonneg _) hexp1 (by linarith)
                  _ = (2 : ℝ) ^ q * Real.exp ((δ / 2) * (-s) * q) := by
                      rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
              have hp2 : |d| ^ q ≤ Real.exp ((δ / 2) * (-s) * q) := by
                calc |d| ^ q ≤ (Real.exp ((δ / 2) * (-s))) ^ q :=
                      Real.rpow_le_rpow (abs_nonneg _) hlin1 (by linarith)
                  _ = Real.exp ((δ / 2) * (-s) * q) := (Real.exp_mul _ _).symm
              calc Real.exp (q * δ * s) * (|Real.exp d - 1| ^ q + |d| ^ q)
                  ≤ Real.exp (q * δ * s) * (((2 : ℝ) ^ q + 1) * Real.exp ((δ / 2) * (-s) * q)) :=
                    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
                _ = ((2 : ℝ) ^ q + 1) * Real.exp ((q * δ / 2) * s) := by
                    rw [show Real.exp (q * δ * s) *
                        (((2 : ℝ) ^ q + 1) * Real.exp ((δ / 2) * (-s) * q)) =
                      ((2 : ℝ) ^ q + 1) *
                        (Real.exp (q * δ * s) * Real.exp ((δ / 2) * (-s) * q)) by ring,
                      ← Real.exp_add]; congr 2; ring
          _ = ((2 : ℝ) ^ q + 1) * (Real.exp (-(q * δ / 2) * R) / (q * δ / 2)) := by
              rw [integral_const_mul, hexp_iic.2]
      have hnear_le : ∫ s in Ioc (-R) 0, Real.exp (q * δ * s) *
            (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
              |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q) ≤
          R * ((Real.exp 1) ^ q + 1) * ρ ^ q := by
        have hcad := (isCadlag_ouLevy_shift hα1 hα.2 hL).continuous_comp₂
          (continuous_ouBrownian_shift hB).isCadlag continuous_sub
        have hbdd := bddAbove_abs_image_of_isCadlag hcad (a := -R) (b := R)
        calc ∫ s in Ioc (-R) 0, _
            ≤ ∫ _ in Ioc (-R) 0, ((Real.exp 1) ^ q + 1) * ρ ^ q := by
              refine setIntegral_mono_on (hint_sum.mono_set Ioc_subset_Iic_self)
                (integrableOn_const (by simp)) measurableSet_Ioc fun s hs ↦ ?_
              set d := ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)
              rw [ouDiffSup_def] at hlt
              have hd_le_ρ : |d| ≤ ρ :=
                (le_csSup hbdd ⟨s, ⟨hs.1.le, by linarith [hs.2]⟩, rfl⟩).trans hlt.le
              have hexp_d : |Real.exp d - 1| ≤ ρ * Real.exp 1 :=
                (abs_exp_sub_one_le d).trans (mul_le_mul hd_le_ρ
                  (Real.exp_le_exp.mpr (hd_le_ρ.trans (min_le_left _ _)))
                  (Real.exp_pos _).le hρ_pos.le)
              have hp1 : |Real.exp d - 1| ^ q ≤ (Real.exp 1) ^ q * ρ ^ q := by
                calc |Real.exp d - 1| ^ q ≤ (ρ * Real.exp 1) ^ q :=
                      Real.rpow_le_rpow (abs_nonneg _) hexp_d (by linarith)
                  _ = (Real.exp 1) ^ q * ρ ^ q := by
                      rw [Real.mul_rpow hρ_pos.le (Real.exp_pos 1).le, mul_comm]
              calc Real.exp (q * δ * s) * (|Real.exp d - 1| ^ q + |d| ^ q)
                  ≤ 1 * ((Real.exp 1) ^ q * ρ ^ q + ρ ^ q) :=
                    mul_le_mul (Real.exp_le_one_iff.mpr
                        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hδ.le) hs.2))
                      (add_le_add hp1 (Real.rpow_le_rpow (abs_nonneg _) hd_le_ρ (by linarith)))
                      (by positivity) zero_le_one
                _ = ((Real.exp 1) ^ q + 1) * ρ ^ q := by ring
          _ = R * ((Real.exp 1) ^ q + 1) * ρ ^ q := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_neg_eq_add, zero_add,
                ENNReal.toReal_ofReal hR_pos.le, smul_eq_mul, mul_assoc]
      simp only [mem_ofPred_eq] at hω
      exact not_lt_of_ge hω (by rw [hsplit]; linarith)
    · exact Or.inl hmem
  simp_rw [← ouDiffSup_def] at hsup_small
  calc levyProbMeasure _
      ≤ levyProbMeasure (E α)ᶜ + levyProbMeasure {ωπ | ρ ≤ ouDiffSup α R ωπ} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hE_prob.le hsup_small.le
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (half_pos hη_pos).le (half_pos hη_pos).le, add_halves]
    _ ≤ η_enn := hη_le

private lemma tendstoInMeasure_of_le_sum_rpow {δ q : ℝ} (hδ : 0 < δ) (hq : 1 ≤ q)
    {F : ℝ → LevySampleSpace → ℝ}
    (hF : ∀ α ∈ Ioo (1 : ℝ) 2, ∀ ωπ, ωπ ∈ levyTemperedSet α → ωπ ∈ brownianTemperedSet →
      0 ≤ F α ωπ ∧ F α ωπ ≤ ∫ s in Iic (0 : ℝ), Real.exp (q * δ * s) *
        (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
          |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q)) :
    TendstoInMeasure levyProbMeasure F (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_prob_integral_exp_mul_sum_rpow_ge hδ hq hε) (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with α hα
  have hsub : {ωπ | ε ≤ ‖F α ωπ - 0‖} ⊆
      {ωπ | ε ≤ ∫ s in Iic (0 : ℝ), Real.exp (q * δ * s) *
        (|Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q +
          |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q)} ∪
      ((levyTemperedSet α)ᶜ ∪ brownianTemperedSetᶜ) := by
    intro ωπ hω
    by_cases hL : ωπ ∈ levyTemperedSet α
    · by_cases hB : ωπ ∈ brownianTemperedSet
      · left
        have ⟨hnn, hle⟩ := hF α hα ωπ hL hB
        simp only [mem_ofPred_eq, sub_zero, Real.norm_of_nonneg hnn] at hω ⊢
        exact hω.trans hle
      · exact Or.inr (Or.inr hB)
    · exact Or.inr (Or.inl hL)
  calc levyProbMeasure _
      ≤ levyProbMeasure _ + (levyProbMeasure (levyTemperedSet α)ᶜ +
          levyProbMeasure brownianTemperedSetᶜ) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_right (measure_union_le _ _) _))
    _ = _ := by
        rw [levyProbMeasure_compl_levyTemperedSet hα.1 hα.2,
          levyProbMeasure_compl_brownianTemperedSet, add_zero, add_zero]

/-- Theorem 4.3 estimate (`\label{3-4.25a}`, exponential term): for every $\delta > 0$ and
$q \ge 1$, $\int_{-\infty}^0 e^{q \delta s} |e^{z_s^\alpha - z_s} - 1|^q\,ds \to 0$ in probability
as $\alpha \to 2^-$. -/
theorem tendstoInMeasure_integral_exp_mul_abs_exp_sub_one_rpow {δ q : ℝ} (hδ : 0 < δ)
    (hq : 1 ≤ q) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ ∫ s in Iic (0 : ℝ), Real.exp (q * δ * s) *
        |Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1| ^ q)
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) :=
  tendstoInMeasure_of_le_sum_rpow hδ hq fun α hα ωπ hL hB ↦ by
    have hints := integrableOn_exp_mul_ou_diff_rpow hα.1 hα.2 hδ hq hL hB
    exact ⟨setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity,
      setIntegral_mono_on hints.1
        ((hints.1.add hints.2).congr_fun (fun s _ ↦ by simp [mul_add]) measurableSet_Iic)
        measurableSet_Iic fun _ _ ↦ mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) q)) (Real.exp_pos _).le⟩

/-- Theorem 4.3 estimate (`\label{3-4.25a}`, linear term): for every $\delta > 0$ and $q \ge 1$,
$\int_{-\infty}^0 e^{q \delta s} |z_s^\alpha - z_s|^q\,ds \to 0$ in probability as
$\alpha \to 2^-$. -/
theorem tendstoInMeasure_integral_exp_mul_abs_sub_rpow {δ q : ℝ} (hδ : 0 < δ) (hq : 1 ≤ q) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ ∫ s in Iic (0 : ℝ), Real.exp (q * δ * s) *
        |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)| ^ q)
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) :=
  tendstoInMeasure_of_le_sum_rpow hδ hq fun α hα ωπ hL hB ↦ by
    have hints := integrableOn_exp_mul_ou_diff_rpow hα.1 hα.2 hδ hq hL hB
    exact ⟨setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity,
      setIntegral_mono_on hints.2
        ((hints.1.add hints.2).congr_fun (fun s _ ↦ by simp [mul_add]) measurableSet_Iic)
        measurableSet_Iic fun _ _ ↦ mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) q)) (Real.exp_pos _).le⟩

/-- Theorem 4.3 estimate (`\label{3-4.25}`, exponential term): for every $\delta > 0$,
$\int_{-\infty}^0 e^{\delta s} |e^{z_s^\alpha - z_s} - 1|\,ds \to 0$ in probability as
$\alpha \to 2^-$. -/
theorem tendstoInMeasure_integral_exp_mul_abs_exp_sub_one {δ : ℝ} (hδ : 0 < δ) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ ∫ s in Iic (0 : ℝ), Real.exp (δ * s) *
        |Real.exp (ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)) - 1|)
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  simpa only [one_mul, Real.rpow_one] using
    tendstoInMeasure_integral_exp_mul_abs_exp_sub_one_rpow hδ (q := 1) le_rfl

/-- Theorem 4.3 estimate (`\label{3-4.25}`, linear term): for every $\delta > 0$,
$\int_{-\infty}^0 e^{\delta s} |z_s^\alpha - z_s|\,ds \to 0$ in probability as $\alpha \to 2^-$. -/
theorem tendstoInMeasure_integral_exp_mul_abs_sub {δ : ℝ} (hδ : 0 < δ) :
    TendstoInMeasure levyProbMeasure
      (fun α ωπ ↦ ∫ s in Iic (0 : ℝ), Real.exp (δ * s) *
        |ouLevy α (levyShift α s ωπ) - ouBrownian (brownianShift s ωπ)|)
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) := by
  simpa only [one_mul, Real.rpow_one] using
    tendstoInMeasure_integral_exp_mul_abs_sub_rpow hδ (q := 1) le_rfl

end ExponentialTailConvergence

end Papers.arxiv_2511_18461
