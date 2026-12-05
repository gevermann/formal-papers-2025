module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Puhalskii, "On tightness and exponential
   tightness in generalised Jackson networks", arXiv:2511.00873,
   https://arxiv.org/abs/2511.00873. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00873.PathBounds

import PaperLib.Probability.Concentration.ProhorovPeeling

/-!
# Normal-Deviation Tightness for Generalised Jackson Networks

This module formalizes Part 2 (`\eqref{eq:27}`) of `Theorem \ref{the:tight}` from A. Puhalskii,
*"On tightness and exponential tightness in generalised Jackson networks"* (`arXiv:2511.00873`,
Section 2 `\label{sec:main-results-1}` and Section 4, *"Proof of the main results."*):
$\lim_{x \to \infty} \limsup_{n \to \infty} \mathbf{P}_n(Q_{n,k}(0) / \sqrt{n} \ge x) = 0$
under critical loading $\sqrt{n}(\lambda_n - (I - P_0^\top)\mu_n) \to r < 0$ and uniformly
bounded second moments. The proof combines `eventually_pos_lower_bound_jacksonEffectiveDrift`,
uniform $L^2$ bounds with `Measure.lintegral_rpow_equilibriumExcessLaw` /
`Measure.lintegral_rpow_le_of_tail_le_add_equilibriumExcessLaw`, Kolmogorov's maximal inequality
(`ProbabilityTheory.measureReal_exists_abs_partialSum_ge_le_kolmogorov`), and the Lyapunov
telescoping inequality `IsStationarySubcriticalGJN.measureReal_Q_ge_le_tsum_oscillation`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_00873

section NDSetup

private lemma eventually_le_sqrt_natCast (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ Real.sqrt (n : ℝ) := by
  refine eventually_atTop.mpr ⟨Nat.ceil (max 0 C ^ 2), fun n hn ↦ ?_⟩
  have hsq : max 0 C ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (le_max_left 0 C)] at hsqrt
  exact (le_max_right 0 C).trans hsqrt

private lemma exists_nd_network_params {K : ℕ} [NeZero K] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    {net : ∀ n, GeneralizedJacksonNetwork K (Ω n)}
    {P : ∀ n, Measure (Ω n)}
    {P₀ : Matrix (Fin K) (Fin K) ℝ} (hP₀ : P₀.IsSubstochasticRouting)
    (hrouting : ∀ n, (net n).routingMatrix (P n) = P₀)
    {lam mu r : Fin K → ℝ}
    (hlam_pos : ∀ k, 0 < lam k) (hmu_pos : ∀ k, 0 < mu k)
    (hlam_lim : Tendsto (fun n ↦ (net n).arrRate (P n)) atTop (𝓝 lam))
    (hmu_lim : Tendsto (fun n ↦ (net n).servRate (P n)) atTop (𝓝 mu))
    (hr_neg : ∀ k, r k < 0)
    (hr_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) • ((net n).arrRate (P n) - (1 - P₀ᵀ) *ᵥ (net n).servRate (P n)))
      atTop (𝓝 r)) :
    ∃ c₀ > 0, ∃ r_max ≥ 1,
      ∀ᶠ n : ℕ in atTop,
        1 ≤ (n : ℝ) ∧
        (∀ j : Fin K, (net n).arrRate (P n) j ≤ r_max ∧ (net n).servRate (P n) j ≤ r_max) ∧
        (∀ j : Fin K,
          P₀.jacksonSlack * c₀ / Real.sqrt (n : ℝ) ≤
            jacksonEffectiveDrift ((net n).routingMatrix (P n)) ((net n).arrRate (P n))
              ((net n).servRate (P n)) j / ((net n).routingMatrix (P n)).jacksonWeights j) ∧
        (2 ≤ (P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))) * Real.sqrt (n : ℝ)) ∧
        ((P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))) / Real.sqrt (n : ℝ) ≤ 1) := by
  have hδ_pos : 0 < P₀.jacksonSlack := hP₀.jacksonSlack_pos
  set κ_b : ℝ := P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))
  have hκ_b : 0 < κ_b := by positivity
  have hn_ge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) :=
    eventually_ge_atTop 1 |>.mono fun _ hn ↦ by exact_mod_cast hn
  have hc_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (n : ℝ) :=
    hn_ge1.mono fun _ hn ↦ Real.sqrt_pos.mpr (by linarith)
  obtain ⟨c₀, hc₀, hdrift⟩ :=
    eventually_pos_lower_bound_jacksonEffectiveDrift hP₀ hc_pos hr_neg hr_lim
  let r_max : ℝ := 1 + ∑ j : Fin K, (lam j + mu j)
  have hrates_ev : ∀ᶠ n : ℕ in atTop,
      ∀ j : Fin K, (net n).arrRate (P n) j ≤ r_max ∧ (net n).servRate (P n) j ≤ r_max := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    have hle := Finset.single_le_sum
      (fun i _ ↦ add_nonneg (hlam_pos i).le (hmu_pos i).le) (Finset.mem_univ j)
    have hlam_lt : lam j < r_max := by dsimp [r_max]; linarith [hmu_pos j]
    have hmu_lt : mu j < r_max := by dsimp [r_max]; linarith [hlam_pos j]
    exact ((tendsto_pi_nhds.mp hlam_lim j).eventually (ge_mem_nhds hlam_lt)).and
      ((tendsto_pi_nhds.mp hmu_lim j).eventually (ge_mem_nhds hmu_lt))
  have hbig_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ κ_b * Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_le_sqrt_natCast (2 / κ_b)] with n hn
    have h := mul_le_mul_of_nonneg_left hn hκ_b.le
    rwa [mul_div_cancel₀ _ hκ_b.ne'] at h
  have hsmall_ev : ∀ᶠ n : ℕ in atTop, κ_b / Real.sqrt (n : ℝ) ≤ 1 := by
    filter_upwards [eventually_le_sqrt_natCast κ_b, hc_pos] with n hn hsq
    exact (div_le_one hsq).mpr hn
  have hr_max1 : 1 ≤ r_max := by
    have : 0 ≤ ∑ j : Fin K, (lam j + mu j) :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg (hlam_pos j).le (hmu_pos j).le
    dsimp [r_max]; linarith
  refine ⟨c₀, hc₀, r_max, hr_max1, ?_⟩
  filter_upwards [hn_ge1, hrates_ev, hdrift, hbig_ev, hsmall_ev]
    with n hn hrates hdr hbig hsmall
  refine ⟨hn, hrates, fun j ↦ ?_, hbig, hsmall⟩
  rw [hrouting n]
  have hw_pos : 0 < P₀.jacksonWeights j := hP₀.jacksonWeights_pos j
  have hδ_le_inv : P₀.jacksonSlack ≤ (P₀.jacksonWeights j)⁻¹ :=
    (le_inv_comm₀ hδ_pos hw_pos).mpr (hP₀.jacksonWeights_le_inv_jacksonSlack j)
  calc P₀.jacksonSlack * c₀ / Real.sqrt (n : ℝ)
      = P₀.jacksonSlack * (c₀ / Real.sqrt (n : ℝ)) := by ring
    _ ≤ (P₀.jacksonWeights j)⁻¹ *
          jacksonEffectiveDrift P₀ ((net n).arrRate (P n)) ((net n).servRate (P n)) j :=
        mul_le_mul hδ_le_inv (hdr j) (by positivity) (inv_nonneg.mpr hw_pos.le)
    _ = jacksonEffectiveDrift P₀ ((net n).arrRate (P n)) ((net n).servRate (P n)) j /
          P₀.jacksonWeights j := by rw [div_eq_inv_mul]

private lemma oscillation_horizon_and_bounds_nd {K : ℕ} {δ c₀ r_max n_real x : ℝ}
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hn : 1 ≤ n_real) (hx : 1 ≤ x)
    (hbig : 2 ≤ (δ ^ 3 / (6 * (4 * (K : ℝ) + 4))) * Real.sqrt n_real)
    (hsmall : (δ ^ 3 / (6 * (4 * (K : ℝ) + 4))) / Real.sqrt n_real ≤ 1) (m : ℕ) :
    let ρ : ℝ := 1 + δ / 2
    let c_n : ℝ := δ * c₀ / Real.sqrt n_real
    let X : ℝ := Real.sqrt n_real * x
    let S : ℝ := ρ ^ m * x
    let κ_b : ℝ := δ ^ 3 / (6 * (4 * (K : ℝ) + 4))
    let a : ℝ := (δ ^ 2 / 6) * ρ ^ m * (δ * X)
    let T : ℝ≥0 := ((δ / c_n) * ρ ^ m * (δ * X)).toNNReal
    let b_m : ℝ := a / (4 * (K : ℝ) + 4)
    0 < a ∧ b_m = κ_b * Real.sqrt n_real * S ∧
      (κ_b / 2) * Real.sqrt n_real * S ≤ b_m - 1 ∧
      ∀ {r : ℝ}, 0 < r → r ≤ r_max →
        ((⌈r * (T : ℝ) + b_m⌉₊ : ℝ) ≤ (r_max * (δ / c₀) + 2) * n_real * S ∧
         (⌊r * (T : ℝ)⌋₊ : ℝ) ≤ (r_max * (δ / c₀) + 2) * n_real * S ∧
         (⌊r * (T : ℝ) + b_m⌋₊ : ℝ) ≤ (r_max * (δ / c₀) + 2) * n_real * S ∧
         (κ_b / (2 * r_max)) * Real.sqrt n_real * S ≤ b_m / (2 * r)) := by
  intro ρ c_n X S κ_b a T b_m
  have hsqrt_pos : 0 < Real.sqrt n_real := Real.sqrt_pos.mpr (by linarith)
  have hS_ge1 : 1 ≤ S := by
    have h1 : 1 ≤ ρ ^ m := one_le_pow₀ (by dsimp [ρ]; linarith)
    dsimp [S]; nlinarith
  have hbm_eq : b_m = κ_b * Real.sqrt n_real * S := by
    have hden : 4 * (K : ℝ) + 4 ≠ 0 := by positivity
    dsimp [b_m, a, X, S, κ_b]; field_simp [hden]
  have hsq : Real.sqrt n_real * Real.sqrt n_real = n_real := Real.mul_self_sqrt (by linarith)
  have hT_coe : (T : ℝ) = (δ / c₀) * n_real * S := by
    have hval : (δ / c_n) * ρ ^ m * (δ * X) = (δ / c₀) * n_real * S := by
      dsimp [c_n, X, S]; field_simp [hδ.ne', hc₀.ne', hsqrt_pos.ne']; nlinarith [hsq]
    rw [show (T : ℝ) = (((δ / c_n) * ρ ^ m * (δ * X)).toNNReal : ℝ) from rfl, hval,
      Real.coe_toNNReal _ (by positivity)]
  have hbm_ge2 : 2 ≤ b_m := by
    rw [hbm_eq]
    calc (2 : ℝ) ≤ κ_b * Real.sqrt n_real := hbig
      _ = (κ_b * Real.sqrt n_real) * 1 := (mul_one _).symm
      _ ≤ (κ_b * Real.sqrt n_real) * S := mul_le_mul_of_nonneg_left hS_ge1 (by linarith)
  have hbm_sub : (κ_b / 2) * Real.sqrt n_real * S ≤ b_m - 1 := by
    rw [show (κ_b / 2) * Real.sqrt n_real * S = b_m / 2 by rw [hbm_eq]; ring]; linarith
  refine ⟨by dsimp [a, X]; positivity, hbm_eq, hbm_sub, fun {r} hr hr_le ↦ ?_⟩
  have hbm_le_nS : b_m ≤ n_real * S := by
    have h1 : b_m = (κ_b / Real.sqrt n_real) * (n_real * S) := by
      rw [hbm_eq]; field_simp [hsqrt_pos.ne']; nlinarith [hsq]
    rw [h1]; exact (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans_eq (one_mul _)
  have hmain : r * (T : ℝ) + b_m + 1 ≤ (r_max * (δ / c₀) + 2) * n_real * S := by
    rw [hT_coe]
    have h1 : r * ((δ / c₀) * n_real * S) ≤ r_max * ((δ / c₀) * n_real * S) :=
      mul_le_mul_of_nonneg_right hr_le (by positivity)
    have h2 : (1 : ℝ) ≤ n_real * S := by nlinarith
    linarith
  refine ⟨(Nat.ceil_lt_add_one (by positivity : 0 ≤ r * (T : ℝ) + b_m)).le.trans hmain,
    (Nat.floor_le (by positivity)).trans (by linarith [show 0 ≤ b_m by linarith]),
    (Nat.floor_le (by positivity)).trans (by linarith), ?_⟩
  rw [hbm_eq, show (κ_b / (2 * r_max)) * Real.sqrt n_real * S =
    (κ_b * Real.sqrt n_real * S) / (2 * r_max) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

end NDSetup

section MomentsAndMarkov

private lemma affine_inc_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    (hX : Measurable X) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {r r_max M₀ : ℝ} (hY0 : ∀ ω, Y 0 ω = r * (X ω : ℝ) - 1)
    (hr0 : 0 ≤ r) (hr : r ≤ r_max) (hint : Integrable (fun ω ↦ (X ω : ℝ) ^ 2) P)
    (hM : ∫ ω, (X ω : ℝ) ^ 2 ∂P ≤ M₀) :
    (∀ i, Integrable (fun ω ↦ Y i ω ^ 2) P) ∧
      (∀ i, ∫ ω, Y i ω ^ 2 ∂P ≤ 2 * r_max ^ 2 * M₀ + 2) := by
  have hmeas0 : Measurable fun ω ↦ (r * (X ω : ℝ) - 1) ^ 2 :=
    ((measurable_const.mul (measurable_coe_nnreal_real.comp hX)).sub measurable_const).pow_const 2
  have hdom : Integrable (fun ω ↦ 2 * r_max ^ 2 * (X ω : ℝ) ^ 2 + 2) P :=
    (hint.const_mul (2 * r_max ^ 2)).fun_add (integrable_const 2)
  have hpt : ∀ ω, (r * (X ω : ℝ) - 1) ^ 2 ≤ 2 * r_max ^ 2 * (X ω : ℝ) ^ 2 + 2 := fun ω ↦ by
    have hr2 : r ^ 2 ≤ r_max ^ 2 := pow_le_pow_left₀ hr0 hr 2
    calc (r * (X ω : ℝ) - 1) ^ 2 ≤ 2 * r ^ 2 * (X ω : ℝ) ^ 2 + 2 := by
          nlinarith [sq_nonneg (r * (X ω : ℝ) + 1)]
      _ ≤ 2 * r_max ^ 2 * (X ω : ℝ) ^ 2 + 2 := by gcongr
  have hi0 : Integrable (fun ω ↦ Y 0 ω ^ 2) P := by
    simp_rw [hY0]
    exact hdom.mono' hmeas0.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hm0 : ∫ ω, Y 0 ω ^ 2 ∂P ≤ 2 * r_max ^ 2 * M₀ + 2 := by
    simp_rw [hY0]
    have hmono := integral_mono (by simpa only [hY0] using hi0) hdom hpt
    rw [integral_add (hint.const_mul _) (integrable_const 2), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    calc ∫ ω, (r * (X ω : ℝ) - 1) ^ 2 ∂P ≤ 2 * r_max ^ 2 * ∫ ω, (X ω : ℝ) ^ 2 ∂P + 2 := hmono
      _ ≤ 2 * r_max ^ 2 * M₀ + 2 := by gcongr
  exact ⟨fun i ↦ ((hident i).comp (continuous_pow 2).measurable).integrable_iff.mpr hi0,
    fun i ↦ (((hident i).comp (continuous_pow 2).measurable).integral_eq).trans_le hm0⟩

private lemma bdd_sq_moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {V_max : ℝ} (hV1 : 1 ≤ V_max)
    (hYm : ∀ i, Measurable (Y i)) (hY1 : ∀ i ω, |Y i ω| ≤ 1) :
    (∀ i, Integrable (fun ω ↦ Y i ω ^ 2) P) ∧ (∀ i, ∫ ω, Y i ω ^ 2 ∂P ≤ V_max) := by
  have hint : ∀ i, Integrable (fun ω ↦ Y i ω ^ 2) P := fun i ↦
    (integrable_const (1 : ℝ)).mono' ((hYm i).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith [hY1 i ω, abs_nonneg (Y i ω)])
  refine ⟨hint, fun i ↦ ?_⟩
  have hle := integral_mono (hint i) (integrable_const (1 : ℝ)) fun ω ↦ by
    rw [← sq_abs]; nlinarith [hY1 i ω, abs_nonneg (Y i ω)]
  rw [integral_const, probReal_univ, one_smul] at hle
  exact hle.trans hV1

private lemma lintegral_equilibriumExcessLaw_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0} (hX : Measurable X)
    (hmean_int : Integrable (fun ω ↦ (X ω : ℝ)) P) (hmean_pos : 0 < ∫ ω, (X ω : ℝ) ∂P)
    {r_max M₀ : ℝ} (hrate : (∫ ω, (X ω : ℝ) ∂P)⁻¹ ≤ r_max)
    (hint : Integrable (fun ω ↦ (X ω : ℝ) ^ 2) P) (hM : ∫ ω, (X ω : ℝ) ^ 2 ∂P ≤ M₀) :
    ∫⁻ t : ℝ, ENNReal.ofReal t ∂(P.map X).equilibriumExcessLaw ≤ ENNReal.ofReal (r_max * M₀) := by
  let F : Measure ℝ≥0 := P.map X
  have _ : IsProbabilityMeasure F :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hr_nn : 0 ≤ r_max := (inv_pos.mpr hmean_pos).le.trans hrate
  have h2 := Measure.lintegral_rpow_equilibriumExcessLaw F zero_le_one
  simp only [Real.rpow_one] at h2; rw [h2]
  have hinv : (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ ≤ ENNReal.ofReal r_max := by
    have hmean_eq : ∫⁻ u, (u : ℝ≥0∞) ∂F = ENNReal.ofReal (∫ ω, (X ω : ℝ) ∂P) := by
      rw [lintegral_map measurable_coe_nnreal_ennreal hX]
      simpa only [ENNReal.ofReal_coe_nnreal] using
        (ofReal_integral_eq_lintegral_ofReal hmean_int (ae_of_all _ fun ω ↦ (X ω).2)).symm
    rw [hmean_eq, ← ENNReal.ofReal_inv_of_pos hmean_pos]
    exact ENNReal.ofReal_le_ofReal hrate
  have hmomF : ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ 2) ∂F ≤ ENNReal.ofReal M₀ := by
    rw [lintegral_map (measurable_coe_nnreal_real.pow_const 2).ennreal_ofReal hX,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hM
  have hqinv : (ENNReal.ofReal (1 + 1 : ℝ))⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]; exact ENNReal.one_le_ofReal.mpr (by norm_num)
  have hsq_pt : ∀ u : ℝ≥0, (u : ℝ) ^ (1 + 1 : ℝ) = (u : ℝ) ^ 2 := fun u ↦ by norm_num
  simp_rw [hsq_pt]
  calc (∫⁻ u, (u : ℝ≥0∞) ∂F)⁻¹ *
        ((ENNReal.ofReal (1 + 1 : ℝ))⁻¹ * ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ 2) ∂F)
      ≤ ENNReal.ofReal r_max * (1 * ENNReal.ofReal M₀) := by gcongr
    _ = ENNReal.ofReal (r_max * M₀) := by rw [one_mul, ← ENNReal.ofReal_mul hr_nn]

private lemma lintegral_arrGap_zero_le {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) (j : Fin K) {r_max M₀ : ℝ}
    (hrate : net.arrRate P j ≤ r_max) (hint : Integrable (fun ω ↦ (net.arrGap j 1 ω : ℝ) ^ 2) P)
    (hM : ∫ ω, (net.arrGap j 1 ω : ℝ) ^ 2 ∂P ≤ M₀) :
    ∫⁻ ω, ENNReal.ofReal (net.arrGap j 0 ω : ℝ) ∂P ≤ ENNReal.ofReal (1 + M₀ + r_max * M₀) := by
  have hM₀ : 0 ≤ M₀ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hM
  calc ∫⁻ ω, ENNReal.ofReal (net.arrGap j 0 ω : ℝ) ∂P
      = ∫⁻ t : ℝ, ENNReal.ofReal t ∂(P.map fun ω ↦ (net.arrGap j 0 ω : ℝ)) :=
        (lintegral_map ENNReal.measurable_ofReal
          (measurable_coe_nnreal_real.comp (hnet.arrGap_meas j 0))).symm
    _ = ∫⁻ t : ℝ, ENNReal.ofReal t ∂(P.map (net.arrGap j 1)).equilibriumExcessLaw := by
        rw [(hnet.arrGap_zero_law j).map_eq]
    _ ≤ ENNReal.ofReal (r_max * M₀) := lintegral_equilibriumExcessLaw_one_le
        (hnet.arrGap_meas j 1) (hnet.arrGap_mean_int j) (hnet.arrGap_mean_pos j)
        (by simpa only [GeneralizedJacksonNetwork.arrRate_def] using hrate) hint hM
    _ ≤ ENNReal.ofReal (1 + M₀ + r_max * M₀) := ENNReal.ofReal_le_ofReal (by linarith)

private lemma lintegral_servGap_zero_le {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) (l : Fin K) {r_max M₀ : ℝ}
    (hrate : net.servRate P l ≤ r_max) (hint : Integrable (fun ω ↦ (net.servGap l 1 ω : ℝ) ^ 2) P)
    (hM : ∫ ω, (net.servGap l 1 ω : ℝ) ^ 2 ∂P ≤ M₀) :
    ∫⁻ ω, ENNReal.ofReal (net.servGap l 0 ω : ℝ) ∂P ≤ ENNReal.ofReal (1 + M₀ + r_max * M₀) := by
  let F : Measure ℝ≥0 := P.map (net.servGap l 1)
  have _ : IsProbabilityMeasure F :=
    ⟨by rw [Measure.map_apply (hnet.servGap_meas l 1) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hM₀ : 0 ≤ M₀ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hM
  have h1 := Measure.lintegral_rpow_le_of_tail_le_add_equilibriumExcessLaw
    (hnet.servGap_meas l 0) zero_lt_one (fun x hx ↦ hnet.measure_servGap_zero_gt_le l hx)
  simp only [Real.rpow_one] at h1
  have hterm1 : ∫⁻ u : ℝ≥0, ENNReal.ofReal (u : ℝ) ∂F ≤ ENNReal.ofReal (1 + M₀) := by
    have hpt : ∀ u : ℝ≥0, ENNReal.ofReal (u : ℝ) ≤ 1 + ENNReal.ofReal ((u : ℝ) ^ 2) := fun u ↦ by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((u : ℝ) - 1)])
    have hmomF : ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ 2) ∂F ≤ ENNReal.ofReal M₀ := by
      rw [lintegral_map (measurable_coe_nnreal_real.pow_const 2).ennreal_ofReal
          (hnet.servGap_meas l 1),
        ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hM
    calc ∫⁻ u : ℝ≥0, ENNReal.ofReal (u : ℝ) ∂F
        ≤ ∫⁻ u : ℝ≥0, (1 + ENNReal.ofReal ((u : ℝ) ^ 2)) ∂F := lintegral_mono hpt
      _ = 1 + ∫⁻ u : ℝ≥0, ENNReal.ofReal ((u : ℝ) ^ 2) ∂F := by
          rw [lintegral_add_left measurable_const, lintegral_one, measure_univ]
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal M₀ := by rw [ENNReal.ofReal_one]; gcongr
      _ = ENNReal.ofReal (1 + M₀) := (ENNReal.ofReal_add zero_le_one hM₀).symm
  have hterm2 := lintegral_equilibriumExcessLaw_one_le (hnet.servGap_meas l 1)
    (hnet.servGap_mean_int l) (hnet.servGap_mean_pos l)
    (by simpa only [GeneralizedJacksonNetwork.servRate_def] using hrate) hint hM
  calc ∫⁻ ω, ENNReal.ofReal (net.servGap l 0 ω : ℝ) ∂P
      ≤ ENNReal.ofReal (1 + M₀) + ENNReal.ofReal (r_max * M₀) := h1.trans (add_le_add hterm1 hterm2)
    _ = ENNReal.ofReal (1 + M₀ + r_max * M₀) :=
        (ENNReal.ofReal_add (by linarith)
          (mul_nonneg ((hnet.servRate_pos l).le.trans hrate) hM₀)).symm

private lemma init_delay_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0} (hX : Measurable X) {M₁ κ_d n_real ρ x d : ℝ} {m : ℕ}
    (hM₁ : 0 ≤ M₁) (hκd : 0 < κ_d) (hn : 1 ≤ n_real) (hρ : 1 < ρ) (hx : 1 ≤ x)
    (hlint : ∫⁻ ω, ENNReal.ofReal (X ω : ℝ) ∂P ≤ ENNReal.ofReal M₁)
    (hd : κ_d * Real.sqrt n_real * (ρ ^ m * x) ≤ d) :
    P.real {ω | d < (X ω : ℝ)} ≤ ((M₁ / κ_d) / x) * (ρ⁻¹) ^ m := by
  have hρ_pos : 0 < ρ := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt n_real := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hS_pos : 0 < ρ ^ m * x := mul_pos (pow_pos hρ_pos m) (by linarith)
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hm_X : AEMeasurable (fun ω ↦ ENNReal.ofReal (X ω : ℝ)) P :=
    (measurable_coe_nnreal_real.comp hX).ennreal_ofReal.aemeasurable
  have hsub : {ω | d < (X ω : ℝ)} ⊆
      {ω | ENNReal.ofReal d ≤ ENNReal.ofReal (X ω : ℝ)} := fun _ hω ↦ ENNReal.ofReal_le_ofReal hω.le
  have hmark : ENNReal.ofReal d * P {ω | d < (X ω : ℝ)} ≤ ENNReal.ofReal M₁ :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
      ((mul_meas_ge_le_lintegral₀ hm_X _).trans hlint)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmark
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd_pos.le,
    ENNReal.toReal_ofReal hM₁, ← measureReal_def] at hreal
  have hden : κ_d * (ρ ^ m * x) ≤ d := by
    calc κ_d * (ρ ^ m * x) = κ_d * 1 * (ρ ^ m * x) := by ring
      _ ≤ κ_d * Real.sqrt n_real * (ρ ^ m * x) := by gcongr
      _ ≤ d := hd
  calc P.real {ω | d < (X ω : ℝ)} ≤ M₁ / d := (le_div_iff₀' hd_pos).mpr hreal
    _ ≤ M₁ / (κ_d * (ρ ^ m * x)) := div_le_div_of_nonneg_left hM₁ (by positivity) hden
    _ = ((M₁ / κ_d) / x) * (ρ⁻¹) ^ m := by
        rw [inv_pow]; field_simp [hκd.ne', (show x ≠ 0 by linarith), (pow_ne_zero m hρ_pos.ne')]

private lemma kolmogorov_nd_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y μ)
    (hsq : ∀ j, Integrable (fun ω ↦ Y j ω ^ 2) μ)
    (hmean : ∀ j, ∫ ω, Y j ω ∂μ = 0)
    {V_max C_N κ n_real ρ x a' : ℝ} {m N : ℕ}
    (hV_nn : 0 ≤ V_max) (hCN : 0 < C_N) (hκ : 0 < κ) (hn : 1 ≤ n_real)
    (hρ : 1 < ρ) (hx : 1 ≤ x)
    (hV : ∀ j, ∫ ω, Y j ω ^ 2 ∂μ ≤ V_max)
    (hN : (N : ℝ) ≤ C_N * n_real * (ρ ^ m * x))
    (ha' : κ * Real.sqrt n_real * (ρ ^ m * x) ≤ a') :
    μ.real {ω | ∃ i ≤ N, a' ≤ ∑ j ∈ Finset.range i, Y j ω} ≤
      ((C_N * V_max / κ ^ 2) / x) * (ρ⁻¹) ^ m := by
  let S : ℝ := ρ ^ m * x
  have hρ_pos : 0 < ρ := by linarith
  have hS_pos : 0 < S := mul_pos (pow_pos hρ_pos m) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt n_real := Real.sqrt_pos.mpr (by linarith)
  have ha'_pos : 0 < a' := lt_of_lt_of_le (by positivity) ha'
  have hsub : {ω | ∃ i ≤ N, a' ≤ ∑ j ∈ Finset.range i, Y j ω} ⊆
      {ω | ∃ i ≤ N, a' ≤ |∑ j ∈ Finset.range i, Y j ω|} :=
    fun _ ⟨i, hi, hle⟩ ↦ ⟨i, hi, hle.trans (le_abs_self _)⟩
  have hkol := (measureReal_mono hsub).trans
    (measureReal_exists_abs_partialSum_ge_le_kolmogorov hY hind hsq hmean N ha'_pos)
  have hsum_V : ∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂μ ≤ C_N * V_max * n_real * S :=
    calc ∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂μ
        ≤ ∑ _j ∈ Finset.range N, V_max := Finset.sum_le_sum fun j _ ↦ hV j
      _ = (N : ℝ) * V_max := by simp
      _ ≤ (C_N * n_real * S) * V_max := mul_le_mul_of_nonneg_right hN hV_nn
      _ = C_N * V_max * n_real * S := by ring
  have ha'_sq : κ ^ 2 * n_real * S ^ 2 ≤ a' ^ 2 := by
    dsimp [S] at ha' ⊢
    simpa only [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ n_real)] using
      pow_le_pow_left₀ (by positivity) ha' 2
  calc μ.real {ω | ∃ i ≤ N, a' ≤ ∑ j ∈ Finset.range i, Y j ω}
      ≤ (∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂μ) / a' ^ 2 := hkol
    _ ≤ (C_N * V_max * n_real * S) / (κ ^ 2 * n_real * S ^ 2) :=
        div_le_div₀ (by positivity) hsum_V (by positivity) ha'_sq
    _ = ((C_N * V_max / κ ^ 2) / x) * (ρ⁻¹) ^ m := by
        dsimp [S]; rw [inv_pow]
        field_simp [hκ.ne', (show n_real ≠ 0 by linarith), (show x ≠ 0 by linarith),
          (pow_ne_zero m hρ_pos.ne')]

private lemma kolmogorov_nd_sum {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : ι → ℕ → Ω → ℝ}
    (hY : ∀ j i, Measurable (Y j i)) (hind : ∀ j, iIndepFun (Y j) μ)
    (hsq : ∀ j i, Integrable (fun ω ↦ Y j i ω ^ 2) μ) (hmean : ∀ j i, ∫ ω, Y j i ω ∂μ = 0)
    {V_max C_N κ n_real ρ x : ℝ} {m : ℕ} {N : ι → ℕ} {a' : ι → ℝ}
    (hV_nn : 0 ≤ V_max) (hCN : 0 < C_N) (hκ : 0 < κ) (hn : 1 ≤ n_real) (hρ : 1 < ρ)
    (hx : 1 ≤ x) (hV : ∀ j i, ∫ ω, Y j i ω ^ 2 ∂μ ≤ V_max)
    (hN : ∀ j, (N j : ℝ) ≤ C_N * n_real * (ρ ^ m * x))
    (ha' : ∀ j, κ * Real.sqrt n_real * (ρ ^ m * x) ≤ a' j) :
    (∑ j : ι, μ.real {ω | ∃ i ≤ N j, a' j ≤ ∑ r ∈ Finset.range i, Y j r ω}) ≤
      (Fintype.card ι : ℝ) * (((C_N * V_max / κ ^ 2) / x) * (ρ⁻¹) ^ m) := by
  calc _ ≤ ∑ _j : ι, ((C_N * V_max / κ ^ 2) / x) * (ρ⁻¹) ^ m :=
        Finset.sum_le_sum fun j _ ↦ kolmogorov_nd_step (hY j) (hind j) (hsq j) (hmean j)
          hV_nn hCN hκ hn hρ hx (hV j) (hN j) (ha' j)
    _ = _ := by simp

private lemma route_kolmogorov_nd_sum {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Fin K → Fin K → ℕ → Ω → ℝ}
    (hY : ∀ l j i, Measurable (Y l j i)) (hind : ∀ l j, iIndepFun (Y l j) P)
    (hmean : ∀ l j i, ∫ ω, Y l j i ω ∂P = 0) (h1 : ∀ l j i ω, |Y l j i ω| ≤ 1)
    {V_max C_N κ n_real ρ x b_m : ℝ} {m : ℕ} {N : Fin K → ℕ}
    (hV1 : 1 ≤ V_max) (hCN : 0 < C_N) (hκ : 0 < κ) (hn : 1 ≤ n_real)
    (hρ : 1 < ρ) (hx : 1 ≤ x)
    (hN : ∀ l, (N l : ℝ) ≤ C_N * n_real * (ρ ^ m * x))
    (hb : κ * Real.sqrt n_real * (ρ ^ m * x) ≤ b_m) :
    (∑ l : Fin K, ∑ j : Fin K,
      P.real {ω | ∃ i ≤ N l, b_m ≤ ∑ r ∈ Finset.range i, Y l j r ω}) ≤
      (K : ℝ) ^ 2 * (((C_N * V_max / κ ^ 2) / x) * (ρ⁻¹) ^ m) := by
  rw [← Fintype.sum_prod_type']
  have h := kolmogorov_nd_sum (Y := fun p : Fin K × Fin K ↦ Y p.1 p.2)
    (fun p ↦ hY p.1 p.2) (fun p ↦ hind p.1 p.2)
    (fun p ↦ (bdd_sq_moment_bound hV1 (hY p.1 p.2) (h1 p.1 p.2)).1)
    (fun p ↦ hmean p.1 p.2) (by linarith) hCN hκ hn hρ hx
    (fun p ↦ (bdd_sq_moment_bound hV1 (hY p.1 p.2) (h1 p.1 p.2)).2)
    (fun p ↦ hN p.1) (fun _ ↦ hb)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  rwa [← sq] at h

end MomentsAndMarkov

section MainTheorems

private lemma measureReal_oscillation_nd_le {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P)
    {P₀ : Matrix (Fin K) (Fin K) ℝ} (hrouting : net.routingMatrix P = P₀)
    {c₀ r_max M₀ n_real x : ℝ} (hc₀ : 0 < c₀) (hr_max : 1 ≤ r_max) (hM₀ : 1 ≤ M₀)
    (hn : 1 ≤ n_real) (hx : 1 ≤ x)
    (hrates : ∀ j : Fin K, net.arrRate P j ≤ r_max ∧ net.servRate P j ≤ r_max)
    (hbig : 2 ≤ (P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))) * Real.sqrt n_real)
    (hsmall : (P₀.jacksonSlack ^ 3 / (6 * (4 * (K : ℝ) + 4))) / Real.sqrt n_real ≤ 1)
    (hxi_int : ∀ j, Integrable (fun ω ↦ (net.arrGap j 1 ω : ℝ) ^ 2) P)
    (hxi_M : ∀ j, ∫ ω, (net.arrGap j 1 ω : ℝ) ^ 2 ∂P ≤ M₀)
    (heta_int : ∀ l, Integrable (fun ω ↦ (net.servGap l 1 ω : ℝ) ^ 2) P)
    (heta_M : ∀ l, ∫ ω, (net.servGap l 1 ω : ℝ) ^ 2 ∂P ≤ M₀) (m : ℕ) :
    let δ : ℝ := P₀.jacksonSlack
    let ρ : ℝ := 1 + δ / 2
    let c_n : ℝ := δ * c₀ / Real.sqrt n_real
    let κ_b : ℝ := δ ^ 3 / (6 * (4 * (K : ℝ) + 4))
    let V_max : ℝ := 2 * r_max ^ 2 * M₀ + 2
    let M₁ : ℝ := 1 + M₀ + r_max * M₀
    let C_N : ℝ := r_max * (δ / c₀) + 2
    let C_kol : ℝ := C_N * V_max / (κ_b / 2) ^ 2
    let C_del : ℝ := M₁ / (κ_b / (2 * r_max))
    let C_tot : ℝ := (4 * (K : ℝ) + 2 * (K : ℝ) ^ 2) * C_kol + 2 * (K : ℝ) * C_del
    P.real {ω | (net.routingMatrix P).jacksonSlack ^ 2 / 6 *
        (1 + (net.routingMatrix P).jacksonSlack / 2) ^ m *
        ((net.routingMatrix P).jacksonSlack * (Real.sqrt n_real * x)) ≤
        net.oscillation P (((net.routingMatrix P).jacksonSlack / c_n) *
          (1 + (net.routingMatrix P).jacksonSlack / 2) ^ m *
          ((net.routingMatrix P).jacksonSlack * (Real.sqrt n_real * x))).toNNReal ω} ≤
      (C_tot / x) * (ρ⁻¹) ^ m := by
  intro δ ρ c_n κ_b V_max M₁ C_N C_kol C_del C_tot
  have hP₀ : P₀.IsSubstochasticRouting := hrouting ▸ hnet.isSubstochasticRouting
  have hδ_pos : 0 < δ := hP₀.jacksonSlack_pos
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  have hκ_b : 0 < κ_b := by dsimp [κ_b]; positivity
  have hκ : 0 < κ_b / 2 := by positivity
  have hκd : 0 < κ_b / (2 * r_max) := by positivity
  have hCN : 0 < C_N := by dsimp [C_N]; positivity
  have hV1 : 1 ≤ V_max := by dsimp [V_max]; linarith [show 0 ≤ 2 * r_max ^ 2 * M₀ by positivity]
  have hV_nn : 0 ≤ V_max := by linarith
  have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
  rw [hrouting]
  obtain ⟨ha_pos, hbm_eq, hbm_sub, hterm_bds⟩ :=
    oscillation_horizon_and_bounds_nd (K := K) hδ_pos hc₀ hn hx hbig hsmall m
  set a : ℝ := (δ ^ 2 / 6) * ρ ^ m * (δ * (Real.sqrt n_real * x))
  set T : ℝ≥0 := ((δ / c_n) * ρ ^ m * (δ * (Real.sqrt n_real * x))).toNNReal
  set b_m : ℝ := a / (4 * (K : ℝ) + 4)
  have hosc := hnet.measureReal_oscillation_ge_le T ha_pos
  have hbm_half : (κ_b / 2) * Real.sqrt n_real * (ρ ^ m * x) ≤ b_m / 2 := by
    rw [hbm_eq]; exact le_of_eq (by ring)
  have hbm_full : (κ_b / 2) * Real.sqrt n_real * (ρ ^ m * x) ≤ b_m := by
    rw [hbm_eq]; linarith [show 0 ≤ κ_b * Real.sqrt n_real * (ρ ^ m * x) by positivity]
  have harr_sq : ∀ j : Fin K,
      (∀ i, Integrable (fun ω ↦ net.arrIncPos P j i ω ^ 2) P) ∧
      (∀ i, ∫ ω, net.arrIncPos P j i ω ^ 2 ∂P ≤ V_max) := fun j ↦
    affine_inc_sq_bound (hnet.arrGap_meas j 1) (hnet.identDistrib_arrIncPos j)
      (fun _ ↦ rfl) (hnet.arrRate_pos j).le (hrates j).1 (hxi_int j) (hxi_M j)
  have hserv_sq : ∀ l : Fin K,
      (∀ i, Integrable (fun ω ↦ net.servIncPos P l i ω ^ 2) P) ∧
      (∀ i, ∫ ω, net.servIncPos P l i ω ^ 2 ∂P ≤ V_max) := fun l ↦
    affine_inc_sq_bound (hnet.servGap_meas l 1) (hnet.identDistrib_servIncPos l)
      (fun _ ↦ rfl) (hnet.servRate_pos l).le (hrates l).2 (heta_int l) (heta_M l)
  have harr_neg_sq : ∀ j i ω, net.arrIncNeg P j i ω ^ 2 = net.arrIncPos P j i ω ^ 2 :=
    fun j i ω ↦ by rw [net.arrIncNeg_eq_neg, neg_sq]
  have hserv_neg_sq : ∀ l i ω, net.servIncNeg P l i ω ^ 2 = net.servIncPos P l i ω ^ 2 :=
    fun l i ω ↦ by rw [net.servIncNeg_eq_neg, neg_sq]
  set G_m : ℝ := (C_kol / x) * (ρ⁻¹) ^ m
  set D_m : ℝ := (C_del / x) * (ρ⁻¹) ^ m
  have hT1 : (∑ j : Fin K, P.real {ω | ∃ i ≤ ⌈net.arrRate P j * (T : ℝ) + b_m⌉₊,
      b_m - 1 ≤ ∑ r ∈ Finset.range i, net.arrIncNeg P j r ω}) ≤ (K : ℝ) * G_m := by
    simpa only [Fintype.card_fin] using kolmogorov_nd_sum hnet.measurable_arrIncNeg
      hnet.iIndepFun_arrIncNeg (fun j i ↦ by simpa only [harr_neg_sq] using (harr_sq j).1 i)
      hnet.integral_arrIncNeg hV_nn hCN hκ hn hρ_gt1 hx
      (fun j i ↦ by simpa only [harr_neg_sq] using (harr_sq j).2 i)
      (fun j ↦ (hterm_bds (hnet.arrRate_pos j) (hrates j).1).1) (fun _ ↦ hbm_sub)
  have hT2 : (∑ j : Fin K, P.real {ω | b_m / (2 * net.arrRate P j) <
      (net.arrGap j 0 ω : ℝ)}) ≤ (K : ℝ) * D_m :=
    (Finset.sum_le_sum fun j _ ↦ init_delay_markov (hnet.arrGap_meas j 0) hM₁_nn hκd hn hρ_gt1 hx
      (lintegral_arrGap_zero_le hnet j (hrates j).1 (hxi_int j) (hxi_M j))
      (hterm_bds (hnet.arrRate_pos j) (hrates j).1).2.2.2).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hT3 : (∑ j : Fin K, P.real {ω | ∃ i ≤ ⌊net.arrRate P j * (T : ℝ)⌋₊,
      b_m / 2 ≤ ∑ r ∈ Finset.range i, net.arrIncPos P j r ω}) ≤ (K : ℝ) * G_m := by
    simpa only [Fintype.card_fin] using kolmogorov_nd_sum hnet.measurable_arrIncPos
      hnet.iIndepFun_arrIncPos (fun j ↦ (harr_sq j).1) hnet.integral_arrIncPos hV_nn hCN hκ hn
      hρ_gt1 hx (fun j ↦ (harr_sq j).2) (fun j ↦ (hterm_bds (hnet.arrRate_pos j) (hrates j).1).2.1)
      (fun _ ↦ hbm_half)
  have hT4 : (∑ l : Fin K, P.real {ω | ∃ i ≤ ⌈net.servRate P l * (T : ℝ) + b_m⌉₊,
      b_m - 1 ≤ ∑ r ∈ Finset.range i, net.servIncNeg P l r ω}) ≤ (K : ℝ) * G_m := by
    simpa only [Fintype.card_fin] using kolmogorov_nd_sum hnet.measurable_servIncNeg
      hnet.iIndepFun_servIncNeg (fun l i ↦ by simpa only [hserv_neg_sq] using (hserv_sq l).1 i)
      hnet.integral_servIncNeg hV_nn hCN hκ hn hρ_gt1 hx
      (fun l i ↦ by simpa only [hserv_neg_sq] using (hserv_sq l).2 i)
      (fun l ↦ (hterm_bds (hnet.servRate_pos l) (hrates l).2).1) (fun _ ↦ hbm_sub)
  have hT5 : (∑ l : Fin K, P.real {ω | b_m / (2 * net.servRate P l) <
      (net.servGap l 0 ω : ℝ)}) ≤ (K : ℝ) * D_m :=
    (Finset.sum_le_sum fun l _ ↦ init_delay_markov (hnet.servGap_meas l 0) hM₁_nn hκd hn hρ_gt1 hx
      (lintegral_servGap_zero_le hnet l (hrates l).2 (heta_int l) (heta_M l))
      (hterm_bds (hnet.servRate_pos l) (hrates l).2).2.2.2).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  have hT6 : (∑ l : Fin K, P.real {ω | ∃ i ≤ ⌊net.servRate P l * (T : ℝ)⌋₊,
      b_m / 2 ≤ ∑ r ∈ Finset.range i, net.servIncPos P l r ω}) ≤ (K : ℝ) * G_m := by
    simpa only [Fintype.card_fin] using kolmogorov_nd_sum hnet.measurable_servIncPos
      hnet.iIndepFun_servIncPos (fun l ↦ (hserv_sq l).1) hnet.integral_servIncPos hV_nn hCN hκ hn
      hρ_gt1 hx (fun l ↦ (hserv_sq l).2)
      (fun l ↦ (hterm_bds (hnet.servRate_pos l) (hrates l).2).2.1) (fun _ ↦ hbm_half)
  have hT7 : (∑ l : Fin K, ∑ j : Fin K,
      P.real {ω | ∃ i ≤ ⌊net.servRate P l * (T : ℝ) + b_m⌋₊,
        b_m ≤ ∑ r ∈ Finset.range i, net.routeIncPos P l j r ω}) ≤ (K : ℝ) ^ 2 * G_m :=
    route_kolmogorov_nd_sum hnet.measurable_routeIncPos hnet.iIndepFun_routeIncPos
      hnet.integral_routeIncPos hnet.abs_routeIncPos_le_one hV1 hCN hκ hn hρ_gt1 hx
      (fun l ↦ (hterm_bds (hnet.servRate_pos l) (hrates l).2).2.2.1) hbm_full
  have hT8 : (∑ l : Fin K, ∑ j : Fin K,
      P.real {ω | ∃ i ≤ ⌊net.servRate P l * (T : ℝ) + b_m⌋₊,
        b_m ≤ ∑ r ∈ Finset.range i, net.routeIncNeg P l j r ω}) ≤ (K : ℝ) ^ 2 * G_m :=
    route_kolmogorov_nd_sum hnet.measurable_routeIncNeg hnet.iIndepFun_routeIncNeg
      hnet.integral_routeIncNeg hnet.abs_routeIncNeg_le_one hV1 hCN hκ hn hρ_gt1 hx
      (fun l ↦ (hterm_bds (hnet.servRate_pos l) (hrates l).2).2.2.1) hbm_full
  have hcomb : (K : ℝ) * G_m + (K : ℝ) * D_m + (K : ℝ) * G_m + (K : ℝ) * G_m +
      (K : ℝ) * D_m + (K : ℝ) * G_m + (K : ℝ) ^ 2 * G_m + (K : ℝ) ^ 2 * G_m =
      (C_tot / x) * (ρ⁻¹) ^ m := by
    dsimp [C_tot, G_m, D_m]; ring
  dsimp only at hosc; linarith

/-- Normal-deviation tightness: for a sequence of stationary subcritical generalised Jackson
networks in normal-deviation critical loading $\sqrt{n}(\lambda_n - (I - P_0^\top)\mu_n) \to r < 0$
with uniformly bounded second moments of generic interarrival and service times,
$$\lim_{x \to \infty} \limsup_{n \to \infty}
  \mathbf{P}_n\!\left(\frac{Q_{n,k}(0)}{\sqrt{n}} \ge x\right) = 0$$
for every station $k \in \mathcal{K}$. -/
theorem theorem_tight_part2 {K : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {net : ∀ n, GeneralizedJacksonNetwork K (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hnet : ∀ n, IsStationarySubcriticalGJN (net n) (P n))
    {P₀ : Matrix (Fin K) (Fin K) ℝ}
    (hrouting : ∀ n, (net n).routingMatrix (P n) = P₀)
    {lam mu r : Fin K → ℝ}
    (hlam_pos : ∀ k, 0 < lam k) (hmu_pos : ∀ k, 0 < mu k)
    (hlam_lim : Tendsto (fun n ↦ (net n).arrRate (P n)) atTop (𝓝 lam))
    (hmu_lim : Tendsto (fun n ↦ (net n).servRate (P n)) atTop (𝓝 mu))
    (hr_neg : ∀ k, r k < 0)
    (hr_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt (n : ℝ) • ((net n).arrRate (P n) - (1 - P₀ᵀ) *ᵥ (net n).servRate (P n)))
      atTop (𝓝 r))
    (hxi_int : ∀ n k, Integrable (fun ω ↦ ((net n).arrGap k 1 ω : ℝ) ^ 2) (P n))
    (hxi_sup : ∀ k, ∃ M : ℝ, ∀ n, ∫ ω, ((net n).arrGap k 1 ω : ℝ) ^ 2 ∂(P n) ≤ M)
    (heta_int : ∀ n k, Integrable (fun ω ↦ ((net n).servGap k 1 ω : ℝ) ^ 2) (P n))
    (heta_sup : ∀ k, ∃ M : ℝ, ∀ n, ∫ ω, ((net n).servGap k 1 ω : ℝ) ^ 2 ∂(P n) ≤ M)
    (k : Fin K) :
    Tendsto (fun x : ℝ ↦
      limsup (fun n : ℕ ↦
        (P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / Real.sqrt (n : ℝ)}) atTop)
      atTop (𝓝 0) := by
  classical
  have _ : NeZero K := ⟨(Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2).ne'⟩
  have hP₀ : P₀.IsSubstochasticRouting := hrouting 0 ▸ (hnet 0).isSubstochasticRouting
  set δ : ℝ := P₀.jacksonSlack
  set ρ : ℝ := 1 + δ / 2
  have hδ_pos : 0 < δ := hP₀.jacksonSlack_pos
  have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ_inv_nn : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (by linarith)
  have hρ_inv_lt1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ_gt1
  obtain ⟨c₀, hc₀, r_max, hr_max1, hev⟩ :=
    exists_nd_network_params hP₀ hrouting hlam_pos hmu_pos hlam_lim hmu_lim hr_neg hr_lim
  choose M_xi hM_xi using hxi_sup
  choose M_eta hM_eta using heta_sup
  let M₀ : ℝ := max 1 (max (Finset.univ.sup' Finset.univ_nonempty M_xi)
    (Finset.univ.sup' Finset.univ_nonempty M_eta))
  have hM₀1 : 1 ≤ M₀ := le_max_left _ _
  have hxi_M₀ : ∀ n j, ∫ ω, ((net n).arrGap j 1 ω : ℝ) ^ 2 ∂(P n) ≤ M₀ := fun n j ↦
    (hM_xi j n).trans (((Finset.le_sup' M_xi (Finset.mem_univ j)).trans (le_max_left _ _)).trans
      (le_max_right _ _))
  have heta_M₀ : ∀ n l, ∫ ω, ((net n).servGap l 1 ω : ℝ) ^ 2 ∂(P n) ≤ M₀ := fun n l ↦
    (hM_eta l n).trans (((Finset.le_sup' M_eta (Finset.mem_univ l)).trans (le_max_right _ _)).trans
      (le_max_right _ _))
  set κ_b : ℝ := δ ^ 3 / (6 * (4 * (K : ℝ) + 4))
  set C_coeff : ℝ :=
    (4 * (K : ℝ) + 2 * (K : ℝ) ^ 2) *
      ((r_max * (δ / c₀) + 2) * (2 * r_max ^ 2 * M₀ + 2) / (κ_b / 2) ^ 2) +
      2 * (K : ℝ) * ((1 + M₀ + r_max * M₀) / (κ_b / (2 * r_max)))
  set C_tot : ℝ := C_coeff * (1 - ρ⁻¹)⁻¹
  have hbound : ∀ x : ℝ, 1 ≤ x → ∀ᶠ n in atTop,
      (P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / Real.sqrt (n : ℝ)} ≤ C_tot / x := by
    intro x hx1
    filter_upwards [hev] with n ⟨hn, hrates, hdrift, hbig, hsmall⟩
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hset_eq : {ω | x ≤ ((net n).Q k 0 ω : ℝ) / Real.sqrt (n : ℝ)} =
        {ω | Real.sqrt (n : ℝ) * x ≤ ((net n).Q k 0 ω : ℝ)} := by
      ext ω; simp only [Set.mem_ofPred_eq, le_div_iff₀ hsqrt_pos]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hset_eq]
    let B : ℕ → ℝ := fun m ↦ (C_coeff / x) * (ρ⁻¹) ^ m
    have hB_sum : Summable B := (summable_geometric_of_lt_one hρ_inv_nn hρ_inv_lt1).mul_left _
    have hstep := measureReal_oscillation_nd_le (hnet n) (hrouting n) hc₀ hr_max1 hM₀1 hn hx1
      hrates hbig hsmall (hxi_int n) (hxi_M₀ n) (heta_int n) (heta_M₀ n)
    have htel := (hnet n).measureReal_Q_ge_le_tsum_oscillation k
      (by positivity : 0 < δ * c₀ / Real.sqrt (n : ℝ)) hdrift
      (by positivity : 0 < Real.sqrt (n : ℝ) * x) hB_sum hstep
    refine htel.trans_eq ?_
    dsimp [B, C_tot]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_inv_nn hρ_inv_lt1]
    ring
  let f : ℝ → ℝ := fun x ↦
    limsup (fun n : ℕ ↦ (P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / Real.sqrt (n : ℝ)}) atTop
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    let u : ℕ → ℝ := fun n ↦ (P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / Real.sqrt (n : ℝ)}
    have hbdd : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1, fun _ ↦ measureReal_le_one⟩
    exact le_limsup_of_le hbdd fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists; exact measureReal_nonneg.trans hn
  have hf_le : ∀ x : ℝ, 1 ≤ x → f x ≤ C_tot / x := fun x hx1 ↦ by
    let u : ℕ → ℝ := fun n ↦ (P n).real {ω | x ≤ ((net n).Q k 0 ω : ℝ) / Real.sqrt (n : ℝ)}
    have hcob : IsCoboundedUnder (· ≤ ·) atTop u :=
      (isBoundedUnder_of ⟨0, fun _ ↦ measureReal_nonneg⟩).isCoboundedUnder_le
    exact limsup_le_of_le hcob (hbound x hx1)
  have hlim_rhs : Tendsto (fun x : ℝ ↦ C_tot / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact squeeze_zero' (Eventually.of_forall hf_nn) (eventually_ge_atTop 1 |>.mono hf_le) hlim_rhs

end MainTheorems

end Papers.arxiv_2511_00873
