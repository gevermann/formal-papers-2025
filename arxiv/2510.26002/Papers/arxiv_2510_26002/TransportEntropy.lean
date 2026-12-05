module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import Papers.arxiv_2510_26002.LorentzTailBound
public import Papers.arxiv_2510_26002.WeightedVariation

/-!
# Weighted CKP Bounds via $L^{2\beta^* - 2}$ and Transport–Entropy Inequalities

Weighted CKP inequality (Theorem 2.2) in terms of $\|w\|_{2\beta^* - 2}$ and
$\sqrt{T_\alpha(\nu \Vert \mu)}$, metric moments `eMetricMoment` and `metricMoment` (`(3.1)`), the
Bolley–Villani / Villani Proposition 7.10 Wasserstein bound (`(3.5)`) on
`TauCeti.wassersteinEDist`, Corollary 3.1, and the repaired Corollary 3.2.

## Main declarations

* `Papers.arxiv_2510_26002.efVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv`,
  `Papers.arxiv_2510_26002.fVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv`: Theorem 2.2
  (`(2.4)`) in extended and real-valued forms across $\alpha \ge 2$ and $1 < \alpha < 2$.
* `Papers.arxiv_2510_26002.eMetricMoment`, `Papers.arxiv_2510_26002.metricMoment`:
  $p$-th metric moment $M_p = (\int \rho(x, x_0)^p\,d\mu)^{1/p}$ (`(3.1)`), basepoint invariance,
  and equivalence with `TauCeti.HasFiniteMoment`.
* `Papers.arxiv_2510_26002.wassersteinEDist_rpow_le_efVariationDist`,
  `Papers.arxiv_2510_26002.wassersteinDist_rpow_le_fVariationDist`: Bolley–Villani inequality
  $W_p^p(\mu, \nu) \le 2^{p-1} \|\rho(\cdot, x_0)^p (\nu - \mu)\|_{\mathrm{TV}}$ (`(3.5)`).
* `Papers.arxiv_2510_26002.wassersteinEDist_le_tsallisDiv_of_le_two`,
  `Papers.arxiv_2510_26002.wassersteinEDist_le_tsallisDiv_of_two_le`: Corollary 3.1 (in both
  `ℝ≥0∞` and `ℝ` forms).
* `Papers.arxiv_2510_26002.transportCkpLpConst`,
  `Papers.arxiv_2510_26002.wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv`,
  `Papers.arxiv_2510_26002.toReal_wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv`:
  repaired Corollary 3.2 with sharp constant $2$ for $\alpha \ge 2$ and
  $(2^{p+1}\beta^\beta)^{1/p}$ for $1 < \alpha < 2$ (plus the $(16\beta^\beta)^{1/p}$ bound
  when $p \le 3$).

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Section 2 Theorem 2.2 (equation `(2.4)`, lines `244`–`250`), Section 3 (equation `(3.1)`,
  equation `(3.5)`, Corollary 3.1, Corollary 3.2, lines `337`–`446`), and Section 11 (Proof of
  Theorem 2.2, lines `1627`–`1628`).

## Formalization Notes

* In Section 3 Corollary 3.2 of `arXiv:2510.26002v1`, combining `(3.5)` ($W_p^p \le 2^{p-1}
  \|\rho(\cdot, x_0)^p (\nu - \mu)\|_{\mathrm{TV}}$) with Theorem 2.2 gives leading constant
  $(2^{p-1} C_\beta^{\mathrm{Thm\,2.2}})^{1/p}$, which evaluates to $2$ for $\alpha \ge 2$ and
  $(2^{p+1} \beta^\beta)^{1/p}$ for $1 < \alpha < 2$. The printed Corollary 3.2 states
  $C_\beta^{1/p}$ with $C_\beta = 2$ for $\alpha \ge 2$ (omitting the $2^{p-1}$ factor from
  `(3.5)`) and $C_\beta = 16 \beta^\beta$ for $\alpha < 2$ (which holds only for $p \le 3$). Both
  regimes are formally refuted on concrete distributions in `TransportEntropyWitness.lean`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

private lemma toReal_le_mul_toReal_mul_te {e b d : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (hb : b ≠ ∞)
    (hd : d ≠ ∞) (hle : e ≤ ENNReal.ofReal c * b * d) :
    e.toReal ≤ c * b.toReal * d.toReal := by
  have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) hb) hd
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono hfin hle

/-! ### Theorem 2.2: $L^{2\beta^* - 2}$ weighted CKP inequality -/

section Theorem22

variable {E : Type*} [MeasurableSpace E]

private lemma ckpLpConst_pos {α : ℝ} (hα : 1 < α) : 0 < ckpLpConst α := by
  rw [ckpLpConst_def]; split_ifs
  · exact zero_lt_two
  · exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (renyiConj_pos hα) _)

private lemma ckpLpConst_nonneg {α : ℝ} (hα : 1 < α) : 0 ≤ ckpLpConst α :=
  (ckpLpConst_pos hα).le

private lemma two_mul_renyiConjStar_sub_two_pos {α : ℝ} (hα : 1 < α) :
    0 < 2 * renyiConjStar α - 2 := by
  linarith [two_le_renyiConjStar hα]

private lemma integrable_of_abs_le_const_te {μ : Measure E} [IsFiniteMeasure μ] {u : E → ℝ}
    (hu : Measurable u) {M : ℝ} (hM : ∀ x, |u x| ≤ M) : Integrable u μ :=
  Integrable.of_bound hu.aestronglyMeasurable M
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)

/-- Extended-nonnegative weighted total variation bound via the $L^{2\beta^* - 2}(\mu)$ norm:
for $\alpha > 1$, probability measures $\nu \ll \mu$, and any nonnegative measurable weight $w$,
`efVariationDist w ν μ ≤ ckpLpConst α * ‖w‖_{L^{2β* - 2}(μ)} * √(T_α(ν ‖ μ))`. -/
theorem efVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv {α : ℝ} (hα : 1 < α)
    {w : E → ℝ} {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνμ : ν ≪ μ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) :
    efVariationDist w ν μ ≤
      ENNReal.ofReal (ckpLpConst α) *
        eLpNorm w (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ *
        tsallisDiv α ν μ ^ (1 / 2 : ℝ) := by
  set p := ENNReal.ofReal (2 * renyiConjStar α - 2)
  have hp_pos : 0 < 2 * renyiConjStar α - 2 := two_mul_renyiConjStar_sub_two_pos hα
  have hp_ne0 : p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hc_pos : ENNReal.ofReal (ckpLpConst α) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (ckpLpConst_pos hα)).ne'
  by_cases hT0 : tsallisDiv α ν μ = 0
  · have hν_eq : ν = μ := (tsallisDiv_eq_zero_iff hα).mp hT0
    subst hν_eq
    rw [efVariationDist_self]
    exact zero_le
  by_cases hT_top : tsallisDiv α ν μ = ∞
  · by_cases hw_zero : eLpNorm w p μ = 0
    · have hae : w =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hp_ne0).mp hw_zero
      rw [efVariationDist_of_ac hνμ hw hw0]
      have hae_int : (fun x ↦ ENNReal.ofReal (w x * |(ν.rnDeriv μ x).toReal - 1|)) =ᵐ[μ] 0 :=
        hae.mono fun x hx ↦ by simp only [Pi.zero_apply] at hx ⊢; simp [hx]
      rw [lintegral_congr_ae hae_int, Pi.zero_def, lintegral_zero]
      exact zero_le
    · rw [hT_top, ENNReal.top_rpow_of_pos (by norm_num),
        ENNReal.mul_top (mul_ne_zero hc_pos hw_zero)]
      exact le_top
  by_cases hw_top : eLpNorm w p μ = ∞
  · have hsqrt_ne0 : tsallisDiv α ν μ ^ (1 / 2 : ℝ) ≠ 0 := by
      intro h0
      rw [ENNReal.rpow_eq_zero_iff] at h0
      rcases h0 with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact hT0 h0
      · norm_num at hneg
    rw [hw_top, ENNReal.mul_top hc_pos, ENNReal.top_mul hsqrt_ne0]
    exact le_top
  have hw_lp : MemLp w p μ := lt_top_iff_ne_top.mpr hw_top
  refine efVariationDist_le_of_forall_abs_integral_sub_le hw hw0 fun u hu_meas hu_le ⟨M, hM⟩ ↦ ?_
  have hu_lp : MemLp u p μ := MemLp.of_bound hu_meas.aestronglyMeasurable M
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
  have hu_le_w : (eLpNorm u p μ).toReal ≤ (eLpNorm w p μ).toReal :=
    ENNReal.toReal_mono hw_top
      (eLpNorm_mono_real hu_meas.aestronglyMeasurable fun x ↦ by
        rw [Real.norm_eq_abs]; exact hu_le x)
  have hreal := (abs_integral_sub_le_ckpLpConst_mul_sqrt_tsallisDiv hα hu_lp hT_top).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu_le_w (ckpLpConst_nonneg hα)) (Real.sqrt_nonneg _))
  refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (ckpLpConst_nonneg hα) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul (ckpLpConst_nonneg hα), ENNReal.ofReal_toReal hw_top, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal hT_top]

/-- Real-valued weighted total variation bound via the $L^{2\beta^* - 2}(\mu)$ norm:
for $\alpha > 1$, probability measures $\nu$ and $\mu$ with $T_\alpha(\nu \Vert \mu) \ne \infty$,
and a nonnegative measurable weight $w \in L^{2\beta^* - 2}(\mu)$,
`fVariationDist w ν μ ≤ ckpLpConst α * ‖w‖_{L^{2β* - 2}(μ)} * √(T_α(ν ‖ μ))`. -/
theorem fVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv {α : ℝ} (hα : 1 < α)
    {w : E → ℝ} {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw_lp : MemLp w (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ)
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    fVariationDist w ν μ ≤
      ckpLpConst α * (eLpNorm w (ENNReal.ofReal (2 * renyiConjStar α - 2)) μ).toReal *
        Real.sqrt (tsallisDiv α ν μ).toReal := by
  have hsqrt_fin : tsallisDiv α ν μ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have h := toReal_le_mul_toReal_mul_te (ckpLpConst_nonneg hα) hw_lp.eLpNorm_ne_top hsqrt_fin
    (efVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv hα (ac_of_tsallisDiv_ne_top hα hfin)
      hw hw0)
  rwa [← fVariationDist_def, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at h

/-- Weighted total variation bound in terms of $\|w\|_{L^2(\mu)}$ when $\alpha \ge 2$:
`fVariationDist w ν μ ≤ 2 * ‖w‖_{L²(μ)} * √(T_α(ν ‖ μ))`. -/
theorem fVariationDist_le_two_mul_sqrt_tsallisDiv_of_two_le {α : ℝ} (hα : 2 ≤ α)
    {w : E → ℝ} {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw_lp : MemLp w 2 μ)
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    fVariationDist w ν μ ≤
      2 * (eLpNorm w 2 μ).toReal * Real.sqrt (tsallisDiv α ν μ).toReal := by
  have hp_eq : ENNReal.ofReal (2 * renyiConjStar α - 2) = 2 := by
    rw [renyiConjStar_of_two_le hα, show (2 * (2 : ℝ) - 2) = 2 by norm_num, ENNReal.ofReal_ofNat 2]
  have h := fVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv (by linarith) hw hw0
    (hp_eq ▸ hw_lp) hfin
  rwa [ckpLpConst_of_two_le hα, hp_eq] at h

/-- Weighted total variation bound in terms of $\|w\|_{L^{2\beta - 2}(\mu)}$ when $1 < \alpha < 2$:
`fVariationDist w ν μ ≤ 4 * β^β * ‖w‖_{L^{2β - 2}(μ)} * √(T_α(ν ‖ μ))`. -/
theorem fVariationDist_le_four_mul_rpow_sqrt_tsallisDiv_of_lt_two {α : ℝ} (hα : 1 < α)
    (hα2 : α < 2) {w : E → ℝ} {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw_lp : MemLp w (ENNReal.ofReal (2 * renyiConj α - 2)) μ)
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    fVariationDist w ν μ ≤
      4 * renyiConj α ^ renyiConj α *
        (eLpNorm w (ENNReal.ofReal (2 * renyiConj α - 2)) μ).toReal *
        Real.sqrt (tsallisDiv α ν μ).toReal := by
  have h := fVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv hα hw hw0
    (renyiConjStar_of_le_two hα hα2.le ▸ hw_lp) hfin
  rwa [ckpLpConst_of_lt_two hα2, renyiConjStar_of_le_two hα hα2.le] at h

end Theorem22

/-! ### Metric moments and Bolley–Villani bound -/

section MetricMoments

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- Extended-nonnegative $p$-th metric moment $M_p = (\int \rho(x, x_0)^p\,d\mu)^{1/p}$. -/
noncomputable def eMetricMoment (p : ℝ) (μ : Measure E) (x₀ : E) : ℝ≥0∞ :=
  eLpNorm (fun x ↦ dist x x₀) (ENNReal.ofReal p) μ

/-- Real-valued $p$-th metric moment $M_p = (\int \rho(x, x_0)^p\,d\mu)^{1/p}$. -/
noncomputable def metricMoment (p : ℝ) (μ : Measure E) (x₀ : E) : ℝ :=
  (eMetricMoment p μ x₀).toReal

/-- Definitional unfolding of `eMetricMoment`. -/
theorem eMetricMoment_def (p : ℝ) (μ : Measure E) (x₀ : E) :
    eMetricMoment p μ x₀ = eLpNorm (fun x ↦ dist x x₀) (ENNReal.ofReal p) μ := by rfl

/-- Definitional unfolding of `metricMoment`. -/
theorem metricMoment_def (p : ℝ) (μ : Measure E) (x₀ : E) :
    metricMoment p μ x₀ = (eMetricMoment p μ x₀).toReal := by rfl

/-- Nonnegativity of `metricMoment`. -/
theorem metricMoment_nonneg (p : ℝ) (μ : Measure E) (x₀ : E) : 0 ≤ metricMoment p μ x₀ :=
  ENNReal.toReal_nonneg

end MetricMoments

section MetricMomentsAndBolleyVillani

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Lebesgue-integral formula for `eMetricMoment p μ x₀` when $0 < p$. -/
theorem eMetricMoment_eq_lintegral_rpow {p : ℝ} (hp : 0 < p) (μ : Measure E) (x₀ : E) :
    eMetricMoment p μ x₀ = (∫⁻ x, edist x x₀ ^ p ∂μ) ^ (1 / p) := by
  have hm : AEStronglyMeasurable (fun x : E ↦ dist x x₀) μ :=
    (continuous_id.dist continuous_const).measurable.aestronglyMeasurable
  rw [eMetricMoment_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le]
  congr 1
  exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg, ← edist_dist]

/-- Raising `eMetricMoment p μ x₀` to the $p$-th power recovers
$\int^- \mathrm{edist}(x, x_0)^p\,d\mu$. -/
theorem eMetricMoment_rpow_eq_lintegral {p : ℝ} (hp : 0 < p) (μ : Measure E) (x₀ : E) :
    eMetricMoment p μ x₀ ^ p = ∫⁻ x, edist x x₀ ^ p ∂μ := by
  rw [eMetricMoment_eq_lintegral_rpow hp, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
    ENNReal.rpow_one]

/-- Real Bochner formula $M_p = (\int \rho(x, x_0)^p\,d\mu)^{1/p}$ when $0 < p$ and
`eMetricMoment p μ x₀ ≠ ∞`. -/
theorem metricMoment_eq_integral_rpow {p : ℝ} (hp : 0 < p) {μ : Measure E} (x₀ : E)
    (hfin : eMetricMoment p μ x₀ ≠ ∞) :
    metricMoment p μ x₀ = (∫ x, dist x x₀ ^ p ∂μ) ^ (1 / p) := by
  have hmem : MemLp (fun x ↦ dist x x₀) (ENNReal.ofReal p) μ := lt_top_iff_ne_top.mpr hfin
  have hint : Integrable (fun x ↦ dist x x₀ ^ p) μ := by
    simpa [Real.norm_of_nonneg (dist_nonneg (x := _))] using
      hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top |>.congr
        (.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_of_nonneg dist_nonneg, ENNReal.toReal_ofReal hp.le])
  rw [metricMoment_def, eMetricMoment_eq_lintegral_rpow hp]
  have hlint : ∫⁻ x, edist x x₀ ^ p ∂μ = ENNReal.ofReal (∫ x, dist x x₀ ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg p)]
    exact lintegral_congr fun x ↦ by
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg p)
    (by positivity), ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg dist_nonneg p) _)]

/-- Power-weight identity $\| \rho(\cdot, x_0)^p \|_{L^q(\mu)} = M_{q p}^p$ for $0 < p, q$. -/
theorem eLpNorm_dist_rpow_eq_eMetricMoment_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (μ : Measure E) (x₀ : E) :
    eLpNorm (fun x ↦ dist x x₀ ^ p) (ENNReal.ofReal q) μ = eMetricMoment (q * p) μ x₀ ^ p := by
  have hm : AEStronglyMeasurable (fun x : E ↦ dist x x₀ ^ p) μ :=
    ((continuous_id.dist continuous_const).measurable.pow_const p).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hq.le,
    eMetricMoment_eq_lintegral_rpow (mul_pos hq hp), ← ENNReal.rpow_mul,
    show 1 / (q * p) * p = 1 / q by field_simp [hp.ne', hq.ne']]
  congr 1
  exact lintegral_congr fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg dist_nonneg p),
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp.le, ← edist_dist, ← ENNReal.rpow_mul,
      mul_comm p q]

/-- Equivalence between `MemLp (fun x ↦ dist x x₀ ^ p) (ENNReal.ofReal q) μ` and finiteness of
`eMetricMoment (q * p) μ x₀`. -/
theorem memLp_dist_rpow_iff_eMetricMoment_ne_top {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (μ : Measure E) (x₀ : E) :
    MemLp (fun x ↦ dist x x₀ ^ p) (ENNReal.ofReal q) μ ↔ eMetricMoment (q * p) μ x₀ ≠ ∞ := by
  rw [memLp_iff, lt_top_iff_ne_top, eLpNorm_dist_rpow_eq_eMetricMoment_rpow hp hq]
  constructor
  · intro hne htop
    rw [htop, ENNReal.top_rpow_of_pos hp] at hne
    exact hne rfl
  · intro hfin
    exact ENNReal.rpow_ne_top_of_nonneg hp.le hfin

/-- Real-valued power-weight identity `‖dist · x₀ ^ p‖_{L^q(μ)} = M_{qp}^p` when finite. -/
theorem toReal_eLpNorm_dist_rpow_eq_metricMoment_rpow {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (μ : Measure E) (x₀ : E) :
    (eLpNorm (fun x ↦ dist x x₀ ^ p) (ENNReal.ofReal q) μ).toReal =
      metricMoment (q * p) μ x₀ ^ p := by
  rw [eLpNorm_dist_rpow_eq_eMetricMoment_rpow hp hq, metricMoment_def, ENNReal.toReal_rpow]

/-- Equivalence between `eMetricMoment p μ x₀ ≠ ∞` and
`TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ` for $0 < p$ and any finite measure $\mu$. -/
theorem eMetricMoment_ne_top_iff_hasFiniteMoment {p : ℝ} (hp : 0 < p) {μ : Measure E}
    [IsFiniteMeasure μ] (x₀ : E) :
    eMetricMoment p μ x₀ ≠ ∞ ↔ TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ := by
  have h1 : eMetricMoment p μ x₀ ≠ ∞ ↔ ∫⁻ x, edist x x₀ ^ p ∂μ ≠ ∞ := by
    rw [← eMetricMoment_rpow_eq_lintegral hp]
    exact ⟨fun h htop ↦ h (by
      by_cases he : eMetricMoment p μ x₀ = ∞
      · exact he
      · exfalso; exact ENNReal.rpow_ne_top_of_nonneg hp.le he htop),
      fun h htop ↦ h (by rw [htop, ENNReal.top_rpow_of_pos hp])⟩
  rw [h1, TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top x₀ μ, ENNReal.toReal_ofReal hp.le]
  simp_rw [edist_comm x₀]

/-- Basepoint independence of finite metric moments: for $0 < p$ and a finite measure $\mu$,
$M_p(\mu, x_0) < \infty$ holds for $x_0$ iff it holds for $x_1$. -/
theorem eMetricMoment_ne_top_iff_of_basepoint {p : ℝ} (hp : 0 < p) {μ : Measure E}
    [IsFiniteMeasure μ] (x₀ x₁ : E) :
    eMetricMoment p μ x₀ ≠ ∞ ↔ eMetricMoment p μ x₁ ≠ ∞ := by
  rw [eMetricMoment_ne_top_iff_hasFiniteMoment hp x₀,
    eMetricMoment_ne_top_iff_hasFiniteMoment hp x₁]

/-- Extended-nonnegative Bolley–Villani Wasserstein bound: for $1 \le p$, jointly measurable
`edist`, probability measures $\mu, \nu$, and any $x_0 \in E$,
`W_p(μ, ν)^p ≤ 2^{p - 1} * efVariationDist (fun x ↦ dist x x₀ ^ p) ν μ`. -/
theorem wassersteinEDist_rpow_le_efVariationDist {p : ℝ} (hp : 1 ≤ p)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x₀ : E) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤
      ENNReal.ofReal (2 ^ (p - 1)) * efVariationDist (fun x ↦ dist x x₀ ^ p) ν μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hw_meas : Measurable (fun x : E ↦ dist x x₀ ^ p) :=
    (continuous_id.dist continuous_const).measurable.pow_const p
  have hw_nn : ∀ x : E, 0 ≤ dist x x₀ ^ p := fun _ ↦ Real.rpow_nonneg dist_nonneg p
  have hgen := generalWassersteinEDist_rpow_max_one_le_lintegral_totalVariation hp0
    (by simp : μ univ = ν univ) x₀ measurable_edist_left
  rw [generalWassersteinEDist_eq_wassersteinEDist_of_one_le hd hp μ ν, max_eq_left hp] at hgen
  refine hgen.trans_eq ?_
  rw [efVariationDist_comm, efVariationDist_eq_lintegral hw_meas hw_nn,
    ← SignedMeasure.totalVariation_neg, neg_sub]
  congr 1
  exact lintegral_congr fun x ↦ by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le]

/-- Real-valued Bolley–Villani Wasserstein bound: when the weighted total variation distance
`efVariationDist (fun x ↦ dist x x₀ ^ p) ν μ` is finite,
`(W_p(μ, ν)).toReal ^ p ≤ 2^{p - 1} * fVariationDist (fun x ↦ dist x x₀ ^ p) ν μ`. -/
theorem wassersteinDist_rpow_le_fVariationDist {p : ℝ} (hp : 1 ≤ p)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x₀ : E)
    (hfin : efVariationDist (fun x ↦ dist x x₀ ^ p) ν μ ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ^ p ≤
      2 ^ (p - 1) * fVariationDist (fun x ↦ dist x x₀ ^ p) ν μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hle := wassersteinEDist_rpow_le_efVariationDist hp hd (μ := μ) (ν := ν) x₀
  have htop : ENNReal.ofReal (2 ^ (p - 1)) * efVariationDist (fun x ↦ dist x x₀ ^ p) ν μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hW_fin : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≠ ∞ := by
    intro hw
    have hpow_top : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p = ∞ := by
      rw [hw, ENNReal.top_rpow_of_pos hp0]
    exact htop (top_le_iff.mp (hpow_top ▸ hle))
  have htr := ENNReal.toReal_mono htop hle
  rwa [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← fVariationDist_def] at htr

end MetricMomentsAndBolleyVillani

/-! ### Transport–entropy inequalities -/

section TransportCorollaries

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Extended-nonnegative $W_p$ bound via $M_{\beta p}$ for $1 < \alpha \le 2$ and $1 \le p$,
with sharp constant `(2^{p - 1} * (16 / 3))^{1 / p}`. -/
theorem wassersteinEDist_le_sharp_tsallisDiv_of_le_two {α p : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    (hp : 1 ≤ p) (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (x₀ : E) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≤
      ENNReal.ofReal ((2 ^ (p - 1) * (16 / 3 : ℝ)) ^ (1 / p)) *
        eMetricMoment (renyiConj α * p) μ x₀ *
        max (tsallisDiv α ν μ ^ (1 / (2 * p))) (tsallisDiv α ν μ ^ (1 / (α * p))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hw_meas : Measurable (fun x : E ↦ dist x x₀ ^ p) :=
    (continuous_id.dist continuous_const).measurable.pow_const p
  have hw_nn : ∀ x : E, 0 ≤ dist x x₀ ^ p := fun _ ↦ Real.rpow_nonneg dist_nonneg p
  have h1 : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤
      ENNReal.ofReal (2 ^ (p - 1) * (16 / 3 : ℝ)) *
        eMetricMoment (renyiConj α * p) μ x₀ ^ p *
        max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α)) := by
    have hbv := wassersteinEDist_rpow_le_efVariationDist hp hd (μ := μ) (ν := ν) x₀
    have hckp := efVariationDist_le_tsallisDiv_of_le_two hα hα2 hνμ hw_meas hw_nn
    rw [eLpNorm_dist_rpow_eq_eMetricMoment_rpow hp0 (renyiConj_pos hα)] at hckp
    refine hbv.trans ((mul_le_mul_of_nonneg_left hckp zero_le).trans_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hpow := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp0.le)
  have hmono : Monotone (fun t : ℝ≥0∞ ↦ t ^ (1 / p)) :=
    fun _ _ hxy ↦ ENNReal.rpow_le_rpow hxy (one_div_nonneg.mpr hp0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    hmono.map_max, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p) by ring,
    show (1 / α) * (1 / p) = 1 / (α * p) by ring] at hpow
  exact hpow

/-- Extended-nonnegative $W_p$ bound via $M_{\beta p}$ for $1 < \alpha \le 2$ and $1 \le p$,
with absolute constant `16 / 3`. -/
theorem wassersteinEDist_le_tsallisDiv_of_le_two {α p : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    (hp : 1 ≤ p) (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (x₀ : E) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≤
      ENNReal.ofReal (16 / 3 : ℝ) * eMetricMoment (renyiConj α * p) μ x₀ *
        max (tsallisDiv α ν μ ^ (1 / (2 * p))) (tsallisDiv α ν μ ^ (1 / (α * p))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hc_le : (2 ^ (p - 1) * (16 / 3 : ℝ)) ^ (1 / p) ≤ 16 / 3 := by
    have h1 : 2 ^ (p - 1) * (16 / 3 : ℝ) ≤ (16 / 3 : ℝ) ^ p := by
      have h8 : (8 / 3 : ℝ) ≤ (8 / 3 : ℝ) ^ p := Real.self_le_rpow_of_one_le (by norm_num) hp
      have h2p : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
        calc (2 : ℝ) ^ (p - 1) * 2
            = 2 ^ (p - 1) * 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = 2 ^ (p - 1 + 1) := (Real.rpow_add two_pos _ _).symm
          _ = 2 ^ p := by ring_nf
      calc 2 ^ (p - 1) * (16 / 3 : ℝ)
          = 2 ^ (p - 1) * 2 * (8 / 3 : ℝ) := by ring
        _ = 2 ^ p * (8 / 3 : ℝ) := by rw [h2p]
        _ ≤ 2 ^ p * (8 / 3 : ℝ) ^ p := mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg zero_le_two p)
        _ = (16 / 3 : ℝ) ^ p := by rw [← Real.mul_rpow zero_le_two (by norm_num)]; norm_num
    calc (2 ^ (p - 1) * (16 / 3 : ℝ)) ^ (1 / p)
        ≤ ((16 / 3 : ℝ) ^ p) ^ (1 / p) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 16 / 3 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]
  refine (wassersteinEDist_le_sharp_tsallisDiv_of_le_two hα hα2 hp hd hνμ x₀).trans ?_
  gcongr

/-- Real-valued $W_p$ bound via $M_{\beta p}$ for $1 < \alpha \le 2$ and $1 \le p$:
`W_p(μ, ν) ≤ (16 / 3) * M_{βp} * max(T_α^{1/(2p)}, T_α^{1/(αp)})`. -/
theorem toReal_wassersteinEDist_le_tsallisDiv_of_le_two {α p : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    (hp : 1 ≤ p) (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x₀ : E)
    (hmom : eMetricMoment (renyiConj α * p) μ x₀ ≠ ∞) (hfin : tsallisDiv α ν μ ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      (16 / 3 : ℝ) * metricMoment (renyiConj α * p) μ x₀ *
        max ((tsallisDiv α ν μ).toReal ^ (1 / (2 * p)))
          ((tsallisDiv α ν μ).toReal ^ (1 / (α * p))) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1 : tsallisDiv α ν μ ^ (1 / (2 * p)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have h2 : tsallisDiv α ν μ ^ (1 / (α * p)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have hmax_fin : max (tsallisDiv α ν μ ^ (1 / (2 * p))) (tsallisDiv α ν μ ^ (1 / (α * p))) ≠ ∞ :=
    (max_lt_iff.mpr ⟨h1.lt_top, h2.lt_top⟩).ne
  have h := toReal_le_mul_toReal_mul_te (by norm_num) hmom hmax_fin
    (wassersteinEDist_le_tsallisDiv_of_le_two hα hα2 hp hd (ac_of_tsallisDiv_ne_top hα hfin) x₀)
  have hmax_eq :
      (max (tsallisDiv α ν μ ^ (1 / (2 * p))) (tsallisDiv α ν μ ^ (1 / (α * p)))).toReal =
        max ((tsallisDiv α ν μ).toReal ^ (1 / (2 * p)))
          ((tsallisDiv α ν μ).toReal ^ (1 / (α * p))) := by
    rcases le_total (tsallisDiv α ν μ ^ (1 / (2 * p))) (tsallisDiv α ν μ ^ (1 / (α * p))) with
      hle | hge
    · have hle_real : (tsallisDiv α ν μ).toReal ^ (1 / (2 * p)) ≤
          (tsallisDiv α ν μ).toReal ^ (1 / (α * p)) := by
        simpa [← ENNReal.toReal_rpow] using ENNReal.toReal_mono h2 hle
      rw [max_eq_right hle, ← ENNReal.toReal_rpow, max_eq_right hle_real]
    · have hge_real : (tsallisDiv α ν μ).toReal ^ (1 / (α * p)) ≤
          (tsallisDiv α ν μ).toReal ^ (1 / (2 * p)) := by
        simpa [← ENNReal.toReal_rpow] using ENNReal.toReal_mono h1 hge
      rw [max_eq_left hge, ← ENNReal.toReal_rpow, max_eq_left hge_real]
  rwa [hmax_eq, ← metricMoment_def] at h

/-- Extended-nonnegative $W_p$ bound via $M_{\beta p}$ when $\alpha \ge 2$ and $1 \le p$:
`W_p(μ, ν) ≤ 2 * 3^{α/p} * M_{βp} * T_α^{1/(αp)}`. -/
theorem wassersteinEDist_le_tsallisDiv_of_two_le {α p : ℝ} (hα : 2 ≤ α) (hp : 1 ≤ p)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (x₀ : E) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≤
      ENNReal.ofReal (2 * (3 : ℝ) ^ (α / p)) * eMetricMoment (renyiConj α * p) μ x₀ *
        tsallisDiv α ν μ ^ (1 / (α * p)) := by
  have hα1 : 1 < α := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hw_meas : Measurable (fun x : E ↦ dist x x₀ ^ p) :=
    (continuous_id.dist continuous_const).measurable.pow_const p
  have hw_nn : ∀ x : E, 0 ≤ dist x x₀ ^ p := fun _ ↦ Real.rpow_nonneg dist_nonneg p
  have h1 : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤
      ENNReal.ofReal ((2 * (3 : ℝ) ^ (α / p)) ^ p) *
        eMetricMoment (renyiConj α * p) μ x₀ ^ p * tsallisDiv α ν μ ^ (1 / α) := by
    have hbv := wassersteinEDist_rpow_le_efVariationDist hp hd (μ := μ) (ν := ν) x₀
    have hckp := efVariationDist_le_tsallisDiv_of_two_le hα hνμ hw_meas hw_nn
    rw [eLpNorm_dist_rpow_eq_eMetricMoment_rpow hp0 (renyiConj_pos hα1)] at hckp
    have hc_le : 2 ^ (p - 1) * (3 : ℝ) ^ α ≤ (2 * (3 : ℝ) ^ (α / p)) ^ p := by
      have h2_le : (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ p :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      calc (2 : ℝ) ^ (p - 1) * (3 : ℝ) ^ α
          ≤ (2 : ℝ) ^ p * (3 : ℝ) ^ α := mul_le_mul_of_nonneg_right h2_le (by positivity)
        _ = (2 : ℝ) ^ p * ((3 : ℝ) ^ (α / p)) ^ p := by
            rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ α hp0.ne']
        _ = (2 * (3 : ℝ) ^ (α / p)) ^ p := by
            rw [← Real.mul_rpow zero_le_two (by positivity)]
    refine hbv.trans ((mul_le_mul_of_nonneg_left hckp zero_le).trans ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal hc_le) zero_le) zero_le
  have hpow := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, show (1 / α) * (1 / p) = 1 / (α * p) by ring] at hpow
  exact hpow

/-- Real-valued $W_p$ bound via $M_{\beta p}$ when $\alpha \ge 2$ and $1 \le p$:
`W_p(μ, ν) ≤ 2 * 3^{α/p} * M_{βp} * T_α^{1/(αp)}`. -/
theorem toReal_wassersteinEDist_le_tsallisDiv_of_two_le {α p : ℝ} (hα : 2 ≤ α) (hp : 1 ≤ p)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x₀ : E)
    (hmom : eMetricMoment (renyiConj α * p) μ x₀ ≠ ∞) (hfin : tsallisDiv α ν μ ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      2 * (3 : ℝ) ^ (α / p) * metricMoment (renyiConj α * p) μ x₀ *
        (tsallisDiv α ν μ).toReal ^ (1 / (α * p)) := by
  have hα1 : 1 < α := by linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow_fin : tsallisDiv α ν μ ^ (1 / (α * p)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have h := toReal_le_mul_toReal_mul_te (by positivity) hmom hpow_fin
    (wassersteinEDist_le_tsallisDiv_of_two_le hα hp hd (ac_of_tsallisDiv_ne_top hα1 hfin) x₀)
  rwa [← metricMoment_def, ← ENNReal.toReal_rpow] at h

/-- Leading constant $(2^{p-1} \cdot \mathrm{ckpLpConst}\ \alpha)^{1/p}$ in the $W_p$
transport–entropy bound via $M_{(2\beta^* - 2)p}$, equal to $2$ for $\alpha \ge 2$ and
$(2^{p+1} \beta^\beta)^{1/p}$ for $1 < \alpha < 2$. -/
noncomputable def transportCkpLpConst (α p : ℝ) : ℝ :=
  if 2 ≤ α then 2 else (2 ^ (p + 1) * renyiConj α ^ renyiConj α) ^ (1 / p)

/-- Definitional unfolding of `transportCkpLpConst`. -/
theorem transportCkpLpConst_def (α p : ℝ) :
    transportCkpLpConst α p =
      if 2 ≤ α then 2 else (2 ^ (p + 1) * renyiConj α ^ renyiConj α) ^ (1 / p) := by rfl

/-- Evaluation of `transportCkpLpConst` when $\alpha \ge 2$. -/
theorem transportCkpLpConst_of_two_le {α : ℝ} (hα : 2 ≤ α) (p : ℝ) :
    transportCkpLpConst α p = 2 := by
  rw [transportCkpLpConst_def, ite_eq_left hα]

/-- Evaluation of `transportCkpLpConst` when $\alpha < 2$. -/
theorem transportCkpLpConst_of_lt_two {α : ℝ} (hα : α < 2) (p : ℝ) :
    transportCkpLpConst α p = (2 ^ (p + 1) * renyiConj α ^ renyiConj α) ^ (1 / p) := by
  rw [transportCkpLpConst_def, ite_eq_right hα.not_ge]

/-- Formula `transportCkpLpConst α p = (2 ^ (p - 1) * ckpLpConst α) ^ (1 / p)` for $0 < p$. -/
theorem transportCkpLpConst_eq_rpow {p : ℝ} (hp : 0 < p) (α : ℝ) :
    transportCkpLpConst α p = (2 ^ (p - 1) * ckpLpConst α) ^ (1 / p) := by
  rcases le_or_gt 2 α with hα2 | hα2
  · rw [transportCkpLpConst_of_two_le hα2, ckpLpConst_of_two_le hα2]
    have h2p : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
      calc (2 : ℝ) ^ (p - 1) * 2
          = 2 ^ (p - 1) * 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = 2 ^ (p - 1 + 1) := (Real.rpow_add two_pos _ _).symm
        _ = 2 ^ p := by ring_nf
    rw [h2p, ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp.ne', Real.rpow_one]
  · rw [transportCkpLpConst_of_lt_two hα2, ckpLpConst_of_lt_two hα2]
    have h2p : (2 : ℝ) ^ (p - 1) * 4 = (2 : ℝ) ^ (p + 1) := by
      calc (2 : ℝ) ^ (p - 1) * 4
          = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ = (2 : ℝ) ^ (p - 1 + 2) := (Real.rpow_add two_pos _ _).symm
        _ = (2 : ℝ) ^ (p + 1) := by ring_nf
    rw [← mul_assoc, h2p]

/-- Extended-nonnegative $W_p$ bound via $M_{(2\beta^* - 2)p}$: for all $\alpha > 1$, $p \ge 1$,
jointly measurable `edist`, probability measures $\nu \ll \mu$, and any basepoint $x_0 \in E$,
`W_p(μ, ν) ≤ transportCkpLpConst α p * eMetricMoment ((2 * β* - 2) * p) μ x₀ * T_α^{1/(2p)}`. -/
theorem wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv {α p : ℝ} (hα : 1 < α)
    (hp : 1 ≤ p) (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hνμ : ν ≪ μ) (x₀ : E) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ≤
      ENNReal.ofReal (transportCkpLpConst α p) *
        eMetricMoment ((2 * renyiConjStar α - 2) * p) μ x₀ *
        tsallisDiv α ν μ ^ (1 / (2 * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < 2 * renyiConjStar α - 2 := two_mul_renyiConjStar_sub_two_pos hα
  have hw_meas : Measurable (fun x : E ↦ dist x x₀ ^ p) :=
    (continuous_id.dist continuous_const).measurable.pow_const p
  have hw_nn : ∀ x : E, 0 ≤ dist x x₀ ^ p := fun _ ↦ Real.rpow_nonneg dist_nonneg p
  have h1 : TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν ^ p ≤
      ENNReal.ofReal (2 ^ (p - 1) * ckpLpConst α) *
        eMetricMoment ((2 * renyiConjStar α - 2) * p) μ x₀ ^ p *
        tsallisDiv α ν μ ^ (1 / 2 : ℝ) := by
    have hbv := wassersteinEDist_rpow_le_efVariationDist hp hd (μ := μ) (ν := ν) x₀
    have hckp := efVariationDist_le_ckpLpConst_mul_sqrt_tsallisDiv hα hνμ hw_meas hw_nn
    rw [eLpNorm_dist_rpow_eq_eMetricMoment_rpow hp0 hq0] at hckp
    refine hbv.trans ((mul_le_mul_of_nonneg_left hckp zero_le).trans_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hpow := ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (ckpLpConst_nonneg hα))
      (by positivity),
    ← transportCkpLpConst_eq_rpow hp0 α, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p) by ring] at hpow
  exact hpow

/-- Real-valued $W_p$ bound via $M_{(2\beta^* - 2)p}$:
`W_p(μ, ν) ≤ transportCkpLpConst α p * M_{(2β* - 2)p} * T_α^{1/(2p)}`. -/
theorem toReal_wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv {α p : ℝ} (hα : 1 < α)
    (hp : 1 ≤ p) (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x₀ : E)
    (hmom : eMetricMoment ((2 * renyiConjStar α - 2) * p) μ x₀ ≠ ∞)
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      transportCkpLpConst α p * metricMoment ((2 * renyiConjStar α - 2) * p) μ x₀ *
        (tsallisDiv α ν μ).toReal ^ (1 / (2 * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hconst_nn : 0 ≤ transportCkpLpConst α p := by
    rw [transportCkpLpConst_eq_rpow hp0 α]
    exact Real.rpow_nonneg (mul_nonneg (by positivity) (ckpLpConst_nonneg hα)) _
  have hpow_fin : tsallisDiv α ν μ ^ (1 / (2 * p)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have h := toReal_le_mul_toReal_mul_te hconst_nn hmom hpow_fin
    (wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv hα hp hd
      (ac_of_tsallisDiv_ne_top hα hfin) x₀)
  rwa [← metricMoment_def, ← ENNReal.toReal_rpow] at h

/-- Real-valued $W_p$ bound via $M_{2p}$ when $\alpha \ge 2$ and $1 \le p$:
`W_p(μ, ν) ≤ 2 * M_{2p} * T_α^{1/(2p)}`. -/
theorem toReal_wassersteinEDist_le_two_mul_tsallisDiv_of_two_le {α p : ℝ} (hα : 2 ≤ α)
    (hp : 1 ≤ p) (hd : Measurable fun z : E × E ↦ edist z.1 z.2) {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x₀ : E)
    (hmom : eMetricMoment (2 * p) μ x₀ ≠ ∞) (hfin : tsallisDiv α ν μ ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      2 * metricMoment (2 * p) μ x₀ * (tsallisDiv α ν μ).toReal ^ (1 / (2 * p)) := by
  have hα1 : 1 < α := by linarith
  have hexp : 2 * renyiConjStar α - 2 = 2 := by rw [renyiConjStar_of_two_le hα]; ring
  have h := toReal_wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv hα1 hp hd x₀
    (by simpa [hexp] using hmom) hfin
  rwa [transportCkpLpConst_of_two_le hα, hexp] at h

/-- Specialization of the $1 < \alpha < 2$ $W_p$ bound when $1 \le p \le 3$: since $2^{p+1} \le 16$,
`W_p(μ, ν) ≤ (16 * β^β)^{1/p} * M_{(2β - 2)p} * T_α^{1/(2p)}`. -/
theorem toReal_wassersteinEDist_le_printed_of_lt_two_of_le_three {α p : ℝ} (hα : 1 < α)
    (hα2 : α < 2) (hp : 1 ≤ p) (hp3 : p ≤ 3) (hd : Measurable fun z : E × E ↦ edist z.1 z.2)
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x₀ : E)
    (hmom : eMetricMoment ((2 * renyiConj α - 2) * p) μ x₀ ≠ ∞)
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    (TauCeti.wassersteinEDist (ENNReal.ofReal p) μ ν).toReal ≤
      (16 * renyiConj α ^ renyiConj α) ^ (1 / p) *
        metricMoment ((2 * renyiConj α - 2) * p) μ x₀ *
        (tsallisDiv α ν μ).toReal ^ (1 / (2 * p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hβ_pos : 0 < renyiConj α := renyiConj_pos hα
  have hstar : renyiConjStar α = renyiConj α := renyiConjStar_of_le_two hα hα2.le
  have h := toReal_wassersteinEDist_le_transportCkpLpConst_mul_tsallisDiv hα hp hd x₀
    (hstar ▸ hmom) hfin
  rw [transportCkpLpConst_of_lt_two hα2, hstar] at h
  have h2_le : (2 : ℝ) ^ (p + 1) ≤ 16 := by
    calc (2 : ℝ) ^ (p + 1)
        ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 16 := by norm_num
  have hconst_le : (2 ^ (p + 1) * renyiConj α ^ renyiConj α) ^ (1 / p) ≤
      (16 * renyiConj α ^ renyiConj α) ^ (1 / p) :=
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hβ_pos.le _)) (by positivity)
  refine h.trans ?_
  gcongr
  exact metricMoment_nonneg _ _ _

end TransportCorollaries

end Papers.arxiv_2510_26002
