module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24470.FourierSobolev
public import Papers.arxiv_2509_24470.KernelAsymptotics

/-!
# Modified Truncated Regularization Operator and Data-Perturbation Stability

This module formalizes the active truncation frequency set `ω_ψ(α)`, the modified truncated
regularization operator `R_{α,ϑ}` as a bounded `L²(ℝ^d)` Fourier multiplier, its joint continuity
with respect to `(h, ϑ) ∈ L²(ℝ^d) × L¹(0, T)` (Section 3), boundedness of the active frequency
support, `H^s(ℝ^d)` regularity, and the `H^s(ℝ^d)` data-perturbation stability bounds (`I₃`) under
standard Lean axioms for `arXiv:2509.24470v1`.

## Main declarations

* `truncFreqSet`: the active truncation frequency set `ω_ψ(α)` and its measurability and
  antitonicity.
* `truncRegOp`, `unitaryFourier_truncRegOp`, `norm_truncRegOp_apply_le`, `norm_truncRegOp_le`: the
  modified truncated regularization operator `R_{α,ϑ}` on `L²(ℝ^d)` and its `1 / α` norm bound.
* `tendsto_truncRegOp`: joint `L²(ℝ^d)` continuity of `R_{α,ϑ_n} h_n → R_{α,ϑ} h`.
* `norm_le_of_mem_truncFreqSet`, `memSobolevHs_truncRegOp`,
  `sobolevNorm_truncRegOp_sub_sq_le_of_rpow_bound`, `sobolevNorm_truncRegOp_sub_sq_le`: frequency
  support bounds and `H^s(ℝ^d)` stability estimates (`I₃`).

## Source correspondence

Formalizes Section 3 and the `I₃` data-stability estimates of Section 4 from `arXiv:2509.24470v1`
(`DDT-source_bulletin-Duy-04-09-20h30.tex`):
* Truncation set `\label{omega}`, operator `\label{regularization-solution}`, and joint continuity
  theorem: Section 3, lines 458–532.
* Active frequency bound and `I₃` stability `\label{H-upper-bound}`, `\label{second-term}`,
  `\label{I3-general}`: Section 4, lines 700–727.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_24470

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ### 1. Truncation frequency set -/

/-- The truncation frequency set
$\omega_\psi(\alpha) = \{z \in \mathbb{R}^d \mid \alpha < |H_\psi(\|z\|^{2\sigma})|\}$. -/
def truncFreqSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | α < |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))|}

/-- Definitional unfolding of `truncFreqSet`. -/
theorem truncFreqSet_def (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (α : ℝ) :
    truncFreqSet d σ T ψ α = {z | α < |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))|} := by
  rfl

/-- Membership characterization for `truncFreqSet`. -/
@[simp, grind =]
theorem mem_truncFreqSet_iff (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ truncFreqSet d σ T ψ α ↔ α < |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| := by
  rfl

/-- `truncFreqSet d σ T ψ` is antitone in the truncation threshold `α`. -/
theorem truncFreqSet_antitone (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) :
    Antitone (truncFreqSet d σ T ψ) :=
  fun _ _ hαβ _ hz ↦ lt_of_le_of_lt hαβ hz

private lemma continuous_biParabolicKernel_all (T : ℝ) (ψ : ℝ → ℝ) :
    Continuous (biParabolicKernel T ψ) := by
  rcases le_or_gt T 0 with hT | hT
  · have hzero : biParabolicKernel T ψ = fun _ ↦ 0 := by
      ext ν
      rw [biParabolicKernel_def, Set.Ioo_eq_empty_of_le hT, Measure.restrict_empty,
        integral_zero_measure]
    rw [hzero]
    exact continuous_const
  · by_cases hφ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume
    · exact continuous_biParabolicKernel hT hφ
    · have hzero : biParabolicKernel T ψ = fun _ ↦ 0 := by
        ext ν
        rw [biParabolicKernel_def]
        refine integral_undef fun hint ↦ hφ ?_
        have hint' : IntervalIntegrable
            (fun s ↦ Real.exp (-(T - s) * ν) * (T - s) * ψ s) volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hint
        have hmul : IntervalIntegrable
            (fun s ↦ Real.exp ((T - s) * ν) *
              (Real.exp (-(T - s) * ν) * (T - s) * ψ s)) volume 0 T :=
          hint'.continuousOn_mul
            (Continuous.continuousOn (by fun_prop : Continuous fun s : ℝ ↦ Real.exp ((T - s) * ν)))
        have hmul_ioo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hmul
        refine hmul_ioo.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
        calc
          Real.exp ((T - s) * ν) * (Real.exp (-(T - s) * ν) * (T - s) * ψ s)
              = Real.exp ((T - s) * ν + (-(T - s) * ν)) * ((T - s) * ψ s) := by
                rw [Real.exp_add]; ring
          _ = (T - s) * ψ s := by
                have hcancel : (T - s) * ν + -(T - s) * ν = 0 := by ring
                rw [hcancel, Real.exp_zero, one_mul]
      rw [hzero]
      exact continuous_const

/-- The truncation frequency set `truncFreqSet d σ T ψ α` is measurable without any
regularity or sign hypotheses on `σ`, `T`, `ψ`, or `α`. -/
theorem measurableSet_truncFreqSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (α : ℝ) :
    MeasurableSet (truncFreqSet d σ T ψ α) := by
  have hmeas : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
      |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| :=
    continuous_abs.measurable.comp
      ((continuous_biParabolicKernel_all T ψ).measurable.comp
        (continuous_norm.measurable.pow_const (2 * σ)))
  exact measurableSet_Ioi.preimage hmeas

/-! ### 2. Modified truncated regularization operator -/

private lemma measurable_indicator_inv_biParabolicKernel (d : ℕ) (σ T α : ℝ) (ϑ : ℝ → ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
      (truncFreqSet d σ T ϑ α).indicator
        (fun z ↦ (biParabolicKernel T ϑ (‖z‖ ^ (2 * σ)) : ℂ)⁻¹) z := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦
      (biParabolicKernel T ϑ (‖z‖ ^ (2 * σ)) : ℂ)⁻¹) =
      fun z ↦ (((biParabolicKernel T ϑ (‖z‖ ^ (2 * σ)))⁻¹ : ℝ) : ℂ) := by
    ext z
    exact (Complex.ofReal_inv _).symm
  rw [hfun]
  refine Measurable.indicator ?_ (measurableSet_truncFreqSet d σ T ϑ α)
  exact Complex.continuous_ofReal.measurable.comp
    (measurable_inv.comp
      ((continuous_biParabolicKernel_all T ϑ).measurable.comp
        (continuous_norm.measurable.pow_const (2 * σ))))

private lemma norm_indicator_inv_biParabolicKernel_le (d : ℕ) (σ T : ℝ) {α : ℝ} (hα : 0 < α)
    (ϑ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖(truncFreqSet d σ T ϑ α).indicator
      (fun z ↦ (biParabolicKernel T ϑ (‖z‖ ^ (2 * σ)) : ℂ)⁻¹) z‖ ≤ 1 / α := by
  by_cases hz : z ∈ truncFreqSet d σ T ϑ α
  · rw [Set.indicator_of_mem hz, norm_inv, Complex.norm_real, Real.norm_eq_abs, one_div]
    exact inv_anti₀ hα (mem_truncFreqSet_iff d σ T ϑ α z |>.mp hz).le
  · rw [Set.indicator_of_notMem hz, norm_zero]
    exact (one_div_pos.mpr hα).le

/-- For `0 < α`, the truncated inverse-kernel symbol on `ℝ^d` belongs to `L^∞(ℝ^d; ℂ)`. -/
theorem memLp_indicator_inv_biParabolicKernel (d : ℕ) (σ T : ℝ) {α : ℝ} (hα : 0 < α)
    (ϑ : ℝ → ℝ) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
      (truncFreqSet d σ T ϑ α).indicator
        (fun z ↦ (biParabolicKernel T ϑ (‖z‖ ^ (2 * σ)) : ℂ)⁻¹) z) ∞ volume :=
  memLp_top_of_bound
    (measurable_indicator_inv_biParabolicKernel d σ T α ϑ).aestronglyMeasurable (1 / α)
    (ae_of_all _ (norm_indicator_inv_biParabolicKernel_le d σ T hα ϑ))

private lemma norm_toLp_indicator_inv_biParabolicKernel_le (d : ℕ) (σ T : ℝ) {α : ℝ}
    (hα : 0 < α) (ϑ : ℝ → ℝ) :
    ‖(memLp_indicator_inv_biParabolicKernel d σ T hα ϑ).toLp _‖ ≤ 1 / α := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top
    (measurable_indicator_inv_biParabolicKernel d σ T α ϑ).aestronglyMeasurable]
  have he := eLpNormEssSup_le_of_ae_bound
    (ae_of_all volume (norm_indicator_inv_biParabolicKernel_le d σ T hα ϑ))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
    (ENNReal.toReal_ofReal (one_div_pos.mpr hα).le)

/-- The modified truncated regularization operator $R_{\alpha,\vartheta}$ on $L^2(\mathbb{R}^d)$,
defined for $\alpha > 0$ as the bounded Fourier multiplier with symbol
$\chi_{\omega_\vartheta(\alpha)}(z) / H_\vartheta(\|z\|^{2\sigma})$ and $0$ for $\alpha \le 0$. -/
def truncRegOp (d : ℕ) (σ T α : ℝ) (ϑ : ℝ → ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  if hα : 0 < α then
    freqMultiplierLpCLM d ((memLp_indicator_inv_biParabolicKernel d σ T hα ϑ).toLp _)
  else 0

/-- Definitional expansion of `truncRegOp` in terms of `freqMultiplierLpCLM`. -/
theorem truncRegOp_def (d : ℕ) (σ T α : ℝ) (ϑ : ℝ → ℝ) :
    truncRegOp d σ T α ϑ =
      if hα : 0 < α then
        freqMultiplierLpCLM d ((memLp_indicator_inv_biParabolicKernel d σ T hα ϑ).toLp _)
      else 0 := by
  rfl

/-- For `0 < α`, `truncRegOp` equals the `L²` Fourier multiplier with the truncated
inverse-kernel symbol. -/
theorem truncRegOp_of_pos (d : ℕ) (σ T : ℝ) {α : ℝ} (hα : 0 < α) (ϑ : ℝ → ℝ) :
    truncRegOp d σ T α ϑ =
      freqMultiplierLpCLM d ((memLp_indicator_inv_biParabolicKernel d σ T hα ϑ).toLp _) := by
  simp [truncRegOp_def, hα]

/-- For `α ≤ 0`, `truncRegOp d σ T α ϑ` vanishes. -/
theorem truncRegOp_of_nonpos (d : ℕ) (σ T : ℝ) {α : ℝ} (hα : α ≤ 0) (ϑ : ℝ → ℝ) :
    truncRegOp d σ T α ϑ = 0 := by
  simp [truncRegOp_def, not_lt.mpr hα]

/-- Fourier-side action of `truncRegOp`: for `0 < α`,
`ℱ(R_{α,ϑ} h)(z) = χ_{ω_ϑ(α)}(z) ℱ(h)(z) / H_ϑ(‖z‖^{2σ})` almost everywhere on `ℝ^d`. -/
theorem unitaryFourier_truncRegOp {d : ℕ} (σ T : ℝ) {α : ℝ} (hα : 0 < α) (ϑ : ℝ → ℝ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑(unitaryFourier d (truncRegOp d σ T α ϑ h)) =ᵐ[volume]
      fun z ↦ (truncFreqSet d σ T ϑ α).indicator
        (fun z ↦ (unitaryFourier d h : EuclideanSpace ℝ (Fin d) → ℂ) z /
          (biParabolicKernel T ϑ (‖z‖ ^ (2 * σ)) : ℂ)) z := by
  let m := (memLp_indicator_inv_biParabolicKernel d σ T hα ϑ).toLp _
  rw [truncRegOp_of_pos d σ T hα ϑ, unitaryFourier_freqMultiplierLpCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m (unitaryFourier d h),
    (memLp_indicator_inv_biParabolicKernel d σ T hα ϑ).coeFn_toLp] with z hsmul hm
  rw [hsmul, Pi.smul_apply', hm, smul_eq_mul]
  by_cases hz : z ∈ truncFreqSet d σ T ϑ α
  · simp only [Set.indicator_of_mem hz, div_eq_mul_inv, mul_comm]
  · simp only [Set.indicator_of_notMem hz, zero_mul]

/-- Pointwise `L²` norm bound `‖R_{α,ϑ} h‖ ≤ (1 / α) * ‖h‖` for `0 < α`. -/
theorem norm_truncRegOp_apply_le {d : ℕ} (σ T : ℝ) {α : ℝ} (hα : 0 < α) (ϑ : ℝ → ℝ)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖truncRegOp d σ T α ϑ h‖ ≤ (1 / α) * ‖h‖ := by
  rw [truncRegOp_of_pos d σ T hα ϑ]
  exact (norm_freqMultiplierLpCLM_apply_le d _ h).trans
    (mul_le_mul_of_nonneg_right (norm_toLp_indicator_inv_biParabolicKernel_le d σ T hα ϑ)
      (norm_nonneg h))

/-- Operator norm bound `‖R_{α,ϑ}‖ ≤ 1 / α` for `0 < α`. -/
theorem norm_truncRegOp_le (d : ℕ) (σ T : ℝ) {α : ℝ} (hα : 0 < α) (ϑ : ℝ → ℝ) :
    ‖truncRegOp d σ T α ϑ‖ ≤ 1 / α := by
  rw [truncRegOp_of_pos d σ T hα ϑ]
  exact (norm_freqMultiplierLpCLM_le d _).trans
    (norm_toLp_indicator_inv_biParabolicKernel_le d σ T hα ϑ)

/-! ### 3. Joint continuity of modified truncated regularization -/

private lemma volume_abs_biParabolicKernel_eq_zero {d : ℕ} (hd : 1 ≤ d) {σ T α : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (hα : 0 < α) {ϑ : ℝ → ℝ}
    (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume) :
    volume {z : EuclideanSpace ℝ (Fin d) |
      |biParabolicKernel T ϑ (‖z‖ ^ (2 * σ))| = α} = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let S : Set ℝ := {ν : ℝ | 0 ≤ ν ∧ |biParabolicKernel T ϑ ν| = α}
  have hS : S.Countable := countable_abs_biParabolicKernel_eq_set hT hϑ hα
  have hsub : {z : EuclideanSpace ℝ (Fin d) |
      |biParabolicKernel T ϑ (‖z‖ ^ (2 * σ))| = α} ⊆
      ⋃ ν ∈ S, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (ν ^ (1 / (2 * σ))) := by
    intro z hz
    refine Set.mem_iUnion₂.mpr ⟨‖z‖ ^ (2 * σ), ⟨Real.rpow_nonneg (norm_nonneg z) _, hz⟩, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, ← Real.rpow_mul (norm_nonneg z),
      mul_one_div_cancel (by positivity : 2 * σ ≠ 0), Real.rpow_one]
  refine measure_mono_null hsub ((measure_biUnion_null_iff hS).mpr fun ν _ ↦ ?_)
  exact Measure.addHaar_sphere volume 0 (ν ^ (1 / (2 * σ)))

private lemma tendsto_indicator_inv_biParabolicKernel_of_ne {d : ℕ} {σ T α : ℝ} (hT : 0 < T)
    (hα : 0 < α) {ϑ : ℝ → ℝ} (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume)
    {ϑSeq : ℕ → ℝ → ℝ} (hϑSeq : ∀ n, IntegrableOn (ϑSeq n) (Set.Ioo 0 T) volume)
    (hϑLim : Tendsto (fun n ↦ l1DistOnIoo T (ϑSeq n) ϑ) atTop (𝓝 0))
    {z : EuclideanSpace ℝ (Fin d)} (hz : |biParabolicKernel T ϑ (‖z‖ ^ (2 * σ))| ≠ α) :
    Tendsto (fun n ↦ (truncFreqSet d σ T (ϑSeq n) α).indicator
        (fun w ↦ (biParabolicKernel T (ϑSeq n) (‖w‖ ^ (2 * σ)) : ℂ)⁻¹) z)
      atTop
      (𝓝 ((truncFreqSet d σ T ϑ α).indicator
        (fun w ↦ (biParabolicKernel T ϑ (‖w‖ ^ (2 * σ)) : ℂ)⁻¹) z)) := by
  let ν : ℝ := ‖z‖ ^ (2 * σ)
  have hν : 0 ≤ ν := Real.rpow_nonneg (norm_nonneg z) _
  have hKLim : Tendsto (fun n ↦ biParabolicKernel T (ϑSeq n) ν) atTop
      (𝓝 (biParabolicKernel T ϑ ν)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [mul_zero] using hϑLim.const_mul T)
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs]
    exact abs_biParabolicKernel_sub_le hT (hϑSeq n) hϑ hν
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hnot : z ∉ truncFreqSet d σ T ϑ α := not_lt.mpr hlt.le
    rw [Set.indicator_of_notMem hnot]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hKLim.abs.eventually (gt_mem_nhds hlt)] with n hn
    have hnot_n : z ∉ truncFreqSet d σ T (ϑSeq n) α := not_lt.mpr hn.le
    rw [Set.indicator_of_notMem hnot_n]
  · have hmem : z ∈ truncFreqSet d σ T ϑ α := hgt
    rw [Set.indicator_of_mem hmem]
    have hne : (biParabolicKernel T ϑ ν : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_pos.mp (hα.trans hgt))
    have hCLim : Tendsto (fun n ↦ (biParabolicKernel T (ϑSeq n) ν : ℂ)⁻¹) atTop
        (𝓝 (biParabolicKernel T ϑ ν : ℂ)⁻¹) :=
      ((Complex.continuous_ofReal.tendsto _).comp hKLim).inv₀ hne
    refine hCLim.congr' ?_
    filter_upwards [hKLim.abs.eventually (lt_mem_nhds hgt)] with n hn
    have hmem_n : z ∈ truncFreqSet d σ T (ϑSeq n) α := hn
    rw [Set.indicator_of_mem hmem_n]

/-- Joint continuity of modified truncated regularization in `L²(ℝ^d)`: for `1 ≤ d`, `0 < T`,
`0 < σ`, `0 < α`, if `hSeq → h` in `L²(ℝ^d)` and `ϑSeq → ϑ` in `L¹(0, T)`, then
`truncRegOp d σ T α (ϑSeq n) (hSeq n) → truncRegOp d σ T α ϑ h` in `L²(ℝ^d)`. -/
theorem tendsto_truncRegOp {d : ℕ} (hd : 1 ≤ d) {σ T α : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    (hα : 0 < α) {ϑ : ℝ → ℝ} (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume)
    {ϑSeq : ℕ → ℝ → ℝ} (hϑSeq : ∀ n, IntegrableOn (ϑSeq n) (Set.Ioo 0 T) volume)
    {h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {hSeq : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hh : Tendsto hSeq atTop (𝓝 h))
    (hϑLim : Tendsto (fun n ↦ l1DistOnIoo T (ϑSeq n) ϑ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ truncRegOp d σ T α (ϑSeq n) (hSeq n)) atTop
      (𝓝 (truncRegOp d σ T α ϑ h)) := by
  have hJ1 : Tendsto (fun n ↦ truncRegOp d σ T α (ϑSeq n) (hSeq n - h)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : Tendsto (fun n ↦ (1 / α) * ‖hSeq n - h‖) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hh).const_mul (1 / α)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
      (fun _ ↦ norm_nonneg _) fun n ↦ norm_truncRegOp_apply_le σ T hα (ϑSeq n) (hSeq n - h)
  have hJ2 : Tendsto (fun n ↦ truncRegOp d σ T α (ϑSeq n) h) atTop
      (𝓝 (truncRegOp d σ T α ϑ h)) := by
    let m : ℕ → Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      fun n ↦ (memLp_indicator_inv_biParabolicKernel d σ T hα (ϑSeq n)).toLp _
    let m₀ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (memLp_indicator_inv_biParabolicKernel d σ T hα ϑ).toLp _
    simp_rw [truncRegOp_of_pos d σ T hα]
    refine tendsto_freqMultiplierLpCLM_apply (m := m) (m₀ := m₀) (C := 1 / α)
      (Eventually.of_forall fun n ↦
        norm_toLp_indicator_inv_biParabolicKernel_le d σ T hα (ϑSeq n)) ?_ h
    have hnull := measure_eq_zero_iff_ae_notMem.mp
      (volume_abs_biParabolicKernel_eq_zero hd hT hσ hα hϑ)
    have hcoe_seq := ae_all_iff.mpr fun n ↦
      (memLp_indicator_inv_biParabolicKernel d σ T hα (ϑSeq n)).coeFn_toLp
    filter_upwards [hnull, hcoe_seq,
      (memLp_indicator_inv_biParabolicKernel d σ T hα ϑ).coeFn_toLp] with z hz hmn hm0
    rw [hm0]
    exact (tendsto_indicator_inv_biParabolicKernel_of_ne hT hα hϑ hϑSeq hϑLim hz).congr
      fun n ↦ (hmn n).symm
  have hsum := hJ1.add hJ2
  rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [← map_add, sub_add_cancel]

/-! ### 4. Bounded frequency support, `H^s` regularity, and `I₃` stability bounds -/

/-- For `0 < T`, `0 < σ`, `0 < α`, and `ϑ` integrable on `(0, T)`, every frequency
`z ∈ truncFreqSet d σ T ϑ α` satisfies
`‖z‖ ≤ ((Real.exp (-1) * ∫ s in Set.Ioo 0 T, |ϑ s|) / α) ^ (1 / (2 * σ))`. -/
theorem norm_le_of_mem_truncFreqSet {d : ℕ} {σ T α : ℝ} {ϑ : ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hT : 0 < T) (hσ : 0 < σ) (hα : 0 < α)
    (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume) (hz : z ∈ truncFreqSet d σ T ϑ α) :
    ‖z‖ ≤ ((Real.exp (-1) * ∫ s in Set.Ioo 0 T, |ϑ s|) / α) ^ (1 / (2 * σ)) := by
  have hν : 0 ≤ ‖z‖ ^ (2 * σ) := Real.rpow_nonneg (norm_nonneg z) _
  have hmul : (‖z‖ ^ (2 * σ)) * α ≤ Real.exp (-1) * ∫ s in Set.Ioo 0 T, |ϑ s| :=
    (mul_le_mul_of_nonneg_left (mem_truncFreqSet_iff d σ T ϑ α z |>.mp hz).le hν).trans
      (mul_abs_biParabolicKernel_le hT hϑ hν)
  have hdiv : ‖z‖ ^ (2 * σ) ≤ (Real.exp (-1) * ∫ s in Set.Ioo 0 T, |ϑ s|) / α :=
    (le_div_iff₀ hα).mpr hmul
  calc
    ‖z‖ = (‖z‖ ^ (2 * σ)) ^ (1 / (2 * σ)) := by
      rw [← Real.rpow_mul (norm_nonneg z), mul_one_div_cancel (by positivity : 2 * σ ≠ 0),
        Real.rpow_one]
    _ ≤ ((Real.exp (-1) * ∫ s in Set.Ioo 0 T, |ϑ s|) / α) ^ (1 / (2 * σ)) :=
      Real.rpow_le_rpow hν hdiv (by positivity)

/-- For `0 < T`, `0 < σ`, `0 < α`, `s : ℝ`, and `ϑ` integrable on `(0, T)`, the regularized output
`truncRegOp d σ T α ϑ g` belongs to `H^s(ℝ^d)` for every `g ∈ L²(ℝ^d)`. -/
theorem memSobolevHs_truncRegOp {d : ℕ} {σ T α : ℝ} (hT : 0 < T) (hσ : 0 < σ) (hα : 0 < α)
    (s : ℝ) {ϑ : ℝ → ℝ} (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemSobolevHs d s (truncRegOp d σ T α ϑ g) := by
  rcases le_or_gt s 0 with hs | hs
  · exact (memSobolevHs_zero d _).mono hs
  · refine memSobolevHs_of_integrable ?_
    let u := truncRegOp d σ T α ϑ g
    let R : ℝ := ((Real.exp (-1) * ∫ t in Set.Ioo 0 T, |ϑ t|) / α) ^ (1 / (2 * σ))
    have hmeas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖z‖ ^ 2) ^ s * ‖(unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2)
        volume := by
      have hw : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) ^ s :=
        (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2).rpow_const
          fun z ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
      exact hw.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)
    have hint_dom : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          (1 + R ^ 2) ^ s * ‖(unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2)
        volume :=
      ((Lp.memLp (unitaryFourier d u)).integrable_norm_pow two_ne_zero).const_mul ((1 + R ^ 2) ^ s)
    refine hint_dom.mono' hmeas ?_
    filter_upwards [unitaryFourier_truncRegOp σ T hα ϑ g] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hmem : z ∈ truncFreqSet d σ T ϑ α
    · have hle : ‖z‖ ≤ R := norm_le_of_mem_truncFreqSet hT hσ hα hϑ hmem
      have hsq : 1 + ‖z‖ ^ 2 ≤ 1 + R ^ 2 :=
        add_le_add_right (pow_le_pow_left₀ (norm_nonneg z) hle 2) 1
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hsq hs.le) (sq_nonneg _)
    · have hzero : (unitaryFourier d u : EuclideanSpace ℝ (Fin d) → ℂ) z = 0 := by
        rw [hz, Set.indicator_of_notMem hmem]
      rw [hzero, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]

/-- Under a general polynomial decay bound `‖w‖ ^ a * |H_ψ(‖w‖^{2σ})| ≤ 2 * c₀` for `‖w‖ ≥ z₁` and
an `L¹(0, T)` perturbation bound `l1DistOnIoo T ψ ψTilde ≤ ε` with `ε * T < α`, every active
frequency `z ∈ truncFreqSet d σ T ψTilde α` satisfies
`‖z‖ ≤ max z₁ ((2 * c₀ / (α - ε * T)) ^ (1 / a))`. -/
theorem norm_le_of_mem_truncFreqSet_of_rpow_bound {d : ℕ} {σ T a z₁ c₀ ε α : ℝ}
    {ψ ψTilde : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hT : 0 < T) (ha : 0 < a) (hz₁ : 0 ≤ z₁) (hc₀ : 0 ≤ c₀)
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume)
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε) (hαε : ε * T < α)
    (hbound : ∀ w : EuclideanSpace ℝ (Fin d),
      z₁ ≤ ‖w‖ → ‖w‖ ^ a * |biParabolicKernel T ψ (‖w‖ ^ (2 * σ))| ≤ 2 * c₀)
    (hz : z ∈ truncFreqSet d σ T ψTilde α) :
    ‖z‖ ≤ max z₁ ((2 * c₀ / (α - ε * T)) ^ (1 / a)) := by
  rcases le_or_gt ‖z‖ z₁ with hle | hgt
  · exact hle.trans (le_max_left _ _)
  · refine le_max_of_le_right ?_
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hz₁ hgt
    have hν : 0 ≤ ‖z‖ ^ (2 * σ) := Real.rpow_nonneg hz_pos.le _
    have hdiff : |biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) -
        biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ))| ≤ ε * T := by
      calc
        |biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) - biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ))|
            ≤ T * l1DistOnIoo T ψ ψTilde := abs_biParabolicKernel_sub_le hT hψ hψTilde hν
        _ ≤ T * ε := mul_le_mul_of_nonneg_left hdist hT.le
        _ = ε * T := mul_comm T ε
    have hlow : α - ε * T ≤ |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| := by
      have htri := abs_sub_abs_le_abs_sub
        (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)))
        (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)))
      rw [abs_sub_comm] at htri
      linarith [mem_truncFreqSet_iff d σ T ψTilde α z |>.mp hz]
    have hsub_pos : 0 < α - ε * T := sub_pos.mpr hαε
    have hrpow_le : ‖z‖ ^ a ≤ 2 * c₀ / (α - ε * T) := by
      refine (le_div_iff₀ hsub_pos).mpr ?_
      exact (mul_le_mul_of_nonneg_left hlow (Real.rpow_pos_of_pos hz_pos a).le).trans
        (hbound z hgt.le)
    rw [one_div]
    exact (Real.le_rpow_inv_iff_of_pos hz_pos.le
      (div_nonneg (mul_nonneg zero_le_two hc₀) hsub_pos.le) ha).mpr hrpow_le

/-- General `H^s(ℝ^d)` data-perturbation stability estimate under a polynomial kernel-decay bound:
for `0 < T`, `0 < σ`, `0 < a`, `0 ≤ z₁`, `0 ≤ c₀`, `0 ≤ s`, `0 < α`, `l1DistOnIoo T ψ ψTilde ≤ ε`,
and `ε * T < α`,
`‖R_{α,ψTilde} h₁ - R_{α,ψTilde} h₂‖_{H^s}² ≤ (1 / α²) * (1 + max(z₁, (2c₀/(α - εT))^{1/a})²)^s *
‖h₁ - h₂‖²`. -/
theorem sobolevNorm_truncRegOp_sub_sq_le_of_rpow_bound {d : ℕ} {σ T a z₁ c₀ ε α s : ℝ}
    {ψ ψTilde : ℝ → ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (ha : 0 < a) (hz₁ : 0 ≤ z₁) (hc₀ : 0 ≤ c₀) (hs : 0 ≤ s)
    (hα : 0 < α) (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume)
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε) (hαε : ε * T < α)
    (hbound : ∀ z : EuclideanSpace ℝ (Fin d),
      z₁ ≤ ‖z‖ → ‖z‖ ^ a * |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ 2 * c₀)
    (h₁ h₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (sobolevNorm d s (truncRegOp d σ T α ψTilde h₁ - truncRegOp d σ T α ψTilde h₂)) ^ 2 ≤
      (1 / α ^ 2) * (1 + (max z₁ ((2 * c₀ / (α - ε * T)) ^ (1 / a))) ^ 2) ^ s * ‖h₁ - h₂‖ ^ 2 := by
  let g := h₁ - h₂
  let M : ℝ := max z₁ ((2 * c₀ / (α - ε * T)) ^ (1 / a))
  let C : ℝ := (1 / α ^ 2) * (1 + M ^ 2) ^ s
  rw [← map_sub]
  obtain ⟨hint_lhs, heq_lhs⟩ :=
    sobolevNorm_sq_eq_integral (memSobolevHs_truncRegOp hT hσ hα s hψTilde g)
  obtain ⟨hint_g, heq_g⟩ := sobolevNorm_sq_eq_integral (memSobolevHs_zero d g)
  simp only [sobolevNorm_zero, Real.rpow_zero, one_mul] at hint_g heq_g
  rw [heq_lhs, heq_g, ← integral_const_mul]
  refine integral_mono_ae hint_lhs (hint_g.const_mul C) ?_
  filter_upwards [unitaryFourier_truncRegOp σ T hα ψTilde g] with z hz
  rw [hz]
  by_cases hmem : z ∈ truncFreqSet d σ T ψTilde α
  · rw [Set.indicator_of_mem hmem, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow]
    have hzM : ‖z‖ ≤ M :=
      norm_le_of_mem_truncFreqSet_of_rpow_bound hT ha hz₁ hc₀ hψ hψTilde hdist hαε hbound hmem
    have hw_le : (1 + ‖z‖ ^ 2) ^ s ≤ (1 + M ^ 2) ^ s :=
      Real.rpow_le_rpow (by positivity)
        (add_le_add_right (pow_le_pow_left₀ (norm_nonneg z) hzM 2) 1) hs
    have hK_gt : α < |biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ))| :=
      mem_truncFreqSet_iff d σ T ψTilde α z |>.mp hmem
    have hdiv_le : ‖(unitaryFourier d g : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 /
        |biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ))| ^ 2 ≤
        (1 / α ^ 2) * ‖(unitaryFourier d g : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (pow_pos hα 2) (pow_le_pow_left₀ hα.le hK_gt.le 2))
        (sq_nonneg _)
    calc
      (1 + ‖z‖ ^ 2) ^ s * (‖(unitaryFourier d g : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 /
          |biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ))| ^ 2)
          ≤ (1 + M ^ 2) ^ s *
              ((1 / α ^ 2) * ‖(unitaryFourier d g : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2) :=
            mul_le_mul hw_le hdiv_le (by positivity) (by positivity)
      _ = C * ‖(unitaryFourier d g : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 := by
            dsimp only [C]; ring
  · rw [Set.indicator_of_notMem hmem, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity

/-- Canonical `H^s(ℝ^d)` data-perturbation stability estimate using the unconditional `O(ν⁻¹)`
kernel decay (`a = 2 * σ`, `z₁ = 0`, `2 * c₀ = e⁻¹ ‖ψ‖_{L¹(0,T)}`). -/
theorem sobolevNorm_truncRegOp_sub_sq_le {d : ℕ} {σ T ε α s : ℝ} {ψ ψTilde : ℝ → ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (hs : 0 ≤ s) (hα : 0 < α)
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume)
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε) (hαε : ε * T < α)
    (h₁ h₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (sobolevNorm d s (truncRegOp d σ T α ψTilde h₁ - truncRegOp d σ T α ψTilde h₂)) ^ 2 ≤
      (1 / α ^ 2) *
        (1 + ((Real.exp (-1) * ∫ t in Set.Ioo 0 T, |ψ t|) / (α - ε * T)) ^ (1 / σ)) ^ s *
          ‖h₁ - h₂‖ ^ 2 := by
  let I : ℝ := Real.exp (-1) * ∫ t in Set.Ioo 0 T, |ψ t|
  have hI : 0 ≤ I :=
    mul_nonneg (Real.exp_pos (-1)).le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
  have hgen := sobolevNorm_truncRegOp_sub_sq_le_of_rpow_bound hT hσ
    (by positivity : 0 < 2 * σ) le_rfl (div_nonneg hI zero_le_two) hs hα hψ hψTilde hdist hαε
    (fun z _ ↦ by
      have hle := mul_abs_biParabolicKernel_le hT hψ (Real.rpow_nonneg (norm_nonneg z) (2 * σ))
      linarith)
    h₁ h₂
  have h2half : 2 * (I / 2) = I := mul_div_cancel₀ I two_ne_zero
  have hQ : 0 ≤ I / (α - ε * T) := div_nonneg hI (sub_pos.mpr hαε).le
  have hmax : (max (0 : ℝ) ((2 * (I / 2) / (α - ε * T)) ^ (1 / (2 * σ)))) ^ 2 =
      (I / (α - ε * T)) ^ (1 / σ) := by
    rw [h2half, max_eq_right (Real.rpow_nonneg hQ _),
      ← Real.rpow_natCast ((I / (α - ε * T)) ^ (1 / (2 * σ))) 2,
      ← Real.rpow_mul hQ]
    congr 1
    ring
  rwa [hmax] at hgen

end Papers.arxiv_2509_24470

end
