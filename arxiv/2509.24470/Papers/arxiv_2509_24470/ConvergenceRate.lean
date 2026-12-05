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
   authors is implied. See Papers/arxiv-2509.24470/README.md. -/

public import Papers.arxiv_2509_24470.ZeroSetEstimates
public import Papers.arxiv_2509_24470.ErrorDecomposition

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Convergence Rate of Truncated Regularization in `H^s(ℝ^d)`

Formalizes Section 5 of `arXiv:2509.24470v1`: inner and outer frequency sublevel integral bounds,
the sharp `H^s(ℝ^d)` convergence rate for all `σ > 0` and `s ∈ [0, γ]`, the literal source-formula
corollary for `1 / 2 ≤ σ ∨ s = 0`, and a non-degenerate counterexample when `0 < σ < 1 / 2`.

## Main declarations
* `rateExponent`, `rateAlpha`, `paperRateAlpha`, `measure_supportTimeSet_pos_of_tendsto_ne_zero`,
  `setIntegral_innerSublevelSet_le`, `setIntegral_innerSublevelSet_le_of_l1DistOnIoo_le`,
  `setIntegral_outerSublevelSet_le`, `exists_rate_of_sublevel_bounds`,
  `exists_rate_under_endpoint_asymptotics`, `exists_paper_rate_of_sublevel_bounds`,
  `exists_paper_rate_under_endpoint_asymptotics`, `exists_counterexample_paper_rate`.

## Source correspondence
Section 5 (`DDT-source_bulletin-Duy-04-09-20h30.tex`, lines 858–962).

## Formalization notes
* **Missing `2σ` factor in the high-frequency stability exponent of the Section 5 rate theorem**
  (`arXiv:2509.24470v1`, `DDT-source_bulletin-Duy-04-09-20h30.tex`, Remark 5.1(ii) line 747 vs.
  lines 880–890 and 938): Remark 5.1(ii) notes `\label{H-lemma}` gives `\eqref{H-upper-bound}` with
  `a = 2σ(2 - θ)` (`exists_rpow_mul_abs_biParabolicKernel_le`), whereas line 938 substitutes
  `a = 2 - θ` into `\eqref{I3-general}`, omitting `2σ` in `s / (2σ(2 - θ))` inside `α(ε)` and
  `2b / (1 + s / (2σ(2 - θ)) + b)`. With `a = 2σ(2 - θ)`, `rateAlpha` gives the sharp rate for all
  `σ > 0` (`exists_rate_under_endpoint_asymptotics`); for `1 / 2 ≤ σ ∨ s = 0`, `paperRateAlpha`
  gives the literal rate (`exists_paper_rate_under_endpoint_asymptotics`); for `0 < σ < 1 / 2` and
  `0 < s ≤ γ` (within `0 < σ ≤ 1`, line 96), `paperRateAlpha` fails on admissible non-degenerate
  data (`exists_counterexample_paper_rate`). -/

public section
noncomputable section
namespace Papers.arxiv_2509_24470
open MeasureTheory Set Filter
open scoped ENNReal Topology SchwartzMap ContDiff
/-! ### 1. Rate parameters and endpoint support nonvanishing -/
/-- Balancing rate exponent `b = min (β * (q - 2) / (2 * q)) ((γ - s) / (2 * σ * (2 - θ)))`. -/
def rateExponent (β q γ s σ θ : ℝ) : ℝ := min (β * (q - 2) / (2 * q)) ((γ - s) / (2 * σ * (2 - θ)))
/-- Definitional unfolding of `rateExponent`. -/
theorem rateExponent_def (β q γ s σ θ : ℝ) :
    rateExponent β q γ s σ θ = min (β * (q - 2) / (2 * q)) ((γ - s) / (2 * σ * (2 - θ))) := by rfl
/-- Sharp truncation threshold `α(ε) = ε ^ (1 / (1 + s / (2 * σ * (2 - θ)) + b))`. -/
def rateAlpha (s σ θ b ε : ℝ) : ℝ := ε ^ (1 / (1 + s / (2 * σ * (2 - θ)) + b))
/-- Definitional unfolding of `rateAlpha`. -/
theorem rateAlpha_def (s σ θ b ε : ℝ) :
    rateAlpha s σ θ b ε = ε ^ (1 / (1 + s / (2 * σ * (2 - θ)) + b)) := by rfl
/-- Literal source truncation threshold `α_paper(ε) = ε ^ (1 / (1 + s / (2 - θ) + b))`. -/
def paperRateAlpha (s θ b ε : ℝ) : ℝ := ε ^ (1 / (1 + s / (2 - θ) + b))
/-- Definitional unfolding of `paperRateAlpha`. -/
theorem paperRateAlpha_def (s θ b ε : ℝ) :
    paperRateAlpha s θ b ε = ε ^ (1 / (1 + s / (2 - θ) + b)) := by rfl

private lemma eventually_nhdsGT_zero {P : ℝ → Prop} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, P ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp h; exact ⟨δ, hδ_pos, fun ε hε ↦ hδ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2, hε.1⟩⟩
/-- Nonzero endpoint asymptotics `τ ^ θ * ψ (T - τ) → p_T ≠ 0` as `τ → 0⁺` imply that
`supportTimeSet T ψ` has positive Lebesgue measure. -/
theorem measure_supportTimeSet_pos_of_tendsto_ne_zero {T θ p_T : ℝ} (hT : 0 < T) (hp_T : p_T ≠ 0)
    {ψ : ℝ → ℝ} (hlim : Tendsto (fun τ ↦ τ ^ θ * ψ (T - τ)) (𝓝[>] 0) (𝓝 p_T)) :
    0 < volume (supportTimeSet T ψ) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := eventually_nhdsGT_zero <| by
    filter_upwards [Ioo_mem_nhdsGT hT, hlim.eventually_ne hp_T] with τ h1 h2 using And.intro h1 h2
  have hsub : Set.Ioo (T - min T δ) T ⊆ supportTimeSet T ψ := fun s hs ↦ by
    obtain ⟨hτ_Ioo, hne⟩ := hδ (T - s) ⟨sub_pos.mpr hs.2,
      (by linarith [hs.1] : T - s < min T δ).trans_le (min_le_right T δ)⟩
    rw [sub_sub_cancel] at hne; exact (mem_supportTimeSet_iff T ψ s).mpr
      ⟨by linarith [hτ_Ioo.2], hs.2, fun h0 ↦ hne (by rw [h0, mul_zero])⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_sub_cancel]; exact ENNReal.ofReal_pos.mpr (lt_min hT hδ_pos)

/-! ### 2. Inner and outer frequency sublevel integral estimates -/
section SublevelIntegrals
variable {d : ℕ} {σ T θ p_T h₀ ρ₀ C₀ β α ε s γ p : ℝ} {ψ ψTilde : ℝ → ℝ}
  {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
private lemma setIntegral_norm_sq_le_volume_rpow_mul_eLpNorm_sq
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hvol : volume B < ⊤) {q : ℝ}
    (hq : 2 < q) {F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hFq : MemLp F (ENNReal.ofReal q) volume) : ∫ z in B, ‖(F : _ → ℂ) z‖ ^ 2 ≤
      ((volume B).toReal) ^ ((q - 2) / q) * ((eLpNorm F (ENNReal.ofReal q) volume).toReal) ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have hqm2_pos : 0 < q - 2 := sub_pos.mpr hq; let p₁ : ℝ := q / (q - 2); let p₂ : ℝ := q / 2
  have hpq : p₁.HolderConjugate p₂ := Real.holderConjugate_iff.mpr ⟨(one_lt_div hqm2_pos).mpr
    (by linarith), by dsimp [p₁, p₂]; field_simp [hq_pos.ne', hqm2_pos.ne']; ring⟩
  let u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := B.indicator 1
  let v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦ ‖(F : _ → ℂ) z‖ₑ ^ (2 : ℝ)
  have hu_meas : AEMeasurable u volume := (measurable_const.indicator hB).aemeasurable
  have hv_meas : AEMeasurable v volume := by
    simpa only [v, ENNReal.rpow_two] using ((Lp.aestronglyMeasurable F).eNorm.pow_const 2)
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hu_meas hv_meas
  have hint := (Lp.memLp F).integrable_norm_pow two_ne_zero
  have hlhs : ENNReal.ofReal (∫ z in B, ‖(F : _ → ℂ) z‖ ^ 2) = ∫⁻ z, (u * v) z ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hint.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _),
      show u * v = B.indicator v by ext z; by_cases hz : z ∈ B <;> simp [u, v, hz],
      lintegral_indicator hB]; exact lintegral_congr fun z ↦ by
      rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, ← ENNReal.rpow_natCast]; rfl
  have hrhs1 : (∫⁻ z, u z ^ p₁ ∂volume) ^ (1 / p₁) = (volume B) ^ ((q - 2) / q) := by
    have h0 := ENNReal.zero_rpow_of_pos (div_pos hq_pos hqm2_pos)
    rw [show (fun z ↦ u z ^ p₁) = B.indicator 1 by
      ext z; by_cases hz : z ∈ B <;> simp [u, p₁, hz, h0], lintegral_indicator_one hB, one_div_div]
  have hrhs2 : (∫⁻ z, v z ^ p₂ ∂volume) ^ (1 / p₂) =
      (eLpNorm F (ENNReal.ofReal q) volume) ^ (2 : ℝ) := by
    rw [show (fun z ↦ v z ^ p₂) = fun z ↦ ‖(F : _ → ℂ) z‖ₑ ^ q by
      ext z; dsimp only [v, p₂]; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ two_ne_zero],
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable F), ENNReal.toReal_ofReal hq_pos.le,
      ← ENNReal.rpow_mul]; congr 1; dsimp [p₂]; field_simp [hq_pos.ne']
  rw [← hlhs, hrhs1, hrhs2] at hhold
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (div_pos hqm2_pos hq_pos).le hvol.ne) (ENNReal.rpow_ne_top_of_nonneg zero_le_two
      hFq.eLpNorm_ne_top)) hhold
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg hB fun _ _ ↦ sq_nonneg _), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, Real.rpow_two] at htoReal

/-- Inner frequency sublevel integral bound via Hausdorff–Young and Hölder's inequality. -/
theorem setIntegral_innerSublevelSet_le (hh₀ : 0 ≤ h₀) (hσ : 0 < σ) (hs : 0 ≤ s)
    (hp : p ∈ Set.Ioo (1 : ℝ) 2) (hf_lp : MemLp f (ENNReal.ofReal p) volume)
    (hvol : volume (innerSublevelSet d σ T ψTilde h₀ α) < ⊤) :
    let q := p / (p - 1); let B := innerSublevelSet d σ T ψTilde h₀ α
    ∫ z in B, (1 + ‖z‖ ^ 2) ^ s * ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 ≤
      (1 + h₀ ^ (1 / σ)) ^ s * ((volume B).toReal) ^ ((q - 2) / q) *
        ((eLpNorm f (ENNReal.ofReal p) volume).toReal) ^ 2 := by
  intro q B; have hB : MeasurableSet B := measurableSet_innerSublevelSet d σ T ψTilde h₀ α
  have hq : 2 < q := (lt_div_iff₀ (sub_pos.mpr hp.1)).mpr (by linarith [hp.1, hp.2])
  let W : ℝ := (1 + h₀ ^ (1 / σ)) ^ s; let F := unitaryFourier d f
  have hW_nn : 0 ≤ W := Real.rpow_nonneg (by linarith [Real.rpow_nonneg hh₀ (1 / σ)]) s
  have hint_sq := (Lp.memLp F).integrable_norm_pow two_ne_zero
  have hpt : ∀ z ∈ B, (1 + ‖z‖ ^ 2) ^ s * ‖(F : _ → ℂ) z‖ ^ 2 ≤ W * ‖(F : _ → ℂ) z‖ ^ 2 :=
    fun z hz ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (add_le_add_right (norm_sq_le_of_mem_innerSublevelSet hσ hz) 1) hs) (sq_nonneg _)
  have hw : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) ^ s :=
    (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2).rpow_const
      fun _ ↦ Or.inl (by positivity : (0 : ℝ) < _).ne'
  have hint_lhs : IntegrableOn (fun z ↦ (1 + ‖z‖ ^ 2) ^ s * ‖(F : _ → ℂ) z‖ ^ 2) B volume := by
    refine (hint_sq.const_mul W).integrableOn.mono'
      (hw.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable F).norm.pow 2)).restrict ?_
    filter_upwards [ae_restrict_mem hB] with z hz
    rw [Real.norm_of_nonneg (by positivity)]; exact hpt z hz
  have hstep1 : _ ≤ W * ∫ z in B, ‖(F : _ → ℂ) z‖ ^ 2 := (integral_const_mul W _).symm ▸
    setIntegral_mono_on hint_lhs (hint_sq.const_mul W).integrableOn hB hpt
  have hhold := setIntegral_norm_sq_le_volume_rpow_mul_eLpNorm_sq hB hvol hq
    (memLp_unitaryFourier_of_mem_Ioo hp hf_lp)
  refine (hstep1.trans (mul_le_mul_of_nonneg_left hhold hW_nn)).trans ?_; rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg
    (lpNorm_unitaryFourier_le_of_mem_Ioo hp hf_lp) 2)
    (mul_nonneg hW_nn (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- Perturbed inner frequency sublevel integral bound on `B_{ψTilde}(α) ⊆ B_ψ(α + ε T)`. -/
theorem setIntegral_innerSublevelSet_le_of_l1DistOnIoo_le (hT : 0 < T) (hh₀ : 0 ≤ h₀) (hσ : 0 < σ)
    (hC₀ : 0 ≤ C₀) (hs : 0 ≤ s) (hp : p ∈ Set.Ioo (1 : ℝ) 2)
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume)
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε) (hρ_mem : α + ε * T ∈ Set.Ioo 0 ρ₀)
    (hinner : ∀ ρ ∈ Set.Ioo 0 ρ₀, volume (innerSublevelSet d σ T ψ h₀ ρ) < ⊤ ∧
      (volume (innerSublevelSet d σ T ψ h₀ ρ)).toReal ≤ C₀ * ρ ^ β)
    (hf_lp : MemLp f (ENNReal.ofReal p) volume) :
    let q := p / (p - 1); let B := innerSublevelSet d σ T ψTilde h₀ α
    ∫ z in B, (1 + ‖z‖ ^ 2) ^ s * ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 ≤
      (1 + h₀ ^ (1 / σ)) ^ s * C₀ ^ ((q - 2) / q) * (α + ε * T) ^ (β * (q - 2) / q) *
        ((eLpNorm f (ENNReal.ofReal p) volume).toReal) ^ 2 := by
  intro q B; obtain ⟨hfin, hvol_le⟩ := hinner (α + ε * T) hρ_mem
  have hsub := innerSublevelSet_subset_of_l1DistOnIoo_le (d := d) (σ := σ) (h₀ := h₀) (α := α)
    hT hψ hψTilde hdist
  have hq : 2 < q := (lt_div_iff₀ (sub_pos.mpr hp.1)).mpr (by linarith [hp.1, hp.2])
  have hrpow_le : ((volume B).toReal) ^ ((q - 2) / q) ≤
      C₀ ^ ((q - 2) / q) * (α + ε * T) ^ (β * (q - 2) / q) :=
    (Real.rpow_le_rpow ENNReal.toReal_nonneg ((ENNReal.toReal_mono hfin.ne
      (measure_mono hsub)).trans hvol_le) (div_nonneg (by linarith) (by linarith))).trans_eq <| by
        rw [Real.mul_rpow hC₀ (Real.rpow_nonneg hρ_mem.1.le β), ← Real.rpow_mul hρ_mem.1.le,
          mul_div_assoc]
  refine (setIntegral_innerSublevelSet_le hh₀ hσ hs hp hf_lp
    ((measure_mono hsub).trans_lt hfin)).trans ?_
  rw [mul_assoc ((1 + h₀ ^ (1 / σ)) ^ s) (C₀ ^ ((q - 2) / q))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le
    (Real.rpow_nonneg (by linarith [Real.rpow_nonneg hh₀ (1 / σ)]) s)) (sq_nonneg _)

/-- Outer frequency sublevel integral bound on `C_{ψTilde}(α) ⊆ C_ψ(α + ε T)` for `s ≤ γ`. -/
theorem setIntegral_outerSublevelSet_le (hT : 0 < T) (hσ : 0 < σ) (hθ : θ < 2) (hp_T : p_T ≠ 0)
    (hh₀ : 0 < h₀) (hρ : 0 < α + ε * T) (hsγ : s ≤ γ) (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume) (hdist : l1DistOnIoo T ψ ψTilde ≤ ε)
    (hlow : ∀ ν ≥ h₀, (1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤
      |biParabolicKernel T ψ ν|) (hf_sob : MemSobolevHs d γ f) :
    let C := outerSublevelSet d σ T ψTilde h₀ α
    ∫ z in C, (1 + ‖z‖ ^ 2) ^ s * ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 ≤
      (outerCutoffConst σ θ p_T) ^ (2 * (s - γ)) *
        (α + ε * T) ^ ((γ - s) / (σ * (2 - θ))) * (sobolevNorm d γ f) ^ 2 := by
  intro C; let C₁ : ℝ := outerCutoffConst σ θ p_T
  have hC₁_pos : 0 < C₁ := outerCutoffConst_pos hθ hp_T
  let R : ℝ := C₁ * (α + ε * T) ^ (-1 / (2 * σ * (2 - θ)))
  have hR_pos : 0 < R := mul_pos hC₁_pos (Real.rpow_pos_of_pos hρ _)
  let K : ℝ := C₁ ^ (2 * (s - γ)) * (α + ε * T) ^ ((γ - s) / (σ * (2 - θ)))
  have hR_pow : (R ^ 2) ^ (s - γ) = K := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le, show (2 : ℕ) * (s - γ) = 2 * (s - γ) by
      push_cast; ring, Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le]
    congr 2; field_simp [hσ.ne', (by linarith : 2 - θ ≠ 0)]; ring
  have hsub1 := outerSublevelSet_subset_of_l1DistOnIoo_le (d := d) (σ := σ) (h₀ := h₀) (α := α)
    hT hψ hψTilde hdist
  have hsub2 := outerSublevelSet_subset (d := d) (T := T) hσ hθ hp_T hh₀ hρ hlow
  obtain ⟨hint_γ, heq_γ⟩ := sobolevNorm_sq_eq_integral hf_sob
  obtain ⟨hint_s, _⟩ := sobolevNorm_sq_eq_integral (hf_sob.mono hsγ)
  have hpt : ∀ z ∈ C, (1 + ‖z‖ ^ 2) ^ s * ‖(unitaryFourier d f : _ → ℂ) z‖ ^ 2 ≤
      K * ((1 + ‖z‖ ^ 2) ^ γ * ‖(unitaryFourier d f : _ → ℂ) z‖ ^ 2) := fun z hz ↦ by
    have hRsq := (pow_le_pow_left₀ hR_pos.le (hsub2 (hsub1 hz)) 2).trans
      (le_add_of_nonneg_left zero_le_one)
    rw [show (1 + ‖z‖ ^ 2) ^ s = (1 + ‖z‖ ^ 2) ^ (s - γ) * (1 + ‖z‖ ^ 2) ^ γ by
      rw [← Real.rpow_add (by positivity), sub_add_cancel], mul_assoc]
    exact mul_le_mul_of_nonneg_right (hR_pow ▸ Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hR_pos)
      hRsq (sub_nonpos.mpr hsγ)) (by positivity)
  rw [heq_γ, ← integral_const_mul]
  exact (setIntegral_mono_on hint_s.integrableOn (hint_γ.const_mul K).integrableOn
    (measurableSet_outerSublevelSet d σ T ψTilde h₀ α) hpt).trans
    (setIntegral_le_integral (hint_γ.const_mul K) (ae_of_all _ fun _ ↦ by positivity))
end SublevelIntegrals

/-! ### 3. Sharp `H^s(ℝ^d)` convergence rate and `1 / 2 ≤ σ ∨ s = 0` corollary -/
private lemma tendsto_rpow_nhdsGT_zero {u : ℝ} (hu : 0 < u) :
    Tendsto (fun ε : ℝ ↦ ε ^ u) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousWithinAt (fun ε : ℝ ↦ ε ^ u) (Set.Ioi 0) 0 :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hu.le).continuousWithinAt
  simpa [Real.zero_rpow hu.ne'] using hc.tendsto
section ConvergenceRate
variable {d : ℕ} {σ T P θ p_T h₀ β ρ₀ C₀ p γ s : ℝ} {ψ : ℝ → ℝ} {ψTilde : ℝ → ℝ → ℝ}
  {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
  {hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
private lemma i3_rpow_weight_le {a z₁ c₀ κ b ε : ℝ} (ha : 0 < a) (hc₀ : 0 < c₀) (hs : 0 ≤ s)
    (hκ_ge : s / a ≤ κ) (hD : 0 < 1 + κ + b) (hε : 0 < ε) (hT : 0 < T)
    (hα_lt_one : ε ^ (1 / (1 + κ + b)) < 1) (hεT_lt : ε * T < ε ^ (1 / (1 + κ + b)) / 2) :
    let α := ε ^ (1 / (1 + κ + b))
    (1 / α ^ 2) * (1 + (max z₁ ((2 * c₀ / (α - ε * T)) ^ (1 / a))) ^ 2) ^ s * ε ^ 2 ≤
      (1 + z₁ ^ 2 + (4 * c₀) ^ (2 / a)) ^ s * ε ^ (2 * b / (1 + κ + b)) := by
  intro α; have hα_pos : 0 < α := Real.rpow_pos_of_pos hε _
  have hsub_pos : 0 < α - ε * T := by linarith
  have hεT_pos : 0 < ε * T := mul_pos hε hT; let u : ℝ := (2 * c₀ / (α - ε * T)) ^ (1 / a)
  have hu_sq : u ^ 2 ≤ (4 * c₀) ^ (2 / a) * α ^ (-2 / a) := by
    have hdiv : 2 * c₀ / (α - ε * T) ≤ 4 * c₀ * α⁻¹ := (div_le_div_of_nonneg_left (by positivity)
      (half_pos hα_pos) (by linarith)).trans_eq (by field_simp [hα_pos.ne']; ring)
    rw [show u ^ 2 = (2 * c₀ / (α - ε * T)) ^ (2 / a) by
      dsimp only [u]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring]
    exact (Real.rpow_le_rpow (by positivity) hdiv (div_pos zero_lt_two ha).le).trans_eq <| by
      rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr hα_pos.le), ← Real.rpow_neg_one α,
        ← Real.rpow_mul hα_pos.le]; congr 2; ring
  have hmax_sq : (max z₁ u) ^ 2 ≤ z₁ ^ 2 + u ^ 2 := by
    rcases le_total z₁ u with hm | hm <;> [rw [max_eq_right hm]; rw [max_eq_left hm]] <;>
      linarith [sq_nonneg z₁, sq_nonneg u]
  have h1_le_rpow : 1 ≤ α ^ (-2 / a) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hα_pos hα_lt_one.le
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) ha.le)
  have h4c_pos : 0 < (4 * c₀) ^ (2 / a) := Real.rpow_pos_of_pos (by positivity) _
  let K : ℝ := 1 + z₁ ^ 2 + (4 * c₀) ^ (2 / a); have hK_pos : 0 < K := by dsimp only [K]; positivity
  have h1K_sq : 1 + (max z₁ u) ^ 2 ≤ K * α ^ (-2 / a) := by dsimp only [K]; nlinarith [sq_nonneg z₁]
  have hw_eq : (K * α ^ (-2 / a)) ^ s = K ^ s * α ^ (-2 * (s / a)) := by
    rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hα_pos.le _), ← Real.rpow_mul hα_pos.le]
    congr 2; ring
  have hw_s : _ ≤ K ^ s * α ^ (-2 * κ) := ((Real.rpow_le_rpow (by positivity) h1K_sq hs).trans_eq
    hw_eq).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hα_pos hα_lt_one.le
      (by linarith)) (Real.rpow_nonneg hK_pos.le s))
  have htail : (1 / α ^ 2) * α ^ (-2 * κ) * ε ^ 2 = ε ^ (2 * b / (1 + κ + b)) := by
    rw [show 1 / α ^ 2 = α ^ (-2 : ℝ) by
      rw [one_div, ← Real.rpow_natCast α 2, ← Real.rpow_neg hα_pos.le]; norm_num,
      ← Real.rpow_add hα_pos, ← Real.rpow_natCast ε 2]; dsimp only [α]
    rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]; congr 1; field_simp [hD.ne']; ring
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_s (by positivity))
    (sq_nonneg _)).trans_eq (by rw [← htail]; ring)
section SublevelRate
variable (hσ : 0 < σ) (hT : 0 < T) (hθ : θ < 2) (hp_T : p_T ≠ 0) (hh₀ : 0 < h₀) (hβ : 0 < β)
  (hρ₀ : 0 < ρ₀) (hC₀ : 0 < C₀) (hp : p ∈ Set.Ioo (1 : ℝ) 2) (hγ : 0 < γ)
  (hs : s ∈ Set.Icc (0 : ℝ) γ) (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
  (htwo : ∀ ν ≥ h₀, (1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤ |biParabolicKernel T ψ ν| ∧
    |biParabolicKernel T ψ ν| ≤ 2 * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)|)
  (hinner : ∀ ρ ∈ Set.Ioo 0 ρ₀, volume (innerSublevelSet d σ T ψ h₀ ρ) < ⊤ ∧
    (volume (innerSublevelSet d σ T ψ h₀ ρ)).toReal ≤ C₀ * ρ ^ β)
  (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume ∧
    l1DistOnIoo T ψ (ψTilde ε) + ‖h - hTilde ε‖ ≤ ε)
  (hf_lp : MemLp f (ENNReal.ofReal p) volume) (hf_sob : MemSobolevHs d γ f)
  (hsol : forwardOp d σ T ψ f = h)
include hσ hT hθ hp_T hh₀ hβ hρ₀ hC₀ hp hγ hs hψ htwo hinner hdata hf_lp hf_sob hsol
private lemma exists_rate_of_exponent_ge {κ : ℝ} (hκ : s / (2 * σ * (2 - θ)) ≤ κ) :
    let q := p / (p - 1); let b := rateExponent β q γ s σ θ; ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      MemSobolevHs d s (f - truncRegOp d σ T (ε ^ (1 / (1 + κ + b))) (ψTilde ε) (hTilde ε)) ∧
      (sobolevNorm d s (f - truncRegOp d σ T (ε ^ (1 / (1 + κ + b))) (ψTilde ε) (hTilde ε))) ^ 2 ≤
        C * ε ^ (2 * b / (1 + κ + b)) := by
  intro q b; let a : ℝ := 2 * σ * (2 - θ); have ha : 0 < a := mul_pos (by positivity) (by linarith)
  have hq : 2 < q := (lt_div_iff₀ (sub_pos.mpr hp.1)).mpr (by linarith [hp.1, hp.2])
  have hb_def : b = min (β * (q - 2) / (2 * q)) ((γ - s) / a) := rateExponent_def β q γ s σ θ
  have hb_nn : 0 ≤ b := hb_def ▸ le_min (div_nonneg (mul_nonneg hβ.le (by linarith))
    (by positivity)) (div_nonneg (sub_nonneg.mpr hs.2) ha.le)
  let D : ℝ := 1 + κ + b; have hκ_nn : 0 ≤ κ := (div_nonneg hs.1 ha.le).trans hκ
  have hD_gt_one : 1 < D := (eq_or_lt_of_le hs.1).elim
    (fun _ ↦ by dsimp only [D]; linarith [show 0 < b from hb_def ▸ lt_min (div_pos
      (mul_pos hβ (by linarith)) (by positivity)) (div_pos (by linarith) ha)])
    (fun hs_pos ↦ by dsimp only [D]; linarith [(div_pos hs_pos ha).trans_le hκ])
  let r : ℝ := 1 / D; have hD_pos : 0 < D := zero_lt_one.trans hD_gt_one
  have hr_pos : 0 < r := one_div_pos.mpr hD_pos
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr ((div_lt_one hD_pos).mpr hD_gt_one)
  let c₀ : ℝ := |p_T * Real.Gamma (2 - θ)|; let z₁ : ℝ := h₀ ^ (1 / (2 * σ))
  have hc₀_pos : 0 < c₀ := abs_pos.mpr (mul_ne_zero hp_T (Real.Gamma_pos_of_pos (by linarith)).ne')
  have hz₁_pos : 0 < z₁ := Real.rpow_pos_of_pos hh₀ _
  have hker_rpow : ∀ z : EuclideanSpace ℝ (Fin d), z₁ ≤ ‖z‖ →
      ‖z‖ ^ a * |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ 2 * c₀ := fun z hz ↦ by
    have hz_pos : 0 < ‖z‖ := hz₁_pos.trans_le hz; have hν_ge : h₀ ≤ ‖z‖ ^ (2 * σ) := by
      have hpow := Real.rpow_le_rpow hz₁_pos.le hz (by positivity : 0 ≤ 2 * σ)
      rwa [show z₁ ^ (2 * σ) = h₀ by dsimp only [z₁]; rw [← Real.rpow_mul hh₀.le,
        one_div_mul_cancel (by positivity), Real.rpow_one]] at hpow
    have hcancel : ‖z‖ ^ a * (‖z‖ ^ (2 * σ)) ^ (θ - 2) = 1 := by
      rw [← Real.rpow_mul hz_pos.le, ← Real.rpow_add hz_pos,
        show a + 2 * σ * (θ - 2) = 0 by dsimp only [a]; ring, Real.rpow_zero]
    exact (mul_le_mul_of_nonneg_left (htwo _ hν_ge).2 (Real.rpow_nonneg hz_pos.le _)).trans_eq
      (by rw [show ‖z‖ ^ a * (2 * (‖z‖ ^ (2 * σ)) ^ (θ - 2) * c₀) =
        2 * c₀ * (‖z‖ ^ a * (‖z‖ ^ (2 * σ)) ^ (θ - 2)) by ring, hcancel, mul_one])
  let A_in : ℝ := (1 + h₀ ^ (1 / σ)) ^ s * C₀ ^ ((q - 2) / q) *
    ((eLpNorm f (ENNReal.ofReal p) volume).toReal) ^ 2
  let A_out : ℝ := (outerCutoffConst σ θ p_T) ^ (2 * (s - γ)) * (sobolevNorm d γ f) ^ 2
  let C_3 : ℝ := (1 + z₁ ^ 2 + (4 * c₀) ^ (2 / a)) ^ s
  let C_tot : ℝ := 2 * (T ^ 2 * (sobolevNorm d s f) ^ 2 + A_in * 2 ^ (2 * b) +
    A_out * 2 ^ (2 * b) + C_3) + 1; have h0_pow : 0 ≤ h₀ ^ (1 / σ) := Real.rpow_nonneg hh₀.le _
  have hcut_pos : 0 < outerCutoffConst σ θ p_T := outerCutoffConst_pos hθ hp_T
  have h4c_pos : 0 < (4 * c₀) ^ (2 / a) := Real.rpow_pos_of_pos (by positivity) _
  have hAin_nn : 0 ≤ A_in := by dsimp only [A_in]; positivity
  have hAout_nn : 0 ≤ A_out := by dsimp only [A_out]; positivity
  have hC3_nn : 0 ≤ C_3 := by dsimp only [C_3]; positivity
  refine ⟨C_tot, by dsimp only [C_tot]; positivity, eventually_nhdsGT_zero ?_⟩
  filter_upwards [hdata, Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_rpow_nhdsGT_zero hr_pos).eventually (gt_mem_nhds (half_pos hρ₀)),
    (tendsto_rpow_nhdsGT_zero hr_pos).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    ((tendsto_rpow_nhdsGT_zero h1mr_pos).const_mul T).eventually
      (gt_mem_nhds (by simp : T * 0 < (1 / 2 : ℝ)))] with ε
      ⟨hψTilde, hsum_err⟩ hε hα_ρ₀ hα_half hT_ratio
  let α : ℝ := ε ^ r; have hα_pos : 0 < α := Real.rpow_pos_of_pos hε.1 r
  have hεT_lt : ε * T < α / 2 := by have hpow_eq : T * ε ^ (1 - r) * α = ε * T := by
                                      dsimp only [α]; rw [mul_assoc, ← Real.rpow_add hε.1,
                                        sub_add_cancel, Real.rpow_one, mul_comm]
                                    linarith [mul_lt_mul_of_pos_right hT_ratio hα_pos]
  have hεT_pos : 0 < ε * T := mul_pos hε.1 hT; have hρ_pos : 0 < α + ε * T := by linarith
  have hdist : l1DistOnIoo T ψ (ψTilde ε) ≤ ε := by linarith [norm_nonneg (h - hTilde ε)]
  have hh_err : ‖h - hTilde ε‖ ≤ ε := by linarith [l1DistOnIoo_nonneg T ψ (ψTilde ε)]
  have hf_s : MemSobolevHs d s f := hf_sob.mono hs.2
  obtain ⟨hint_s, _⟩ := sobolevNorm_sq_eq_integral hf_s
  refine ⟨hf_s.sub (memSobolevHs_truncRegOp hT hσ hα_pos s hψTilde (hTilde ε)), ?_⟩
  let B_ε := innerSublevelSet d σ T (ψTilde ε) h₀ α
  let C_ε := outerSublevelSet d σ T (ψTilde ε) h₀ α; let F := unitaryFourier d f
  have h3terms := sobolevNorm_sub_truncRegOp_sq_le_three_terms hT hσ hα_pos hψ hψTilde hdist
    hf_s hsol (hTilde := hTilde ε)
  rw [freqSublevelSet_def, setOf_abs_biParabolicKernel_le_eq_union d σ T (ψTilde ε) h₀ α,
    setIntegral_union (disjoint_innerSublevelSet_outerSublevelSet d σ T (ψTilde ε) h₀ α)
      (measurableSet_outerSublevelSet d σ T (ψTilde ε) h₀ α)
      hint_s.integrableOn hint_s.integrableOn] at h3terms
  have hI1_bound : (T ^ 2 * ε ^ 2 / α ^ 2) * (sobolevNorm d s f) ^ 2 ≤
      T ^ 2 * (sobolevNorm d s f) ^ 2 * ε ^ (2 * b / D) := by
    have hquot : ε ^ 2 / α ^ 2 = ε ^ (2 - 2 * r) := by
      dsimp only [α]; rw [div_eq_mul_inv, ← Real.rpow_natCast ε 2, ← Real.rpow_natCast (ε ^ r) 2,
        ← Real.rpow_mul hε.1.le, ← Real.rpow_neg hε.1.le, ← Real.rpow_add hε.1]
      congr 1; push_cast; ring
    exact (by rw [← hquot]; ring : (T ^ 2 * ε ^ 2 / α ^ 2) * (sobolevNorm d s f) ^ 2 =
      T ^ 2 * (sobolevNorm d s f) ^ 2 * ε ^ (2 - 2 * r)).trans_le (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le (by
          dsimp only [r]; rw [show 2 - 2 * (1 / D) = (2 * D - 2) / D by field_simp [hD_pos.ne']]
          exact div_le_div_of_nonneg_right (by dsimp only [D]; linarith) hD_pos.le))
        (by positivity))
  have hρ_2b_le : ∀ {u : ℝ}, 2 * b ≤ u → (α + ε * T) ^ u ≤ 2 ^ (2 * b) * ε ^ (2 * b / D) :=
    fun {u} hu ↦ ((Real.rpow_le_rpow_of_exponent_ge hρ_pos (by linarith) hu).trans
      (Real.rpow_le_rpow hρ_pos.le (by linarith : α + ε * T ≤ 2 * α) (by positivity))).trans_eq <|
        by rw [Real.mul_rpow zero_le_two hα_pos.le]; dsimp only [α, r]
           rw [← Real.rpow_mul hε.1.le, one_div_mul_eq_div]
  have hIin_bound : (∫ z in B_ε, (1 + ‖z‖ ^ 2) ^ s * ‖(F : _ → ℂ) z‖ ^ 2) ≤
      A_in * 2 ^ (2 * b) * ε ^ (2 * b / D) := by
    have hin : _ ≤ A_in * (α + ε * T) ^ (β * (q - 2) / q) :=
      (setIntegral_innerSublevelSet_le_of_l1DistOnIoo_le hT hh₀.le hσ hC₀.le hs.1 hp hψ hψTilde
        hdist ⟨hρ_pos, by linarith⟩ hinner hf_lp).trans_eq (by dsimp only [A_in, q]; ring)
    have h2b_le : 2 * b ≤ β * (q - 2) / q := by
      linarith [show b ≤ β * (q - 2) / (2 * q) from hb_def ▸ min_le_left _ _,
        show 2 * (β * (q - 2) / (2 * q)) = β * (q - 2) / q by field_simp [(by linarith : q ≠ 0)]]
    exact (hin.trans (mul_le_mul_of_nonneg_left (hρ_2b_le h2b_le) hAin_nn)).trans_eq (by ring)
  have hIout_bound : (∫ z in C_ε, (1 + ‖z‖ ^ 2) ^ s * ‖(F : _ → ℂ) z‖ ^ 2) ≤
      A_out * 2 ^ (2 * b) * ε ^ (2 * b / D) := by
    have hout : _ ≤ A_out * (α + ε * T) ^ ((γ - s) / (σ * (2 - θ))) :=
      (setIntegral_outerSublevelSet_le hT hσ hθ hp_T hh₀ hρ_pos hs.2 hψ hψTilde hdist
        (fun ν hν ↦ (htwo ν hν).1) hf_sob).trans_eq (by dsimp only [A_out]; ring)
    have h2b_le : 2 * b ≤ (γ - s) / (σ * (2 - θ)) := by
      linarith [show b ≤ (γ - s) / a from hb_def ▸ min_le_right _ _,
        show 2 * ((γ - s) / a) = (γ - s) / (σ * (2 - θ)) by
          dsimp only [a]; field_simp [hσ.ne', (by linarith : 2 - θ ≠ 0)]]
    exact (hout.trans (mul_le_mul_of_nonneg_left (hρ_2b_le h2b_le) hAout_nn)).trans_eq (by ring)
  have hI3_bound : _ ≤ C_3 * ε ^ (2 * b / D) :=
    ((sobolevNorm_truncRegOp_sub_sq_le_of_rpow_bound hT hσ ha hz₁_pos.le hc₀_pos.le hs.1 hα_pos
      hψ hψTilde hdist (by linarith) hker_rpow h (hTilde ε)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh_err 2) (by positivity))).trans
      (i3_rpow_weight_le ha hc₀_pos hs.1 hκ hD_pos hε.1 hT (by linarith) hεT_lt)
  have hpos_rate : 0 < ε ^ (2 * b / D) := Real.rpow_pos_of_pos hε.1 _; dsimp only [C_tot]; linarith

/-- Sharp `H^s(ℝ^d)` convergence rate under explicit two-sided kernel and inner-sublevel bounds. -/
theorem exists_rate_of_sublevel_bounds :
    let q := p / (p - 1); let b := rateExponent β q γ s σ θ; ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      MemSobolevHs d s (f - truncRegOp d σ T (rateAlpha s σ θ b ε) (ψTilde ε) (hTilde ε)) ∧
      (sobolevNorm d s (f - truncRegOp d σ T (rateAlpha s σ θ b ε) (ψTilde ε) (hTilde ε))) ^ 2 ≤
        C * ε ^ (2 * b / (1 + s / (2 * σ * (2 - θ)) + b)) := by
  simpa only [rateAlpha_def] using exists_rate_of_exponent_ge hσ hT hθ hp_T hh₀ hβ hρ₀ hC₀ hp hγ
    hs hψ htwo hinner hdata hf_lp hf_sob hsol le_rfl

/-- Literal source rate corollary under explicit sublevel bounds when `1 / 2 ≤ σ ∨ s = 0`. -/
theorem exists_paper_rate_of_sublevel_bounds (hσs : 1 / 2 ≤ σ ∨ s = 0) :
    let q := p / (p - 1); let b := rateExponent β q γ s σ θ; ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      MemSobolevHs d s (f - truncRegOp d σ T (paperRateAlpha s θ b ε) (ψTilde ε) (hTilde ε)) ∧
      (sobolevNorm d s (f - truncRegOp d σ T (paperRateAlpha s θ b ε) (ψTilde ε) (hTilde ε))) ^ 2 ≤
        C * ε ^ (2 * b / (1 + s / (2 - θ) + b)) := by
  have hκ : s / (2 * σ * (2 - θ)) ≤ s / (2 - θ) := hσs.elim
    (fun _ ↦ div_le_div_of_nonneg_left hs.1 (by linarith) (by nlinarith))
    (fun hs0 ↦ by simp [hs0])
  simpa only [paperRateAlpha_def] using exists_rate_of_exponent_ge hσ hT hθ hp_T hh₀ hβ hρ₀ hC₀ hp
    hγ hs hψ htwo hinner hdata hf_lp hf_sob hsol hκ
end SublevelRate

section EndpointRate
variable (hd : 1 ≤ d) (hσ : 0 < σ) (hT : 0 < T) (hP : 0 < P) (hθ : θ < 2) (hp_T : p_T ≠ 0)
  (hp : p ∈ Set.Ioo (1 : ℝ) 2) (hγ : 0 < γ) (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
  (hlim : Tendsto (fun τ ↦ τ ^ θ * ψ (T - τ)) (𝓝[>] 0) (𝓝 p_T))
  (hψBound : ∀ τ ∈ Set.Ioo 0 T, |τ ^ θ * ψ (T - τ)| ≤ P)
  (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume ∧
    l1DistOnIoo T ψ (ψTilde ε) + ‖h - hTilde ε‖ ≤ ε)
  (hf_lp : MemLp f (ENNReal.ofReal p) volume) (hf_sob : MemSobolevHs d γ f)
  (hsol : forwardOp d σ T ψ f = h)
include hd hσ hT hP hθ hp_T hp hγ hψ hlim hψBound hdata hf_lp hf_sob hsol

/-- Sharp `H^s(ℝ^d)` convergence rate under endpoint asymptotics for `σ > 0` and `s ∈ [0, γ]`. -/
theorem exists_rate_under_endpoint_asymptotics :
    ∃ β > 0, (∃ h₀ > 0, (∀ ν ≥ h₀, (1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤
          |biParabolicKernel T ψ ν| ∧ |biParabolicKernel T ψ ν| ≤
          2 * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)|) ∧
        ∃ ρ₀ > 0, ∃ C₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, volume (innerSublevelSet d σ T ψ h₀ ρ) < ⊤ ∧
          (volume (innerSublevelSet d σ T ψ h₀ ρ)).toReal ≤ C₀ * ρ ^ β) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) γ, let q := p / (p - 1); let b := rateExponent β q γ s σ θ
        ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
          MemSobolevHs d s (f - truncRegOp d σ T (rateAlpha s σ θ b ε) (ψTilde ε) (hTilde ε)) ∧
          (sobolevNorm d s (f - truncRegOp d σ T (rateAlpha s σ θ b ε) (ψTilde ε) (hTilde ε))) ^ 2
            ≤ C * ε ^ (2 * b / (1 + s / (2 * σ * (2 - θ)) + b)) := by
  obtain ⟨h₀, hh₀, htwo⟩ :=
    exists_two_sided_biParabolicKernel_bound hT hP hθ hp_T hψ.aestronglyMeasurable hlim hψBound
  obtain ⟨β, hβ, ρ₀, hρ₀, C₀, hC₀, hinner⟩ :=
    exists_volume_innerSublevelSet_le hd hT hσ hθ hp_T hh₀ hψ htwo
  exact ⟨β, hβ, ⟨h₀, hh₀, htwo, ρ₀, hρ₀, C₀, hC₀, hinner⟩, fun s hs ↦
    exists_rate_of_sublevel_bounds hσ hT hθ hp_T hh₀ hβ hρ₀ hC₀ hp hγ hs hψ htwo hinner
      hdata hf_lp hf_sob hsol⟩

/-- Literal source rate corollary under endpoint asymptotics whenever `1 / 2 ≤ σ ∨ s = 0`. -/
theorem exists_paper_rate_under_endpoint_asymptotics :
    ∃ β > 0, (∃ h₀ > 0, (∀ ν ≥ h₀, (1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤
          |biParabolicKernel T ψ ν| ∧ |biParabolicKernel T ψ ν| ≤
          2 * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)|) ∧
        ∃ ρ₀ > 0, ∃ C₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, volume (innerSublevelSet d σ T ψ h₀ ρ) < ⊤ ∧
          (volume (innerSublevelSet d σ T ψ h₀ ρ)).toReal ≤ C₀ * ρ ^ β) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) γ, 1 / 2 ≤ σ ∨ s = 0 →
        let q := p / (p - 1); let b := rateExponent β q γ s σ θ
        ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
          MemSobolevHs d s (f - truncRegOp d σ T (paperRateAlpha s θ b ε) (ψTilde ε) (hTilde ε)) ∧
          (sobolevNorm d s
            (f - truncRegOp d σ T (paperRateAlpha s θ b ε) (ψTilde ε) (hTilde ε))) ^ 2 ≤
            C * ε ^ (2 * b / (1 + s / (2 - θ) + b)) := by
  obtain ⟨β, hβ, ⟨h₀, hh₀, htwo, ρ₀, hρ₀, C₀, hC₀, hinner⟩, _⟩ :=
    exists_rate_under_endpoint_asymptotics hd hσ hT hP hθ hp_T hp hγ hψ hlim hψBound hdata hf_lp
      hf_sob hsol
  exact ⟨β, hβ, ⟨h₀, hh₀, htwo, ρ₀, hρ₀, C₀, hC₀, hinner⟩, fun s hs hσs ↦
    exists_paper_rate_of_sublevel_bounds hσ hT hθ hp_T hh₀ hβ hρ₀ hC₀ hp hγ hs hψ htwo
      hinner hdata hf_lp hf_sob hsol hσs⟩
end EndpointRate
end ConvergenceRate
/-! ### 4. Counterexample refuting the literal source formula for `0 < σ < 1 / 2` -/
private lemma exp_neg_div_two_le_biParabolicKernel {h₀ ν : ℝ} (hν : ν ∈ Set.Icc 0 h₀) :
    (1 / 2) * Real.exp (-h₀) ≤ biParabolicKernel 1 (fun _ ↦ 1) ν := by
  rw [biParabolicKernel_eq_intervalIntegral zero_le_one]
  have hmono : ∫ s in (0 : ℝ)..1, Real.exp (-h₀) * (1 - s) ≤
      ∫ s in (0 : ℝ)..1, Real.exp (-(1 - s) * ν) * (1 - s) * 1 :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable fun s hs ↦ by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2, hν.1, hν.2])) (by linarith [hs.2])
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ ↦ -(Real.exp (-h₀) / 2) * (1 - t) ^ 2) (Real.exp (-h₀) * (1 - s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - s) ^ (2 - 1) * (0 - 1)) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).pow 2
    convert h1.const_mul (-(Real.exp (-h₀) / 2)) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable] at hmono; linarith
private abbrev shellBall (α : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.ball (WithLp.toLp 2 (fun _ : Fin 1 ↦ 5 / (16 * α))) 1
private lemma memLp_shellInd (α ε : ℝ) : MemLp ((shellBall α).indicator fun _ ↦
    ((max ε 0 / Real.sqrt (volume (shellBall α)).toReal : ℝ) : ℂ)) 2 volume :=
  memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet _ (Or.inr measure_ball_lt_top.ne)
private def shellPerturb (α ε : ℝ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  unitaryFourierInv 1 ((memLp_shellInd α ε).toLp _)
private lemma norm_shellPerturb_le {α ε : ℝ} (hε : 0 < ε) : ‖shellPerturb α ε‖ ≤ ε := by
  let V : ℝ := (volume (shellBall α)).toReal; have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [shellPerturb, norm_unitaryFourierInv]
  have hsq : ‖(memLp_shellInd α ε).toLp _‖ ^ 2 = ε ^ 2 := by
    rw [(memLp_shellInd α ε).norm_toLp_sq, show (fun z ↦ ‖((shellBall α).indicator fun _ ↦
      ((max ε 0 / Real.sqrt V : ℝ) : ℂ)) z‖ ^ 2) = (shellBall α).indicator (fun _ ↦
        (ε / Real.sqrt V) ^ 2) by ext z; by_cases hz : z ∈ shellBall α <;>
          simp [hz, max_eq_left hε.le, div_pow, sq_abs],
      integral_indicator measurableSet_ball, setIntegral_const, Measure.real, smul_eq_mul,
      div_pow, Real.sq_sqrt hV_pos.le]
    change V * (ε ^ 2 / V) = ε ^ 2; field_simp [hV_pos.ne']
  nlinarith [norm_nonneg ((memLp_shellInd α ε).toLp _), hsq.le]
private lemma shell_sobolevNorm_sq_ge
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))} (hf_s2 : MemSobolevHs 1 2 f)
    {h₀ α ε : ℝ} (hh₀ : 0 < h₀) (hα_pos : 0 < α) (hα_32 : α < 1 / 32)
    (hα_h0 : α < 1 / (4 * (h₀ + 1) ^ 2)) (hε : 0 < ε)
    (hker : ∀ ν ≥ h₀, 1 / 2 ≤ ν ^ 2 * |biParabolicKernel 1 (fun _ ↦ 1) ν| ∧
      ν ^ 2 * |biParabolicKernel 1 (fun _ ↦ 1) ν| ≤ 2) :
    (1 / 16384) * (ε ^ (2 : ℝ) * α ^ (-6 : ℝ)) ≤ (sobolevNorm 1 2 (f - truncRegOp 1 (1 / 4) 1 α
      (fun _ ↦ 1) (forwardOp 1 (1 / 4) 1 (fun _ ↦ 1) f - shellPerturb α ε))) ^ 2 := by
  let ψ : ℝ → ℝ := fun _ ↦ 1; let h := forwardOp 1 (1 / 4) 1 ψ f; let B := shellBall α
  let V := (volume B).toReal; let c := WithLp.toLp 2 (fun _ : Fin 1 ↦ 5 / (16 * α))
  have hψ_int : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hB_fin : volume B ≠ ⊤ := (measure_ball_lt_top (μ := volume) (x := c)).ne
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume c zero_lt_one).ne' hB_fin
  have h1_lt : 1 < 1 / (16 * α) := (one_lt_div (by positivity)).mpr (by linarith)
  have hc_norm : ‖c‖ = 5 / (16 * α) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; change √(‖5 / (16 * α)‖ ^ 2) = 5 / (16 * α)
    rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq (by positivity)]
  have hB_shell : ∀ z ∈ B, 1 / (4 * α) < ‖z‖ ∧ z ∈ truncFreqSet 1 (1 / 4) 1 ψ α ∧
      biParabolicKernel 1 ψ (‖z‖ ^ (2 * (1 / 4 : ℝ))) ≠ 0 ∧
      |biParabolicKernel 1 ψ (‖z‖ ^ (2 * (1 / 4 : ℝ)))| ≤ 8 * α := fun z hz ↦ by
    change z ∈ Metric.ball c 1 at hz; rw [Metric.mem_ball, dist_eq_norm] at hz
    have htri1 := norm_le_norm_add_norm_sub' c z; rw [norm_sub_rev] at htri1
    have htri2 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by simpa [add_sub_cancel] using norm_add_le c (z - c)
    have d1 : 5 / (16 * α) - 1 / (16 * α) = 1 / (4 * α) := by field_simp [hα_pos.ne']; ring
    have d2 : 5 / (16 * α) + 1 / (16 * α) = 3 / (8 * α) := by field_simp [hα_pos.ne']; ring
    have hzr1 : 1 / (4 * α) < ‖z‖ := by linarith [hc_norm]
    have hzr2 : ‖z‖ < 3 / (8 * α) := by linarith [hc_norm]
    have hz_pos : 0 < ‖z‖ := (by positivity : 0 < 1 / (4 * α)).trans hzr1
    have h4αz : 1 < ‖z‖ * (4 * α) := (div_lt_iff₀ (by positivity)).mp hzr1
    have h8αz : ‖z‖ * (8 * α) < 3 := (lt_div_iff₀ (by positivity)).mp hzr2
    let ν : ℝ := ‖z‖ ^ (2 * (1 / 4 : ℝ)); have hν_nn : 0 ≤ ν := Real.rpow_nonneg hz_pos.le _
    have hν_sq : ν ^ 2 = ‖z‖ := by
      dsimp only [ν]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz_pos.le]; norm_num
    have hν_ge : h₀ ≤ ν := by
      have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * (h₀ + 1) ^ 2)).mp hα_h0
      have h2 : (h₀ + 1) ^ 2 < ν ^ 2 := lt_of_mul_lt_mul_left (by
        rw [← hν_sq] at h4αz; linarith [show 4 * α * ν ^ 2 = ν ^ 2 * (4 * α) by ring,
          show 4 * α * (h₀ + 1) ^ 2 = α * (4 * (h₀ + 1) ^ 2) by ring] :
        4 * α * (h₀ + 1) ^ 2 < 4 * α * ν ^ 2) (by positivity)
      nlinarith
    obtain ⟨hk_lo, hk_hi⟩ := hker ν hν_ge; rw [hν_sq] at hk_lo hk_hi
    have hk_pos : 0 < |biParabolicKernel 1 ψ ν| := pos_of_mul_pos_right (by linarith) hz_pos.le
    have hk_gt_α : α < |biParabolicKernel 1 ψ ν| := by
      linarith [mul_lt_mul_of_pos_right h8αz hk_pos,
        mul_le_mul_of_nonneg_left hk_lo (by positivity : 0 ≤ 8 * α)]
    have hk_le_8α : |biParabolicKernel 1 ψ ν| ≤ 8 * α := by
      linarith [mul_le_mul_of_nonneg_right h4αz.le hk_pos.le,
        mul_le_mul_of_nonneg_left hk_hi (by positivity : 0 ≤ 4 * α)]
    exact ⟨hzr1, (mem_truncFreqSet_iff 1 (1 / 4) 1 ψ α z).mpr hk_gt_α, abs_pos.mp hk_pos, hk_le_8α⟩
  let δh := shellPerturb α ε; let u := f - truncRegOp 1 (1 / 4) 1 α ψ (h - δh)
  let F := unitaryFourier 1
  obtain ⟨hint_u, heq_u⟩ := sobolevNorm_sq_eq_integral (hf_s2.sub
    (memSobolevHs_truncRegOp zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hα_pos 2 hψ_int (h - δh)))
  let u₁ := F f - F (truncRegOp 1 (1 / 4) 1 α ψ h); let u₂ := F (truncRegOp 1 (1 / 4) 1 α ψ δh)
  have hae_u : ∀ᵐ z ∂volume, z ∈ B → (F u : _ → ℂ) z =
      ((ε / Real.sqrt V : ℝ) : ℂ) / (biParabolicKernel 1 ψ (‖z‖ ^ (2 * (1 / 4 : ℝ))) : ℂ) := by
    have hFδ : ⇑(F δh) =ᵐ[volume] B.indicator fun _ ↦ ((max ε 0 / Real.sqrt V : ℝ) : ℂ) := by
      dsimp only [F, δh, shellPerturb, B, V]; rw [unitaryFourier_unitaryFourierInv]
      exact (memLp_shellInd α ε).coeFn_toLp
    rw [show F u = u₁ + u₂ by rw [show u = (f - truncRegOp 1 (1 / 4) 1 α ψ h) +
      truncRegOp 1 (1 / 4) 1 α ψ δh by dsimp only [u]; rw [map_sub]; abel, map_add, map_sub]]
    filter_upwards [Lp.coeFn_add u₁ u₂, Lp.coeFn_sub (F f) (F (truncRegOp 1 (1 / 4) 1 α ψ h)),
      unitaryFourier_truncRegOp (1 / 4) 1 hα_pos ψ h,
      unitaryFourier_truncRegOp (1 / 4) 1 hα_pos ψ δh,
      unitaryFourier_forwardOp 1 (1 / 4) 1 ψ f, hFδ] with z hadd hsub htr_h htr_p hh hp_val hzB
    obtain ⟨_, hz_tr, hk_ne, _⟩ := hB_shell z hzB
    rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, htr_h, htr_p, Set.indicator_of_mem hz_tr,
      Set.indicator_of_mem hz_tr, hh, hp_val, Set.indicator_of_mem hzB, max_eq_left hε.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hk_ne), sub_self, zero_add]
  let c_low : ℝ := (1 / (16384 * V)) * (ε ^ (2 : ℝ) * α ^ (-6 : ℝ))
  have hB_int_ge : ∫ _ in B, c_low ≤ ∫ z in B, (1 + ‖z‖ ^ 2) ^ (2 : ℝ) * ‖(F u : _ → ℂ) z‖ ^ 2 := by
    refine setIntegral_mono_ae_restrict (integrableOn_const (hs := hB_fin)) hint_u.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hae_u] with z hzB huz
    obtain ⟨hzr1, _, hk_ne, hk_le⟩ := hB_shell z hzB
    rw [huz hzB, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hε.le (Real.sqrt_nonneg V)), Real.norm_eq_abs, div_pow,
      div_pow, Real.sq_sqrt hV_pos.le]
    have hw_ge : (1 / (4 * α)) ^ 4 ≤ (1 + ‖z‖ ^ 2) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; have h1 : (1 / (4 * α)) ^ 2 ≤ 1 + ‖z‖ ^ 2 :=
        (pow_le_pow_left₀ (by positivity) hzr1.le 2).trans (le_add_of_nonneg_left zero_le_one)
      linarith [pow_le_pow_left₀ (by positivity) h1 2,
        show ((1 / (4 * α)) ^ 2) ^ 2 = (1 / (4 * α)) ^ 4 by ring]
    have hquo_ge := div_le_div_of_nonneg_left (by positivity : 0 ≤ ε ^ 2 / V)
      (sq_pos_of_pos (abs_pos.mpr hk_ne)) (pow_le_pow_left₀ (abs_nonneg _) hk_le 2)
    have hprod_eq : (1 / (4 * α)) ^ 4 * ((ε ^ 2 / V) / (8 * α) ^ 2) = c_low := by
      dsimp only [c_low]; rw [Real.rpow_two, Real.rpow_neg hα_pos.le,
        show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast α 6]
      field_simp [hα_pos.ne', hV_pos.ne']; ring
    exact hprod_eq.symm.trans_le (mul_le_mul hw_ge hquo_ge (by positivity) (by positivity))
  rw [setIntegral_const, Measure.real, smul_eq_mul,
    show (volume B).toReal * c_low = (1 / 16384) * (ε ^ (2 : ℝ) * α ^ (-6 : ℝ)) by
      dsimp only [V, c_low] at *; field_simp [hV_pos.ne']] at hB_int_ge
  have hle_full := setIntegral_le_integral hint_u (ae_of_all _ fun _ ↦ by positivity) (s := B)
  rw [← heq_u] at hle_full; linarith
/-- Non-degenerate counterexample in the sub-half polyharmonic regime `0 < σ < 1 / 2`
(`d = 1`, `σ = 1 / 4`, `T = 1`) refuting the literal `paperRateAlpha` convergence rate. -/
theorem exists_counterexample_paper_rate :
    ∃ (σ T P θ p_T h₀ p γ s : ℝ) (ψ : ℝ → ℝ)
      (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
      0 < σ ∧ σ < 1 / 2 ∧ σ ≤ 1 ∧ 0 < T ∧ 0 < P ∧ θ < 2 ∧ p_T ≠ 0 ∧ 0 < h₀ ∧
      p ∈ Set.Ioo (1 : ℝ) 2 ∧ 0 < γ ∧ s ∈ Set.Icc (0 : ℝ) γ ∧ f ≠ 0 ∧
      IntegrableOn ψ (Set.Ioo 0 T) volume ∧ 0 < volume (supportTimeSet T ψ) ∧
      MemLp f (ENNReal.ofReal p) volume ∧ MemSobolevHs 1 γ f ∧ forwardOp 1 σ T ψ f = h ∧
      Tendsto (fun τ ↦ τ ^ θ * ψ (T - τ)) (𝓝[>] 0) (𝓝 p_T) ∧
      (∀ τ ∈ Set.Ioo 0 T, |τ ^ θ * ψ (T - τ)| ≤ P) ∧
      (∀ ν ≥ h₀, (1 / 2) * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)| ≤ |biParabolicKernel T ψ ν| ∧
        |biParabolicKernel T ψ ν| ≤ 2 * ν ^ (θ - 2) * |p_T * Real.Gamma (2 - θ)|) ∧
      ∀ β > 0, (∃ ρ₀ > 0, ∃ C₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, volume (innerSublevelSet 1 σ T ψ h₀ ρ) < ⊤
          ∧ (volume (innerSublevelSet 1 σ T ψ h₀ ρ)).toReal ≤ C₀ * ρ ^ β) ∧
        ∃ (ψTilde : ℝ → ℝ → ℝ) (hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
          (∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume ∧
            l1DistOnIoo T ψ (ψTilde ε) + ‖h - hTilde ε‖ ≤ ε) ∧
          let q := p / (p - 1); let b := rateExponent β q γ s σ θ
          (∀ ε > 0, MemSobolevHs 1 s
            (f - truncRegOp 1 σ T (paperRateAlpha s θ b ε) (ψTilde ε) (hTilde ε))) ∧
          ¬ ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, (sobolevNorm 1 s
              (f - truncRegOp 1 σ T (paperRateAlpha s θ b ε) (ψTilde ε) (hTilde ε))) ^ 2 ≤
                C * ε ^ (2 * b / (1 + s / (2 - θ) + b)) := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) := (χ.hasCompactSupport.comp_left
    Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp χ.contDiff)
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := φ.toLp 2 volume
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have hcoe := φ.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    rw [show φ.toLp 2 volume = f from rfl, hf0] at hcoe
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ {x | φ x ≠ 0} := fun x hx ↦ by
      change (χ x : ℂ) ≠ 0
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]; exact one_ne_zero
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one).ne'
      (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq (hcoe.symm.trans (Lp.coeFn_zero ℂ 2 _))))
  have hf_lp : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) volume :=
    (φ.memLp (ENNReal.ofReal (3 / 2 : ℝ)) volume).ae_eq (φ.coeFn_toLp 2 volume).symm
  have hf_sob : MemSobolevHs 1 3 f := memSobolevHs_toLp_schwartz 3 φ; let ψ : ℝ → ℝ := fun _ ↦ 1
  let h := forwardOp 1 (1 / 4 : ℝ) 1 ψ f
  have hψ_int : IntegrableOn ψ (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hlim : Tendsto (fun τ : ℝ ↦ τ ^ (0 : ℝ) * ψ (1 - τ)) (𝓝[>] 0) (𝓝 1) := by
    simp only [Real.rpow_zero, ψ, mul_one]; exact tendsto_const_nhds
  have hψBound : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, |τ ^ (0 : ℝ) * ψ (1 - τ)| ≤ 1 := fun _ _ ↦ by simp [ψ]
  obtain ⟨h₀, hh₀, htwo⟩ := exists_two_sided_biParabolicKernel_bound zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 2) one_ne_zero hψ_int.aestronglyMeasurable hlim hψBound
  have hker : ∀ ν ≥ h₀, 1 / 2 ≤ ν ^ 2 * |biParabolicKernel 1 ψ ν| ∧
      ν ^ 2 * |biParabolicKernel 1 ψ ν| ≤ 2 := fun ν hν ↦ by
    have hν_pos : 0 < ν := hh₀.trans_le hν; have h := htwo ν hν
    have hΓ2 : |(1 : ℝ) * Real.Gamma (2 - 0)| = 1 := by
      rw [one_mul, sub_zero, show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
        Real.Gamma_one, one_mul, abs_one]
    rw [hΓ2, mul_one, mul_one, zero_sub, Real.rpow_neg hν_pos.le, Real.rpow_two] at h
    exact ⟨(by field_simp [hν_pos.ne'] : 1 / 2 = ν ^ 2 * (1 / 2 * (ν ^ 2)⁻¹)).trans_le
        (mul_le_mul_of_nonneg_left h.1 (sq_nonneg ν)),
      (mul_le_mul_of_nonneg_left h.2 (sq_nonneg ν)).trans_eq (by field_simp [hν_pos.ne'])⟩
  refine ⟨1 / 4, 1, 1, 0, 1, h₀, 3 / 2, 3, 2, ψ, f, h,
    by norm_num, by norm_num, by norm_num, zero_lt_one, zero_lt_one, by norm_num, one_ne_zero,
    hh₀, ⟨by norm_num, by norm_num⟩, by norm_num, ⟨by norm_num, by norm_num⟩, hf_ne, hψ_int,
    measure_supportTimeSet_pos_of_tendsto_ne_zero zero_lt_one one_ne_zero hlim, hf_lp, hf_sob, rfl,
    hlim, hψBound, htwo, fun β hβ ↦ ⟨?_, ?_⟩⟩
  · refine ⟨(1 / 2) * Real.exp (-h₀), by positivity, 1, zero_lt_one, fun ρ hρ ↦ ?_⟩
    rw [show innerSublevelSet 1 (1 / 4) 1 ψ h₀ ρ = ∅ by
      ext z; simp only [mem_innerSublevelSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle hν_hi
      have hge := exp_neg_div_two_le_biParabolicKernel ⟨Real.rpow_nonneg (norm_nonneg z) _, hν_hi⟩
      rw [abs_of_pos (lt_of_lt_of_le (by positivity) hge)] at hle; linarith [hρ.2], measure_empty]
    exact ⟨ENNReal.zero_lt_top, by simp only [ENNReal.toReal_zero]; positivity [hρ.1]⟩
  · let q : ℝ := (3 / 2 : ℝ) / (3 / 2 - 1); let b : ℝ := rateExponent β q 3 2 (1 / 4) 0
    have hb_eq : b = min (β / 6) 1 := by dsimp only [b, q]; rw [rateExponent_def]; ring_nf
    have hb_pos : 0 < b := hb_eq ▸ lt_min (by positivity) zero_lt_one
    have hb_le_one : b ≤ 1 := hb_eq ▸ min_le_right _ _
    refine ⟨fun _ ↦ ψ, fun ε ↦ h - shellPerturb (paperRateAlpha 2 0 b ε) ε, ?_,
      ⟨fun ε hε ↦ (hf_sob.mono (by norm_num)).sub (memSobolevHs_truncRegOp zero_lt_one
        (by norm_num : (0 : ℝ) < 1 / 4)
        (by rw [paperRateAlpha_def]; exact Real.rpow_pos_of_pos hε _) 2 hψ_int _), ?_⟩⟩
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [l1DistOnIoo_self, zero_add, sub_sub_cancel]; exact ⟨hψ_int, norm_shellPerturb_le hε⟩
    · intro ⟨C, hC_pos, ε₀, hε₀_pos, hbound⟩
      have hD_pos : 0 < 1 + (2 : ℝ) / (2 - 0) + b := by linarith
      let α_thr : ℝ := min (1 / 32) (1 / (4 * (h₀ + 1) ^ 2))
      have hα_thr_pos : 0 < α_thr := lt_min (by norm_num) (by positivity)
      have hα_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), paperRateAlpha 2 0 b ε < α_thr := by
        simpa only [paperRateAlpha_def] using
          (tendsto_rpow_nhdsGT_zero (one_div_pos.mpr hD_pos)).eventually (gt_mem_nhds hα_thr_pos)
      obtain ⟨δ, hδ_pos, hδ⟩ := eventually_nhdsGT_zero <| by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hε₀_pos zero_lt_one), hα_ev,
          ((tendsto_rpow_nhdsGT_zero (div_pos (by positivity : 0 < 2 * b) hD_pos)).const_mul
            C).eventually (gt_mem_nhds (by simp : C * 0 < (1 / 16384 : ℝ)))] with ε h1 h2 h3
          using And.intro h1 (And.intro h2 h3)
      let ε : ℝ := δ / 2; have hε_pos : 0 < ε := half_pos hδ_pos
      obtain ⟨hε_Ioo, hα_lt, hrhs_lt⟩ := hδ ε ⟨hε_pos, half_lt_self hδ_pos⟩
      have hα_pos : 0 < paperRateAlpha 2 0 b ε := by
        rw [paperRateAlpha_def]; exact Real.rpow_pos_of_pos hε_pos _
      have hcomb : _ ≤ C * ε ^ (2 * b / (1 + (2 : ℝ) / (2 - 0) + b)) :=
        (shell_sobolevNorm_sq_ge (hf_sob.mono (by norm_num)) hh₀ hα_pos
          (hα_lt.trans_le (min_le_left _ _)) (hα_lt.trans_le (min_le_right _ _)) hε_pos hker).trans
          (hbound ε ⟨hε_pos, hε_Ioo.2.trans_le (min_le_left _ _)⟩)
      have hrpow_ge_one : 1 ≤ ε ^ (2 : ℝ) * (paperRateAlpha 2 0 b ε) ^ (-6 : ℝ) := by
        rw [paperRateAlpha_def, show 1 / (1 + (2 : ℝ) / (2 - 0) + b) = 1 / (2 + b) by
          congr 1; ring, ← Real.rpow_mul hε_pos.le, ← Real.rpow_add hε_pos]
        have h2b_pos : 0 < 2 + b := add_pos zero_lt_two hb_pos
        have hexp : 2 + 1 / (2 + b) * (-6) ≤ 0 := by
          rw [show 2 + 1 / (2 + b) * (-6) = (2 * b - 2) / (2 + b) by field_simp [h2b_pos.ne']; ring]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2b_pos.le
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_ge hε_pos (hε_Ioo.2.trans_le (min_le_right _ _)).le hexp
      nlinarith
end Papers.arxiv_2509_24470
end
