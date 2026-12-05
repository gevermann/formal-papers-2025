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

public import Papers.arxiv_2509_24470.TruncatedOperator

/-!
# Forward Operator, Zero/Sublevel Sets, and Three-Term `H^s` Error Decomposition

This module formalizes the frequency zero and sublevel sets `𝒵_ψ` and `π_ψ(β)`, null Lebesgue
measure of `𝒵_ψ` when `m(N_ψ) > 0`, the forward bi-parabolic source-to-final-data operator `𝐊_ψ`,
and the three-term `H^s(ℝ^d)` error decomposition (`I₁`, `I₂`, `I₃`) under standard Lean axioms for
`arXiv:2509.24470v1`.

## Main declarations

* `freqZeroSet`, `freqSublevelSet`: the frequency zero and sublevel sets `𝒵_ψ` and `π_ψ(β)`, their
  measurability, complement relations with `truncFreqSet`, monotonicity, and `L¹(0, T)` perturbation
  inclusion.
* `volume_freqZeroSet_eq_zero`, `ae_biParabolicKernel_ne_zero`: Lebesgue nullity of `𝒵_ψ` and
  almost-everywhere nonvanishing of `H_ψ(‖z‖^{2σ})` when `m(N_ψ) > 0`.
* `forwardOp`, `unitaryFourier_forwardOp`: the forward bi-parabolic operator
  `𝐊_ψ f = ℱ⁻¹(H_ψ(‖z‖^{2σ}) ℱ f)` on `L²(ℝ^d)`.
* `sobolevNorm_sub_truncRegOp_exact_sq_eq`, `sobolevNorm_sub_truncRegOp_sq_le_three_terms`: exact
  `I₁ + I₂` identity (`\label{I12}`) and `2(I₁ + I₂ + I₃)` error bound (`\label{insert}` +
  `\label{I1-estimate}`).

## Source correspondence

Formalizes the forward operator and zero-set nullity of Section 2 and the error decomposition of
Section 4 from `arXiv:2509.24470v1`
(`DDT-source_bulletin-Duy-04-09-20h30.tex`):
* Forward operator `𝐊_ψ`, zero set `𝒵_ψ`, nullity `m_d(𝒵_ψ) = 0`, and sublevel set `π_ψ(β)`:
  Section 2, lines 170–279.
* Error decomposition `\label{insert}`, `\label{I12}`, `\label{I1-estimate}`, and sublevel
  perturbation inclusion: Section 4, lines 594–670.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_24470

open MeasureTheory Set Filter
open scoped ENNReal Topology

private lemma continuous_biParabolicKernel_everywhere (T : ℝ) (ψ : ℝ → ℝ) :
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

/-- The frequency zero set
`𝒵_ψ = {z ∈ ℝ^d | H_ψ(‖z‖^{2σ}) = 0}` of the bi-parabolic symbol. -/
def freqZeroSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) = 0}

/-- Definitional unfolding of `freqZeroSet`. -/
theorem freqZeroSet_def (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) :
    freqZeroSet d σ T ψ = {z | biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) = 0} := by
  rw [freqZeroSet]

/-- Membership characterization for `freqZeroSet`. -/
@[simp, grind =]
theorem mem_freqZeroSet_iff (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ freqZeroSet d σ T ψ ↔ biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) = 0 := by
  rw [freqZeroSet_def]; rfl

/-- `freqZeroSet d σ T ψ` is Borel measurable without hypotheses on `σ`, `T`, or `ψ`. -/
theorem measurableSet_freqZeroSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) :
    MeasurableSet (freqZeroSet d σ T ψ) := by
  rw [freqZeroSet_def]
  exact (measurableSet_singleton (0 : ℝ)).preimage
    ((continuous_biParabolicKernel_everywhere T ψ).measurable.comp
      (continuous_norm.measurable.pow_const (2 * σ)))

/-- When `1 ≤ d`, `0 < T`, `0 < σ`, `ψ` is integrable on `(0, T)`, and `m(N_ψ) > 0`, the frequency
zero set `𝒵_ψ` has Lebesgue measure zero (`m_d(𝒵_ψ) = 0`). -/
theorem volume_freqZeroSet_eq_zero {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ)) :
    volume (freqZeroSet d σ T ψ) = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let S : Set ℝ := {ν : ℝ | 0 ≤ ν ∧ biParabolicKernel T ψ ν = 0}
  have hS : S.Countable := countable_biParabolicKernel_zero_set hT hψ hpos
  have hsub : freqZeroSet d σ T ψ ⊆
      ⋃ ν ∈ S, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (ν ^ (1 / (2 * σ))) := by
    intro z hz
    rw [mem_freqZeroSet_iff] at hz
    refine Set.mem_iUnion₂.mpr ⟨‖z‖ ^ (2 * σ), ⟨Real.rpow_nonneg (norm_nonneg z) _, hz⟩, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, ← Real.rpow_mul (norm_nonneg z),
      mul_one_div_cancel (by positivity : 2 * σ ≠ 0), Real.rpow_one]
  refine measure_mono_null hsub ((measure_biUnion_null_iff hS).mpr fun ν _ ↦ ?_)
  exact Measure.addHaar_sphere volume 0 (ν ^ (1 / (2 * σ)))

/-- When `1 ≤ d`, `0 < T`, `0 < σ`, `ψ` is integrable on `(0, T)`, and `m(N_ψ) > 0`,
`H_ψ(‖z‖^{2σ}) ≠ 0` for almost every `z ∈ ℝ^d`. -/
theorem ae_biParabolicKernel_ne_zero {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ)) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume, biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) ≠ 0 := by
  simpa [mem_freqZeroSet_iff] using
    measure_eq_zero_iff_ae_notMem.mp (volume_freqZeroSet_eq_zero hd hT hσ hψ hpos)

/-- The frequency sublevel set
`π_ψ(β) = {z ∈ ℝ^d | |H_ψ(‖z‖^{2σ})| ≤ β}` of the bi-parabolic symbol. -/
def freqSublevelSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (β : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ β}

/-- Definitional unfolding of `freqSublevelSet`. -/
theorem freqSublevelSet_def (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (β : ℝ) :
    freqSublevelSet d σ T ψ β = {z | |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ β} := by
  rw [freqSublevelSet]

/-- Membership characterization for `freqSublevelSet`. -/
@[simp, grind =]
theorem mem_freqSublevelSet_iff (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (β : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ freqSublevelSet d σ T ψ β ↔ |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ β := by
  rw [freqSublevelSet_def]; rfl

/-- `freqSublevelSet d σ T ψ β` is Borel measurable without hypotheses on `σ`, `T`, `ψ`, or `β`. -/
theorem measurableSet_freqSublevelSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (β : ℝ) :
    MeasurableSet (freqSublevelSet d σ T ψ β) := by
  rw [freqSublevelSet_def]
  exact measurableSet_Iic.preimage
    (continuous_abs.measurable.comp
      ((continuous_biParabolicKernel_everywhere T ψ).measurable.comp
        (continuous_norm.measurable.pow_const (2 * σ))))

/-- Complement relation `(truncFreqSet d σ T ψ α)ᶜ = freqSublevelSet d σ T ψ α`. -/
@[simp]
theorem compl_truncFreqSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (α : ℝ) :
    (truncFreqSet d σ T ψ α)ᶜ = freqSublevelSet d σ T ψ α := by
  ext z; simp [not_lt]

/-- Complement relation `(freqSublevelSet d σ T ψ α)ᶜ = truncFreqSet d σ T ψ α`. -/
@[simp]
theorem compl_freqSublevelSet (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) (α : ℝ) :
    (freqSublevelSet d σ T ψ α)ᶜ = truncFreqSet d σ T ψ α := by
  ext z; simp [not_le]

/-- Monotonicity of `freqSublevelSet` in the threshold `β`. -/
theorem freqSublevelSet_mono {d : ℕ} {σ T : ℝ} {ψ : ℝ → ℝ} {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    freqSublevelSet d σ T ψ β₁ ⊆ freqSublevelSet d σ T ψ β₂ := by
  intro z hz
  rw [mem_freqSublevelSet_iff] at hz ⊢
  exact hz.trans hβ

/-- `L¹(0, T)` perturbation inclusion `π_{ψTilde}(α) ⊆ π_ψ(α + ε T)`. -/
theorem freqSublevelSet_subset_of_l1DistOnIoo_le {d : ℕ} {σ T α ε : ℝ} (hT : 0 < T)
    {ψ ψTilde : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume)
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε) :
    freqSublevelSet d σ T ψTilde α ⊆ freqSublevelSet d σ T ψ (α + ε * T) := by
  intro z hz
  rw [mem_freqSublevelSet_iff] at hz ⊢
  have hlip := abs_biParabolicKernel_sub_le hT hψ hψTilde
    (ν := ‖z‖ ^ (2 * σ)) (Real.rpow_nonneg (norm_nonneg z) (2 * σ))
  have htri := abs_add_le (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)))
    (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) - biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)))
  rw [add_sub_cancel] at htri
  have hmul : T * l1DistOnIoo T ψ ψTilde ≤ ε * T := by nlinarith
  linarith

private lemma abs_biParabolicKernel_le_weighted_integral (T : ℝ) (ψ : ℝ → ℝ) {ν : ℝ}
    (hν : 0 ≤ ν) :
    |biParabolicKernel T ψ ν| ≤ ∫ s in Set.Ioo 0 T, |(T - s) * ψ s| := by
  rcases le_or_gt T 0 with hT | hT
  · rw [biParabolicKernel_def, Set.Ioo_eq_empty_of_le hT, setIntegral_empty, setIntegral_empty,
      abs_zero]
  · by_cases hφ : IntegrableOn (fun s ↦ (T - s) * ψ s) (Set.Ioo 0 T) volume
    · rw [biParabolicKernel_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm
        (fun s ↦ Real.exp (-(T - s) * ν) * (T - s) * ψ s)).trans ?_
      refine setIntegral_mono_on (integrableOn_biParabolicKernel_integrand hT hφ ν).norm hφ.norm
        measurableSet_Ioo fun s hs ↦ ?_
      have hsub : 0 ≤ T - s := sub_nonneg.mpr hs.2.le
      have hexp : Real.exp (-(T - s) * ν) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _) hexp
    · have hzero : biParabolicKernel T ψ ν = 0 := by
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
        refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hmul).congr_fun
          (fun s _ ↦ ?_) measurableSet_Ioo
        calc
          Real.exp ((T - s) * ν) * (Real.exp (-(T - s) * ν) * (T - s) * ψ s)
              = Real.exp ((T - s) * ν + (-(T - s) * ν)) * ((T - s) * ψ s) := by
                rw [Real.exp_add]; ring
          _ = (T - s) * ψ s := by
                have hcancel : (T - s) * ν + -(T - s) * ν = 0 := by ring
                rw [hcancel, Real.exp_zero, one_mul]
      rw [hzero, abs_zero]
      exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _

/-- The forward bi-parabolic symbol `z ↦ (H_ψ(‖z‖^{2σ}) : ℂ)` belongs to `L^∞(ℝ^d; ℂ)` without
hypotheses on `σ`, `T`, or `ψ`. -/
theorem memLp_biParabolicKernelSymbol (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦
      (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ)) ∞ volume := by
  refine memLp_top_of_bound ?_ (∫ s in Set.Ioo 0 T, |(T - s) * ψ s|) (ae_of_all _ fun z ↦ ?_)
  · exact (Complex.continuous_ofReal.measurable.comp
      ((continuous_biParabolicKernel_everywhere T ψ).measurable.comp
        (continuous_norm.measurable.pow_const (2 * σ)))).aestronglyMeasurable
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_biParabolicKernel_le_weighted_integral T ψ (Real.rpow_nonneg (norm_nonneg z) _)

/-- The forward bi-parabolic source-to-final-data operator
`𝐊_ψ f = ℱ⁻¹(H_ψ(‖z‖^{2σ}) ℱ f)` on `L²(ℝ^d; ℂ)`. -/
def forwardOp (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  freqMultiplierLpCLM d ((memLp_biParabolicKernelSymbol d σ T ψ).toLp _)

/-- Definitional expansion of `forwardOp` as a bounded `L²` Fourier multiplier. -/
theorem forwardOp_def (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ) :
    forwardOp d σ T ψ =
      freqMultiplierLpCLM d ((memLp_biParabolicKernelSymbol d σ T ψ).toLp _) := by
  rw [forwardOp]

/-- Fourier-side action of `forwardOp`:
`ℱ(𝐊_ψ f)(z) = H_ψ(‖z‖^{2σ}) ℱ(f)(z)` almost everywhere on `ℝ^d`. -/
theorem unitaryFourier_forwardOp (d : ℕ) (σ T : ℝ) (ψ : ℝ → ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ⇑(unitaryFourier d (forwardOp d σ T ψ f)) =ᵐ[volume]
      fun z ↦ (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) *
        (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z := by
  let m := (memLp_biParabolicKernelSymbol d σ T ψ).toLp _
  rw [forwardOp_def, unitaryFourier_freqMultiplierLpCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m (unitaryFourier d f),
    (memLp_biParabolicKernelSymbol d σ T ψ).coeFn_toLp] with z hsmul hm
  rw [hsmul, Pi.smul_apply', hm, smul_eq_mul]

/-- Exact error identity `‖f - R_{α,ψTilde} h‖_{H^s}² = I₁ + I₂` when `𝐊_ψ f = h`. -/
theorem sobolevNorm_sub_truncRegOp_exact_sq_eq {d : ℕ} {σ T α s : ℝ} {ψ ψTilde : ℝ → ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (hα : 0 < α)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume)
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemSobolevHs d s f) (hsol : forwardOp d σ T ψ f = h) :
    (sobolevNorm d s (f - truncRegOp d σ T α ψTilde h)) ^ 2 =
      (∫ z in truncFreqSet d σ T ψTilde α,
        (1 + ‖z‖ ^ 2) ^ s *
          ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z -
            (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z *
              ((biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) /
                (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ))‖ ^ 2) +
      (∫ z in freqSublevelSet d σ T ψTilde α,
        (1 + ‖z‖ ^ 2) ^ s *
          ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2) := by
  have hmem_sub : MemSobolevHs d s (f - truncRegOp d σ T α ψTilde h) :=
    hf.sub (memSobolevHs_truncRegOp hT hσ hα s hψTilde h)
  obtain ⟨hint, heq⟩ := sobolevNorm_sq_eq_integral hmem_sub
  rw [heq, ← integral_add_compl (measurableSet_truncFreqSet d σ T ψTilde α) hint,
    compl_truncFreqSet]
  have hae_diff :
      ⇑(unitaryFourier d (f - truncRegOp d σ T α ψTilde h)) =ᵐ[volume]
        fun z ↦ (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z -
          (truncFreqSet d σ T ψTilde α).indicator
            (fun z ↦ (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z *
              ((biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) /
                (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ))) z := by
    rw [map_sub]
    have hFh : ⇑(unitaryFourier d h) =ᵐ[volume]
        fun z ↦ (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) *
          (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z := by
      rw [← hsol]; exact unitaryFourier_forwardOp d σ T ψ f
    filter_upwards [Lp.coeFn_sub (unitaryFourier d f)
      (unitaryFourier d (truncRegOp d σ T α ψTilde h)),
      unitaryFourier_truncRegOp σ T hα ψTilde h, hFh] with z hsub htr hh
    rw [hsub, Pi.sub_apply, htr]
    by_cases hz : z ∈ truncFreqSet d σ T ψTilde α
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hh]
      ring
    · simp only [Set.indicator_of_notMem hz]
  congr 1
  · refine setIntegral_congr_ae (measurableSet_truncFreqSet d σ T ψTilde α) ?_
    filter_upwards [hae_diff] with z hz hmem
    rw [hz, Set.indicator_of_mem hmem]
  · refine setIntegral_congr_ae (measurableSet_freqSublevelSet d σ T ψTilde α) ?_
    filter_upwards [hae_diff] with z hz hmem
    have hnot : z ∉ truncFreqSet d σ T ψTilde α := by
      rw [← compl_freqSublevelSet]; exact fun hc ↦ hc hmem
    rw [hz, Set.indicator_of_notMem hnot, sub_zero]

/-- Three-term `H^s` regularization error estimate (`\label{insert}` + `\label{I1-estimate}`):
when `𝐊_ψ f = h` and `l1DistOnIoo T ψ ψTilde ≤ ε`,
`‖f - R_{α,ψTilde} hTilde‖_{H^s}² ≤ 2 * ((T² ε² / α²) ‖f‖_{H^s}² + I₂ + I₃)`. -/
theorem sobolevNorm_sub_truncRegOp_sq_le_three_terms {d : ℕ} {σ T α ε s : ℝ}
    {ψ ψTilde : ℝ → ℝ} (hT : 0 < T) (hσ : 0 < σ) (hα : 0 < α)
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume)
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε)
    {f h hTilde : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemSobolevHs d s f) (hsol : forwardOp d σ T ψ f = h) :
    (sobolevNorm d s (f - truncRegOp d σ T α ψTilde hTilde)) ^ 2 ≤
      2 * ((T ^ 2 * ε ^ 2 / α ^ 2) * (sobolevNorm d s f) ^ 2 +
        (∫ z in freqSublevelSet d σ T ψTilde α,
          (1 + ‖z‖ ^ 2) ^ s *
            ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2) +
        (sobolevNorm d s
          (truncRegOp d σ T α ψTilde h - truncRegOp d σ T α ψTilde hTilde)) ^ 2) := by
  have hmem1 : MemSobolevHs d s (f - truncRegOp d σ T α ψTilde h) :=
    hf.sub (memSobolevHs_truncRegOp hT hσ hα s hψTilde h)
  have hmem2 : MemSobolevHs d s
      (truncRegOp d σ T α ψTilde h - truncRegOp d σ T α ψTilde hTilde) :=
    (memSobolevHs_truncRegOp hT hσ hα s hψTilde h).sub
      (memSobolevHs_truncRegOp hT hσ hα s hψTilde hTilde)
  have hsplit := sobolevNorm_sub_add_sub_sq_le hmem1 hmem2
  rw [sobolevNorm_sub_truncRegOp_exact_sq_eq hT hσ hα hψTilde hf hsol] at hsplit
  obtain ⟨hint_f, heq_f⟩ := sobolevNorm_sq_eq_integral hf
  have hpt : ∀ z ∈ truncFreqSet d σ T ψTilde α,
      (1 + ‖z‖ ^ 2) ^ s *
        ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z -
          (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z *
            ((biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) /
              (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ))‖ ^ 2 ≤
        T ^ 2 * ε ^ 2 / α ^ 2 *
          ((1 + ‖z‖ ^ 2) ^ s *
            ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2) := by
    intro z hz
    have hK_gt : α < |biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ))| :=
      (mem_truncFreqSet_iff d σ T ψTilde α z).mp hz
    have hK_ne : (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_pos.mp (hα.trans hK_gt))
    have hfac :
        (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z -
          (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z *
            ((biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) /
              (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ)) =
          (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z *
            (((biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) -
              biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℝ) : ℂ) /
              (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ)) := by
      push_cast; field_simp [hK_ne]
    rw [hfac, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, div_pow]
    have hnum : |biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) -
        biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ T * ε := by
      rw [abs_sub_comm]
      exact (abs_biParabolicKernel_sub_le hT hψ hψTilde
        (Real.rpow_nonneg (norm_nonneg z) _)).trans
        (mul_le_mul_of_nonneg_left hdist hT.le)
    have hquo : |biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) -
        biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ^ 2 /
        |biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ))| ^ 2 ≤ T ^ 2 * ε ^ 2 / α ^ 2 := by
      have hnum_sq : |biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) -
          biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ^ 2 ≤ T ^ 2 * ε ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) hnum 2).trans_eq (mul_pow T ε 2)
      exact div_le_div₀ (by positivity) hnum_sq (pow_pos hα 2) (pow_le_pow_left₀ hα.le hK_gt.le 2)
    calc
      (1 + ‖z‖ ^ 2) ^ s * (‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 *
          (|biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) -
              biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ^ 2 /
            |biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ))| ^ 2))
          ≤ (1 + ‖z‖ ^ 2) ^ s *
              (‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2 *
                (T ^ 2 * ε ^ 2 / α ^ 2)) := by gcongr
      _ = T ^ 2 * ε ^ 2 / α ^ 2 *
            ((1 + ‖z‖ ^ 2) ^ s *
              ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2) := by ring
  have hI1_le :
      (∫ z in truncFreqSet d σ T ψTilde α,
        (1 + ‖z‖ ^ 2) ^ s *
          ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z -
            (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z *
              ((biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) /
                (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ))‖ ^ 2) ≤
        (T ^ 2 * ε ^ 2 / α ^ 2) * (sobolevNorm d s f) ^ 2 := by
    rw [heq_f, ← integral_const_mul]
    have hint_sub : IntegrableOn
        (fun z ↦ (1 + ‖z‖ ^ 2) ^ s *
          ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z -
            (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z *
              ((biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) /
                (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ))‖ ^ 2)
        (truncFreqSet d σ T ψTilde α) volume := by
      refine (hint_f.const_mul (T ^ 2 * ε ^ 2 / α ^ 2)).integrableOn.mono' ?_ ?_
      · have hw : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) ^ s :=
          (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2).rpow_const
            fun _ ↦ Or.inl (by positivity : (0 : ℝ) < _).ne'
        have hK1 : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
            (biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) :=
          Complex.continuous_ofReal.measurable.comp
            ((continuous_biParabolicKernel_everywhere T ψ).measurable.comp
              (continuous_norm.measurable.pow_const (2 * σ)))
        have hK2 : Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
            (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ) :=
          Complex.continuous_ofReal.measurable.comp
            ((continuous_biParabolicKernel_everywhere T ψTilde).measurable.comp
              (continuous_norm.measurable.pow_const (2 * σ)))
        have hdiff_m : AEStronglyMeasurable
            (fun z ↦ (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z -
              (unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z *
                ((biParabolicKernel T ψ (‖z‖ ^ (2 * σ)) : ℂ) /
                  (biParabolicKernel T ψTilde (‖z‖ ^ (2 * σ)) : ℂ))) volume :=
          (Lp.aestronglyMeasurable _).sub
            ((Lp.aestronglyMeasurable _).mul (hK1.div hK2).aestronglyMeasurable)
        exact (hw.aestronglyMeasurable.mul (hdiff_m.norm.pow 2)).restrict
      · filter_upwards [ae_restrict_mem (measurableSet_truncFreqSet d σ T ψTilde α)] with z hz
        rw [Real.norm_of_nonneg (by positivity)]
        exact hpt z hz
    exact (setIntegral_mono_on hint_sub (hint_f.const_mul (T ^ 2 * ε ^ 2 / α ^ 2)).integrableOn
      (measurableSet_truncFreqSet d σ T ψTilde α) hpt).trans
      (setIntegral_le_integral (hint_f.const_mul (T ^ 2 * ε ^ 2 / α ^ 2))
        (ae_of_all _ fun z ↦ by positivity))
  linarith

end Papers.arxiv_2509_24470

end
