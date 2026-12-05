module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, Qing Huo Liu, Qiwei Zhan,
   Eric T. Chung, Changqing Ye, "MatExPre: A matrix exponential preconditioner for the
   high-frequency Helmholtz equation", arXiv:2506.03617,
   https://arxiv.org/abs/2506.03617. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See
   Papers/arxiv_2506_03617/README.md.
-/

public import PaperLib.Analysis.Sobolev.ComplexZeroTrace

/-!
# Spectral Half-Plane Estimates for the Absorbing Helmholtz Operator

Formalization of Section 2.1 of Fu, Liu, Zhan, Chung, and Ye (`arXiv:2506.03617`) for
`ℋ Φ = c² ΔΦ + i W Φ` on an open domain `Ω` in a finite-dimensional real inner product space `E`
with homogeneous Dirichlet condition `Φ ∈ H¹₀(Ω; ℂ) ∩ H²(Ω; ℂ)`. Building on
`Sobolev.ComplexZeroTraceH2` and `Sobolev.setIntegral_value_mul_trace_iteratedGradient_eq_neg`
from `PaperLib.Analysis.Sobolev.ComplexZeroTrace`, we define
`Papers.arxiv_2506_03617.absorbingHelmholtzApply`, prove
`Papers.arxiv_2506_03617.helmholtz_div_c_sq_iff` (`eq:helmholtz` <-> `eq:helmholtz-absorbing`),
establish `Papers.arxiv_2506_03617.absorbing_eigenvalue_weighted_energy_eq`,
`Papers.arxiv_2506_03617.absorbing_eigenvalue_im_eq`,
`Papers.arxiv_2506_03617.absorbing_eigenvalue_im_lower_bound`,
`Papers.arxiv_2506_03617.absorbing_eigenvalue_im_nonneg`,
`Papers.arxiv_2506_03617.absorbing_eigenvalue_im_nonneg_of_contDiffOn`,
`Papers.arxiv_2506_03617.absorbing_eigenvalue_im_pos_of_lower_bound`, and
`Papers.arxiv_2506_03617.absorbing_min_im_eigenvalue_pos_of_lower_bound`, and verify sharpness via
`Papers.arxiv_2506_03617.sinComplexZeroTraceH2_satisfies_absorbing_bounds` (`main-text.tex`,
lines 7–9, 94–102, 154–174, 185).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_03617

open MeasureTheory Set Filter TopologicalSpace InnerProductSpace Sobolev
open scoped ENNReal ContDiff Gradient InnerProductSpace

/-! ### Complex zero-trace `H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` carrier, Green identities, and 1D witness -/

/-- Complex-valued Sobolev space `H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` on `Ω`. -/
public abbrev ComplexZeroTraceH2 := @Sobolev.ComplexZeroTraceH2

section

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Green's first identity pairing `u ∈ W^{2,2}(Ω)` against `v ∈ W^{1,2}_0(Ω)`. -/
theorem setIntegral_value_mul_trace_iteratedGradient_eq_neg
    (u : TauCeti.Wkp μ Ω 2 2) {v : TauCeti.W1p μ Ω 2} (hv : v ∈ TauCeti.w1p0Submodule μ Ω 2) :
    ∫ x in Ω, TauCeti.W1p.value v x *
        LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂μ =
      -∫ x in Ω, ⟪TauCeti.W1p.gradient v x,
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x⟫_ℝ ∂μ :=
  @Sobolev.setIntegral_value_mul_trace_iteratedGradient_eq_neg E _ _ _ _ _ μ _ Ω u v hv

/-- Complex Green's first identity `∫_Ω conj(Φ) ΔΦ ∂μ = -∫_Ω |∇Φ|² ∂μ`. -/
theorem ComplexZeroTraceH2.setIntegral_conj_value_mul_laplacian (Φ : ComplexZeroTraceH2 μ Ω) :
    ∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.laplacian x ∂μ =
      -((∫ x in Ω, Φ.gradNormSq x ∂μ : ℝ) : ℂ) :=
  @Sobolev.ComplexZeroTraceH2.setIntegral_conj_value_mul_laplacian E _ _ _ _ _ μ _ Ω Φ

/-- Real part of `∫_Ω conj(Φ) ΔΦ ∂μ`. -/
theorem ComplexZeroTraceH2.re_setIntegral_conj_value_mul_laplacian (Φ : ComplexZeroTraceH2 μ Ω) :
    (∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.laplacian x ∂μ).re = -∫ x in Ω, Φ.gradNormSq x ∂μ ∧
      (∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.laplacian x ∂μ).re ≤ 0 :=
  @Sobolev.ComplexZeroTraceH2.re_setIntegral_conj_value_mul_laplacian E _ _ _ _ _ μ _ Ω Φ

/-- Imaginary part of `∫_Ω conj(Φ) ΔΦ ∂μ`. -/
theorem ComplexZeroTraceH2.im_setIntegral_conj_value_mul_laplacian (Φ : ComplexZeroTraceH2 μ Ω) :
    (∫ x in Ω, starRingEnd ℂ (Φ.value x) * Φ.laplacian x ∂μ).im = 0 :=
  @Sobolev.ComplexZeroTraceH2.im_setIntegral_conj_value_mul_laplacian E _ _ _ _ _ μ _ Ω Φ

end

/-- The bounded open interval `(0, π) ⊆ ℝ` as an `Opens ℝ` domain. -/
public abbrev intervalZeroPi := Sobolev.intervalZeroPi

/-- Underlying set equality `(intervalZeroPi : Set ℝ) = Set.Ioo 0 Real.pi`. -/
theorem coe_intervalZeroPi : (intervalZeroPi : Set ℝ) = Set.Ioo 0 Real.pi :=
  Sobolev.coe_intervalZeroPi

/-- Real zero-trace Sobolev function representing `x ↦ sin x` in `H²(0, π) ∩ H¹₀(0, π)`. -/
public abbrev sinZeroTraceW2p := Sobolev.sinZeroTraceW2p

/-- Almost-everywhere agreement of `sinZeroTraceW2p` with `Real.sin` on `(0, π)`. -/
theorem value_sinZeroTraceW2p_ae :
    (TauCeti.Wkp.value 2
      (sinZeroTraceW2p : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2) : ℝ → ℝ)
      =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] Real.sin := Sobolev.value_sinZeroTraceW2p_ae

/-- Almost-everywhere agreement of the weak Laplacian of `sinZeroTraceW2p` with `-Real.sin`. -/
theorem trace_iteratedGradient_sinZeroTraceW2p_ae :
    (fun x ↦ LinearMap.trace ℝ ℝ (TauCeti.Wkp.iteratedGradient 1
      (sinZeroTraceW2p : TauCeti.Wkp (volume : Measure ℝ) intervalZeroPi 2 2) x))
      =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] fun x ↦ -Real.sin x :=
  Sobolev.trace_iteratedGradient_sinZeroTraceW2p_ae

/-- Explicit complex zero-trace function `Φ(x) = sin x` in `H²((0, π); ℂ) ∩ H¹₀((0, π); ℂ)`. -/
public abbrev sinComplexZeroTraceH2 := Sobolev.sinComplexZeroTraceH2

/-- Pointwise a.e. value `sinComplexZeroTraceH2.value x = (sin x : ℂ)` on `(0, π)`. -/
theorem value_sinComplexZeroTraceH2_ae :
    sinComplexZeroTraceH2.value =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi]
      fun x ↦ (Real.sin x : ℂ) := Sobolev.value_sinComplexZeroTraceH2_ae

/-- Pointwise a.e. weak Laplacian `sinComplexZeroTraceH2.laplacian x = (-sin x : ℂ)`. -/
theorem laplacian_sinComplexZeroTraceH2_ae :
    sinComplexZeroTraceH2.laplacian =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi]
      fun x ↦ (-Real.sin x : ℂ) := Sobolev.laplacian_sinComplexZeroTraceH2_ae

/-- Non-degeneracy of the 1D Dirichlet witness `sinComplexZeroTraceH2` in `L²((0, π); ℂ)`. -/
theorem sinComplexZeroTraceH2_value_not_ae_zero :
    ¬ (sinComplexZeroTraceH2.value =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] 0) :=
  Sobolev.sinComplexZeroTraceH2_value_not_ae_zero

/-! ### Absorbing Helmholtz operator and frequency-domain equation equivalence -/

section Operator

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Pointwise action of the complex absorbing potential Helmholtz operator
`ℋ Φ(x) = c(x)² ΔΦ(x) + i W(x) Φ(x)` (`eq:helmholtz-absorbing`). -/
def absorbingHelmholtzApply (c W : E → ℝ) (Φ : ComplexZeroTraceH2 μ Ω) (x : E) : ℂ :=
  ((c x ^ 2 : ℝ) : ℂ) * Φ.laplacian x + Complex.I * (W x : ℂ) * Φ.value x

/-- Definitional unfolding of `absorbingHelmholtzApply`. -/
theorem absorbingHelmholtzApply_def (c W : E → ℝ) (Φ : ComplexZeroTraceH2 μ Ω) (x : E) :
    absorbingHelmholtzApply c W Φ x =
      ((c x ^ 2 : ℝ) : ℂ) * Φ.laplacian x + Complex.I * (W x : ℂ) * Φ.value x := by rfl

/-- Pointwise equivalence between `(omega² / c²) Φ + ΔΦ = -f` (`eq:helmholtz`) and
`omega² Φ + ℋ Φ = -c² f` with `W = 0` (`eq:helmholtz-absorbing`) whenever `c x ≠ 0`. -/
theorem helmholtz_div_c_sq_iff {c : E → ℝ} {Φ : ComplexZeroTraceH2 μ Ω} {f : E → ℂ}
    {omega : ℝ} {x : E} (hcx : c x ≠ 0) :
    ((omega ^ 2 / c x ^ 2 : ℝ) : ℂ) * Φ.value x + Φ.laplacian x = -f x ↔
      ((omega ^ 2 : ℝ) : ℂ) * Φ.value x + absorbingHelmholtzApply c 0 Φ x =
        -(((c x ^ 2 : ℝ) : ℂ) * f x) := by
  have hc2 : ((c x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hcx)
  rw [absorbingHelmholtzApply_def]
  simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Complex.ofReal_div]
  have hid : ((omega ^ 2 : ℝ) : ℂ) * Φ.value x + ((c x ^ 2 : ℝ) : ℂ) * Φ.laplacian x =
      ((c x ^ 2 : ℝ) : ℂ) *
        (((omega ^ 2 : ℝ) : ℂ) / ((c x ^ 2 : ℝ) : ℂ) * Φ.value x + Φ.laplacian x) := by
    field_simp [hc2]
  rw [hid, ← mul_neg]; exact (mul_right_inj' hc2).symm

end Operator

/-! ### Measure-theoretic `L^∞` helpers -/

section EssSupHelpers

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

private lemma aestronglyMeasurable_inv_real {f : α → ℝ} (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun x ↦ (f x)⁻¹) ν := hf.aemeasurable.inv.aestronglyMeasurable

private lemma memLp_inv_sq_of_lower_bound {c : α → ℝ} (hc_meas : AEStronglyMeasurable c ν)
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂ν, c₀ ≤ |c x|) : MemLp (fun x ↦ (c x ^ 2)⁻¹) ⊤ ν := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hc_pos
  refine memLp_top_of_bound (aestronglyMeasurable_inv_real (hc_meas.pow 2)) (c₀ ^ 2)⁻¹ ?_
  filter_upwards [hc₀] with x hx
  rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (sq_nonneg _)]
  exact inv_anti₀ (pow_pos hc₀_pos 2)
    (by rw [← sq_abs (c x)]; exact pow_le_pow_left₀ hc₀_pos.le hx 2)

private lemma ae_abs_le_toReal_eLpNorm_top {f : α → ℝ} (hf_meas : AEStronglyMeasurable f ν)
    (hf_bdd : eLpNorm f ⊤ ν ≠ ⊤) : ∀ᵐ x ∂ν, |f x| ≤ (eLpNorm f ⊤ ν).toReal := by
  rw [eLpNorm_exponent_top hf_meas] at hf_bdd ⊢
  filter_upwards [eNorm_ae_le_eLpNormEssSup f ν] with x hx
  rw [← ENNReal.ofReal_le_iff_le_toReal hf_bdd, ← Real.eNorm_eq_ofReal_abs]; exact hx

private lemma eLpNorm_inv_top_ne_top {c : α → ℝ} (hc_meas : AEStronglyMeasurable c ν)
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂ν, c₀ ≤ |c x|) : eLpNorm (fun x ↦ (c x)⁻¹) ⊤ ν ≠ ⊤ := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hc_pos
  refine (memLp_top_of_bound (aestronglyMeasurable_inv_real hc_meas) c₀⁻¹ ?_).eLpNorm_lt_top.ne
  filter_upwards [hc₀] with x hx
  rw [Real.norm_eq_abs, abs_inv]; exact inv_anti₀ hc₀_pos hx

private lemma toReal_eLpNorm_top_pos_of_ae_lower_bound {f : α → ℝ} {m : ℝ} (hν : ν ≠ 0)
    (hf_meas : AEStronglyMeasurable f ν) (hf_bdd : eLpNorm f ⊤ ν ≠ ⊤) (hm_pos : 0 < m)
    (hm : ∀ᵐ x ∂ν, m ≤ |f x|) : 0 < (eLpNorm f ⊤ ν).toReal := by
  have : NeZero ν := ⟨hν⟩
  obtain ⟨x, hx1, hx2⟩ := (hm.and (ae_abs_le_toReal_eLpNorm_top hf_meas hf_bdd)).exists
  exact lt_of_lt_of_le hm_pos (hx1.trans hx2)

end EssSupHelpers

/-! ### Eigenvalue energy identity and imaginary-part bounds -/

section EigenvalueBounds

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private lemma integrable_conj_value_mul_laplacian (Φ : ComplexZeroTraceH2 μ Ω) :
    Integrable (fun x ↦ starRingEnd ℂ (Φ.value x) * Φ.laplacian x) (μ.restrict Ω) :=
  (Complex.conjCLE.toContinuousLinearMap.comp_memLp' Φ.memLp_value).integrable_mul Φ.memLp_laplacian

private lemma integrable_norm_sq_div_c_sq {c : E → ℝ} (Φ : ComplexZeroTraceH2 μ Ω)
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|) :
    Integrable (fun x ↦ ‖Φ.value x‖ ^ 2 / c x ^ 2) (μ.restrict Ω) := by
  refine (Φ.integrable_norm_value_sq.mul_of_top_right
    (memLp_inv_sq_of_lower_bound hc_meas hc_pos)).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.mul_apply]; ring

private lemma integrable_W_mul_norm_sq {W : E → ℝ} (Φ : ComplexZeroTraceH2 μ Ω)
    (hW_meas : AEStronglyMeasurable W (μ.restrict Ω)) (hW_bdd : eLpNorm W ⊤ (μ.restrict Ω) ≠ ⊤) :
    Integrable (fun x ↦ W x * ‖Φ.value x‖ ^ 2) (μ.restrict Ω) :=
  Φ.integrable_norm_value_sq.bdd_mul hW_meas
    ((ae_abs_le_toReal_eLpNorm_top hW_meas hW_bdd).mono fun _ hx ↦ by rwa [Real.norm_eq_abs])

private lemma integrable_W_div_c_sq_mul_norm_sq {c W : E → ℝ} (Φ : ComplexZeroTraceH2 μ Ω)
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hW_meas : AEStronglyMeasurable W (μ.restrict Ω)) (hW_bdd : eLpNorm W ⊤ (μ.restrict Ω) ≠ ⊤) :
    Integrable (fun x ↦ (W x / c x ^ 2) * ‖Φ.value x‖ ^ 2) (μ.restrict Ω) := by
  refine ((integrable_norm_sq_div_c_sq Φ hc_meas hc_pos).bdd_mul hW_meas
    ((ae_abs_le_toReal_eLpNorm_top hW_meas hW_bdd).mono fun _ hx ↦ by
      rwa [Real.norm_eq_abs])).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; ring

private lemma setIntegral_norm_value_sq_pos {Φ : ComplexZeroTraceH2 μ Ω}
    (hΦ_ne : ¬ (Φ.value =ᵐ[μ.restrict Ω] 0)) : 0 < ∫ x in Ω, ‖Φ.value x‖ ^ 2 ∂μ := by
  have hnonneg : 0 ≤ᵐ[μ.restrict Ω] fun x ↦ ‖Φ.value x‖ ^ 2 := ae_of_all _ fun x ↦ sq_nonneg _
  refine (integral_nonneg_of_ae hnonneg).lt_of_ne' fun hzero ↦ hΦ_ne ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg Φ.integrable_norm_value_sq).mp hzero]
    with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

private lemma setIntegral_norm_sq_div_c_sq_pos {c : E → ℝ} {Φ : ComplexZeroTraceH2 μ Ω}
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hΦ_ne : ¬ (Φ.value =ᵐ[μ.restrict Ω] 0)) : 0 < ∫ x in Ω, ‖Φ.value x‖ ^ 2 / c x ^ 2 ∂μ := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hc_pos
  have hnonneg : 0 ≤ᵐ[μ.restrict Ω] fun x ↦ ‖Φ.value x‖ ^ 2 / c x ^ 2 :=
    ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  refine (integral_nonneg_of_ae hnonneg).lt_of_ne' fun hzero ↦ hΦ_ne ?_
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg
    (integrable_norm_sq_div_c_sq Φ hc_meas ⟨c₀, hc₀_pos, hc₀⟩)).mp hzero
  filter_upwards [hae, hc₀] with x hx hcx
  have hc_ne : c x ^ 2 ≠ 0 := pow_ne_zero 2 (abs_pos.mp (lt_of_lt_of_le hc₀_pos hcx))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hx).resolve_right hc_ne))

private lemma restrict_ne_zero_of_not_ae_zero {Φ : ComplexZeroTraceH2 μ Ω}
    (hΦ_ne : ¬ (Φ.value =ᵐ[μ.restrict Ω] 0)) : μ.restrict Ω ≠ 0 :=
  fun hμ0 ↦ hΦ_ne (by rw [hμ0, ae_zero]; exact Filter.eventually_bot)

/-- Strict positivity of `‖c‖_{L^∞(Ω)}² · ‖c⁻¹‖_{L^∞(Ω)}² · ∫_Ω ‖Φ‖² ∂μ` for nonzero `Φ` and
bounded wave speed `c` bounded away from zero. -/
theorem eLpNorm_sq_mul_inv_sq_mul_setIntegral_pos
    {c : E → ℝ} {Φ : ComplexZeroTraceH2 μ Ω}
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hc_bdd : eLpNorm c ⊤ (μ.restrict Ω) ≠ ⊤)
    (hΦ_ne : ¬ (Φ.value =ᵐ[μ.restrict Ω] 0)) :
    0 <
      (eLpNorm c ⊤ (μ.restrict Ω)).toReal ^ 2 *
        (eLpNorm (fun x ↦ (c x)⁻¹) ⊤ (μ.restrict Ω)).toReal ^ 2 *
        ∫ x in Ω, ‖Φ.value x‖ ^ 2 ∂μ := by
  have hμ : μ.restrict Ω ≠ 0 := restrict_ne_zero_of_not_ae_zero hΦ_ne
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hc_pos
  have hc_sup_pos : 0 < (eLpNorm c ⊤ (μ.restrict Ω)).toReal :=
    toReal_eLpNorm_top_pos_of_ae_lower_bound hμ hc_meas hc_bdd hc₀_pos hc₀
  have hcinv_ge : ∀ᵐ x ∂μ.restrict Ω, ((eLpNorm c ⊤ (μ.restrict Ω)).toReal)⁻¹ ≤ |(c x)⁻¹| := by
    filter_upwards [hc₀, ae_abs_le_toReal_eLpNorm_top hc_meas hc_bdd] with x hx_lo hx_hi
    rw [abs_inv]; exact inv_anti₀ (lt_of_lt_of_le hc₀_pos hx_lo) hx_hi
  have hcinv_sup_pos : 0 < (eLpNorm (fun x ↦ (c x)⁻¹) ⊤ (μ.restrict Ω)).toReal :=
    toReal_eLpNorm_top_pos_of_ae_lower_bound hμ (aestronglyMeasurable_inv_real hc_meas)
      (eLpNorm_inv_top_ne_top hc_meas ⟨c₀, hc₀_pos, hc₀⟩) (inv_pos.mpr hc_sup_pos) hcinv_ge
  have hint_pos : 0 < ∫ x in Ω, ‖Φ.value x‖ ^ 2 ∂μ := setIntegral_norm_value_sq_pos hΦ_ne
  positivity

/-- **Weighted energy identity for absorbing Helmholtz eigenfunctions.** If
`Φ ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` satisfies `ℋ Φ(x) = lam Φ(x)` a.e. on `Ω`, then
`lam ∫_Ω |Φ|² / c² = -∫_Ω |∇Φ|² + i ∫_Ω (W / c²) |Φ|²`. -/
theorem absorbing_eigenvalue_weighted_energy_eq
    {c W : E → ℝ} {Φ : ComplexZeroTraceH2 μ Ω} {lam : ℂ}
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hW_meas : AEStronglyMeasurable W (μ.restrict Ω))
    (hW_bdd : eLpNorm W ⊤ (μ.restrict Ω) ≠ ⊤)
    (heig : ∀ᵐ x ∂μ.restrict Ω, absorbingHelmholtzApply c W Φ x = lam * Φ.value x) :
    lam * ((∫ x in Ω, ‖Φ.value x‖ ^ 2 / c x ^ 2 ∂μ : ℝ) : ℂ) =
      -((∫ x in Ω, Φ.gradNormSq x ∂μ : ℝ) : ℂ) +
        Complex.I * ((∫ x in Ω, (W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hc_pos
  have hpt : ∀ᵐ x ∂μ.restrict Ω,
      lam * ((‖Φ.value x‖ ^ 2 / c x ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (Φ.value x) * Φ.laplacian x +
          Complex.I * (((W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [heig, hc₀] with x hx hcx
    rw [absorbingHelmholtzApply_def] at hx
    have hc_ne : ((c x ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (abs_pos.mp (lt_of_lt_of_le hc₀_pos hcx)))
    have hconj_mul : starRingEnd ℂ (Φ.value x) * Φ.value x = ((‖Φ.value x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    calc lam * ((‖Φ.value x‖ ^ 2 / c x ^ 2 : ℝ) : ℂ)
        = (starRingEnd ℂ (Φ.value x) / ((c x ^ 2 : ℝ) : ℂ)) * (lam * Φ.value x) := by
          rw [Complex.ofReal_div, ← hconj_mul]; ring
      _ = starRingEnd ℂ (Φ.value x) * Φ.laplacian x +
            Complex.I * (((W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 : ℝ) : ℂ) := by
          rw [← hx, mul_add]; congr 1
          · field_simp [hc_ne]
          · rw [Complex.ofReal_mul, Complex.ofReal_div, ← hconj_mul]; ring
  have hint_rhs2 : Integrable
      (fun x ↦ Complex.I * (((W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 : ℝ) : ℂ)) (μ.restrict Ω) :=
    ((integrable_W_div_c_sq_mul_norm_sq Φ hc_meas ⟨c₀, hc₀_pos, hc₀⟩ hW_meas hW_bdd).ofReal
      ).const_mul Complex.I
  calc lam * ((∫ x in Ω, ‖Φ.value x‖ ^ 2 / c x ^ 2 ∂μ : ℝ) : ℂ)
      = ∫ x in Ω, lam * ((‖Φ.value x‖ ^ 2 / c x ^ 2 : ℝ) : ℂ) ∂μ := by
        rw [← integral_complex_ofReal, ← integral_const_mul]
    _ = ∫ x in Ω, (starRingEnd ℂ (Φ.value x) * Φ.laplacian x +
          Complex.I * (((W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 : ℝ) : ℂ)) ∂μ := integral_congr_ae hpt
    _ = -((∫ x in Ω, Φ.gradNormSq x ∂μ : ℝ) : ℂ) +
          Complex.I * ((∫ x in Ω, (W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
        rw [integral_add (integrable_conj_value_mul_laplacian Φ) hint_rhs2,
          Φ.setIntegral_conj_value_mul_laplacian, integral_const_mul, integral_complex_ofReal]

/-- **Exact Rayleigh quotient formula for `lam.im`.** For any nonzero eigenfunction
`Φ ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` of `ℋ = c² Δ + i W` with eigenvalue `lam`,
`lam.im = (∫_Ω (W / c²) |Φ|²) / (∫_Ω |Φ|² / c²)`. -/
theorem absorbing_eigenvalue_im_eq
    {c W : E → ℝ} {Φ : ComplexZeroTraceH2 μ Ω} {lam : ℂ}
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hW_meas : AEStronglyMeasurable W (μ.restrict Ω))
    (hW_bdd : eLpNorm W ⊤ (μ.restrict Ω) ≠ ⊤)
    (hΦ_ne : ¬ (Φ.value =ᵐ[μ.restrict Ω] 0))
    (heig : ∀ᵐ x ∂μ.restrict Ω, absorbingHelmholtzApply c W Φ x = lam * Φ.value x) :
    lam.im =
      (∫ x in Ω, (W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 ∂μ) /
        (∫ x in Ω, ‖Φ.value x‖ ^ 2 / c x ^ 2 ∂μ) := by
  have henergy := absorbing_eigenvalue_weighted_energy_eq hc_meas hc_pos hW_meas hW_bdd heig
  have hD_pos : 0 < ∫ x in Ω, ‖Φ.value x‖ ^ 2 / c x ^ 2 ∂μ :=
    setIntegral_norm_sq_div_c_sq_pos hc_meas hc_pos hΦ_ne
  have him := congrArg Complex.im henergy
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.add_im, Complex.neg_im, neg_zero, Complex.I_re, Complex.I_im, one_mul] at him
  exact eq_div_of_mul_eq hD_pos.ne' him

/-- **Quantitative lower bound on `lam.im`.** Under `W ≥ 0` a.e. and `c, c⁻¹ ∈ L^∞(Ω)`, every
nonzero Dirichlet eigenfunction `Φ ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` of `ℋ = c² Δ + i W` satisfies
`(∫_Ω W |Φ|²) / (‖c‖_{L^∞(Ω)}² ‖c⁻¹‖_{L^∞(Ω)}² ∫_Ω |Φ|²) ≤ lam.im`. -/
theorem absorbing_eigenvalue_im_lower_bound
    {c W : E → ℝ} {Φ : ComplexZeroTraceH2 μ Ω} {lam : ℂ}
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hc_bdd : eLpNorm c ⊤ (μ.restrict Ω) ≠ ⊤)
    (hW_meas : AEStronglyMeasurable W (μ.restrict Ω))
    (hW_bdd : eLpNorm W ⊤ (μ.restrict Ω) ≠ ⊤)
    (hW_nonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ W x)
    (hΦ_ne : ¬ (Φ.value =ᵐ[μ.restrict Ω] 0))
    (heig : ∀ᵐ x ∂μ.restrict Ω, absorbingHelmholtzApply c W Φ x = lam * Φ.value x) :
    (∫ x in Ω, W x * ‖Φ.value x‖ ^ 2 ∂μ) /
        ((eLpNorm c ⊤ (μ.restrict Ω)).toReal ^ 2 *
          (eLpNorm (fun x ↦ (c x)⁻¹) ⊤ (μ.restrict Ω)).toReal ^ 2 *
          ∫ x in Ω, ‖Φ.value x‖ ^ 2 ∂μ) ≤
      lam.im := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hc_pos
  set C_sup : ℝ := (eLpNorm c ⊤ (μ.restrict Ω)).toReal
  set Cinv_sup : ℝ := (eLpNorm (fun x ↦ (c x)⁻¹) ⊤ (μ.restrict Ω)).toReal
  set N : ℝ := ∫ x in Ω, W x * ‖Φ.value x‖ ^ 2 ∂μ
  set D : ℝ := ∫ x in Ω, ‖Φ.value x‖ ^ 2 / c x ^ 2 ∂μ
  have hc_le : ∀ᵐ x ∂μ.restrict Ω, |c x| ≤ C_sup := ae_abs_le_toReal_eLpNorm_top hc_meas hc_bdd
  have hcinv_le : ∀ᵐ x ∂μ.restrict Ω, |(c x)⁻¹| ≤ Cinv_sup :=
    ae_abs_le_toReal_eLpNorm_top (aestronglyMeasurable_inv_real hc_meas)
      (eLpNorm_inv_top_ne_top hc_meas ⟨c₀, hc₀_pos, hc₀⟩)
  have hnum_le : N / C_sup ^ 2 ≤ ∫ x in Ω, (W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 ∂μ := by
    rw [← integral_div]
    refine integral_mono_ae ((integrable_W_mul_norm_sq Φ hW_meas hW_bdd).div_const (C_sup ^ 2))
      (integrable_W_div_c_sq_mul_norm_sq Φ hc_meas ⟨c₀, hc₀_pos, hc₀⟩ hW_meas hW_bdd) ?_
    filter_upwards [hW_nonneg, hc₀, hc_le] with x hWx hcx_lo hcx_hi
    have hc_sq : 0 < c x ^ 2 ∧ c x ^ 2 ≤ C_sup ^ 2 := by
      rw [← sq_abs (c x)]
      exact ⟨pow_pos (lt_of_lt_of_le hc₀_pos hcx_lo) 2, pow_le_pow_left₀ (abs_nonneg _) hcx_hi 2⟩
    calc W x * ‖Φ.value x‖ ^ 2 / C_sup ^ 2 = (W x * ‖Φ.value x‖ ^ 2) * (C_sup ^ 2)⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ (W x * ‖Φ.value x‖ ^ 2) * (c x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hc_sq.1 hc_sq.2) (mul_nonneg hWx (sq_nonneg _))
      _ = (W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 := by ring
  have hden_le : D ≤ Cinv_sup ^ 2 * ∫ x in Ω, ‖Φ.value x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_norm_sq_div_c_sq Φ hc_meas ⟨c₀, hc₀_pos, hc₀⟩)
      (Φ.integrable_norm_value_sq.const_mul (Cinv_sup ^ 2)) ?_
    filter_upwards [hcinv_le] with x hcinvx
    calc ‖Φ.value x‖ ^ 2 / c x ^ 2 = |(c x)⁻¹| ^ 2 * ‖Φ.value x‖ ^ 2 := by
          rw [abs_inv, inv_pow, sq_abs]; ring
      _ ≤ Cinv_sup ^ 2 * ‖Φ.value x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hcinvx 2) (sq_nonneg _)
  have hD_pos : 0 < D := setIntegral_norm_sq_div_c_sq_pos hc_meas ⟨c₀, hc₀_pos, hc₀⟩ hΦ_ne
  have hN0_nonneg : 0 ≤ N / C_sup ^ 2 := div_nonneg
    (integral_nonneg_of_ae (hW_nonneg.mono fun _ hWx ↦ mul_nonneg hWx (sq_nonneg _)))
      (sq_nonneg C_sup)
  rw [absorbing_eigenvalue_im_eq hc_meas ⟨c₀, hc₀_pos, hc₀⟩ hW_meas hW_bdd hΦ_ne heig]
  calc N / (C_sup ^ 2 * Cinv_sup ^ 2 * ∫ x in Ω, ‖Φ.value x‖ ^ 2 ∂μ)
      = (N / C_sup ^ 2) / (Cinv_sup ^ 2 * ∫ x in Ω, ‖Φ.value x‖ ^ 2 ∂μ) := by
        rw [div_div, mul_assoc]
    _ ≤ (N / C_sup ^ 2) / D := div_le_div_of_nonneg_left hN0_nonneg hD_pos hden_le
    _ ≤ (∫ x in Ω, (W x / c x ^ 2) * ‖Φ.value x‖ ^ 2 ∂μ) / D :=
        div_le_div_of_nonneg_right hnum_le hD_pos.le

/-- **Nonnegativity of `lam.im` for measurable wave speed `c`.** Any nonzero Dirichlet
eigenfunction `Φ ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` of `ℋ = c² Δ + i W` with `c` measurable and bounded away
from zero and `0 ≤ W ∈ L^∞(Ω)` satisfies `0 ≤ lam.im`. -/
theorem absorbing_eigenvalue_im_nonneg
    {c W : E → ℝ} {Φ : ComplexZeroTraceH2 μ Ω} {lam : ℂ}
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hW_meas : AEStronglyMeasurable W (μ.restrict Ω))
    (hW_bdd : eLpNorm W ⊤ (μ.restrict Ω) ≠ ⊤)
    (hW_nonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ W x)
    (hΦ_ne : ¬ (Φ.value =ᵐ[μ.restrict Ω] 0))
    (heig : ∀ᵐ x ∂μ.restrict Ω, absorbingHelmholtzApply c W Φ x = lam * Φ.value x) :
    0 ≤ lam.im := by
  rw [absorbing_eigenvalue_im_eq hc_meas hc_pos hW_meas hW_bdd hΦ_ne heig]
  exact div_nonneg (integral_nonneg_of_ae
      (hW_nonneg.mono fun _ hWx ↦ mul_nonneg (div_nonneg hWx (sq_nonneg _)) (sq_nonneg _)))
    (setIntegral_norm_sq_div_c_sq_pos hc_meas hc_pos hΦ_ne).le

/-- **Upper half-plane eigenvalue proposition for smooth bounded wave speed `c`.** If
`c ∈ C^∞(Ω) ∩ L^∞(Ω)` is bounded below away from zero, `W ∈ L^∞(Ω)` satisfies `W ≥ 0` a.e. on `Ω`,
and a nonzero `Φ ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` satisfies `ℋ Φ = lam Φ` a.e. on `Ω`, then both the
quantitative `L^∞` lower bound and `0 ≤ lam.im` hold. -/
theorem absorbing_eigenvalue_im_nonneg_of_contDiffOn
    {c W : E → ℝ} {Φ : ComplexZeroTraceH2 μ Ω} {lam : ℂ}
    (hc_smooth : ContDiffOn ℝ ∞ c Ω)
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hc_bdd : eLpNorm c ⊤ (μ.restrict Ω) ≠ ⊤)
    (hW_meas : AEStronglyMeasurable W (μ.restrict Ω))
    (hW_bdd : eLpNorm W ⊤ (μ.restrict Ω) ≠ ⊤)
    (hW_nonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ W x)
    (hΦ_ne : ¬ (Φ.value =ᵐ[μ.restrict Ω] 0))
    (heig : ∀ᵐ x ∂μ.restrict Ω, absorbingHelmholtzApply c W Φ x = lam * Φ.value x) :
    (∫ x in Ω, W x * ‖Φ.value x‖ ^ 2 ∂μ) /
        ((eLpNorm c ⊤ (μ.restrict Ω)).toReal ^ 2 *
          (eLpNorm (fun x ↦ (c x)⁻¹) ⊤ (μ.restrict Ω)).toReal ^ 2 *
          ∫ x in Ω, ‖Φ.value x‖ ^ 2 ∂μ) ≤
      lam.im ∧
      0 ≤ lam.im := by
  have hc_meas : AEStronglyMeasurable c (μ.restrict Ω) :=
    hc_smooth.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet
  have hlb := absorbing_eigenvalue_im_lower_bound hc_meas hc_pos hc_bdd hW_meas hW_bdd
    hW_nonneg hΦ_ne heig
  exact ⟨hlb, le_trans (div_nonneg (integral_nonneg_of_ae (hW_nonneg.mono fun _ hWx ↦
    mul_nonneg hWx (sq_nonneg _)))
    (eLpNorm_sq_mul_inv_sq_mul_setIntegral_pos hc_meas hc_pos hc_bdd hΦ_ne).le) hlb⟩

/-- **Strict lower bound on `lam.im` under uniform absorbing shift `W ≥ W_min > 0`.** When
`W_min ≤ W` a.e. on `Ω` for `W_min > 0`, every nonzero Dirichlet eigenfunction
`Φ ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` of `ℋ = c² Δ + i W` satisfies
`W_min / (‖c‖_{L^∞(Ω)}² ‖c⁻¹‖_{L^∞(Ω)}²) ≤ lam.im` and `0 < lam.im`. -/
theorem absorbing_eigenvalue_im_pos_of_lower_bound
    {c W : E → ℝ} {Φ : ComplexZeroTraceH2 μ Ω} {lam : ℂ} {W_min : ℝ}
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hc_bdd : eLpNorm c ⊤ (μ.restrict Ω) ≠ ⊤)
    (hW_meas : AEStronglyMeasurable W (μ.restrict Ω))
    (hW_bdd : eLpNorm W ⊤ (μ.restrict Ω) ≠ ⊤)
    (hW_min_pos : 0 < W_min)
    (hW_ge : ∀ᵐ x ∂μ.restrict Ω, W_min ≤ W x)
    (hΦ_ne : ¬ (Φ.value =ᵐ[μ.restrict Ω] 0))
    (heig : ∀ᵐ x ∂μ.restrict Ω, absorbingHelmholtzApply c W Φ x = lam * Φ.value x) :
    W_min /
        ((eLpNorm c ⊤ (μ.restrict Ω)).toReal ^ 2 *
          (eLpNorm (fun x ↦ (c x)⁻¹) ⊤ (μ.restrict Ω)).toReal ^ 2) ≤
      lam.im ∧
      0 < lam.im := by
  set C_sup : ℝ := (eLpNorm c ⊤ (μ.restrict Ω)).toReal
  set Cinv_sup : ℝ := (eLpNorm (fun x ↦ (c x)⁻¹) ⊤ (μ.restrict Ω)).toReal
  set I2 : ℝ := ∫ x in Ω, ‖Φ.value x‖ ^ 2 ∂μ
  have hW_nonneg : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ W x := hW_ge.mono fun _ hx ↦ hW_min_pos.le.trans hx
  have hlb := absorbing_eigenvalue_im_lower_bound hc_meas hc_pos hc_bdd hW_meas hW_bdd
    hW_nonneg hΦ_ne heig
  have hint_pos : 0 < I2 := setIntegral_norm_value_sq_pos hΦ_ne
  have hden_pos : 0 < C_sup ^ 2 * Cinv_sup ^ 2 * I2 :=
    eLpNorm_sq_mul_inv_sq_mul_setIntegral_pos hc_meas hc_pos hc_bdd hΦ_ne
  have hnum_ge : W_min * I2 ≤ ∫ x in Ω, W x * ‖Φ.value x‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_ae (Φ.integrable_norm_value_sq.const_mul W_min)
      (integrable_W_mul_norm_sq Φ hW_meas hW_bdd)
      (hW_ge.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg _))
  have hmain : W_min / (C_sup ^ 2 * Cinv_sup ^ 2) ≤ lam.im := calc
    W_min / (C_sup ^ 2 * Cinv_sup ^ 2)
        = (W_min * I2) / (C_sup ^ 2 * Cinv_sup ^ 2 * I2) := by
          rw [mul_div_mul_right _ _ hint_pos.ne']
    _ ≤ (∫ x in Ω, W x * ‖Φ.value x‖ ^ 2 ∂μ) / (C_sup ^ 2 * Cinv_sup ^ 2 * I2) :=
        div_le_div_of_nonneg_right hnum_ge hden_pos.le
    _ ≤ lam.im := hlb
  exact ⟨hmain,
    lt_of_lt_of_le (div_pos hW_min_pos (pos_of_mul_pos_left hden_pos hint_pos.le)) hmain⟩

/-- **Uniform spectral gap `λ* = min_k Im(λ_k) > 0` under uniform absorbing shift
`W ≥ W_min > 0`.** For any nonempty finite family of nonzero Dirichlet eigenfunctions
`Φ k ∈ H²(Ω; ℂ) ∩ H¹₀(Ω; ℂ)` of `ℋ = c² Δ + i W` with eigenvalues `lam k`,
`W_min / (‖c‖_{L^∞(Ω)}² ‖c⁻¹‖_{L^∞(Ω)}²) ≤ min_k (lam k).im` and `0 < min_k (lam k).im`. -/
theorem absorbing_min_im_eigenvalue_pos_of_lower_bound
    {ι : Type*} [Fintype ι] [Nonempty ι] {c W : E → ℝ} {Φ : ι → ComplexZeroTraceH2 μ Ω}
    {lam : ι → ℂ} {W_min : ℝ}
    (hc_meas : AEStronglyMeasurable c (μ.restrict Ω))
    (hc_pos : ∃ c₀ > 0, ∀ᵐ x ∂μ.restrict Ω, c₀ ≤ |c x|)
    (hc_bdd : eLpNorm c ⊤ (μ.restrict Ω) ≠ ⊤)
    (hW_meas : AEStronglyMeasurable W (μ.restrict Ω))
    (hW_bdd : eLpNorm W ⊤ (μ.restrict Ω) ≠ ⊤)
    (hW_min_pos : 0 < W_min)
    (hW_ge : ∀ᵐ x ∂μ.restrict Ω, W_min ≤ W x)
    (hΦ_ne : ∀ k, ¬ ((Φ k).value =ᵐ[μ.restrict Ω] 0))
    (heig : ∀ k, ∀ᵐ x ∂μ.restrict Ω,
      absorbingHelmholtzApply c W (Φ k) x = lam k * (Φ k).value x) :
    W_min /
        ((eLpNorm c ⊤ (μ.restrict Ω)).toReal ^ 2 *
          (eLpNorm (fun x ↦ (c x)⁻¹) ⊤ (μ.restrict Ω)).toReal ^ 2) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (lam k).im) ∧
      0 < Finset.univ.inf' Finset.univ_nonempty (fun k ↦ (lam k).im) := by
  have hk : ∀ k,
      W_min /
          ((eLpNorm c ⊤ (μ.restrict Ω)).toReal ^ 2 *
            (eLpNorm (fun x ↦ (c x)⁻¹) ⊤ (μ.restrict Ω)).toReal ^ 2) ≤
        (lam k).im ∧
        0 < (lam k).im :=
    fun k ↦ absorbing_eigenvalue_im_pos_of_lower_bound hc_meas hc_pos hc_bdd hW_meas hW_bdd
      hW_min_pos hW_ge (hΦ_ne k) (heig k)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ (lam k).im)
  exact ⟨Finset.le_inf' Finset.univ_nonempty (fun k ↦ (lam k).im) fun k _ ↦ (hk k).1,
    hk₀ ▸ (hk k₀).2⟩

end EigenvalueBounds

/-! ### Concrete intended-domain Dirichlet eigenfunction witness on `(0, π)` -/

section Witness

/-- On `(0, π)` with constant coefficients `c ≡ 1` and `W ≡ 1`, `sinComplexZeroTraceH2` is a strong
`L²` eigenfunction of `ℋ = c² Δ + i W` with eigenvalue `-1 + i`. -/
theorem sinComplexZeroTraceH2_eigenvalue_eq :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict intervalZeroPi,
      absorbingHelmholtzApply (fun _ ↦ 1) (fun _ ↦ 1) sinComplexZeroTraceH2 x =
        (-1 + Complex.I) * sinComplexZeroTraceH2.value x := by
  filter_upwards [value_sinComplexZeroTraceH2_ae, laplacian_sinComplexZeroTraceH2_ae]
    with x hv hl
  rw [absorbingHelmholtzApply_def, hv, hl]; push_cast; ring

/-- Non-vacuity and sharpness check: `sinComplexZeroTraceH2` on `(0, π)` with `c ≡ 1`, `W ≡ 1`,
`W_min = 1`, and `lam = -1 + i` is non-zero in `L²((0, π); ℂ)`, satisfies
`ℋ Φ = (-1 + i) Φ` a.e., satisfies every hypothesis of both
`absorbing_eigenvalue_im_nonneg_of_contDiffOn` and `absorbing_eigenvalue_im_pos_of_lower_bound`,
and attains `W_min / (‖c‖_{L^∞}² ‖c⁻¹‖_{L^∞}²) = 1 = lam.im`. -/
theorem sinComplexZeroTraceH2_satisfies_absorbing_bounds :
    ¬ (sinComplexZeroTraceH2.value =ᵐ[(volume : Measure ℝ).restrict intervalZeroPi] 0) ∧
    (∀ᵐ x ∂(volume : Measure ℝ).restrict intervalZeroPi,
      absorbingHelmholtzApply (fun _ ↦ 1) (fun _ ↦ 1) sinComplexZeroTraceH2 x =
        (-1 + Complex.I) * sinComplexZeroTraceH2.value x) ∧
    0 ≤ (-1 + Complex.I).im ∧
    ((1 : ℝ) /
        ((eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) ⊤
            ((volume : Measure ℝ).restrict intervalZeroPi)).toReal ^ 2 *
          (eLpNorm (fun x : ℝ ↦ ((fun _ : ℝ ↦ (1 : ℝ)) x)⁻¹) ⊤
            ((volume : Measure ℝ).restrict intervalZeroPi)).toReal ^ 2) ≤
        (-1 + Complex.I).im ∧
      0 < (-1 + Complex.I).im) ∧
    (1 : ℝ) /
        ((eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) ⊤
            ((volume : Measure ℝ).restrict intervalZeroPi)).toReal ^ 2 *
          (eLpNorm (fun x : ℝ ↦ ((fun _ : ℝ ↦ (1 : ℝ)) x)⁻¹) ⊤
            ((volume : Measure ℝ).restrict intervalZeroPi)).toReal ^ 2) =
      (-1 + Complex.I).im := by
  let ν := (volume : Measure ℝ).restrict intervalZeroPi
  have hc_meas : AEStronglyMeasurable (fun _ : ℝ ↦ (1 : ℝ)) ν := aestronglyMeasurable_const
  have hc_pos : ∃ c₀ > 0, ∀ᵐ _ ∂ν, c₀ ≤ |(1 : ℝ)| := ⟨1, one_pos, ae_of_all _ fun _ ↦ by norm_num⟩
  have hc_bdd : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) ⊤ ν ≠ ⊤ := (memLp_top_const (1 : ℝ)).eLpNorm_lt_top.ne
  have hprop := absorbing_eigenvalue_im_nonneg_of_contDiffOn
    (Φ := sinComplexZeroTraceH2) (lam := -1 + Complex.I)
    contDiffOn_const hc_pos hc_bdd hc_meas hc_bdd (ae_of_all _ fun _ ↦ zero_le_one)
    sinComplexZeroTraceH2_value_not_ae_zero sinComplexZeroTraceH2_eigenvalue_eq
  have hpos := absorbing_eigenvalue_im_pos_of_lower_bound
    (Φ := sinComplexZeroTraceH2) (lam := -1 + Complex.I) (W_min := 1)
    hc_meas hc_pos hc_bdd hc_meas hc_bdd one_pos (ae_of_all _ fun _ ↦ le_rfl)
    sinComplexZeroTraceH2_value_not_ae_zero sinComplexZeroTraceH2_eigenvalue_eq
  have heLp1 : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) ⊤ ν = 1 := by
    rw [eLpNorm_const (1 : ℝ) (by simp)
      (restrict_ne_zero_of_not_ae_zero sinComplexZeroTraceH2_value_not_ae_zero)]; simp
  have heLp_inv : eLpNorm (fun x : ℝ ↦ ((fun _ : ℝ ↦ (1 : ℝ)) x)⁻¹) ⊤ ν = 1 := by
    simpa only [inv_one] using heLp1
  refine ⟨sinComplexZeroTraceH2_value_not_ae_zero, sinComplexZeroTraceH2_eigenvalue_eq,
    hprop.2, hpos, ?_⟩
  change (1 : ℝ) / ((eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) ⊤ ν).toReal ^ 2 *
    (eLpNorm (fun x : ℝ ↦ ((fun _ : ℝ ↦ (1 : ℝ)) x)⁻¹) ⊤ ν).toReal ^ 2) = (-1 + Complex.I).im
  rw [heLp1, heLp_inv]; simp

end Witness

end Papers.arxiv_2506_03617
