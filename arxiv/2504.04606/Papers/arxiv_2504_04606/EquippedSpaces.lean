module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Jaramillo Quiceno, Plamen
   Neytchev Nechev, "On the Deformed Algebras Applications to Quantum Physics", arXiv:2504.04606
   (v1), https://arxiv.org/abs/2504.04606v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04606.AlgebraAndDerivative
public import PaperLib.Analysis.QCalculus.Symmetric
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Section 4: Equipped (Rigged) Hilbert Spaces and $q$-Deformed Fock States

Formalization of Section 4 (`Equipped spaces`, L100–128) of *On the Deformed Algebras Applications
to Quantum Physics* (`arXiv:2504.04606v1`), under standard Lean axioms:

1. **Equipped Hilbert space $\mathcal{S} \hookrightarrow L^2 \hookrightarrow \mathcal{S}'$**
   (L102–111): `l2_separable`, `isometricEquiv_of_hilbertBasis`
   (`TauCeti.twoPiHermiteHilbertBasis`, `twoPiHermite_basis_eq_schwartz_toLp`),
   `schwartz_toLp_injective`, `schwartz_unique_ae_representative`, `schwartz_toLp_denseRange`,
   `lp_toTemperedDistribution_injective`, `real_gelfandDual_injective`,
   `gaussian_schwartz_ne_zero`, `dirac_toTemperedDistribution_eq_delta`, `dirac_integral_eq_eval`,
   `dirac_toTemperedDistribution_apply`, `finite_dirac_sum_apply`,
   `finite_dirac_measure_sum_apply`, `delta_notMem_range_lp_toTemperedDistributionCLM`.
2. **Vacuum $L^2$ non-existence and $q^2$-vs-$q$-invariance** (L112–116):
   `no_nonzero_l2_vacuum_real`, `no_nonzero_l2_vacuum_complex`, `no_nonzero_l2_vacuum_complex_ae`
   for  (`symmQDerivComplex`), `exists_symmQDeriv_zero_not_fockLadder`
   (`oscillatingVacuum`), and `eq_const_of_symmQDerivComplex_eq_zero_of_continuousAt_zero`.
3. **Fock ladder and $\mathcal{S}'$ realization** (L116–128): `fockState`
   (`symmQDeriv_fockState_zero`, `symmQDeriv_fockState_succ`, `symmQDeriv_fockState`,
   `mul_x_fockState`),  (`numberOp_fockState`, `symmQInt_ne_nat_of_two_le`), and for
   $\psi_0 \equiv 1$, `fockStateDist` (`smulLeftCLM_x_fockStateDist`,
   `symmQDerivComplex_fockStateDist_succ`, `symmNumberOpDist`, `schwartzScaleCLM`,
   `symmNumberOpAdjointCLM`, `symmNumberOpDist_fockStateDist`,
   `symmNumberOpDist_fockStateDist_eq_smul_symmQDeriv`).

## Errata addressed

* `Quantum-algebras.tex` L106: Writes $(\mathcal{S}^* \subset H_z^*, \mathcal{S})$ with the
  inclusion reversed; the canonical rigged Hilbert space is
  $\mathcal{S} \hookrightarrow L^2 \hookrightarrow \mathcal{S}'$, and
  `delta_notMem_range_lp_toTemperedDistributionCLM` shows $\delta_{x_0} \notin L^2(\mathbb{R})$.
* `Quantum-algebras.tex` L112–116: No nonzero $\psi_0 \in L^2(\mathbb{R}, \mathbb{C})$ satisfies
  $D^{(q)}_x \psi_0 = 0$ a.e. for $q \in (0, 1)$, and pointwise on $\mathbb{R} \setminus \{0\}$
  it enforces only $q^2$-invariance, not $q$-invariance (automatic under continuity at $0$). Thus
  Fock states live in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ not $L^2(\mathbb{R}, \mathbb{C})$.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_04606

open MeasureTheory MeasureTheory.Measure SchwartzMap TemperedDistribution
open scoped ComplexConjugate InnerProductSpace ENNReal

/-! ### 1. Equipped / rigged Hilbert space and Dirac point measures -/

section EquippedSpace

/-- The Hilbert space `L²(ℝ, ℂ)` is separable. -/
theorem l2_separable : TopologicalSpace.SeparableSpace (Lp ℂ 2 (volume : Measure ℝ)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩; exact inferInstance

/-- Unitary isomorphism `H ≃ₗᵢ[ℂ] L²(ℝ, ℂ)` from a countable `HilbertBasis`. -/
def isometricEquiv_of_hilbertBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ℕ ℂ H) : H ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  b.repr.trans (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.symm

/-- Evaluation formula for `isometricEquiv_of_hilbertBasis`. -/
@[simp]
theorem isometricEquiv_of_hilbertBasis_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ℕ ℂ H) (x : H) :
    isometricEquiv_of_hilbertBasis b x =
      (TauCeti.twoPiHermiteHilbertBasis ℂ).repr.symm (b.repr x) := by
  rw [isometricEquiv_of_hilbertBasis]; rfl

/-- Every vector of `TauCeti.twoPiHermiteHilbertBasis ℂ` has a Schwartz representative. -/
theorem twoPiHermite_basis_eq_schwartz_toLp (n : ℕ) :
    (TauCeti.twoPiHermiteHilbertBasis ℂ) n =
      (TauCeti.twoPiHermiteSchwartzMap n).toLp 2 (volume : Measure ℝ) := by
  rw [TauCeti.coe_twoPiHermiteHilbertBasis, TauCeti.toLp_twoPiHermiteSchwartzMap]

/-- The canonical embedding `𝓢(ℝ, ℂ) → L²(ℝ, ℂ)` is injective. -/
theorem schwartz_toLp_injective :
    Function.Injective (fun f : 𝓢(ℝ, ℂ) ↦ f.toLp 2 (volume : Measure ℝ)) :=
  SchwartzMap.injective_toLp 2 volume

/-- Each `L²` equivalence class contains at most one Schwartz representative. -/
theorem schwartz_unique_ae_representative {f g : 𝓢(ℝ, ℂ)} (h : (f : ℝ → ℂ) =ᵐ[volume] g) :
    f = g :=
  SchwartzMap.ext (congrFun ((Continuous.ae_eq_iff_eq volume f.continuous g.continuous).mp h))

/-- The Schwartz subspace `𝓢(ℝ, ℂ)` has dense range in `L²(ℝ, ℂ)`. -/
theorem schwartz_toLp_denseRange :
    DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
  SchwartzMap.denseRange_toLpCLM (by simp)

/-- The canonical embedding `L²(ℝ, ℂ) → 𝓢'(ℝ, ℂ)` is injective. -/
theorem lp_toTemperedDistribution_injective :
    Function.Injective (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2) := by
  rw [← ContinuousLinearMap.coe_coe]
  exact LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot

/-- A dense `V →L[ℝ] L²(ℝ, ℝ)` induces an injective `gelfandDual`. -/
theorem real_gelfandDual_injective {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (ι : V →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (hι : DenseRange ι) :
    Function.Injective ι.gelfandDual := ι.gelfandDual_injective hι

/-- The standard Gaussian provides a concrete nonzero element of `𝓢(ℝ, ℂ)`. -/
theorem gaussian_schwartz_ne_zero :
    (SchwartzMap.gaussian (V := ℝ) (by norm_num : (0 : ℝ) < (1 : ℂ).re) : 𝓢(ℝ, ℂ)) ≠ 0 := by
  intro h; have h0 := DFunLike.congr_fun h 0; simp [SchwartzMap.gaussian_apply] at h0

/-- The tempered distribution of `Measure.dirac x₀` equals `TemperedDistribution.delta x₀`. -/
theorem dirac_toTemperedDistribution_eq_delta (x₀ : ℝ) :
    (MeasureTheory.Measure.dirac x₀).toTemperedDistribution = TemperedDistribution.delta x₀ :=
  TemperedDistribution.toTemperedDistribution_dirac_eq_delta x₀

/-- Integrating `f : 𝓢(ℝ, ℂ)` against `Measure.dirac x₀` evaluates `f` at `x₀`. -/
theorem dirac_integral_eq_eval (x₀ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, f x ∂(MeasureTheory.Measure.dirac x₀) = f x₀ :=
  integral_dirac' f x₀ f.continuous.stronglyMeasurable

/-- Point-measure realization `(Measure.dirac x₀).toTemperedDistribution f = f x₀`. -/
theorem dirac_toTemperedDistribution_apply (x₀ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (MeasureTheory.Measure.dirac x₀).toTemperedDistribution f = f x₀ := by
  rw [dirac_toTemperedDistribution_eq_delta, TemperedDistribution.delta_apply]

/-- Finite linear combinations of Dirac functionals evaluate by finite evaluation sums. -/
theorem finite_dirac_sum_apply {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    (f : 𝓢(ℝ, ℂ)) :
    (∑ i ∈ s, c i • TemperedDistribution.delta (x i)) f = ∑ i ∈ s, c i * f (x i) := by
  simp [sum_apply, smul_apply, smul_eq_mul]

/-- Point-measure integral realization of finite linear combinations of Dirac deltas. -/
theorem finite_dirac_measure_sum_apply {ι : Type*} (s : Finset ι) (c : ι → ℂ) (x : ι → ℝ)
    (f : 𝓢(ℝ, ℂ)) :
    (∑ i ∈ s, c i • (MeasureTheory.Measure.dirac (x i)).toTemperedDistribution) f =
      ∑ i ∈ s, c i * ∫ t : ℝ, f t ∂(MeasureTheory.Measure.dirac (x i)) := by
  simp [sum_apply, smul_apply, smul_eq_mul]

/-- The Dirac functional `δ_{x₀}` does not lie in the range of `L²(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ)`,
refuting the reversed inclusion `𝓢* ⊂ H_z*` in `Quantum-algebras.tex` L106. -/
theorem delta_notMem_range_lp_toTemperedDistributionCLM (x₀ : ℝ) :
    TemperedDistribution.delta x₀ ∉
      Set.range (MeasureTheory.Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2) := by
  rintro ⟨g, hg⟩
  let δ : ℝ := 1 / (8 * (‖g‖ + 1) ^ 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨ψ, hψ_tsupp, hψ_comp, hψ_cd, hψ_range, hψ_val⟩ := exists_contDiff_tsupport_subset
    (n := (⊤ : ℕ∞)) (Ioo_mem_nhds (sub_lt_self x₀ hδ) (lt_add_of_pos_right x₀ hδ))
  let φr : 𝓢(ℝ, ℝ) := hψ_comp.toSchwartzMap hψ_cd
  let φ : 𝓢(ℝ, ℂ) := φr.postcompCLM Complex.ofRealCLM
  have hφ_apply (x : ℝ) : φ x = (ψ x : ℂ) := by
    simp [φ, φr, HasCompactSupport.toSchwartzMap_toFun]
  have hinner : inner ℂ (φ.toLp 2 volume) g = (1 : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x : ℝ ↦ inner ℂ ((φ.toLp 2 volume : ℝ → ℂ) x) (g x)) =ᵐ[volume]
        fun x : ℝ ↦ φ x • g x := by
      filter_upwards [SchwartzMap.coeFn_toLp φ 2 volume] with x hx
      rw [hx, RCLike.inner_apply, hφ_apply, Complex.conj_ofReal, smul_eq_mul, mul_comm]
    rw [integral_congr_ae hae, ← MeasureTheory.Lp.toTemperedDistribution_apply g φ,
      ← MeasureTheory.Lp.toTemperedDistributionCLM_apply g, hg,
      TemperedDistribution.delta_apply, hφ_apply, hψ_val, Complex.ofReal_one]
  have hcs : (1 : ℝ) ≤ ‖φ.toLp 2 volume‖ * ‖g‖ := by
    simpa [hinner] using norm_inner_le_norm (𝕜 := ℂ) (φ.toLp 2 volume) g
  have hnorm_le : ‖φ.toLp 2 volume‖ ≤ Real.sqrt (2 * δ) := by
    rw [MeasureTheory.Lp.norm_def,
      MeasureTheory.eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ 2 volume)]
    have hpt : ∀ x : ℝ,
        ‖φ x‖ₑ ≤ ‖(Set.Ioo (x₀ - δ) (x₀ + δ)).indicator (fun _ ↦ (1 : ℝ)) x‖ₑ := fun x ↦ by
      by_cases hx : x ∈ Set.Ioo (x₀ - δ) (x₀ + δ)
      · rw [Set.indicator_of_mem hx, hφ_apply]
        have hmem := hψ_range (Set.mem_range_self x)
        refine eNorm_le_iff_norm_le.mpr ?_
        rw [Complex.norm_real, Real.norm_of_nonneg hmem.1, norm_one]
        exact hmem.2
      · have h0 : ψ x = 0 :=
          Function.notMem_support.mp fun h ↦ hx (hψ_tsupp (subset_tsupport ψ h))
        simp [hφ_apply, h0]
    have hle := MeasureTheory.eLpNorm_mono_eNorm (p := 2) (μ := volume)
      φ.continuous.aestronglyMeasurable hpt
    rw [MeasureTheory.eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet
      (by norm_num) (by norm_num), Real.volume_Ioo,
      show (x₀ + δ) - (x₀ - δ) = 2 * δ by ring, eNorm_one, one_mul,
      ENNReal.toReal_ofNat] at hle
    have htop : ENNReal.ofReal (2 * δ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    refine (ENNReal.toReal_mono htop hle).trans_eq ?_
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (2 * δ) = 1 / (2 * (‖g‖ + 1)) := by
    have h2δ : 2 * δ = (1 / (2 * (‖g‖ + 1))) ^ 2 := by
      dsimp only [δ]; field_simp; ring
    rw [h2δ, Real.sqrt_sq (by positivity)]
  have hprod : Real.sqrt (2 * δ) * ‖g‖ < 1 := by
    rw [hsqrt, one_div_mul_eq_div, div_lt_one (by positivity)]
    linarith [norm_nonneg g]
  linarith [mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg g)]

end EquippedSpace

/-! ### 2. Non-existence of $L^2$ vacua, $q^2$-periodic counterexample, and continuity at $0$ -/

section VacuumDisproof

private theorem sub_inv_ne_zero_of_Ioo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : q - q⁻¹ ≠ 0 :=
  fun h ↦ (show q ^ 2 < 1 by nlinarith).ne <| by
    simpa [sub_mul, inv_mul_cancel₀ hq0.ne', sub_eq_zero, ← sq] using congr_arg (· * q) h

private lemma ae_zero_of_scale_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {F : ℝ → ℝ}
    (hnn : ∀ x, 0 ≤ F x) (hint : Integrable F volume)
    (heq : (fun x : ℝ ↦ F (q * x)) =ᵐ[volume] fun x : ℝ ↦ F (q⁻¹ * x)) : F =ᵐ[volume] 0 := by
  have h1 := Measure.integral_comp_mul_left F q
  have h2 := Measure.integral_comp_inv_mul_left F q
  rw [abs_of_pos (inv_pos.mpr hq0), smul_eq_mul] at h1; rw [abs_of_pos hq0, smul_eq_mul] at h2
  have hmul : (q⁻¹ - q) * ∫ y : ℝ, F y = 0 := by
    linarith [h1.symm.trans ((integral_congr_ae heq).trans h2)]
  exact (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnn) hint).mp
    ((mul_eq_zero.mp hmul).resolve_left fun h ↦ sub_inv_ne_zero_of_Ioo hq0 hq1 (by linarith))

/-- **Erratum Disproof (Real $L^2$)**: No nonzero `ψ₀ ∈ L²(ℝ)` has `D^{(q)}_x ψ₀ = 0` a.e. -/
theorem no_nonzero_l2_vacuum_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ψ₀ : Lp ℝ 2 (volume : Measure ℝ))
    (hvac : ∀ᵐ x ∂(volume : Measure ℝ), QCalculus.symmQDeriv q ψ₀ x = 0) : ψ₀ = 0 := by
  have heq : (fun x : ℝ ↦ ψ₀ (q * x) ^ 2) =ᵐ[volume] fun x : ℝ ↦ ψ₀ (q⁻¹ * x) ^ 2 := by
    filter_upwards [hvac, ae_ne volume (0 : ℝ)] with x hx hzx
    rw [QCalculus.symmQDeriv_of_ne_zero hzx] at hx
    rw [sub_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right
      (mul_ne_zero (sub_inv_ne_zero_of_Ioo hq0 hq1) hzx))]
  exact (Lp.eq_zero_iff_ae_eq_zero).mpr <| (ae_zero_of_scale_eq hq0 hq1 (fun _ ↦ sq_nonneg _)
    ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable ψ₀)).mp (Lp.memLp ψ₀))
    heq).mono fun _ hy ↦ sq_eq_zero_iff.mp hy

/-- **Erratum Disproof (Complex $L^2$)**: No nonzero `ψ₀ ∈ L²(ℝ, ℂ)` has `D^{(q)}_x ψ₀ = 0`. -/
theorem no_nonzero_l2_vacuum_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ψ₀ : Lp ℂ 2 (volume : Measure ℝ))
    (hvac : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 → symmQDerivComplex q ψ₀ x = 0) : ψ₀ = 0 := by
  have heq : (fun x : ℝ ↦ ‖ψ₀ (q * x)‖ ^ 2) =ᵐ[volume] fun x : ℝ ↦ ‖ψ₀ (q⁻¹ * x)‖ ^ 2 := by
    filter_upwards [hvac, ae_ne volume (0 : ℝ)] with x hx hzx
    have hqx := hx hzx; rw [symmQDerivComplex_of_ne_zero q _ hzx] at hqx
    rw [sub_eq_zero.mp ((div_eq_zero_iff.mp hqx).resolve_right
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (sub_inv_ne_zero_of_Ioo hq0 hq1) hzx)))]
  exact (Lp.eq_zero_iff_ae_eq_zero).mpr <| (ae_zero_of_scale_eq hq0 hq1 (fun _ ↦ sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ₀)).mp (Lp.memLp ψ₀))
    heq).mono fun _ hy ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hy)

/-- Variant of `no_nonzero_l2_vacuum_complex` assuming `symmQDerivComplex q ψ₀ x = 0` a.e. on
`ℝ`. -/
theorem no_nonzero_l2_vacuum_complex_ae {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ψ₀ : Lp ℂ 2 (volume : Measure ℝ))
    (hvac : ∀ᵐ x ∂(volume : Measure ℝ), symmQDerivComplex q ψ₀ x = 0) : ψ₀ = 0 :=
  no_nonzero_l2_vacuum_complex hq0 hq1 ψ₀ (hvac.mono fun _ hx _ ↦ hx)

/-- Oscillating $q^2$-periodic test function `cos (π * log |x| / log q)`, `0` at `0`. -/
def oscillatingVacuum (q : ℝ) (x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.cos (Real.pi * Real.log |x| / Real.log q)

/-- Defining formula for `oscillatingVacuum`. -/
theorem oscillatingVacuum_def (q : ℝ) (x : ℝ) : oscillatingVacuum q x =
    if x = 0 then 0 else Real.cos (Real.pi * Real.log |x| / Real.log q) := by
  rw [oscillatingVacuum]

/-- Evaluation of `oscillatingVacuum` at `x = 1`. -/
@[simp]
theorem oscillatingVacuum_one (q : ℝ) : oscillatingVacuum q 1 = 1 := by
  simp [oscillatingVacuum_def]

/-- Sign-flipping dilation `oscillatingVacuum q (q * x) = -oscillatingVacuum q x` for `x ≠ 0`. -/
theorem oscillatingVacuum_mul_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : x ≠ 0) :
    oscillatingVacuum q (q * x) = -oscillatingVacuum q x := by
  have hlog : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  rw [oscillatingVacuum_def, ite_eq_right_iff.mpr (absurd · (mul_ne_zero hq0.ne' hx)),
    oscillatingVacuum_def, ite_eq_right_iff.mpr (absurd · hx), show Real.pi * Real.log |q * x| /
      Real.log q = Real.pi * Real.log |x| / Real.log q + Real.pi by
        rw [abs_mul, abs_of_pos hq0, Real.log_mul hq0.ne' (abs_ne_zero.mpr hx)]
        field_simp [hlog]; ring, Real.cos_add_pi]

/-- Sign-flipping inverse dilation `oscillatingVacuum q (q⁻¹ * x) = -oscillatingVacuum q x`. -/
theorem oscillatingVacuum_mul_q_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : x ≠ 0) :
    oscillatingVacuum q (q⁻¹ * x) = -oscillatingVacuum q x := by
  have h := oscillatingVacuum_mul_q hq0 hq1 (mul_ne_zero (inv_ne_zero hq0.ne') hx)
  rw [mul_inv_cancel_left₀ hq0.ne'] at h; linarith

/-- **Counterexample**: `oscillatingVacuum q` solves `D^{(q)}_x ψ₀ = 0`, failing ladder. -/
theorem exists_symmQDeriv_zero_not_fockLadder {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ ψ₀ : ℝ → ℝ, (∀ x ≠ 0, QCalculus.symmQDeriv q ψ₀ x = 0) ∧
      QCalculus.symmQDeriv q (fun t ↦ t * ψ₀ t) 1 ≠
        Real.sqrt (QCalculus.symmQInt q 1) * ψ₀ 1 := by
  refine ⟨oscillatingVacuum q, fun x hx ↦ ?_, ?_⟩
  · rw [QCalculus.symmQDeriv_of_ne_zero hx, oscillatingVacuum_mul_q hq0 hq1 hx,
      oscillatingVacuum_mul_q_inv hq0 hq1 hx, sub_self, zero_div]
  · have hm := oscillatingVacuum_mul_q hq0 hq1 one_ne_zero
    have hmi := oscillatingVacuum_mul_q_inv hq0 hq1 one_ne_zero
    simp only [mul_one, oscillatingVacuum_one] at hm hmi
    rw [QCalculus.symmQDeriv_of_ne_zero one_ne_zero, mul_one, mul_one, mul_one, hm, hmi,
      oscillatingVacuum_one, QCalculus.symmQInt_one_right, Real.sqrt_one, one_mul, show
        (q * -1 - q⁻¹ * -1) / (q - q⁻¹) = -1 by
          rw [show q * -1 - q⁻¹ * -1 = -(q - q⁻¹) by ring, neg_div,
            div_self (sub_inv_ne_zero_of_Ioo hq0 hq1)]]; norm_num

/-- A solution of `D^{(q)}_x ψ₀ = 0` on `ℝ \ {0}` continuous at `0` is constant. -/
theorem eq_const_of_symmQDerivComplex_eq_zero_of_continuousAt_zero {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {ψ₀ : ℝ → ℂ} (hvac : ∀ x ≠ 0, symmQDerivComplex q ψ₀ x = 0)
    (hcont : ContinuousAt ψ₀ 0) (x : ℝ) : ψ₀ x = ψ₀ 0 := by
  by_cases hx : x = 0
  · subst hx; rfl
  · have hqinv : ∀ n : ℕ, ψ₀ ((q ^ 2) ^ n * x) = ψ₀ x := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hy : q * ((q ^ 2) ^ n * x) ≠ 0 :=
          mul_ne_zero hq0.ne' (mul_ne_zero (pow_ne_zero n (pow_ne_zero 2 hq0.ne')) hx)
        have hden : (((q - q⁻¹) * (q * ((q ^ 2) ^ n * x)) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero (sub_inv_ne_zero_of_Ioo hq0 hq1) hy)
        have hstep := sub_eq_zero.mp ((div_eq_zero_iff.mp
          (by simpa [symmQDerivComplex_of_ne_zero q _ hy] using hvac _ hy)).resolve_right hden)
        rw [show q * (q * ((q ^ 2) ^ n * x)) = (q ^ 2) ^ (n + 1) * x by ring,
          inv_mul_cancel_left₀ hq0.ne'] at hstep; exact hstep.trans ih
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ψ₀ ((q ^ 2) ^ n * x)) Filter.atTop (nhds (ψ₀ 0)) :=
      hcont.tendsto.comp <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q)
          (by nlinarith)).mul_const x
    simp_rw [hqinv] at hlim; exact tendsto_const_nhds_iff.mp hlim

end VacuumDisproof

/-! ### 3. Fock ladder relations and tempered distribution realization -/

section FockLadder

/-- Fock state `ψₙ(x) = ([n]_q!)⁻¹/² xⁿ ψ₀(x)` generated from a vacuum `ψ₀ : ℝ → ℂ`. -/
def fockState (q : ℝ) (ψ₀ : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (QCalculus.symmQFactorial q n))⁻¹ : ℂ) * (x : ℂ) ^ n * ψ₀ x

/-- Defining formula for `fockState`. -/
theorem fockState_def (q : ℝ) (ψ₀ : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    fockState q ψ₀ n x = ((Real.sqrt (QCalculus.symmQFactorial q n))⁻¹ : ℂ) * (x : ℂ) ^ n *
      ψ₀ x := by rw [fockState]

/-- Evaluation of `fockState`. -/
@[simp, grind =]
theorem fockState_apply (q : ℝ) (ψ₀ : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    fockState q ψ₀ n x = ((Real.sqrt (QCalculus.symmQFactorial q n))⁻¹ : ℂ) * (x : ℂ) ^ n *
      ψ₀ x := by rw [fockState_def]

/-- The `0`-th Fock state recovers the vacuum `ψ₀`. -/
theorem fockState_zero (q : ℝ) (ψ₀ : ℝ → ℂ) (x : ℝ) : fockState q ψ₀ 0 x = ψ₀ x := by simp

/-- Vacuum annihilation `D^{(q)}_x ψ₀(x) = 0` away from `0`. -/
theorem symmQDeriv_fockState_zero {q : ℝ} (ψ₀ : ℝ → ℂ)
    (hqinv : ∀ x, ψ₀ (q * x) = ψ₀ (q⁻¹ * x)) {x : ℝ} (hx : x ≠ 0) :
    symmQDerivComplex q (fockState q ψ₀ 0) x = 0 := by
  simp [symmQDerivComplex_of_ne_zero q _ hx, hqinv x]

/-- Creation / raising relation `x * ψₙ(x) = √([n+1]_q) * ψ_{n+1}(x)` for `q > 0`. -/
theorem mul_x_fockState {q : ℝ} (hq0 : 0 < q) (ψ₀ : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    (x : ℂ) * fockState q ψ₀ n x =
      (Real.sqrt (QCalculus.symmQInt q (n + 1)) : ℂ) * fockState q ψ₀ (n + 1) x := by
  have hs : (Real.sqrt (QCalculus.symmQInt q (n + 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (QCalculus.symmQInt_pos hq0 (Nat.succ_pos n))).ne'
  simp only [fockState_apply, QCalculus.symmQFactorial_succ,
    Real.sqrt_mul (QCalculus.symmQFactorial_pos hq0 n).le, Complex.ofReal_mul, pow_succ']
  field_simp [hs]

/-- Lowering `D^{(q)}_x ψ_{n+1}(x) = √([n+1]_q) * ψ_n(x)` (`q`-invariant `ψ₀`, `x ≠ 0`). -/
theorem symmQDeriv_fockState_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ψ₀ : ℝ → ℂ}
    (hqinv : ∀ x, ψ₀ (q * x) = ψ₀ x) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    symmQDerivComplex q (fockState q ψ₀ (n + 1)) x =
      (Real.sqrt (QCalculus.symmQInt q (n + 1)) : ℂ) * fockState q ψ₀ n x := by
  have hqinv' : ∀ y, ψ₀ (q⁻¹ * y) = ψ₀ y := fun y ↦ by
    rw [← hqinv (q⁻¹ * y), mul_inv_cancel_left₀ hq0.ne']
  have hint : 0 < QCalculus.symmQInt q (n + 1) := QCalculus.symmQInt_pos hq0 (Nat.succ_pos n)
  have hpow : (((q * x : ℝ) : ℂ) ^ (n + 1) - ((q⁻¹ * x : ℝ) : ℂ) ^ (n + 1)) /
      (((q - q⁻¹) * x : ℝ) : ℂ) = ((QCalculus.symmQInt q (n + 1) : ℝ) : ℂ) * (x : ℂ) ^ n := by
    rw [QCalculus.symmQInt_eq_div hq0.ne' hq1.ne (by linarith) (n + 1)]
    push_cast; rw [mul_pow, mul_pow, pow_succ' (x : ℂ) n]
    field_simp [Complex.ofReal_ne_zero.mpr (sub_inv_ne_zero_of_Ioo hq0 hq1),
      Complex.ofReal_ne_zero.mpr hx]
  rw [symmQDerivComplex_of_ne_zero q _ hx]; simp only [fockState_apply, hqinv x, hqinv' x]
  rw [← sub_mul, ← mul_sub, mul_div_right_comm, mul_div_assoc, hpow,
    QCalculus.symmQFactorial_succ, Real.sqrt_mul (QCalculus.symmQFactorial_pos hq0 n).le,
    Complex.ofReal_mul]
  have hsf : (Real.sqrt (QCalculus.symmQFactorial q n) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (QCalculus.symmQFactorial_pos hq0 n)).ne'
  have hsi : (Real.sqrt (QCalculus.symmQInt q (n + 1)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hint).ne'
  field_simp [hsf, hsi]; rw [← Complex.ofReal_pow (Real.sqrt _), Real.sq_sqrt hint.le]

/-- Unified lowering relation `D^{(q)}_x ψ_n(x) = √([n]_q) * ψ_{n-1}(x)` for all `n : ℕ`. -/
theorem symmQDeriv_fockState {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ψ₀ : ℝ → ℂ}
    (hqinv : ∀ x, ψ₀ (q * x) = ψ₀ x) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    symmQDerivComplex q (fockState q ψ₀ n) x =
      (Real.sqrt (QCalculus.symmQInt q n) : ℂ) * fockState q ψ₀ (n - 1) x := by
  cases n with
  | zero => simpa using symmQDeriv_fockState_zero ψ₀ (fun y ↦ by
      rw [hqinv y]; simpa [← mul_assoc, mul_inv_cancel₀ hq0.ne'] using hqinv (q⁻¹ * y)) hx
  | succ n => simpa using symmQDeriv_fockState_succ hq0 hq1 hqinv n hx

/-- Number operator  (L126): `x * D^{(q)}_x ψ_n(x) = [n]_q * ψ_n(x)` (`x ≠ 0`). -/
theorem numberOp_fockState {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {ψ₀ : ℝ → ℂ}
    (hqinv : ∀ x, ψ₀ (q * x) = ψ₀ x) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * symmQDerivComplex q (fockState q ψ₀ n) x =
      ((QCalculus.symmQInt q n : ℝ) : ℂ) * fockState q ψ₀ n x := by
  cases n with
  | zero => simp [symmQDeriv_fockState hq0 hq1 hqinv 0 hx]
  | succ n =>
    rw [symmQDeriv_fockState_succ hq0 hq1 hqinv n hx, mul_left_comm, mul_x_fockState hq0 ψ₀ n x,
      ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (QCalculus.symmQInt_pos hq0 (Nat.succ_pos n)).le]

/-- For `q ∈ (0, 1)` and `n ≥ 2`, the eigenvalue `[n]_q` of `N̂` differs from `n`. -/
theorem symmQInt_ne_nat_of_two_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 2 ≤ n) :
    QCalculus.symmQInt q n ≠ (n : ℝ) := QCalculus.symmQInt_ne_nat hq0.ne' hq1.ne (by linarith) hn

/-- For a constant vacuum `ψ₀ ≡ c`, the lowering identity holds globally for all `x : ℝ`. -/
theorem symmQDerivComplex_fockState_const_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (c : ℂ)
    (n : ℕ) (x : ℝ) :
    symmQDerivComplex q (fockState q (fun _ ↦ c) (n + 1)) x =
      (Real.sqrt (QCalculus.symmQInt q (n + 1)) : ℂ) * fockState q (fun _ ↦ c) n x := by
  by_cases hx : x = 0
  · subst hx; rw [symmQDerivComplex_zero, show fockState q (fun _ ↦ c) (n + 1) = fun t : ℝ ↦
        ((Real.sqrt (QCalculus.symmQFactorial q (n + 1)))⁻¹ : ℂ) * c * (t : ℂ) ^ (n + 1) by
      ext t; simp [fockState_apply]; ring]
    have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (0 : ℂ) ^ n) 0 := by
      simpa using (hasDerivAt_pow (n + 1) (0 : ℂ)).comp_ofReal
    rw [(hpow.const_mul _).deriv]; cases n <;> simp
  · exact symmQDeriv_fockState_succ hq0 hq1 (fun _ ↦ rfl) n hx

/-- For a constant vacuum `ψ₀ ≡ c`, `D^{(q)}_x ψ₀(x) = 0` globally for all `x : ℝ`. -/
@[simp]
theorem symmQDerivComplex_fockState_const_zero (q : ℝ) (c : ℂ) (x : ℝ) :
    symmQDerivComplex q (fockState q (fun _ ↦ c) 0) x = 0 := by
  rw [show fockState q (fun _ ↦ c) 0 = fun _ ↦ c by ext t; simp]
  by_cases hx : x = 0
  · simp [hx]
  · simp [symmQDerivComplex_of_ne_zero q _ hx]

/-- Each polynomial Fock state `fockState q (fun _ ↦ 1) n` has temperate growth. -/
theorem hasTemperateGrowth_fockState_const (q : ℝ) (n : ℕ) :
    (fockState q (fun _ ↦ 1) n).HasTemperateGrowth := by
  rw [show fockState q (fun _ ↦ 1) n = fun x : ℝ ↦
      ((Real.sqrt (QCalculus.symmQFactorial q n))⁻¹ : ℂ) * (x : ℂ) ^ n by ext x; simp]
  exact (Function.HasTemperateGrowth.const _).mul (Complex.hasTemperateGrowth_ofReal.pow n)

/-- The `n`-th polynomial Fock state as a tempered distribution in `𝓢'(ℝ, ℂ)`. -/
def fockStateDist (q : ℝ) (n : ℕ) : 𝓢'(ℝ, ℂ) :=
  (hasTemperateGrowth_fockState_const q n).toTemperedDistribution

/-- Defining formula for `fockStateDist`. -/
theorem fockStateDist_def (q : ℝ) (n : ℕ) : fockStateDist q n =
    (hasTemperateGrowth_fockState_const q n).toTemperedDistribution := by rw [fockStateDist]

/-- Evaluation of `fockStateDist q n` on a Schwartz test function `g : 𝓢(ℝ, ℂ)`. -/
@[simp]
theorem fockStateDist_apply (q : ℝ) (n : ℕ) (g : 𝓢(ℝ, ℂ)) : fockStateDist q n g =
    ∫ x : ℝ, g x * fockState q (fun _ ↦ 1) n x := by simp [fockStateDist_def]

/-- `fockStateDist q 0` coincides with `volume.toTemperedDistribution`. -/
theorem fockStateDist_zero (q : ℝ) :
    fockStateDist q 0 = (volume : Measure ℝ).toTemperedDistribution := by ext g; simp

/-- Distributional raising `x • fockStateDist q n = √([n+1]_q) • fockStateDist q (n + 1)`. -/
theorem smulLeftCLM_x_fockStateDist {q : ℝ} (hq0 : 0 < q) (n : ℕ) :
    TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ)) (fockStateDist q n) =
      (Real.sqrt (QCalculus.symmQInt q (n + 1)) : ℂ) • fockStateDist q (n + 1) := by
  ext g; simp only [TemperedDistribution.smulLeftCLM_apply_apply, fockStateDist_apply,
    SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, smul_eq_mul,
    smul_apply]; rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [mul_assoc, mul_comm (g x), ← mul_assoc, mul_x_fockState hq0 _ n x]; ring)

/-- `symmQDerivComplex q (fockState q (fun _ ↦ 1) n)` has temperate growth for
`q ∈ (0, 1)`. -/
theorem hasTemperateGrowth_symmQDerivComplex_fockState_const {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (n : ℕ) :
    (symmQDerivComplex q (fockState q (fun _ ↦ 1) n)).HasTemperateGrowth := by
  cases n with
  | zero =>
    rw [show symmQDerivComplex q (fockState q (fun _ ↦ 1) 0) = 0 by ext x; simp]
    exact .zero
  | succ n =>
    rw [show symmQDerivComplex q (fockState q (fun _ ↦ 1) (n + 1)) = fun x ↦
        (Real.sqrt (QCalculus.symmQInt q (n + 1)) : ℂ) * fockState q (fun _ ↦ 1) n x by
      ext x; exact symmQDerivComplex_fockState_const_succ hq0 hq1 1 n x]
    exact (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_fockState_const q n)

/-- Distributional lowering relation `D^{(q)}_x ψ_{n+1} = √([n+1]_q) • ψ_n` in `𝓢'(ℝ, ℂ)`. -/
theorem symmQDerivComplex_fockStateDist_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (hasTemperateGrowth_symmQDerivComplex_fockState_const hq0 hq1
      (n + 1)).toTemperedDistribution =
      (Real.sqrt (QCalculus.symmQInt q (n + 1)) : ℂ) • fockStateDist q n := by
  ext g; simp only [Function.HasTemperateGrowth.toTemperedDistribution_apply, smul_eq_mul,
    smul_apply, fockStateDist_apply]; rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [symmQDerivComplex_fockState_const_succ hq0 hq1 1 n x]; ring)

/-- Continuous dilation operator `g ↦ (x ↦ g (c * x))` on `𝓢(ℝ, ℂ)` for `c ≠ 0`. -/
def schwartzScaleCLM (c : ℝ) (hc : c ≠ 0) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc))

/-- Defining formula for `schwartzScaleCLM`. -/
theorem schwartzScaleCLM_def (c : ℝ) (hc : c ≠ 0) :
    schwartzScaleCLM c hc = SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)) := by rw [schwartzScaleCLM]

/-- Pointwise evaluation of `schwartzScaleCLM`. -/
@[simp]
theorem schwartzScaleCLM_apply (c : ℝ) (hc : c ≠ 0) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    schwartzScaleCLM c hc g x = g (c * x) := by
  rw [schwartzScaleCLM_def, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]; congr 1; ring

/-- Formal adjoint of `N̂ = x D^{(q)}_x` on `𝓢(ℝ, ℂ)`. -/
def symmNumberOpAdjointCLM {q : ℝ} (hq0 : q ≠ 0) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (((q - q⁻¹ : ℝ) : ℂ)⁻¹) • (((q⁻¹ : ℝ) : ℂ) • schwartzScaleCLM q⁻¹ (inv_ne_zero hq0) -
    ((q : ℝ) : ℂ) • schwartzScaleCLM q hq0)

/-- Defining formula for `symmNumberOpAdjointCLM`. -/
theorem symmNumberOpAdjointCLM_def {q : ℝ} (hq0 : q ≠ 0) : symmNumberOpAdjointCLM hq0 =
    (((q - q⁻¹ : ℝ) : ℂ)⁻¹) • (((q⁻¹ : ℝ) : ℂ) • schwartzScaleCLM q⁻¹ (inv_ne_zero hq0) -
      ((q : ℝ) : ℂ) • schwartzScaleCLM q hq0) := by rw [symmNumberOpAdjointCLM]

/-- Pointwise evaluation of `symmNumberOpAdjointCLM`. -/
@[simp]
theorem symmNumberOpAdjointCLM_apply {q : ℝ} (hq0 : q ≠ 0) (g : 𝓢(ℝ, ℂ)) (y : ℝ) :
    symmNumberOpAdjointCLM hq0 g y =
      (((q⁻¹ : ℝ) : ℂ) * g (q⁻¹ * y) - ((q : ℝ) : ℂ) * g (q * y)) / ((q - q⁻¹ : ℝ) : ℂ) := by
  rw [symmNumberOpAdjointCLM_def]; simp [div_eq_inv_mul]

/-- Distributional $q$-number operator `N̂ = x D^{(q)}_x` on `𝓢'(ℝ, ℂ)`. -/
def symmNumberOpDist {q : ℝ} (hq0 : q ≠ 0) : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (symmNumberOpAdjointCLM hq0)

/-- Defining formula for `symmNumberOpDist`. -/
theorem symmNumberOpDist_def {q : ℝ} (hq0 : q ≠ 0) :
    symmNumberOpDist hq0 = PointwiseConvergenceCLM.precomp ℂ (symmNumberOpAdjointCLM hq0) := by
  rw [symmNumberOpDist]

/-- Evaluation of `symmNumberOpDist` on `T : 𝓢'(ℝ, ℂ)` and `g : 𝓢(ℝ, ℂ)`. -/
@[simp]
theorem symmNumberOpDist_apply_apply {q : ℝ} (hq0 : q ≠ 0) (T : 𝓢'(ℝ, ℂ)) (g : 𝓢(ℝ, ℂ)) :
    symmNumberOpDist hq0 T g = T (symmNumberOpAdjointCLM hq0 g) := by
  rw [symmNumberOpDist_def]; rfl

private lemma integrable_schwartz_mul_of_hasTemperateGrowth (g : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ}
    (hf : f.HasTemperateGrowth) : Integrable (fun x : ℝ ↦ g x * f x) volume :=
  (memLp_one_iff_integrable.mp
    ((SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℂ ℂ) hf g).memLp 1 volume)).congr
    (.of_forall fun x ↦ by simp [SchwartzMap.bilinLeftCLM_apply])

private lemma hasTemperateGrowth_comp_mul_left (c : ℝ) {f : ℝ → ℂ} (hf : f.HasTemperateGrowth) :
    (fun x : ℝ ↦ f (c * x)).HasTemperateGrowth := by
  rw [show (fun x : ℝ ↦ f (c * x)) = f ∘ ⇑(c • ContinuousLinearMap.id ℝ ℝ) by ext x; simp]
  exact hf.comp (c • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth

private lemma integrable_const_scale (c : ℝ) (hc : c ≠ 0) (g : 𝓢(ℝ, ℂ)) {f : ℝ → ℂ}
    (hf : f.HasTemperateGrowth) :
    Integrable (fun y : ℝ ↦ ((c : ℝ) : ℂ) * (g (c * y) * f y)) volume :=
  ((integrable_schwartz_mul_of_hasTemperateGrowth
    (schwartzScaleCLM c hc g) hf).const_mul ((c : ℝ) : ℂ)).congr (.of_forall fun _ ↦ by simp)

private lemma integral_pos_scale_mul {c : ℝ} (hc : 0 < c) (g : 𝓢(ℝ, ℂ)) (f : ℝ → ℂ) :
    (∫ y : ℝ, ((c⁻¹ : ℝ) : ℂ) * (g (c⁻¹ * y) * f y)) = ∫ x : ℝ, g x * f (c * x) := by
  have hm := Measure.integral_comp_mul_left (fun y : ℝ ↦ g (c⁻¹ * y) * f y) c
  rw [abs_of_pos (inv_pos.mpr hc), Complex.real_smul, show (fun x : ℝ ↦ g (c⁻¹ * (c * x)) *
      f (c * x)) = fun x : ℝ ↦ g x * f (c * x) by ext x; rw [inv_mul_cancel_left₀ hc.ne']] at hm
  rw [integral_const_mul, ← hm]

/-- Pointwise identity `x * symmQDerivComplex q f x = (f (q * x) - f (q⁻¹ * x)) / (q - q⁻¹)`. -/
theorem x_mul_symmQDerivComplex_eq (q : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    (x : ℂ) * symmQDerivComplex q f x = (f (q * x) - f (q⁻¹ * x)) / ((q - q⁻¹ : ℝ) : ℂ) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [symmQDerivComplex_of_ne_zero q _ hx]; push_cast
    by_cases hden : ((q : ℂ) - (q⁻¹ : ℂ)) = 0 <;>
      [simp [hden]; field_simp [hden, Complex.ofReal_ne_zero.mpr hx]]

/-- Temperate growth of `x ↦ x * symmQDerivComplex q f x` whenever `f` has temperate
growth. -/
theorem hasTemperateGrowth_x_mul_symmQDerivComplex (q : ℝ) {f : ℝ → ℂ}
    (hf : f.HasTemperateGrowth) :
    (fun x : ℝ ↦ (x : ℂ) * symmQDerivComplex q f x).HasTemperateGrowth := by
  rw [show (fun x : ℝ ↦ (x : ℂ) * symmQDerivComplex q f x) =
      fun x : ℝ ↦ ((q - q⁻¹ : ℝ) : ℂ)⁻¹ * (f (q * x) - f (q⁻¹ * x)) by
    ext x; rw [x_mul_symmQDerivComplex_eq, div_eq_inv_mul]]
  exact (Function.HasTemperateGrowth.const _).mul
    ((hasTemperateGrowth_comp_mul_left q hf).sub (hasTemperateGrowth_comp_mul_left q⁻¹ hf))

/-- `symmNumberOpDist` on temperate-growth `f` matches `x ↦ x * symmQDerivComplex q f x`. -/
theorem symmNumberOpDist_toTemperedDistribution {q : ℝ} (hq0 : 0 < q) {f : ℝ → ℂ}
    (hf : f.HasTemperateGrowth) :
    symmNumberOpDist hq0.ne' hf.toTemperedDistribution =
      (hasTemperateGrowth_x_mul_symmQDerivComplex q hf).toTemperedDistribution := by
  ext g; simp only [symmNumberOpDist_apply_apply, symmNumberOpAdjointCLM_apply,
    Function.HasTemperateGrowth.toTemperedDistribution_apply, smul_eq_mul]
  have hint (c : ℝ) :=
    integrable_schwartz_mul_of_hasTemperateGrowth g (hasTemperateGrowth_comp_mul_left c hf)
  have hL2 : (∫ y : ℝ, ((q : ℝ) : ℂ) * (g (q * y) * f y)) = ∫ x : ℝ, g x * f (q⁻¹ * x) := by
    simpa [inv_inv] using integral_pos_scale_mul (inv_pos.mpr hq0) g f
  rw [integral_congr_ae (.of_forall fun y ↦ show
      ((((q⁻¹ : ℝ) : ℂ) * g (q⁻¹ * y) - ((q : ℝ) : ℂ) * g (q * y)) /
        ((q - q⁻¹ : ℝ) : ℂ)) * f y = ((q - q⁻¹ : ℝ) : ℂ)⁻¹ *
        (((q⁻¹ : ℝ) : ℂ) * (g (q⁻¹ * y) * f y) - ((q : ℝ) : ℂ) * (g (q * y) * f y)) by ring)]
  rw [integral_const_mul,
    integral_sub (integrable_const_scale q⁻¹ (inv_ne_zero hq0.ne') g hf)
      (integrable_const_scale q hq0.ne' g hf),
    integral_pos_scale_mul hq0 g f, hL2, ← integral_sub (hint q) (hint q⁻¹), ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [x_mul_symmQDerivComplex_eq, div_eq_inv_mul]; ring)

/-- Distributional eigenvalue equation  (L126) in `𝓢'(ℝ, ℂ)`. -/
theorem symmNumberOpDist_fockStateDist {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    symmNumberOpDist hq0.ne' (fockStateDist q n) =
      ((QCalculus.symmQInt q n : ℝ) : ℂ) • fockStateDist q n := by
  rw [fockStateDist_def, symmNumberOpDist_toTemperedDistribution hq0]
  ext g; simp only [Function.HasTemperateGrowth.toTemperedDistribution_apply, smul_eq_mul,
    smul_apply]; rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  by_cases hx : x = 0
  · subst hx; cases n <;> simp [fockState_apply]
  · rw [numberOp_fockState hq0 hq1 (fun _ ↦ rfl) n hx]; ring

/-- Distributional factorization `N̂ ψ_{n+1} = x̂ (D^{(q)}_x ψ_{n+1})` in `𝓢'(ℝ, ℂ)`. -/
theorem symmNumberOpDist_fockStateDist_eq_smul_symmQDeriv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) : symmNumberOpDist hq0.ne' (fockStateDist q (n + 1)) =
      TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
        (hasTemperateGrowth_symmQDerivComplex_fockState_const hq0 hq1
          (n + 1)).toTemperedDistribution := by
  rw [symmNumberOpDist_fockStateDist hq0 hq1 (n + 1),
    symmQDerivComplex_fockStateDist_succ hq0 hq1 n,
    map_smul, smulLeftCLM_x_fockStateDist hq0 n, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (QCalculus.symmQInt_pos hq0 (Nat.succ_pos n)).le]

end FockLadder

end Papers.arxiv_2504_04606
