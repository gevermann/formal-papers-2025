module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, "On the lattice
   property of the Koopman operator spectrum", arXiv:2507.23498 (v1),
   https://arxiv.org/abs/2507.23498. Original paper copyright (c) 2025 Jason J. Bramburger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Spectrum
public import Mathlib.Dynamics.Flow
public import Papers.arxiv_2507_23498.Defs

import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.NumberTheory.Real.Irrational

/-!
# Repaired Ergodic Lattice Theorem and Continuous-Time Koopman Semigroups

Formalizes the sharp repaired Theorem 1.1 (`thm:Main`) under ergodicity and the deterministic
continuous-time flow extension of Section 2 from Jason J. Bramburger,
*On the lattice property of the Koopman operator spectrum* (`arXiv:2507.23498v1`), inside
`namespace Papers.arxiv_2507_23498`:

1. **Repaired discrete-time multiplicative lattice (`thm:Main`)**:
   for every ergodic probability-preserving transformation `T : M → M`, `spectrum ℂ K` contains
   `1`, is closed under multiplication (via the ergodic Koopman spectrum trichotomy), and is
   also closed under inversion when `K` is surjective; pure-point eigenvalues form a subgroup of
   `Circle`.
2. **Domain-authentic witnesses across all three spectral regimes**:
   one-sided Bernoulli shift (`closedBall 0 1`), two-state swap (`{z | z ^ 2 = 1}`), and
   irrational circle rotation (`sphere 0 1`).
3. **Deterministic continuous-time flow Koopman semigroups (Section 2, lines 140–141)**:
   for a measure-preserving flow `Φ : Flow ℝ M`, the operators `K_t = koopmanL2CLM (Φ t) (hmp t)`
   form a strongly continuous commuting unitary one-parameter group satisfying the multiplicative
   lattice property at ergodic times, illustrated concretely by `circleIrrationalFlow`
   (including its Fourier infinitesimal generator eigenvalues and unit-circle spectrum at `t = 1`).

## Main declarations

- `Papers.arxiv_2507_23498.ergodic_koopman_spectrum_lattice`,
  `Papers.arxiv_2507_23498.ergodic_koopman_spectrum_trichotomy`,
  `Papers.arxiv_2507_23498.ergodic_unitary_koopman_spectrum_inv`,
  `Papers.arxiv_2507_23498.ergodic_koopmanPointSpectrum_lattice`.
- `Papers.arxiv_2507_23498.bernoulliShift_ergodic_disk_lattice`,
  `Papers.arxiv_2507_23498.boolNot_ergodic_roots_lattice`,
  `Papers.arxiv_2507_23498.irrationalRotation_ergodic_circle_lattice`.
- `Papers.arxiv_2507_23498.koopmanL2CLM_flow_zero`,
  `Papers.arxiv_2507_23498.koopmanL2CLM_flow_add`,
  `Papers.arxiv_2507_23498.koopmanL2CLM_flow_comm`,
  `Papers.arxiv_2507_23498.koopmanL2CLM_flow_unitary`,
  `Papers.arxiv_2507_23498.continuous_koopmanL2CLM_flow_apply`,
  `Papers.arxiv_2507_23498.ergodic_flow_koopman_spectrum_lattice`.
- `Papers.arxiv_2507_23498.measurePreserving_circleIrrationalFlow`,
  `Papers.arxiv_2507_23498.continuous_circleIrrationalFlow_koopman`,
  `Papers.arxiv_2507_23498.circleIrrationalFlow_fourier_generator`,
  `Papers.arxiv_2507_23498.circleIrrationalFlow_spectrum_one`.

## Source correspondence

Corresponds to `KoopSpec.tex` (`arXiv:2507.23498v1`):

- Section 1, Theorem 1.1 (`\label{thm:Main}`, lines 117–119, repaired under `Ergodic T μ`):
  `ergodic_koopman_spectrum_lattice`, `ergodic_koopman_spectrum_trichotomy`,
  `ergodic_unitary_koopman_spectrum_inv`, `ergodic_koopmanPointSpectrum_lattice`,
  `bernoulliShift_ergodic_disk_lattice`, `boolNot_ergodic_roots_lattice`,
  `irrationalRotation_ergodic_circle_lattice`.
- Section 2, continuous-time ODE / flow Koopman semigroup (lines 140–141):
  `koopmanL2CLM_flow_zero`, `koopmanL2CLM_flow_add`, `koopmanL2CLM_flow_comm`,
  `koopmanL2CLM_flow_unitary`, `continuous_koopmanL2CLM_flow_apply`,
  `ergodic_flow_koopman_spectrum_lattice`, `measurePreserving_circleIrrationalFlow`,
  `continuous_circleIrrationalFlow_koopman`, `circleIrrationalFlow_fourier_generator`,
  `circleIrrationalFlow_spectrum_one`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2507_23498/Counterexamples.lean` for
disproofs of literal `thm:Main` without ergodicity and measure preservation.
-/

public section

namespace Papers.arxiv_2507_23498

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace Topology

/-! ### 1. Repaired discrete-time ergodic lattice theorem and regime witnesses -/

section DiscreteErgodicLattice

/-- **Repaired Theorem 1.1 (`thm:Main`)**: for any ergodic measure-preserving transformation `T` on
a probability space `(M, μ)`, the $L^2(\mu)$ Koopman spectrum contains `1` and is closed under
complex multiplication. -/
theorem ergodic_koopman_spectrum_lattice {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {T : M → M} (hT : Ergodic T μ) :
    (1 : ℂ) ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) ∧
      ∀ ⦃c₁ c₂ : ℂ⦄,
        c₁ ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) →
        c₂ ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) →
        c₁ * c₂ ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) :=
  ⟨Ergodic.one_mem_spectrum_koopmanL2CLM hT,
    fun _ _ hc₁ hc₂ ↦ Ergodic.mul_mem_spectrum_koopmanL2CLM hT hc₁ hc₂⟩

/-- Complete structural trichotomy underlying the repaired ergodic lattice theorem: `spectrum ℂ K`
is either `closedBall 0 1`, `sphere 0 1`, or `{z : ℂ | z ^ m = 1}` for some `m > 0`. -/
theorem ergodic_koopman_spectrum_trichotomy {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {T : M → M} (hT : Ergodic T μ) :
    spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) = Metric.closedBall (0 : ℂ) 1 ∨
      spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) = Metric.sphere (0 : ℂ) 1 ∨
      ∃ m : ℕ, 0 < m ∧
        spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) = {z : ℂ | z ^ m = 1} :=
  Ergodic.spectrum_koopmanL2CLM_trichotomy hT

/-- When an ergodic probability-preserving Koopman operator is surjective, its spectrum is closed
under inversion in addition to multiplication. -/
theorem ergodic_unitary_koopman_spectrum_inv {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {T : M → M} (hT : Ergodic T μ)
    (hsurj : Function.Surjective (koopmanL2CLM T hT.toMeasurePreserving)) {c : ℂ}
    (hc : c ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving)) :
    c⁻¹ ∈ spectrum ℂ (koopmanL2CLM T hT.toMeasurePreserving) :=
  Ergodic.inv_mem_spectrum_koopmanL2CLM_of_surjective hT hsurj hc

/-- Under ergodicity on a probability space, the Koopman point spectrum `koopmanPointSpectrum T μ`
is closed under `1`, multiplication, and inversion, forming a subgroup of `Circle`. -/
theorem ergodic_koopmanPointSpectrum_lattice {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {T : M → M} (hT : Ergodic T μ) :
    (1 : ℂ) ∈ koopmanPointSpectrum T μ ∧
      (∀ ⦃c₁ c₂ : ℂ⦄, c₁ ∈ koopmanPointSpectrum T μ → c₂ ∈ koopmanPointSpectrum T μ →
        c₁ * c₂ ∈ koopmanPointSpectrum T μ) ∧
      (∀ ⦃c : ℂ⦄, c ∈ koopmanPointSpectrum T μ → c⁻¹ ∈ koopmanPointSpectrum T μ) :=
  ⟨one_mem_koopmanPointSpectrum T (IsProbabilityMeasure.ne_zero μ),
    fun _ _ hc₁ hc₂ ↦ Ergodic.mul_mem_koopmanPointSpectrum hT hc₁ hc₂,
    fun _ hc ↦ Ergodic.inv_mem_koopmanPointSpectrum hT hc⟩

/-- Non-surjective ergodic disk regime witness: for the one-sided Bernoulli shift on
`(ℕ → Bool, Measure.infinitePi fun _ ↦ uniformBoolMeasure)`, the spectrum is `closedBall 0 1`,
exhibiting the disk multiplicative lattice. -/
theorem bernoulliShift_ergodic_disk_lattice :
    let hErg := (Measure.isStronglyMixing_shift_infinitePi_const uniformBoolMeasure).ergodic
    let K := koopmanL2CLM (TauCeti.Probability.shift Bool) hErg.toMeasurePreserving
    spectrum ℂ K = Metric.closedBall (0 : ℂ) 1 ∧
      ∀ ⦃c₁ c₂ : ℂ⦄, c₁ ∈ spectrum ℂ K → c₂ ∈ spectrum ℂ K → c₁ * c₂ ∈ spectrum ℂ K := by
  intro hErg K
  exact ⟨bernoulliShift_koopmanL2CLM_spectrum_eq_closedBall,
    fun _ _ hc₁ hc₂ ↦ Ergodic.mul_mem_spectrum_koopmanL2CLM hErg hc₁ hc₂⟩

/-- Atomic ergodic finite-root regime witness: for `Bool.not` on `(Bool, uniformBoolMeasure)`, the
spectrum is `{z : ℂ | z ^ 2 = 1}` (`{1, -1}`), exhibiting a finite multiplicative group lattice.
-/
theorem boolNot_ergodic_roots_lattice :
    let K := koopmanL2CLM Bool.not ergodic_not_uniformBoolMeasure.toMeasurePreserving
    spectrum ℂ K = {z : ℂ | z ^ 2 = 1} ∧
      ∀ ⦃c₁ c₂ : ℂ⦄, c₁ ∈ spectrum ℂ K → c₂ ∈ spectrum ℂ K → c₁ * c₂ ∈ spectrum ℂ K := by
  intro K
  exact ⟨boolNot_koopmanL2CLM_spectrum_eq,
    fun _ _ hc₁ hc₂ ↦ Ergodic.mul_mem_spectrum_koopmanL2CLM ergodic_not_uniformBoolMeasure hc₁ hc₂⟩

/-- Atomless unitary ergodic circle regime witness: for irrational rotation by `√2` on
`(AddCircle 1, haarAddCircle)`, the spectrum is `Metric.sphere 0 1`, exhibiting the circle group
lattice. -/
theorem irrationalRotation_ergodic_circle_lattice :
    let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
    let hmp := measurePreserving_add_left (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) a
    let K := koopmanL2CLM (a + ·) hmp
    spectrum ℂ K = Metric.sphere (0 : ℂ) 1 ∧
      ∀ ⦃c₁ c₂ : ℂ⦄, c₁ ∈ spectrum ℂ K → c₂ ∈ spectrum ℂ K → c₁ * c₂ ∈ spectrum ℂ K := by
  have hp : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  intro a hmp K
  have hspec := irrationalRotation_koopmanL2CLM_spectrum_eq_sphere
  refine ⟨hspec, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  rw [hspec] at hc₁ hc₂ ⊢
  rw [Metric.mem_sphere, dist_zero_right] at hc₁ hc₂ ⊢
  rw [norm_mul, hc₁, hc₂, one_mul]

end DiscreteErgodicLattice

/-! ### 2. Continuous-time flow Koopman semigroups and strong continuity -/

section ContinuousTimeFlow

/-- At `t = 0`, the Koopman operator of a measure-preserving flow `Φ : Flow ℝ M` is the identity.
-/
theorem koopmanL2CLM_flow_zero {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {μ : Measure M} (Φ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) :
    koopmanL2CLM (Φ 0) (hmp 0) = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  ext1 φ
  refine Lp.ext_iff.mpr ?_
  refine (coeFn_koopmanL2 (Φ 0) (hmp 0) φ).trans ?_
  filter_upwards with x
  simp

/-- One-parameter semigroup composition law for a measure-preserving flow `Φ : Flow ℝ M`:
`K (s + t) = K t ∘ K s`. -/
theorem koopmanL2CLM_flow_add {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {μ : Measure M} (Φ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (s t : ℝ) :
    koopmanL2CLM (Φ (s + t)) (hmp (s + t)) =
      (koopmanL2CLM (Φ t) (hmp t)).comp (koopmanL2CLM (Φ s) (hmp s)) := by
  have hcomp : Φ (s + t) = Φ s ∘ Φ t := funext fun x ↦ Φ.map_add s t x
  ext1 φ
  rw [← koopmanL2CLM_comp (hmp s) (hmp t)]
  refine Lp.ext_iff.mpr ?_
  refine (coeFn_koopmanL2 (Φ (s + t)) (hmp (s + t)) φ).trans ?_
  refine EventuallyEq.trans ?_ (coeFn_koopmanL2 (Φ s ∘ Φ t) ((hmp s).comp (hmp t)) φ).symm
  filter_upwards with x
  simp [hcomp]

/-- Commutativity of the one-parameter flow Koopman semigroup: `K s * K t = K t * K s`. -/
theorem koopmanL2CLM_flow_comm {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {μ : Measure M} (Φ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (s t : ℝ) :
    koopmanL2CLM (Φ s) (hmp s) * koopmanL2CLM (Φ t) (hmp t) =
      koopmanL2CLM (Φ t) (hmp t) * koopmanL2CLM (Φ s) (hmp s) := by
  change (koopmanL2CLM (Φ s) (hmp s)).comp (koopmanL2CLM (Φ t) (hmp t)) =
    (koopmanL2CLM (Φ t) (hmp t)).comp (koopmanL2CLM (Φ s) (hmp s))
  rw [← koopmanL2CLM_flow_add Φ hmp t s, ← koopmanL2CLM_flow_add Φ hmp s t, add_comm s t]

/-- Every time-`t` Koopman operator of a measure-preserving flow `Φ : Flow ℝ M` is unitary. -/
theorem koopmanL2CLM_flow_unitary {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    {μ : Measure M} (Φ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (t : ℝ) :
    koopmanL2CLM (Φ t) (hmp t) ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  refine koopmanL2CLM_mem_unitary (hmp t) (hmp (-t)) ?_
  filter_upwards with x
  simp [← Φ.map_add]

private lemma continuousAt_koopmanL2CLM_flow_toLp {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (Φ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ) (f : M →ᵇ ℂ) (t₀ : ℝ) :
    ContinuousAt (fun t : ℝ ↦
      koopmanL2CLM (Φ t) (hmp t) (BoundedContinuousFunction.toLp 2 μ ℂ f)) t₀ := by
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro u hu
  let φ : Lp ℂ 2 μ := BoundedContinuousFunction.toLp 2 μ ℂ f
  let F : ℕ → M → ℝ := fun n x ↦ ‖f (Φ (u n) x) - f (Φ t₀ x)‖ ^ 2
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by
    have hcont : Continuous (F n) :=
      ((f.continuous.comp (Φ.continuous_toFun (u n))).sub
        (f.continuous.comp (Φ.continuous_toFun t₀))).norm.pow 2
    exact hcont.aestronglyMeasurable
  have hF_bd : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖F n x‖ ≤ (2 * ‖f‖) ^ 2 := fun n ↦
    Eventually.of_forall fun x ↦ by
      dsimp only [F]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsub : ‖f (Φ (u n) x) - f (Φ t₀ x)‖ ≤ 2 * ‖f‖ :=
        (norm_sub_le _ _).trans <| by
          linarith [f.norm_coe_le_norm (Φ (u n) x), f.norm_coe_le_norm (Φ t₀ x)]
      exact sq_le_sq' (by linarith [norm_nonneg (f (Φ (u n) x) - f (Φ t₀ x))]) hsub
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 0) :=
    Eventually.of_forall fun x ↦ by
      have hcont_x : Continuous (fun t : ℝ ↦ ‖f (Φ t x) - f (Φ t₀ x)‖ ^ 2) :=
        ((f.continuous.comp (Φ.continuous continuous_id continuous_const)).sub
          continuous_const).norm.pow 2
      have hlim_x := (hcont_x.tendsto t₀).comp hu
      simpa only [Function.comp_def, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using
        hlim_x
  have hint_eq : ∀ n : ℕ, ‖koopmanL2CLM (Φ (u n)) (hmp (u n)) φ -
      koopmanL2CLM (Φ t₀) (hmp t₀) φ‖ ^ 2 = ∫ x, F n x ∂μ := fun n ↦ by
    have hae : ⇑(koopmanL2CLM (Φ (u n)) (hmp (u n)) φ - koopmanL2CLM (Φ t₀) (hmp t₀) φ) =ᵐ[μ]
        fun x ↦ f (Φ (u n) x) - f (Φ t₀ x) := by
      refine (Lp.coeFn_sub _ _).trans ?_
      have h1 := (coeFn_koopmanL2 (Φ (u n)) (hmp (u n)) φ).trans
        ((hmp (u n)).quasiMeasurePreserving.ae_eq_comp
          (BoundedContinuousFunction.coeFn_toLp 2 μ ℂ f))
      have h2 := (coeFn_koopmanL2 (Φ t₀) (hmp t₀) φ).trans
        ((hmp t₀).quasiMeasurePreserving.ae_eq_comp
          (BoundedContinuousFunction.coeFn_toLp 2 μ ℂ f))
      filter_upwards [h1, h2] with x hx1 hx2
      simp only [Pi.sub_apply, Function.comp_apply, koopmanL2CLM_apply] at hx1 hx2 ⊢
      rw [hx1, hx2]
    have hinner :
        (⟪koopmanL2CLM (Φ (u n)) (hmp (u n)) φ - koopmanL2CLM (Φ t₀) (hmp t₀) φ,
            koopmanL2CLM (Φ (u n)) (hmp (u n)) φ - koopmanL2CLM (Φ t₀) (hmp t₀) φ⟫_ℂ).re =
          ∫ x, F n x ∂μ := by
      rw [L2.inner_def]
      have hre_ae :
          (fun x ↦ ⟪(koopmanL2CLM (Φ (u n)) (hmp (u n)) φ -
              koopmanL2CLM (Φ t₀) (hmp t₀) φ) x,
            (koopmanL2CLM (Φ (u n)) (hmp (u n)) φ -
              koopmanL2CLM (Φ t₀) (hmp t₀) φ) x⟫_ℂ) =ᵐ[μ]
            fun x ↦ ((F n x : ℝ) : ℂ) := by
        filter_upwards [hae] with x hx
        simp only [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow, F]
      rw [integral_congr_ae hre_ae, integral_complex_ofReal]
      simp
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).trans hinner
  have hsq_lim : Tendsto (fun n ↦
      ‖koopmanL2CLM (Φ (u n)) (hmp (u n)) φ - koopmanL2CLM (Φ t₀) (hmp t₀) φ‖ ^ 2)
      atTop (𝓝 0) := by
    simp_rw [hint_eq]
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * ‖f‖) ^ 2) hF_meas
        (integrable_const ((2 * ‖f‖) ^ 2)) hF_bd hF_lim
  have hnorm_lim : Tendsto (fun n ↦
      ‖koopmanL2CLM (Φ (u n)) (hmp (u n)) φ - koopmanL2CLM (Φ t₀) (hmp t₀) φ‖)
      atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Strong continuity of the flow Koopman semigroup**: for a measure-preserving continuous flow
`Φ : Flow ℝ M` on a normal Borel topological space with a finite weakly regular measure `μ`, every
orbit `t ↦ koopmanL2CLM (Φ t) (hmp t) φ` is norm-continuous in `Lp ℂ 2 μ`. -/
theorem continuous_koopmanL2CLM_flow_apply {M : Type*} [TopologicalSpace M] [NormalSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [μ.WeaklyRegular] (Φ : Flow ℝ M) (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) μ μ)
    (φ : Lp ℂ 2 μ) :
    Continuous (fun t : ℝ ↦ koopmanL2CLM (Φ t) (hmp t) φ) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hdense := BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ (p := (2 : ℝ≥0∞))
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  obtain ⟨f, hf_dist⟩ := Metric.denseRange_iff.mp hdense φ (ε / 3) (by positivity)
  have hf_cont := Metric.continuousAt_iff.mp
    (continuousAt_koopmanL2CLM_flow_toLp Φ hmp f t₀) (ε / 3) (by positivity)
  rcases hf_cont with ⟨δ, hδ, hδ_ball⟩
  refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
  let ψ : Lp ℂ 2 μ := BoundedContinuousFunction.toLp 2 μ ℂ f
  have h1 : dist (koopmanL2CLM (Φ t) (hmp t) φ) (koopmanL2CLM (Φ t) (hmp t) ψ) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, norm_koopmanL2CLM_apply]
    rwa [← dist_eq_norm]
  have h2 : dist (koopmanL2CLM (Φ t) (hmp t) ψ) (koopmanL2CLM (Φ t₀) (hmp t₀) ψ) < ε / 3 :=
    hδ_ball ht
  have h3 : dist (koopmanL2CLM (Φ t₀) (hmp t₀) ψ) (koopmanL2CLM (Φ t₀) (hmp t₀) φ) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, norm_koopmanL2CLM_apply]
    rwa [← dist_eq_norm, dist_comm]
  calc dist (koopmanL2CLM (Φ t) (hmp t) φ) (koopmanL2CLM (Φ t₀) (hmp t₀) φ)
      ≤ dist (koopmanL2CLM (Φ t) (hmp t) φ) (koopmanL2CLM (Φ t) (hmp t) ψ) +
          dist (koopmanL2CLM (Φ t) (hmp t) ψ) (koopmanL2CLM (Φ t₀) (hmp t₀) φ) :=
        dist_triangle _ _ _
    _ ≤ dist (koopmanL2CLM (Φ t) (hmp t) φ) (koopmanL2CLM (Φ t) (hmp t) ψ) +
          (dist (koopmanL2CLM (Φ t) (hmp t) ψ) (koopmanL2CLM (Φ t₀) (hmp t₀) ψ) +
            dist (koopmanL2CLM (Φ t₀) (hmp t₀) ψ) (koopmanL2CLM (Φ t₀) (hmp t₀) φ)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
    _ = ε := by ring

/-- **Continuous-time flow Koopman lattice theorem**: at any time `t` for which `Φ t` is ergodic
with respect to a probability measure `μ`, the spectrum of `koopmanL2CLM (Φ t) (hmp t)` contains
`1` and is closed under multiplication and inversion. -/
theorem ergodic_flow_koopman_spectrum_lattice {M : Type*} [TopologicalSpace M]
    [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ] (Φ : Flow ℝ M)
    (hmp : ∀ s : ℝ, MeasurePreserving (Φ s) μ μ) {t : ℝ} (hErg : Ergodic (Φ t) μ) :
    (1 : ℂ) ∈ spectrum ℂ (koopmanL2CLM (Φ t) (hmp t)) ∧
      (∀ ⦃c₁ c₂ : ℂ⦄, c₁ ∈ spectrum ℂ (koopmanL2CLM (Φ t) (hmp t)) →
        c₂ ∈ spectrum ℂ (koopmanL2CLM (Φ t) (hmp t)) →
        c₁ * c₂ ∈ spectrum ℂ (koopmanL2CLM (Φ t) (hmp t))) ∧
      (∀ ⦃c : ℂ⦄, c ∈ spectrum ℂ (koopmanL2CLM (Φ t) (hmp t)) →
        c⁻¹ ∈ spectrum ℂ (koopmanL2CLM (Φ t) (hmp t))) := by
  have hsurj : Function.Surjective (koopmanL2CLM (Φ t) hErg.toMeasurePreserving) := by
    intro φ
    refine ⟨koopmanL2CLM (Φ (-t)) (hmp (-t)) φ, ?_⟩
    refine Lp.ext_iff.mpr <| (coeFn_koopmanL2 (Φ t) hErg.toMeasurePreserving _).trans ?_
    refine (hErg.toMeasurePreserving.quasiMeasurePreserving.ae_eq_comp
      (coeFn_koopmanL2 (Φ (-t)) (hmp (-t)) φ)).trans ?_
    filter_upwards with x
    simp [← Φ.map_add]
  refine ⟨Ergodic.one_mem_spectrum_koopmanL2CLM hErg,
    fun _ _ hc₁ hc₂ ↦ Ergodic.mul_mem_spectrum_koopmanL2CLM hErg hc₁ hc₂,
    fun _ hc ↦ Ergodic.inv_mem_spectrum_koopmanL2CLM_of_surjective hErg hsurj hc⟩

end ContinuousTimeFlow

/-! ### 3. Concrete ODE circle-flow witness -/

section ConcreteODEFlow

open AddCircle

/-- Every time-`t` map of `circleIrrationalFlow` preserves `AddCircle.haarAddCircle`. -/
theorem measurePreserving_circleIrrationalFlow (t : ℝ) :
    MeasurePreserving (circleIrrationalFlow t)
      (@haarAddCircle 1 ⟨zero_lt_one⟩) (@haarAddCircle 1 ⟨zero_lt_one⟩) := by
  have hp : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  simpa only [funext (circleIrrationalFlow_def t)] using
    measurePreserving_add_left (@haarAddCircle (1 : ℝ) hp)
      ((t * Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))

/-- The Koopman semigroup of `circleIrrationalFlow` has continuous $L^2$ orbits. -/
theorem continuous_circleIrrationalFlow_koopman (φ : Lp ℂ 2 (@haarAddCircle 1 ⟨zero_lt_one⟩)) :
    Continuous (fun t : ℝ ↦
      koopmanL2CLM (circleIrrationalFlow t) (measurePreserving_circleIrrationalFlow t) φ) := by
  have hp : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hwr : (@haarAddCircle (1 : ℝ) hp).WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure (@haarAddCircle (1 : ℝ) hp)
  exact continuous_koopmanL2CLM_flow_apply circleIrrationalFlow
    measurePreserving_circleIrrationalFlow φ

/-- Every Fourier character `fourier n` is a continuous-time Koopman generator eigenfunction of
`circleIrrationalFlow` with eigenvalue `2π i n √2`. -/
theorem circleIrrationalFlow_fourier_generator (n : ℤ) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction circleIrrationalFlow
      (fun x ↦ (@fourier 1 n x : ℂ))
      (2 * Real.pi * Complex.I * (n : ℂ) * (Real.sqrt 2 : ℂ)) := by
  rw [Dynamics.Semigroup.isKoopmanGenEigenfunction_iff_forall]
  intro x
  let c : ℂ := 2 * Real.pi * Complex.I * (n : ℂ) * (Real.sqrt 2 : ℂ)
  have hfun : (fun t : ℝ ↦ (@fourier 1 n (circleIrrationalFlow t x) : ℂ)) =
      fun t : ℝ ↦ Complex.exp ((t : ℂ) * c) * (@fourier 1 n x : ℂ) := by
    ext t
    rw [circleIrrationalFlow_apply, fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul,
      ← fourier_apply, ← fourier_apply, fourier_coe_apply]
    congr 1
    push_cast
    simp only [div_one, c]
    ring_nf
  have hderiv_t : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 :=
    Complex.ofRealCLM.hasDerivAt
  have hderiv_arg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * c) c 0 := by
    simpa only [one_mul] using hderiv_t.mul_const c
  have hderiv_exp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * c) * (@fourier 1 n x : ℂ))
      (c * (@fourier 1 n x : ℂ)) 0 := by
    have hcexp := hderiv_arg.cexp
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hcexp
    exact hcexp.mul_const _
  rw [hfun]
  exact hderiv_exp.hasDerivWithinAt

/-- At time `t = 1`, `circleIrrationalFlow 1` is ergodic and its $L^2$ Koopman spectrum
equals the full unit circle `Metric.sphere (0 : ℂ) 1`, satisfying the multiplicative and inversion
lattice laws. -/
theorem circleIrrationalFlow_spectrum_one :
    let K := koopmanL2CLM (circleIrrationalFlow 1) (measurePreserving_circleIrrationalFlow 1)
    Ergodic (circleIrrationalFlow 1) (@haarAddCircle 1 ⟨zero_lt_one⟩) ∧
      spectrum ℂ K = Metric.sphere (0 : ℂ) 1 ∧
      ∀ ⦃c₁ c₂ : ℂ⦄, c₁ ∈ spectrum ℂ K → c₂ ∈ spectrum ℂ K → c₁ * c₂ ∈ spectrum ℂ K := by
  have hp : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  have ha_ord : addOrderOf a = 0 := by
    rw [addOrderOf_eq_zero_iff, AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div]
    intro q hq
    rw [div_one] at hq
    exact irrational_sqrt_two ⟨q, hq⟩
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = @haarAddCircle 1 hp := by
    simpa using (@volume_eq_smul_haarAddCircle 1 hp)
  have hErg : Ergodic (a + ·) (@haarAddCircle 1 hp) := hvol ▸ ergodic_add_left.mpr ha_ord
  have hfun_eq : circleIrrationalFlow 1 = (a + ·) := funext fun x ↦ by
    simp [circleIrrationalFlow_apply, a]
  have hErg1 : Ergodic (circleIrrationalFlow 1) (@haarAddCircle 1 hp) := hfun_eq ▸ hErg
  have hK_eq :
      koopmanL2CLM (circleIrrationalFlow 1) (measurePreserving_circleIrrationalFlow 1) =
        koopmanL2CLM (a + ·) (measurePreserving_add_left haarAddCircle a) := by
    ext1 φ
    refine Lp.ext_iff.mpr <| (coeFn_koopmanL2 (circleIrrationalFlow 1) _ φ).trans ?_
    refine EventuallyEq.trans ?_ (coeFn_koopmanL2 (a + ·) _ φ).symm
    filter_upwards with x
    simp [hfun_eq]
  have hspec :
      spectrum ℂ (koopmanL2CLM (circleIrrationalFlow 1)
        (measurePreserving_circleIrrationalFlow 1)) = Metric.sphere (0 : ℂ) 1 := by
    rw [hK_eq]
    exact irrationalRotation_koopmanL2CLM_spectrum_eq_sphere
  refine ⟨hErg1, hspec, fun c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  rw [hspec] at hc₁ hc₂ ⊢
  rw [Metric.mem_sphere, dist_zero_right] at hc₁ hc₂ ⊢
  rw [norm_mul, hc₁, hc₂, one_mul]

end ConcreteODEFlow

end Papers.arxiv_2507_23498
