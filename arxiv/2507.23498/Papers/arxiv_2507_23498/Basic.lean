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
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2507_23498.Defs

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Discrete-Time Koopman Foundations, Weyl Criterion, and Section 3 Analytic Chain

Formalizes Section 1 (`(1.1)`–`(1.4)`, Banach-algebra failure in $L^2$, normal Weyl criterion,
and the repaired Corollary 1.2) and the valid analytic steps of Section 3 (`(3.1)`–`(3.7)`) from
Jason J. Bramburger, *On the lattice property of the Koopman operator spectrum*
(`arXiv:2507.23498v1`), inside `namespace Papers.arxiv_2507_23498`:

1. **Eigenfunction invariance, conserved quantities, and products (`(1.1)`–`(1.2)`)**:
   zero-locus invariance for $\lambda \neq 0$, orbit conservation for $\lambda = 1$, and
   pointwise/$L^2$ eigenfunction products when non-vanishing and square-integrable.
2. **Failure of $L^2$ as a Banach algebra (lines 94–103)**:
   `invCbrtOnIoc` ($x^{-1/3}$ on `(0, 1]`) is an $L^2$ eigenfunction of the bounded Koopman
   operator of `x ↦ x / 2` on `unitIntervalProbMeasure`, yet its square fails to lie in $L^2$.
3. **Spectrum and Weyl's criterion (`(1.3)`–`(1.4)`)**:
   equivalence of `spectrum ℂ K` with failure of bijectivity / bounded invertibility, inclusion of
   eigenvalues, constant Weyl sequences from eigenpairs, and exact equivalence with approximate
   point spectrum for unitary Koopman operators.
4. **Repaired Corollary 1.2 (lines 123–129)**:
   spectral disk bound `‖c‖ ≤ 1` for measure-preserving Koopman operators and `‖c‖ ≤ C` for
   bounded Koopman operators with pullback constant `C`.
5. **Valid Section 3 analytic chain (`(3.1)`–`(3.7)`)**:
   $L^2$ residual convergence to zero implies convergence in measure (`(3.1)`), an a.e.-convergent
   subsequence, and Egorov almost-uniform convergence; uniform $L^2$ norm bounds
   `1 / k ^ 2 ≤ ‖f_{n,m,k} g_{n,m,k}‖_2 ≤ m ^ 2`; triangle bound `(3.3)`; and tail bound `(3.7)`
   outside `M_m`.

## Main declarations

- `Papers.arxiv_2507_23498.discreteKoopman_zeroLocus_preimage`,
  `Papers.arxiv_2507_23498.discreteKoopman_zeroLocus_mapsTo`,
  `Papers.arxiv_2507_23498.discreteKoopman_conserved_of_eigen_one`,
  `Papers.arxiv_2507_23498.discreteKoopman_eigen_mul`,
  `Papers.arxiv_2507_23498.discreteKoopman_hasEigenvector_mul`,
  `Papers.arxiv_2507_23498.boundedKoopmanL2CLM_eigen_mul`.
- `Papers.arxiv_2507_23498.memLp_invCbrtOnIoc`,
  `Papers.arxiv_2507_23498.not_memLp_invCbrtOnIoc_mul_self`,
  `Papers.arxiv_2507_23498.hasBoundedKoopmanPullback_half_unitIntervalProbMeasure`,
  `Papers.arxiv_2507_23498.invCbrtOnIoc_eigen_half_unitIntervalProbMeasure`.
- `Papers.arxiv_2507_23498.mem_spectrum_iff_not_bijective`,
  `Papers.arxiv_2507_23498.mem_spectrum_of_boundedKoopmanL2CLM_eigenvalue`,
  `Papers.arxiv_2507_23498.mem_approximatePointSpectrum_of_eigenpair`,
  `Papers.arxiv_2507_23498.unitary_koopmanL2CLM_approximatePointSpectrum_eq_spectrum`.
- `Papers.arxiv_2507_23498.norm_le_one_of_mem_spectrum_koopmanL2CLM`,
  `Papers.arxiv_2507_23498.norm_le_of_mem_spectrum_boundedKoopmanL2CLM`.
- `Papers.arxiv_2507_23498.tendstoInMeasure_residual_of_weyl`,
  `Papers.arxiv_2507_23498.exists_ae_tendsto_and_egorov_of_weyl`,
  `Papers.arxiv_2507_23498.truncObs_mul_norm_bounds`,
  `Papers.arxiv_2507_23498.weyl_product_triangle_bound`,
  `Papers.arxiv_2507_23498.l2_norm_split_off_bad_set`.

## Source correspondence

Corresponds to `KoopSpec.tex` (`arXiv:2507.23498v1`):

- Section 1, Eq. `(1.1)` (lines 80–84): `discreteKoopman_zeroLocus_preimage`,
  `discreteKoopman_zeroLocus_mapsTo`, `discreteKoopman_conserved_of_eigen_one`.
- Section 1, Eq. `(1.2)` (lines 85–92): `discreteKoopman_eigen_mul`,
  `discreteKoopman_hasEigenvector_mul`, `boundedKoopmanL2CLM_eigen_mul`.
- Section 1 (lines 94–103): `memLp_invCbrtOnIoc`, `not_memLp_invCbrtOnIoc_mul_self`,
  `hasBoundedKoopmanPullback_half_unitIntervalProbMeasure`,
  `invCbrtOnIoc_eigen_half_unitIntervalProbMeasure`.
- Section 1, Eq. `(1.3)` (lines 104–109): `mem_spectrum_iff_not_bijective`,
  `mem_spectrum_of_boundedKoopmanL2CLM_eigenvalue`.
- Section 1, Eq. `(1.4)` (lines 110–116): `mem_approximatePointSpectrum_of_eigenpair`,
  `unitary_koopmanL2CLM_approximatePointSpectrum_eq_spectrum`.
- Section 1, Corollary 1.2 repaired (lines 123–129):
  `norm_le_one_of_mem_spectrum_koopmanL2CLM`,
  `norm_le_of_mem_spectrum_boundedKoopmanL2CLM`.
- Section 3, Eqs. `(3.1)`–`(3.7)` (lines 182–245):
  `tendstoInMeasure_residual_of_weyl`, `exists_ae_tendsto_and_egorov_of_weyl`,
  `truncObs_mul_norm_bounds`, `weyl_product_triangle_bound`, `l2_norm_split_off_bad_set`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2507_23498/Counterexamples.lean` for
discrepancies in Eq. `(1.2)` (zero-product eigenfunctions), general Weyl's criterion, literal
Corollary 1.2 without measure preservation, and Section 3 Eq. `(3.8)`.
-/

public section

namespace Papers.arxiv_2507_23498

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

/-! ### 1. Discrete-time eigenfunctions, conserved quantities, and products -/

section DiscreteEigenfunctions

/-- For an eigenfunction `f : M → ℂ` of `T : M → M` with nonzero eigenvalue `c ≠ 0`, the zero
locus `{x | f x = 0}` is completely invariant under `T`: `T ⁻¹' {x | f x = 0} = {x | f x = 0}`. -/
theorem discreteKoopman_zeroLocus_preimage {M : Type*} (T : M → M) {f : M → ℂ} {c : ℂ}
    (hc : c ≠ 0) (hf : ∀ x, f (T x) = c * f x) :
    T ⁻¹' {x | f x = 0} = {x | f x = 0} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq, hf x, mul_eq_zero, hc, false_or]

/-- Forward invariance of the zero locus `{x | f x = 0}` for a Koopman eigenfunction `f`. -/
theorem discreteKoopman_zeroLocus_mapsTo {M : Type*} (T : M → M) {f : M → ℂ} {c : ℂ}
    (hf : ∀ x, f (T x) = c * f x) :
    Set.MapsTo T {x | f x = 0} {x | f x = 0} := by
  intro x hx
  simp only [mem_ofPred_eq] at hx ⊢
  rw [hf x, hx, mul_zero]

/-- Eigenfunctions with eigenvalue `1` are conserved quantities along all forward orbits of `T`. -/
theorem discreteKoopman_conserved_of_eigen_one {M : Type*} (T : M → M) {f : M → ℂ}
    (hf : ∀ x, f (T x) = f x) (n : ℕ) (x : M) : f (T^[n] x) = f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hf, ih]

/-- Pointwise eigenfunction product identity `(1.2)`:
`[K (f * g)] (x) = (c₁ * c₂) * (f x * g x)`. -/
theorem discreteKoopman_eigen_mul {M : Type*} (T : M → M) {f g : M → ℂ} {c₁ c₂ : ℂ}
    (hf : ∀ x, f (T x) = c₁ * f x) (hg : ∀ x, g (T x) = c₂ * g x) (x : M) :
    Dynamics.Semigroup.discreteKoopmanOp T (f * g) x = (c₁ * c₂) * (f * g) x := by
  simp only [Dynamics.Semigroup.discreteKoopmanOp_apply, Pi.mul_apply, hf x, hg x]
  ring

/-- When the pointwise product `f * g` of two Koopman eigenfunctions is not identically zero,
`(c₁ * c₂, f * g)` is an eigenpair of `Dynamics.Semigroup.discreteKoopmanLinearMap ℂ T`. -/
theorem discreteKoopman_hasEigenvector_mul {M : Type*} (T : M → M) {f g : M → ℂ} {c₁ c₂ : ℂ}
    (hf : ∀ x, f (T x) = c₁ * f x) (hg : ∀ x, g (T x) = c₂ * g x)
    (hne : ∃ x, f x * g x ≠ 0) :
    f * g ≠ 0 ∧
      Dynamics.Semigroup.discreteKoopmanLinearMap ℂ T (f * g) = (c₁ * c₂) • (f * g) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne
    exact hx (congr_fun h0 x)
  · ext x
    simpa [Dynamics.Semigroup.discreteKoopmanLinearMap_apply] using
      discreteKoopman_eigen_mul T hf hg x

/-- In $L^2(\mu)$, when two measurable Koopman eigenfunctions have a square-integrable,
non-a.e.-zero pointwise product `f * g`, `(c₁ * c₂, hfg.toLp (f * g))` is an eigenpair of
`MeasureTheory.boundedKoopmanL2CLM T hT`. -/
theorem boundedKoopmanL2CLM_eigen_mul {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (T : M → M) {C : ℝ} (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C)
    {f g : M → ℂ} {c₁ c₂ : ℂ}
    (hf : f ∘ T =ᵐ[μ] fun x ↦ c₁ * f x) (hg : g ∘ T =ᵐ[μ] fun x ↦ c₂ * g x)
    (hfg : MemLp (f * g) 2 μ) (hfg_ne : ¬ (f * g =ᵐ[μ] 0)) :
    hfg.toLp (f * g) ≠ 0 ∧
      boundedKoopmanL2CLM T hT (hfg.toLp (f * g)) = (c₁ * c₂) • hfg.toLp (f * g) := by
  refine ⟨fun h0 ↦ hfg_ne ?_, ?_⟩
  · exact hfg.coeFn_toLp.symm.trans ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero _ _ _))
  · refine Lp.ext_iff.mpr ?_
    have h1 : ⇑(boundedKoopmanL2CLM T hT (hfg.toLp (f * g))) =ᵐ[μ] (f * g) ∘ T :=
      (coeFn_boundedKoopmanL2CLM T hT _).trans
        (hT.quasiMeasurePreserving.ae_eq_comp hfg.coeFn_toLp)
    have h2 : (f * g) ∘ T =ᵐ[μ] fun x ↦ (c₁ * c₂) * (f * g) x := by
      filter_upwards [hf, hg] with x hfx hgx
      change f (T x) * g (T x) = (c₁ * c₂) * (f x * g x)
      rw [show f (T x) = c₁ * f x from hfx, show g (T x) = c₂ * g x from hgx]
      ring
    have h3 : ⇑((c₁ * c₂) • hfg.toLp (f * g)) =ᵐ[μ] fun x ↦ (c₁ * c₂) * (f * g) x :=
      (Lp.coeFn_smul (c₁ * c₂) (hfg.toLp (f * g))).trans
        (hfg.coeFn_toLp.mono fun _ hx ↦ congrArg ((c₁ * c₂) * ·) hx)
    exact h1.trans (h2.trans h3.symm)

end DiscreteEigenfunctions

/-! ### 2. $L^2$ is not a Banach algebra under pointwise multiplication -/

section NotBanachAlgebra

private lemma measurable_invCbrtOnIoc : Measurable invCbrtOnIoc := by
  rw [funext invCbrtOnIoc_def]
  exact Measurable.ite measurableSet_Ioc
    (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const _)) measurable_const

/-- The singular observable `invCbrtOnIoc` ($x^{-1/3}$ on `(0, 1]`) lies in
$L^2(\mathrm{unitIntervalProbMeasure})$. -/
theorem memLp_invCbrtOnIoc : MemLp invCbrtOnIoc 2 unitIntervalProbMeasure := by
  refine (memLp_two_iff_integrable_sq_norm measurable_invCbrtOnIoc.aestronglyMeasurable).mpr ?_
  rw [unitIntervalProbMeasure_def]
  change IntegrableOn (fun x ↦ ‖invCbrtOnIoc x‖ ^ 2) (Set.Ioc (0 : ℝ) 1) volume
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(2 / 3 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  have hfun : IntegrableOn (fun x ↦ ‖invCbrtOnIoc x‖ ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
    refine hpow.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self hx
    rw [invCbrtOnIoc_apply_of_mem hx_ioc, Complex.norm_real, Real.norm_of_nonneg
      (Real.rpow_nonneg hx.1.le _), ← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    norm_num
  exact hfun.congr_set_ae Ioo_ae_eq_Ioc.symm

/-- The pointwise square `invCbrtOnIoc * invCbrtOnIoc` fails to lie in
$L^2(\mathrm{unitIntervalProbMeasure})$, showing that $L^2(\mu)$ is not closed under pointwise
multiplication. -/
theorem not_memLp_invCbrtOnIoc_mul_self :
    ¬ MemLp (invCbrtOnIoc * invCbrtOnIoc) 2 unitIntervalProbMeasure := by
  intro hmem
  have hint : IntegrableOn (fun x ↦ ‖(invCbrtOnIoc * invCbrtOnIoc) x‖ ^ 2)
      (Set.Ioc (0 : ℝ) 1) volume := by
    have hsq := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    rwa [unitIntervalProbMeasure_def] at hsq
  have hint_oo : IntegrableOn (fun x : ℝ ↦ x ^ (-(4 / 3 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume := by
    refine (hint.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hx_ioc : x ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioo_subset_Ioc_self hx
    simp only [Pi.mul_apply, invCbrtOnIoc_apply_of_mem hx_ioc, ← Complex.ofReal_mul,
      Complex.norm_real]
    have hnn : 0 ≤ x ^ (-(1 / 3 : ℝ)) * x ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx.1.le _)
    rw [Real.norm_of_nonneg hnn, ← Real.rpow_add hx.1, ← Real.rpow_natCast,
      ← Real.rpow_mul hx.1.le]
    norm_num
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint_oo
  norm_num at hlt

/-- The continuous map `x ↦ x / 2` has bounded $L^2$ Koopman pullback with constant `√2` on
`unitIntervalProbMeasure`. -/
theorem hasBoundedKoopmanPullback_half_unitIntervalProbMeasure :
    Dynamics.Semigroup.HasBoundedKoopmanPullback unitIntervalProbMeasure
      (fun x : ℝ ↦ x / 2) (Real.sqrt 2) := by
  refine Dynamics.Semigroup.hasBoundedKoopmanPullback_of_map_le (Real.sqrt_nonneg 2)
    (measurable_id.div_const 2) ?_
  rw [Real.sq_sqrt (by norm_num)]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  have hm : Measurable (fun x : ℝ ↦ x / 2) := measurable_id.div_const 2
  rw [unitIntervalProbMeasure_def, Measure.map_apply hm hs,
    Measure.restrict_apply (hs.preimage hm), smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have hsub : (fun x : ℝ ↦ x / 2) ⁻¹' s ∩ Set.Ioc 0 1 ⊆
      (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ⁻¹' (s ∩ Set.Ioc 0 1) := by
    rintro x ⟨hxs, hx0, hx1⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [div_eq_inv_mul] using hxs
    · linarith
    · linarith
  have hvol := Real.volume_preimage_mul_left (by norm_num : (1 / 2 : ℝ) ≠ 0) (s ∩ Set.Ioc 0 1)
  have h2 : ENNReal.ofReal |(1 / 2 : ℝ)⁻¹| = ENNReal.ofReal 2 := by norm_num
  rw [h2] at hvol
  exact (measure_mono hsub).trans_eq hvol

/-- `invCbrtOnIoc` defines a genuine nonzero $L^2$ eigenfunction of the bounded Koopman operator
of `x ↦ x / 2` on `unitIntervalProbMeasure` with eigenvalue `2 ^ (1 / 3)`, demonstrating that the
product of two $L^2$ eigenfunctions need not belong to $L^2$. -/
theorem invCbrtOnIoc_eigen_half_unitIntervalProbMeasure :
    memLp_invCbrtOnIoc.toLp invCbrtOnIoc ≠ 0 ∧
      boundedKoopmanL2CLM (fun x : ℝ ↦ x / 2)
        hasBoundedKoopmanPullback_half_unitIntervalProbMeasure
        (memLp_invCbrtOnIoc.toLp invCbrtOnIoc) =
          (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) • (memLp_invCbrtOnIoc.toLp invCbrtOnIoc) := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hae : ∀ᵐ x ∂unitIntervalProbMeasure, invCbrtOnIoc x = 0 :=
      memLp_invCbrtOnIoc.coeFn_toLp.symm.trans ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero _ _ _))
    rw [unitIntervalProbMeasure_def, ae_restrict_iff' measurableSet_Ioc] at hae
    have hnull : volume (Set.Ioc (0 : ℝ) 1) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
      refine fun h ↦ ?_
      have hpos : (0 : ℝ) < x ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hx.1 _
      have hval := h hx
      simp only [invCbrtOnIoc_apply_of_mem hx, Complex.ofReal_eq_zero] at hval
      exact hpos.ne' hval
    have hvol : volume (Set.Ioc (0 : ℝ) 1) = 1 := by rw [Real.volume_Ioc]; norm_num
    rw [hvol] at hnull
    exact one_ne_zero hnull
  · rw [boundedKoopmanL2CLM_toLp]
    refine Lp.ext_iff.mpr ?_
    refine (MemLp.coeFn_toLp _).trans ?_
    have hsmul : ⇑((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) • memLp_invCbrtOnIoc.toLp invCbrtOnIoc) =ᵐ[
        unitIntervalProbMeasure] fun x ↦ (((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * invCbrtOnIoc x :=
      (Lp.coeFn_smul _ _).trans (memLp_invCbrtOnIoc.coeFn_toLp.mono fun _ hx ↦ by simp [hx])
    refine EventuallyEq.trans ?_ hsmul.symm
    rw [unitIntervalProbMeasure_def]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hx_half : x / 2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [Function.comp_apply, invCbrtOnIoc_apply_of_mem hx_half,
      invCbrtOnIoc_apply_of_mem hx, ← Complex.ofReal_mul]
    congr 1
    rw [div_eq_mul_inv, Real.mul_rpow hx.1.le (by norm_num)]
    have hmul_pow : (2⁻¹ : ℝ) ^ (-(1 / 3 : ℝ)) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    rw [hmul_pow, mul_comm]

end NotBanachAlgebra

/-! ### 3. Spectrum equivalence, Weyl's criterion, and repaired Corollary 1.2 -/

section SpectrumAndWeyl

/-- Operator-theoretic characterization `(1.3)` of the spectrum of a bounded operator on a complex
Banach space: `c ∈ spectrum ℂ K ↔ ¬ Function.Bijective (K - c • 1)` (equivalently, `K - c • 1` has
no bounded inverse). -/
theorem mem_spectrum_iff_not_bijective {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (c : ℂ) :
    c ∈ spectrum ℂ K ↔ ¬ Function.Bijective (K - c • (1 : H →L[ℂ] H)) := by
  rw [spectrum.mem_iff, ← ContinuousLinearMap.isUnit_iff_bijective]
  have hneg : algebraMap ℂ (H →L[ℂ] H) c - K = -(K - c • (1 : H →L[ℂ] H)) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_sub]
  rw [hneg, IsUnit.neg_iff]

/-- Every eigenvalue of `MeasureTheory.boundedKoopmanL2CLM T hT` belongs to its spectrum. -/
theorem mem_spectrum_of_boundedKoopmanL2CLM_eigenvalue {M : Type*} [MeasurableSpace M]
    {μ : Measure M} (T : M → M) {C : ℝ}
    (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) {c : ℂ} {φ : Lp ℂ 2 μ}
    (hφ0 : φ ≠ 0) (hφ : boundedKoopmanL2CLM T hT φ = c • φ) :
    c ∈ spectrum ℂ (boundedKoopmanL2CLM T hT) := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hker :
      (algebraMap ℂ (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) c - boundedKoopmanL2CLM T hT) φ = 0 := by
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, hφ, sub_self]
  have hu0 : (u : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) φ = 0 := hu.symm ▸ hker
  have hphi0 : φ = 0 := calc
    φ = (u.inv * (u : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) φ := by
      rw [u.inv_val, one_apply_eq_self]
    _ = u.inv ((u : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) φ) := rfl
    _ = 0 := by rw [hu0, map_zero]
  exact hφ0 hphi0

/-- Every eigenpair `(c, φ)` of a bounded operator yields a constant Weyl sequence. -/
theorem mem_approximatePointSpectrum_of_eigenpair {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (K : H →L[ℂ] H) {c : ℂ} {φ : H} (hφ0 : φ ≠ 0) (hφ : K φ = c • φ) :
    c ∈ K.approximatePointSpectrum := by
  rw [ContinuousLinearMap.mem_approximatePointSpectrum_iff]
  refine ⟨fun _ ↦ ((‖φ‖⁻¹ : ℝ) : ℂ) • φ, fun _ ↦ ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg φ)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ0)]
  · have hzero : (fun _ : ℕ ↦
        K (((‖φ‖⁻¹ : ℝ) : ℂ) • φ) - c • (((‖φ‖⁻¹ : ℝ) : ℂ) • φ)) = fun _ ↦ 0 :=
      funext fun _ ↦ by rw [map_smul, hφ, smul_comm, sub_self]
    rw [hzero]
    exact tendsto_const_nhds

/-- For an a.e.-invertible measure-preserving map `f : M → M` (having a measure-preserving
partner `g` with `f ∘ g =ᵐ[μ] id`), the `L²` Koopman operator is unitary and hence Weyl's
criterion holds identically: `approximatePointSpectrum = spectrum ℂ`. -/
theorem unitary_koopmanL2CLM_approximatePointSpectrum_eq_spectrum {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {f g : M → M} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    (koopmanL2CLM f hf).approximatePointSpectrum = spectrum ℂ (koopmanL2CLM f hf) := by
  have hunit : koopmanL2CLM f hf ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
    koopmanL2CLM_mem_unitary hf hg hfg
  have hnorm : IsStarNormal (koopmanL2CLM f hf) := ⟨by
    rw [commute_iff_eq, Unitary.star_mul_self_of_mem hunit, Unitary.mul_star_self_of_mem hunit]⟩
  exact ContinuousLinearMap.approximatePointSpectrum_eq_spectrum_of_isStarNormal _ hnorm

/-- **Repaired Corollary 1.2 (measure-preserving case)**: for any measure-preserving map
`T : M → M`, every `c ∈ spectrum ℂ (koopmanL2CLM T hT)` satisfies `‖c‖ ≤ 1`. -/
theorem norm_le_one_of_mem_spectrum_koopmanL2CLM {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (T : M → M) (hT : MeasurePreserving T μ μ) {c : ℂ}
    (hc : c ∈ spectrum ℂ (koopmanL2CLM T hT)) : ‖c‖ ≤ 1 := by
  have hnorm : ‖koopmanL2CLM T hT‖ * ‖(1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]
    simpa only [mul_one] using mul_le_mul (norm_koopmanL2CLM_le T hT)
      ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
  have hmem := (spectrum.subset_closedBall_norm_mul (koopmanL2CLM T hT)) hc
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans hnorm

/-- **Generalized Corollary 1.2 (bounded pullback case)**: if `T` has bounded $L^2$ Koopman
pullback with constant `C`, every `c ∈ spectrum ℂ (boundedKoopmanL2CLM T hT)` satisfies
`‖c‖ ≤ C`. -/
theorem norm_le_of_mem_spectrum_boundedKoopmanL2CLM {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (T : M → M) {C : ℝ} (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C) {c : ℂ}
    (hc : c ∈ spectrum ℂ (boundedKoopmanL2CLM T hT)) : ‖c‖ ≤ C := by
  have hmem := spectrum_boundedKoopmanL2CLM_subset_closedBall T hT hc
  rwa [Metric.mem_closedBall, dist_zero_right] at hmem

end SpectrumAndWeyl

/-! ### 4. Valid Section 3 analytic chain `(3.1)`–`(3.7)` -/

section SectionThreeAnalyticChain

/-- Section 3 Eq. `(3.1)`: $L^2$ convergence `K (f n) - c • f n → 0` implies convergence in
measure to `0` of `(K (f n)) x - c * (f n) x`. -/
theorem tendstoInMeasure_residual_of_weyl {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f : ℕ → Lp ℂ 2 μ) (c : ℂ)
    (hlim : Tendsto (fun n ↦ K (f n) - c • f n) atTop (𝓝 0)) :
    TendstoInMeasure μ (fun n x ↦ (K (f n) : M → ℂ) x - c * (f n : M → ℂ) x) atTop 0 := by
  have hmeas := tendstoInMeasure_of_tendsto_Lp hlim
  have hleft : ∀ n : ℕ,
      (fun x ↦ (⇑(K (f n) - c • f n) x)) =ᵐ[μ]
        fun x ↦ (K (f n) : M → ℂ) x - c * (f n : M → ℂ) x := fun n ↦ by
    filter_upwards [Lp.coeFn_sub (K (f n)) (c • f n), Lp.coeFn_smul c (f n)] with x hsub hsm
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm ⊢
    rw [hsub, hsm]
  exact hmeas.congr hleft (Lp.coeFn_zero ℂ 2 μ)

/-- Section 3 subsequence + Egorov step (lines 189–190, 226–233): on a finite measure space,
any $L^2$ Weyl residual sequence admits a strictly increasing subsequence converging `μ`-a.e. to
`0` and uniformly outside measurable sets of arbitrarily small positive measure. -/
theorem exists_ae_tendsto_and_egorov_of_weyl {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasure μ] (K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f : ℕ → Lp ℂ 2 μ) (c : ℂ)
    (hlim : Tendsto (fun n ↦ K (f n) - c • f n) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n ↦ (K (f (φ n)) : M → ℂ) x - c * (f (φ n) : M → ℂ) x)
        atTop (𝓝 0)) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set M, MeasurableSet E ∧ μ E ≤ ε ∧
        TendstoUniformlyOn
          (fun n x ↦ (K (f (φ n)) : M → ℂ) x - c * (f (φ n) : M → ℂ) x) 0 atTop Eᶜ := by
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_residual_of_weyl K f c hlim).exists_seq_tendsto_ae
  refine ⟨φ, hφ_mono, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hφ_ae] with x hx
    exact hx
  · have hmeas : ∀ n, AEStronglyMeasurable
        (fun x ↦ (K (f (φ n)) : M → ℂ) x - c * (f (φ n) : M → ℂ) x) μ := fun n ↦
      (Lp.aestronglyMeasurable (K (f (φ n)))).sub
        ((Lp.aestronglyMeasurable (f (φ n))).const_mul c)
    exact tendstoUniformlyOn_of_ae_tendsto' hmeas hφ_ae hε

/-- Section 3 (lines 212–213): on a probability space, for measurable `f g : M → ℝ` and
`1 ≤ m`, `1 ≤ k`, the truncated product `x ↦ truncObs m k (f x) * truncObs m k (g x)` lies in
`Lp ℂ 2 μ` with norm bounded between `1 / k ^ 2` and `m ^ 2`. -/
theorem truncObs_mul_norm_bounds {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsProbabilityMeasure μ] {f g : M → ℝ} (hf : Measurable f) (hg : Measurable g)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    let u : M → ℂ := fun x ↦ ((truncObs m k (f x) * truncObs m k (g x) : ℝ) : ℂ)
    ∃ hu : MemLp u 2 μ, (1 : ℝ) / (k : ℝ) ^ 2 ≤ ‖hu.toLp u‖ ∧ ‖hu.toLp u‖ ≤ (m : ℝ) ^ 2 := by
  intro u
  have hm_u : Measurable u := Complex.continuous_ofReal.measurable.comp <|
    ((measurable_truncObs m k).comp hf).mul ((measurable_truncObs m k).comp hg)
  have hbd_hi : ∀ x : M, ‖u x‖ ≤ (m : ℝ) ^ 2 := fun x ↦ by
    dsimp [u]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (abs_truncObs_le hm hk (f x)) (abs_truncObs_le hm hk (g x))
      (abs_nonneg _) (Nat.cast_nonneg m)
  have hbd_lo : ∀ x : M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ ‖u x‖ := fun x ↦ by
    dsimp [u]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      show (1 : ℝ) / (k : ℝ) ^ 2 = (1 / (k : ℝ)) * (1 / (k : ℝ)) by ring]
    exact mul_le_mul (abs_truncObs_ge hm hk (f x)) (abs_truncObs_ge hm hk (g x))
      (by positivity) (abs_nonneg _)
  have hu : MemLp u 2 μ :=
    MemLp.of_bound hm_u.aestronglyMeasurable ((m : ℝ) ^ 2) (Eventually.of_forall hbd_hi)
  refine ⟨hu, ?_, ?_⟩
  · rw [Lp.norm_toLp]
    have hconst :
        eLpNorm (fun _ : M ↦ ((1 : ℝ) / (k : ℝ) ^ 2 : ℝ)) 2 μ =
          ENNReal.ofReal ((1 : ℝ) / (k : ℝ) ^ 2) := by
      rw [eLpNorm_const' (c := ((1 : ℝ) / (k : ℝ) ^ 2)) (by norm_num) (by norm_num),
        measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_of_nonneg (by positivity)]
    have hmono : eLpNorm (fun _ : M ↦ ((1 : ℝ) / (k : ℝ) ^ 2 : ℝ)) 2 μ ≤ eLpNorm u 2 μ :=
      eLpNorm_mono aestronglyMeasurable_const fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hbd_lo x
    rw [hconst] at hmono
    have hto := ENNReal.toReal_mono hu.eLpNorm_ne_top hmono
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  · rw [Lp.norm_toLp]
    have hle := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := μ) (f := u) (C := (m : ℝ) ^ 2)
      hm_u.aestronglyMeasurable (Eventually.of_forall hbd_hi)
    rw [measure_univ, ENNReal.one_rpow, one_mul] at hle
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Section 3 Eq. `(3.3)` (lines 215–223): triangle and bounded-multiplier bound for the product
residual norm divided by `‖u‖`. -/
theorem weyl_product_triangle_bound {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (T : M → M) {C : ℝ} (hT : Dynamics.Semigroup.HasBoundedKoopmanPullback μ T C)
    {f' g' : M → ℂ} (hf' : MemLp f' 2 μ) (hg' : MemLp g' 2 μ)
    (hfg' : MemLp (f' * g') 2 μ) {m : ℝ} (hm : 0 ≤ m)
    (hf_bd : ∀ x, ‖f' x‖ ≤ m) (hg_bd : ∀ x, ‖g' x‖ ≤ m)
    {k : ℕ} (hk : 1 ≤ k)
    (hnorm_lo : (1 : ℝ) / (k : ℝ) ^ 2 ≤ ‖hfg'.toLp (f' * g')‖) (c₁ c₂ : ℂ) :
    ‖boundedKoopmanL2CLM T hT (hfg'.toLp (f' * g')) - (c₁ * c₂) • hfg'.toLp (f' * g')‖ /
        ‖hfg'.toLp (f' * g')‖ ≤
      (k : ℝ) ^ 2 * m * ‖boundedKoopmanL2CLM T hT (hf'.toLp f') - c₁ • hf'.toLp f'‖ +
        ‖c₁‖ * (k : ℝ) ^ 2 * m * ‖boundedKoopmanL2CLM T hT (hg'.toLp g') - c₂ • hg'.toLp g'‖ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have h1k_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) ^ 2 := by positivity
  have hinv_le : (‖hfg'.toLp (f' * g')‖)⁻¹ ≤ (k : ℝ) ^ 2 := by
    have h := inv_anti₀ h1k_pos hnorm_lo
    simpa only [one_div, inv_inv] using h
  let u₁ : M → ℂ := fun x ↦ (f' (T x) - c₁ * f' x) * g' (T x)
  let u₂ : M → ℂ := fun x ↦ (g' (T x) - c₂ * g' x) * (c₁ * f' x)
  have hdiff₁ : MemLp (fun x ↦ f' (T x) - c₁ * f' x) 2 μ :=
    (hT.memLp_comp hf').sub (hf'.const_mul c₁)
  have hdiff₂ : MemLp (fun x ↦ g' (T x) - c₂ * g' x) 2 μ :=
    (hT.memLp_comp hg').sub (hg'.const_mul c₂)
  have hmeas_u₁ : AEStronglyMeasurable u₁ μ :=
    hdiff₁.aestronglyMeasurable.mul (hT.memLp_comp hg').aestronglyMeasurable
  have hmeas_u₂ : AEStronglyMeasurable u₂ μ :=
    hdiff₂.aestronglyMeasurable.mul (hf'.aestronglyMeasurable.const_mul c₁)
  have hbd_u₁ : ∀ᵐ x ∂μ, ‖u₁ x‖ ≤ m * ‖f' (T x) - c₁ * f' x‖ :=
    Eventually.of_forall fun x ↦ by
      dsimp only [u₁]
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hg_bd (T x)) (norm_nonneg _)
  have hbd_u₂ : ∀ᵐ x ∂μ, ‖u₂ x‖ ≤ (‖c₁‖ * m) * ‖g' (T x) - c₂ * g' x‖ :=
    Eventually.of_forall fun x ↦ by
      dsimp only [u₂]
      rw [norm_mul, norm_mul, mul_comm ‖g' (T x) - c₂ * g' x‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hf_bd x) (norm_nonneg _)) (norm_nonneg _)
  have hu₁ : MemLp u₁ 2 μ := hdiff₁.of_le_mul hmeas_u₁ hbd_u₁
  have hu₂ : MemLp u₂ 2 μ := hdiff₂.of_le_mul hmeas_u₂ hbd_u₂
  have hsplit :
      boundedKoopmanL2CLM T hT (hfg'.toLp (f' * g')) - (c₁ * c₂) • hfg'.toLp (f' * g') =
        hu₁.toLp u₁ + hu₂.toLp u₂ := by
    rw [boundedKoopmanL2CLM_toLp]
    refine Lp.ext_iff.mpr ?_
    have hlhs :
        ⇑((hT.memLp_comp hfg').toLp ((f' * g') ∘ T) - (c₁ * c₂) • hfg'.toLp (f' * g')) =ᵐ[μ]
          fun x ↦ f' (T x) * g' (T x) - c₁ * c₂ * (f' x * g' x) := by
      refine (Lp.coeFn_sub _ _).trans ?_
      filter_upwards [MemLp.coeFn_toLp (hT.memLp_comp hfg'),
        Lp.coeFn_smul (c₁ * c₂) (hfg'.toLp (f' * g')), hfg'.coeFn_toLp] with x h1 h2 h3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.mul_apply]
        at h1 h2 h3 ⊢
      rw [h1, h2, h3]
    have hrhs : ⇑(hu₁.toLp u₁ + hu₂.toLp u₂) =ᵐ[μ] fun x ↦ u₁ x + u₂ x := by
      refine (Lp.coeFn_add _ _).trans ?_
      filter_upwards [hu₁.coeFn_toLp, hu₂.coeFn_toLp] with x h1 h2
      simp only [Pi.add_apply]
      rw [h1, h2]
    have hpt : (fun x ↦ f' (T x) * g' (T x) - c₁ * c₂ * (f' x * g' x)) =ᵐ[μ]
        fun x ↦ u₁ x + u₂ x := Eventually.of_forall fun x ↦ by
      dsimp only [u₁, u₂]
      ring
    exact hlhs.trans (hpt.trans hrhs.symm)
  have hdiff₁_eq :
      hdiff₁.toLp (fun x ↦ f' (T x) - c₁ * f' x) =
        boundedKoopmanL2CLM T hT (hf'.toLp f') - c₁ • hf'.toLp f' := by
    rw [boundedKoopmanL2CLM_toLp]
    refine Lp.ext_iff.mpr ?_
    refine hdiff₁.coeFn_toLp.trans ?_
    refine EventuallyEq.symm ((Lp.coeFn_sub _ _).trans ?_)
    filter_upwards [MemLp.coeFn_toLp (hT.memLp_comp hf'),
      Lp.coeFn_smul c₁ (hf'.toLp f'), hf'.coeFn_toLp] with x h1 h2 h3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hdiff₂_eq :
      hdiff₂.toLp (fun x ↦ g' (T x) - c₂ * g' x) =
        boundedKoopmanL2CLM T hT (hg'.toLp g') - c₂ • hg'.toLp g' := by
    rw [boundedKoopmanL2CLM_toLp]
    refine Lp.ext_iff.mpr ?_
    refine hdiff₂.coeFn_toLp.trans ?_
    refine EventuallyEq.symm ((Lp.coeFn_sub _ _).trans ?_)
    filter_upwards [MemLp.coeFn_toLp (hT.memLp_comp hg'),
      Lp.coeFn_smul c₂ (hg'.toLp g'), hg'.coeFn_toLp] with x h1 h2 h3
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  have hnorm₁ :
      ‖hu₁.toLp u₁‖ ≤ m * ‖boundedKoopmanL2CLM T hT (hf'.toLp f') - c₁ • hf'.toLp f'‖ := by
    rw [← hdiff₁_eq, Lp.norm_toLp, Lp.norm_toLp]
    have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas_u₁ hbd_u₁ 2
    have hne : ENNReal.ofReal m * eLpNorm (fun x ↦ f' (T x) - c₁ * f' x) 2 μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiff₁.eLpNorm_ne_top
    have hto := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hm] at hto
  have hnorm₂ :
      ‖hu₂.toLp u₂‖ ≤ ‖c₁‖ * m * ‖boundedKoopmanL2CLM T hT (hg'.toLp g') - c₂ • hg'.toLp g'‖ := by
    rw [← hdiff₂_eq, Lp.norm_toLp, Lp.norm_toLp]
    have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas_u₂ hbd_u₂ 2
    have hne : ENNReal.ofReal (‖c₁‖ * m) * eLpNorm (fun x ↦ g' (T x) - c₂ * g' x) 2 μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiff₂.eLpNorm_ne_top
    have hto := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg c₁) hm)] at hto
  have hnum_le :
      ‖boundedKoopmanL2CLM T hT (hfg'.toLp (f' * g')) - (c₁ * c₂) • hfg'.toLp (f' * g')‖ ≤
        m * ‖boundedKoopmanL2CLM T hT (hf'.toLp f') - c₁ • hf'.toLp f'‖ +
          ‖c₁‖ * m * ‖boundedKoopmanL2CLM T hT (hg'.toLp g') - c₂ • hg'.toLp g'‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hnorm₁ hnorm₂)
  rw [div_eq_mul_inv, mul_comm]
  calc
    (‖hfg'.toLp (f' * g')‖)⁻¹ *
        ‖boundedKoopmanL2CLM T hT (hfg'.toLp (f' * g')) - (c₁ * c₂) • hfg'.toLp (f' * g')‖
        ≤ (k : ℝ) ^ 2 *
          (m * ‖boundedKoopmanL2CLM T hT (hf'.toLp f') - c₁ • hf'.toLp f'‖ +
            ‖c₁‖ * m * ‖boundedKoopmanL2CLM T hT (hg'.toLp g') - c₂ • hg'.toLp g'‖) :=
        mul_le_mul hinv_le hnum_le (norm_nonneg _) hk_pos.le
    _ = (k : ℝ) ^ 2 * m * ‖boundedKoopmanL2CLM T hT (hf'.toLp f') - c₁ • hf'.toLp f'‖ +
          ‖c₁‖ * (k : ℝ) ^ 2 * m *
            ‖boundedKoopmanL2CLM T hT (hg'.toLp g') - c₂ • hg'.toLp g'‖ := by ring

/-- Section 3 Eq. `(3.7)` (lines 238–245): Minkowski split of `‖h‖_2` into the good set `A` and
a bad set `Aᶜ` of measure at most `1 / (4 * m ^ 6)` on which `‖h x‖ ≤ 2 * m`. -/
theorem l2_norm_split_off_bad_set {M : Type*} [MeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasure μ] {A : Set M} (hA : MeasurableSet A) {h : M → ℂ} (hh : MemLp h 2 μ)
    {m : ℕ} (hm : 1 ≤ m) (hbd : ∀ x ∈ Aᶜ, ‖h x‖ ≤ 2 * (m : ℝ))
    (hmeas : μ Aᶜ ≤ 1 / (4 * (m : ℝ≥0∞) ^ 6)) :
    ‖hh.toLp h‖ ≤ ‖(hh.indicator hA.nullMeasurableSet).toLp (A.indicator h)‖ +
      1 / (m : ℝ) ^ 2 := by
  have hhA : MemLp (A.indicator h) 2 μ := hh.indicator hA.nullMeasurableSet
  have hhAc : MemLp (Aᶜ.indicator h) 2 μ := hh.indicator hA.compl.nullMeasurableSet
  have hsplit : hh.toLp h = hhA.toLp (A.indicator h) + hhAc.toLp (Aᶜ.indicator h) := by
    refine Lp.ext_iff.mpr ?_
    refine hh.coeFn_toLp.trans ?_
    refine EventuallyEq.symm ((Lp.coeFn_add _ _).trans ?_)
    filter_upwards [hhA.coeFn_toLp, hhAc.coeFn_toLp] with x h1 h2
    simp only [Pi.add_apply]
    rw [h1, h2]
    by_cases hx : x ∈ A <;> simp [hx]
  have hnorm_Ac : ‖hhAc.toLp (Aᶜ.indicator h)‖ ≤ 1 / (m : ℝ) ^ 2 := by
    rw [Lp.norm_toLp]
    have hconst_le : eLpNorm (Aᶜ.indicator h) 2 μ ≤
        eLpNorm (Aᶜ.indicator fun _ ↦ (2 * (m : ℝ))) 2 μ := by
      refine eLpNorm_mono_real hhAc.aestronglyMeasurable fun x ↦ ?_
      by_cases hx : x ∈ Aᶜ
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        exact hbd x hx
      · simp [hx]
    have hconst_eq :
        eLpNorm (Aᶜ.indicator fun _ ↦ (2 * (m : ℝ))) 2 μ =
          ENNReal.ofReal (2 * (m : ℝ)) * (μ Aᶜ) ^ (1 / 2 : ℝ) := by
      rw [eLpNorm_indicator_const hA.compl.nullMeasurableSet (by norm_num) (by norm_num),
        Real.eNorm_of_nonneg (by positivity), ENNReal.toReal_ofNat, one_div]
    rw [hconst_eq] at hconst_le
    have hμ_ne_top : μ Aᶜ ≠ ⊤ := measure_ne_top μ Aᶜ
    have hprod_ne_top : ENNReal.ofReal (2 * (m : ℝ)) * (μ Aᶜ) ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ_ne_top)
    have hto := ENNReal.toReal_mono hprod_ne_top hconst_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hto
    have hreal_meas : (μ Aᶜ).toReal ≤ 1 / (4 * (m : ℝ) ^ 6) := by
      have h4m_ne_zero : (4 * (m : ℝ≥0∞) ^ 6) ≠ 0 := by positivity
      have hdiv_ne_top : (1 / (4 * (m : ℝ≥0∞) ^ 6)) ≠ ⊤ :=
        ENNReal.div_ne_top ENNReal.one_ne_top h4m_ne_zero
      have hto_meas := ENNReal.toReal_mono hdiv_ne_top hmeas
      simpa [ENNReal.toReal_div] using hto_meas
    have hsqrt : Real.sqrt ((μ Aᶜ).toReal) ≤ 1 / (2 * (m : ℝ) ^ 3) := by
      calc Real.sqrt ((μ Aᶜ).toReal)
          ≤ Real.sqrt (1 / (4 * (m : ℝ) ^ 6)) := Real.sqrt_le_sqrt hreal_meas
        _ = 1 / (2 * (m : ℝ) ^ 3) := by
            rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
            congr 1
            rw [show (4 * (m : ℝ) ^ 6) = (2 * (m : ℝ) ^ 3) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
    calc (eLpNorm (Aᶜ.indicator h) 2 μ).toReal
        ≤ 2 * (m : ℝ) * Real.sqrt ((μ Aᶜ).toReal) := hto
      _ ≤ 2 * (m : ℝ) * (1 / (2 * (m : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 1 / (m : ℝ) ^ 2 := by field_simp
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add le_rfl hnorm_Ac)

end SectionThreeAnalyticChain

end Papers.arxiv_2507_23498
