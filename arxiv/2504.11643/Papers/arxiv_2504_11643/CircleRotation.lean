module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Oprea, Alex Townsend, Yunan Yang,
   "The Distributional Koopman Operator for Random Dynamical Systems", arXiv:2504.11643,
   https://arxiv.org/abs/2504.11643, DOI: https://doi.org/10.1007/s00498-025-00423-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2504_11643.MatrixDMD
public import Papers.arxiv_2504_11643.Observables
public import Papers.arxiv_2504_11643.RandomDynamicalSystem
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Random Rotations on the Circle: Analytical Koopman Spectrum, Sub-Arc DMD, and Noise Perturbation

This module formalizes under standard Lean axioms the discrete-time random circle rotation
dynamical system, its exact Stochastic Koopman Operator (SKO) and Distributional Koopman Operator
(DKO) Fourier spectrum and eigenfunction completeness, the sub-arc indicator observable and
conditional uniform distribution setup for Dynamic Mode Decomposition (DMD), and the additive
Gaussian-noise circle rotation perturbation in Oprea, Townsend, and Yang (`arXiv:2504.11643`).

## Main declarations

* `Papers.arxiv_2504_11643.uniformSymmetricHalf`, `Papers.arxiv_2504_11643.circleRotationRDS`:
  uniform probability law on $[-1/2, 1/2]$ and the discrete-time Markov RDS on
  `AddCircle (2 * Real.pi)` with constant drift $\nu$ and i.i.d. uniform increments, together with
  step and shift recurrences, Feller continuity (`continuous_transferOp_circleRotationRDS`), and
  positive-time shift non-independence (`not_indepFun_id_θ_one_circleRotationRDS`).
* `Papers.arxiv_2504_11643.circleRotationPaperRecurrence`,
  `Papers.arxiv_2504_11643.circleRotationPaperRecurrence_succ_eq`,
  `Papers.arxiv_2504_11643.exists_not_cocycle_circleRotationPaperRecurrence`: literal recurrence
  combining $\theta_1 \omega$ with $\omega_n$ and concrete counterexample witnessing failure of the
  RDS cocycle identity on $[-1/2, 1/2]^{\mathbb{N}} \times \mathbb{S}^1$.
* `Papers.arxiv_2504_11643.circleFourierObs`,
  `Papers.arxiv_2504_11643.circleRotationEigenvalue`,
  `Papers.arxiv_2504_11643.sko_one_circleFourierObs`,
  `Papers.arxiv_2504_11643.isSKOEigenfunction_circleFourierObs`,
  `Papers.arxiv_2504_11643.isDKOEigenfunction_circleFourierObs`,
  `Papers.arxiv_2504_11643.circleRotationEigenvalue_injective`,
  `Papers.arxiv_2504_11643.existsUnique_circleFourierObs_of_sko_eq_smul`: Fourier modes
  $\hat{g}_k(x) = e^{\mathrm{i} k x}$, eigenvalues
  $\lambda_k = (\mathrm{i} - \mathrm{i} e^{\mathrm{i} k}) / k$ ($\lambda_0 = 1$), spectral bounds
  and injectivity via irrationality of $\pi$, and pointwise completeness of SKO eigenfunctions on
  `AddCircle (2 * Real.pi)`.
* `Papers.arxiv_2504_11643.circleSubArc`, `Papers.arxiv_2504_11643.circleArcIndicatorObs`,
  `Papers.arxiv_2504_11643.circleArcDKOObs`, `Papers.arxiv_2504_11643.circleSubArcUniformProba`,
  `Papers.arxiv_2504_11643.linearIndependent_circleArcDKOObs`,
  `Papers.arxiv_2504_11643.rank_dkoPsiMatrix_circleArcDKOObs`: pairwise-disjoint sub-arc
  partitions of $\mathbb{S}^1$, indicator observables, conditional sub-arc uniform distributions,
  biorthogonality, linear independence, and full row rank of the DKO snapshot matrix.
* `Papers.arxiv_2504_11643.eigenvalueMSE`, `Papers.arxiv_2504_11643.noisyCircleRotationRDS`,
  `Papers.arxiv_2504_11643.transferOp_noisyCircleRotationRDS_zero`,
  `Papers.arxiv_2504_11643.sko_one_noisyCircleRotationRDS_circleFourierObs`: eigenvalue
  mean-squared error metric and the Gaussian-polluted circle rotation Markov RDS with zero-noise
  transfer-operator recovery and damped Fourier spectrum.

## Source correspondence

* Section 2.1, Example 1 (lines 255–269): `uniformSymmetricHalf`, `circleRotationRDS`,
  `isMarkovRDS_circleRotationRDS`, `circleRotationRDS_Φ_succ`, `circleRotationRDS_Φ_succ_shift`,
  `continuous_transferOp_circleRotationRDS`.
* Section 6.1 (lines 713–725): `circleFourierObs`, `circleRotationEigenvalue`,
  `sko_one_circleFourierObs`, `isSKOEigenfunction_circleFourierObs`,
  `isDKOEigenfunction_circleFourierObs`, `existsUnique_circleFourierObs_of_sko_eq_smul`.
* Section 6.1.1 (lines 728–762): `circleSubArc`, `circleArcIndicatorObs`, `circleArcDKOObs`,
  `sum_circleArcDKOObs`, `circleSubArcUniformProba`, `circleArcDKOObs_subArcUniformProba`,
  `linearIndependent_circleArcDKOObs`, `rank_dkoPsiMatrix_circleArcDKOObs`.
* Section 6.1.2 (lines 764–789): `eigenvalueMSE`, `noisyCircleRotationRDS`,
  `transferOp_noisyCircleRotationRDS_zero`, `sko_one_noisyCircleRotationRDS_circleFourierObs`.

## Formalization Notes

* In Section 2.1, Example 1 (line 266) of `arXiv:2504.11643`, the recurrence is written
  $\Phi_{n+1}(\omega, x) = (\Phi_n(\theta_1 \omega, x) + \nu + \omega_n) \bmod 2\pi$, simultaneously
  shifting the noise sequence inside $\Phi_n$ and indexing the outer increment at $n$. Evaluating
  this recurrence yields $\Phi_{n+1}(\omega, x) = (x + (n + 1)(\nu + \omega_n)) \bmod 2\pi$
  (`circleRotationPaperRecurrence_succ_eq`), which fails the cocycle law
  $\Phi_2(\omega, x) = \Phi_1(\theta_1 \omega, \Phi_1(\omega, x))$ on $[-1/2, 1/2]^{\mathbb{N}}$
  (`exists_not_cocycle_circleRotationPaperRecurrence`). The cocycle-consistent i.i.d. RDS satisfies
  both $\Phi_{n+1}(\omega, x) = \Phi_n(\omega, x) + \nu + \omega_n$ (`circleRotationRDS_Φ_succ`)
  and $\Phi_{n+1}(\omega, x) = \Phi_n(\theta_1 \omega, x) + \nu + \omega_0$
  (`circleRotationRDS_Φ_succ_shift`).
* On the Bernoulli shift noise space of Example 1, `not_indepFun_id_θ_one_circleRotationRDS`
  witnesses at positive discrete time $n = 1 > 0$ that $\mathrm{id}$ and $\theta_1$ are not
  independent under $p$ (complementing the Section 2.1 / Appendix A erratum note in
  `RandomDynamicalSystem.lean`).
-/

public section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ComplexConjugate

namespace Papers.arxiv_2504_11643

/-! ### Internal i.i.d. step builder -/

section InternalIIDStep

private theorem measurable_iidIterate_uncurry {Ξ M : Type*} [MeasurableSpace Ξ] [MeasurableSpace M]
    {step : Ξ → M → M} (hstep : Measurable (Function.uncurry step)) :
    ∀ n : ℕ, Measurable (fun q : (ℕ → Ξ) × M ↦ RandomDynamicalSystem.iidIterate step n q.1 q.2)
  | 0 => by
    simp only [RandomDynamicalSystem.iidIterate_zero]
    exact measurable_snd
  | n + 1 => by
    simp only [RandomDynamicalSystem.iidIterate_succ]
    exact hstep.comp (((measurable_pi_apply n).comp measurable_fst).prodMk
      (measurable_iidIterate_uncurry hstep n))

private def iidIteratePrefixLocal {Ξ M : Type*} (step : Ξ → M → M) :
    (n : ℕ) → (Fin n → Ξ) → M → M
  | 0, _, x => x
  | n + 1, u, x => step (u (Fin.last n)) (iidIteratePrefixLocal step n (Fin.init u) x)

private theorem iidIterate_eq_prefixLocal {Ξ M : Type*} (step : Ξ → M → M) :
    ∀ (n : ℕ) (ω : ℕ → Ξ) (x : M),
      RandomDynamicalSystem.iidIterate step n ω x =
        iidIteratePrefixLocal step n (fun i : Fin n ↦ ω i) x
  | 0, _, _ => by simp [iidIteratePrefixLocal]
  | n + 1, ω, x => by
    rw [RandomDynamicalSystem.iidIterate_succ, iidIteratePrefixLocal]
    exact congrArg (step (ω n)) (iidIterate_eq_prefixLocal step n ω x)

private theorem measurable_iidIteratePrefixLocal {Ξ M : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace M] {step : Ξ → M → M} (hstep : Measurable (Function.uncurry step)) (x : M) :
    ∀ n : ℕ, Measurable (fun u : Fin n → Ξ ↦ iidIteratePrefixLocal step n u x)
  | 0 => measurable_const
  | n + 1 => by
    have hinit : Measurable (Fin.init : (Fin (n + 1) → Ξ) → (Fin n → Ξ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc i)
    exact hstep.comp ((measurable_pi_apply (Fin.last n)).prodMk
      ((measurable_iidIteratePrefixLocal hstep x n).comp hinit))

private theorem measurePreserving_shift_infinitePiLocal {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : ProbabilityMeasure Ξ) (m : ℕ) :
    MeasurePreserving (fun (ω : ℕ → Ξ) k ↦ ω (k + m))
      (Measure.infinitePi fun _ : ℕ ↦ (μ : Measure Ξ))
      (Measure.infinitePi fun _ : ℕ ↦ (μ : Measure Ξ)) := by
  have hm : Measurable (fun (ω : ℕ → Ξ) k ↦ ω (k + m)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + m)
  refine ⟨hm, Measure.eq_infinitePi (fun _ : ℕ ↦ (μ : Measure Ξ)) fun s t ht ↦ ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let emb : ℕ ↪ ℕ := ⟨(· + m), add_left_injective m⟩
  let t' : ℕ → Set Ξ := fun j ↦ if m ≤ j then t (j - m) else univ
  have hpre : (fun (ω : ℕ → Ξ) k ↦ ω (k + m)) ⁻¹' Set.pi s t = Set.pi (s.map emb) t' := by
    ext ω; simp only [mem_preimage, Set.mem_pi]
    refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      change ω (i + m) ∈ t' (i + m); simp [t', Nat.le_add_left m i, h i hi]
    · simpa [emb, t', Nat.le_add_left m i] using h (emb i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  rw [hpre, Measure.infinitePi_pi _ fun j _ ↦ ?_, Finset.prod_map]
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [emb, t', Nat.le_add_left m i]
  · simp only [t']; split_ifs; exacts [ht _, .univ]

private theorem iIndepFun_coord_infinitePiLocal {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : ProbabilityMeasure Ξ) :
    iIndepFun (fun (k : ℕ) (ω : ℕ → Ξ) ↦ ω k)
      (Measure.infinitePi fun _ : ℕ ↦ (μ : Measure Ξ)) := by
  rw [iIndepFun_iff_finset]; intro s
  change iIndepFun (fun (i : s) (ω : ℕ → Ξ) ↦ ω i)
    (Measure.infinitePi fun _ : ℕ ↦ (μ : Measure Ξ))
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i : s ↦ (measurable_pi_apply (i : ℕ)).aemeasurable)]
  change (Measure.infinitePi fun _ : ℕ ↦ (μ : Measure Ξ)).map s.restrict = _
  rw [Measure.infinitePi_map_restrict]; simp_rw [Measure.infinitePi_map_eval]

private noncomputable def mkIIDStepRDS {Ξ M : Type*} [MeasurableSpace Ξ] [MeasurableSpace M]
    (μ : ProbabilityMeasure Ξ) (step : Ξ → M → M)
    (hstep : Measurable (Function.uncurry step)) :
    RandomDynamicalSystem ℕ (ℕ → Ξ) M where
  p := ⟨Measure.infinitePi fun _ : ℕ ↦ (μ : Measure Ξ), inferInstance⟩
  θ n ω k := ω (k + n)
  Φ := RandomDynamicalSystem.iidIterate step
  measurable_θ n _ := Measurable.of_eval fun k ↦ measurable_pi_apply (k + n)
  measurePreserving_θ n _ := measurePreserving_shift_infinitePiLocal μ n
  θ_zero _ := by ext k; simp
  θ_add t s _ _ ω := by ext k; simp [Nat.add_assoc, Nat.add_comm t s]
  measurable_Φ :=
    measurable_from_prod_countable_right fun n ↦ measurable_iidIterate_uncurry hstep n
  Φ_zero := RandomDynamicalSystem.iidIterate_zero step
  Φ_add _ _ _ _ := RandomDynamicalSystem.iidIterate_add step _ _

private theorem isMarkovRDS_mkIIDStepRDS {Ξ M : Type*} [MeasurableSpace Ξ] [MeasurableSpace M]
    (μ : ProbabilityMeasure Ξ) (step : Ξ → M → M)
    (hstep : Measurable (Function.uncurry step)) :
    IsMarkovRDS (mkIIDStepRDS μ step hstep) := by
  rw [isMarkovRDS_iff]; intro s _ x
  let S : Set ℕ := {k | s ≤ k}
  let Tset : Set ℕ := {k | k < s}
  have hdisj : Disjoint S Tset :=
    Set.disjoint_left.mpr fun k (hkS : s ≤ k) (hkT : k < s) ↦ (not_lt_of_ge hkS) hkT
  have hblock := (iIndepFun_coord_infinitePiLocal μ).indepFun_set S Tset hdisj measurable_pi_apply
  have hm₁ : Measurable (fun (u : S → Ξ) (k : ℕ) ↦ u ⟨k + s, Nat.le_add_left s k⟩) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (⟨k + s, Nat.le_add_left s k⟩ : S)
  have hm₂ : Measurable (fun v : Tset → Ξ ↦
      iidIteratePrefixLocal step s (fun i : Fin s ↦ v ⟨i.1, i.2⟩) x) :=
    (measurable_iidIteratePrefixLocal hstep x s).comp
      (Measurable.of_eval fun i : Fin s ↦ measurable_pi_apply (⟨i.1, i.2⟩ : Tset))
  refine (hblock.comp hm₁ hm₂).congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun ω ↦ ?_)
  exact (iidIterate_eq_prefixLocal step s ω x).symm

private theorem measurable_measure_preimage_uncurry {Ξ M : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace M] {step : Ξ → M → M} (hstep : Measurable (Function.uncurry step))
    (π : Measure M) [SFinite π] {B : Set M} (hB : MeasurableSet B) :
    Measurable (fun q : Ξ ↦ π (step q ⁻¹' B)) := by
  let F : Ξ × M → ℝ≥0∞ := (Function.uncurry step ⁻¹' B).indicator 1
  have heq : (fun q : Ξ ↦ π (step q ⁻¹' B)) = fun q ↦ ∫⁻ x, F (q, x) ∂π := by
    ext q
    exact (lintegral_indicator_one
      (hstep.comp (measurable_const.prodMk measurable_id) hB)).symm
  rw [heq]
  exact (measurable_one.indicator (hstep hB)).lintegral_prod_right'

end InternalIIDStep

/-! ### 1. Symmetric Uniform Noise Law and Random Circle Rotation RDS -/

/-- The uniform Lebesgue probability measure on the symmetric interval `[-1/2, 1/2] ⊆ ℝ`. -/
noncomputable def uniformSymmetricHalf : ProbabilityMeasure ℝ :=
  ⟨volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)), ⟨by simp [Real.volume_Icc]; norm_num⟩⟩

/-- Definitional unfolding of `uniformSymmetricHalf`. -/
theorem uniformSymmetricHalf_def :
    uniformSymmetricHalf =
      ⟨volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)), ⟨by simp [Real.volume_Icc]; norm_num⟩⟩ := by rfl

/-- Coercion of `uniformSymmetricHalf` to `Measure ℝ` is `volume.restrict (Icc (-1/2) (1/2))`. -/
@[simp, grind =]
theorem toMeasure_uniformSymmetricHalf :
    (uniformSymmetricHalf : Measure ℝ) = volume.restrict (Icc (-1 / 2 : ℝ) (1 / 2)) := by rfl

/-- Integrating against `uniformSymmetricHalf` coincides with set integration over `[-1/2, 1/2]`. -/
theorem integral_uniformSymmetricHalf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ u, f u ∂(uniformSymmetricHalf : Measure ℝ) = ∫ u in Icc (-1 / 2 : ℝ) (1 / 2), f u := by rfl

/-- Integrating against `uniformSymmetricHalf` equals the interval integral on `-1/2..1/2`. -/
theorem integral_uniformSymmetricHalf_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ u, f u ∂(uniformSymmetricHalf : Measure ℝ) = ∫ u in (-1 / 2 : ℝ)..(1 / 2), f u := by
  rw [integral_uniformSymmetricHalf, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num)]

/-- Single-step random rotation map on `AddCircle (2 * Real.pi)` with drift `ν` and angle `ω`. -/
noncomputable def circleRotationStep (ν ω : ℝ) (x : AddCircle (2 * Real.pi)) :
    AddCircle (2 * Real.pi) := x + (↑(ν + ω) : AddCircle (2 * Real.pi))

/-- Evaluation of `circleRotationStep`. -/
@[simp, grind =]
theorem circleRotationStep_apply (ν ω : ℝ) (x : AddCircle (2 * Real.pi)) :
    circleRotationStep ν ω x = x + (↑(ν + ω) : AddCircle (2 * Real.pi)) := by rfl

private theorem measurable_uncurry_circleRotationStep (ν : ℝ) :
    Measurable (Function.uncurry (circleRotationStep ν)) :=
  (continuous_snd.add ((AddCircle.continuous_mk' (2 * Real.pi)).comp
    (continuous_const.add continuous_fst))).measurable

/-- Discrete-time Markov RDS of random rotations on `AddCircle (2 * Real.pi)` with drift `ν` and
i.i.d. `uniformSymmetricHalf` increments. -/
noncomputable def circleRotationRDS (ν : ℝ) :
    RandomDynamicalSystem ℕ (ℕ → ℝ) (AddCircle (2 * Real.pi)) :=
  mkIIDStepRDS uniformSymmetricHalf (circleRotationStep ν)
    (measurable_uncurry_circleRotationStep ν)

/-- `circleRotationRDS ν` satisfies `IsMarkovRDS`. -/
instance isMarkovRDS_circleRotationRDS (ν : ℝ) : IsMarkovRDS (circleRotationRDS ν) :=
  isMarkovRDS_mkIIDStepRDS _ _ _

/-- Underlying infinite-product Bernoulli measure `(circleRotationRDS ν).p` on `ℕ → ℝ`. -/
@[simp, grind =]
theorem toMeasure_p_circleRotationRDS (ν : ℝ) :
    ((circleRotationRDS ν).p : Measure (ℕ → ℝ)) =
      Measure.infinitePi fun _ : ℕ ↦ (uniformSymmetricHalf : Measure ℝ) := by rfl

/-- Action of the base shift `(circleRotationRDS ν).θ` on `ω : ℕ → ℝ`. -/
@[simp, grind =]
theorem circleRotationRDS_θ_apply (ν : ℝ) (n : ℕ) (ω : ℕ → ℝ) (k : ℕ) :
    (circleRotationRDS ν).θ n ω k = ω (k + n) := by rfl

/-- Cocycle `(circleRotationRDS ν).Φ` coincides with `iidIterate (circleRotationStep ν)`. -/
theorem circleRotationRDS_Φ_def (ν : ℝ) :
    (circleRotationRDS ν).Φ = RandomDynamicalSystem.iidIterate (circleRotationStep ν) := by rfl

/-- Initial-time identity `(circleRotationRDS ν).Φ 0 ω x = x`. -/
@[grind =]
theorem circleRotationRDS_Φ_zero (ν : ℝ) (ω : ℕ → ℝ) (x : AddCircle (2 * Real.pi)) :
    (circleRotationRDS ν).Φ 0 ω x = x := by simp

/-- Forward step recurrence `(circleRotationRDS ν).Φ (n + 1) ω x = Φ n ω x + ↑(ν + ω n)`. -/
@[simp, grind =]
theorem circleRotationRDS_Φ_succ (ν : ℝ) (n : ℕ) (ω : ℕ → ℝ) (x : AddCircle (2 * Real.pi)) :
    (circleRotationRDS ν).Φ (n + 1) ω x =
      (circleRotationRDS ν).Φ n ω x + (↑(ν + ω n) : AddCircle (2 * Real.pi)) := by
  simp [circleRotationRDS_Φ_def]

/-- Time-`1` state evolution `(circleRotationRDS ν).Φ 1 ω x = x + ↑(ν + ω 0)`. -/
@[grind =]
theorem circleRotationRDS_Φ_one (ν : ℝ) (ω : ℕ → ℝ) (x : AddCircle (2 * Real.pi)) :
    (circleRotationRDS ν).Φ 1 ω x = x + (↑(ν + ω 0) : AddCircle (2 * Real.pi)) := by simp

/-- Closed-form sum representation of `(circleRotationRDS ν).Φ n ω x`. -/
theorem circleRotationRDS_Φ_eq_sum (ν : ℝ) (n : ℕ) (ω : ℕ → ℝ) (x : AddCircle (2 * Real.pi)) :
    (circleRotationRDS ν).Φ n ω x =
      x + ∑ k ∈ Finset.range n, (↑(ν + ω k) : AddCircle (2 * Real.pi)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [circleRotationRDS_Φ_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Rotation equivariance of `(circleRotationRDS ν).Φ n ω` on `AddCircle (2 * Real.pi)`. -/
theorem circleRotationRDS_Φ_add_state (ν : ℝ) (n : ℕ) (ω : ℕ → ℝ)
    (x y : AddCircle (2 * Real.pi)) :
    (circleRotationRDS ν).Φ n ω (x + y) = (circleRotationRDS ν).Φ n ω x + y := by
  rw [circleRotationRDS_Φ_eq_sum, circleRotationRDS_Φ_eq_sum, add_right_comm]

/-- Shifted cocycle recurrence `(circleRotationRDS ν).Φ (n + 1) ω x =
Φ n ((circleRotationRDS ν).θ 1 ω) x + ↑(ν + ω 0)`. -/
theorem circleRotationRDS_Φ_succ_shift (ν : ℝ) (n : ℕ) (ω : ℕ → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    (circleRotationRDS ν).Φ (n + 1) ω x =
      (circleRotationRDS ν).Φ n ((circleRotationRDS ν).θ 1 ω) x +
        (↑(ν + ω 0) : AddCircle (2 * Real.pi)) := by
  rw [(circleRotationRDS ν).Φ_add (Nat.zero_le n) (Nat.zero_le 1) ω x,
    circleRotationRDS_Φ_one, circleRotationRDS_Φ_add_state]

/-- Continuity of `x ↦ (circleRotationRDS ν).Φ n ω x` for every `n` and `ω`. -/
@[fun_prop]
theorem continuous_Φ_circleRotationRDS (ν : ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    Continuous ((circleRotationRDS ν).Φ n ω) := by
  rw [funext (circleRotationRDS_Φ_eq_sum ν n ω)]; exact continuous_id.add continuous_const

/-- Weak (Feller) continuity of `(circleRotationRDS ν).transferOp n` for all `n : ℕ`. -/
theorem continuous_transferOp_circleRotationRDS (ν : ℝ) (n : ℕ) :
    Continuous ((circleRotationRDS ν).transferOp n) :=
  (circleRotationRDS ν).continuous_transferOp_of_ae_continuous n
    (ae_of_all _ (continuous_Φ_circleRotationRDS ν n))

private theorem map_eval_zero_circleRotationRDS (ν : ℝ) :
    ((circleRotationRDS ν).p : Measure (ℕ → ℝ)).map (fun ω ↦ ω 0) =
      (uniformSymmetricHalf : Measure ℝ) := by
  rw [toMeasure_p_circleRotationRDS]; exact Measure.infinitePi_map_eval _ 0

private theorem measure_cylinder_zero_Icc_half (ν : ℝ) :
    ((circleRotationRDS ν).p : Measure (ℕ → ℝ)) {ω : ℕ → ℝ | ω 0 ∈ Icc (0 : ℝ) (1 / 2)} =
      ENNReal.ofReal (1 / 2) := by
  have hm0 : Measurable (fun ω : ℕ → ℝ ↦ ω 0) := measurable_pi_apply 0
  have hpre : {ω : ℕ → ℝ | ω 0 ∈ Icc (0 : ℝ) (1 / 2)} =
      (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Icc (0 : ℝ) (1 / 2) := rfl
  rw [hpre, ← Measure.map_apply hm0 measurableSet_Icc, map_eval_zero_circleRotationRDS ν,
    toMeasure_uniformSymmetricHalf, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc (by norm_num) le_rfl), Real.volume_Icc, sub_zero]

/-- For every `n : ℕ`, `id` and `(circleRotationRDS ν).θ n` are not independent under `p`. -/
theorem not_indepFun_id_θ_circleRotationRDS (ν : ℝ) (n : ℕ) :
    ¬ IndepFun id ((circleRotationRDS ν).θ n) ((circleRotationRDS ν).p : Measure (ℕ → ℝ)) := by
  intro hind
  have hA : MeasurableSet {ω : ℕ → ℝ | ω 0 ∈ Icc (0 : ℝ) (1 / 2)} :=
    measurableSet_Icc.preimage (measurable_pi_apply 0)
  have h01 := measure_eq_zero_or_one_of_indepFun_id (circleRotationRDS ν).p
    ((circleRotationRDS ν).measurePreserving_θ (Nat.zero_le n)) hind hA
  rw [measure_cylinder_zero_Icc_half ν] at h01
  rcases h01 with h0 | h1
  · exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne' h0
  · rw [← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)).ne h1

/-- At positive step `n = 1`, `id` and `(circleRotationRDS ν).θ 1` fail to be independent. -/
theorem not_indepFun_id_θ_one_circleRotationRDS (ν : ℝ) :
    ¬ IndepFun id ((circleRotationRDS ν).θ 1) ((circleRotationRDS ν).p : Measure (ℕ → ℝ)) :=
  not_indepFun_id_θ_circleRotationRDS ν 1

/-- Literal recurrence combining the shifted noise `fun k ↦ ω (k + 1)` with `ω n`. -/
noncomputable def circleRotationPaperRecurrence (ν : ℝ) :
    ℕ → (ℕ → ℝ) → AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi)
  | 0, _, x => x
  | n + 1, ω, x =>
      circleRotationPaperRecurrence ν n (fun k ↦ ω (k + 1)) x +
        (↑(ν + ω n) : AddCircle (2 * Real.pi))

/-- Base step of `circleRotationPaperRecurrence` at `n = 0`. -/
@[simp, grind =]
theorem circleRotationPaperRecurrence_zero (ν : ℝ) (ω : ℕ → ℝ) (x : AddCircle (2 * Real.pi)) :
    circleRotationPaperRecurrence ν 0 ω x = x := by rfl

/-- Recursive step of `circleRotationPaperRecurrence` at `n + 1`. -/
@[simp, grind =]
theorem circleRotationPaperRecurrence_succ (ν : ℝ) (n : ℕ) (ω : ℕ → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    circleRotationPaperRecurrence ν (n + 1) ω x =
      circleRotationPaperRecurrence ν n (fun k ↦ ω (k + 1)) x +
        (↑(ν + ω n) : AddCircle (2 * Real.pi)) := by rfl

/-- Because shifting `ω` upward by `1` while decrementing `n` preserves the index sum,
`circleRotationPaperRecurrence ν (n + 1) ω x` collapses to `x + (n + 1) • ↑(ν + ω n)`, discarding
`ω 0, ..., ω (n - 1)`. -/
theorem circleRotationPaperRecurrence_succ_eq (ν : ℝ) (n : ℕ) (ω : ℕ → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    circleRotationPaperRecurrence ν (n + 1) ω x =
      x + (n + 1) • (↑(ν + ω n) : AddCircle (2 * Real.pi)) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [circleRotationPaperRecurrence_succ, ih (fun k ↦ ω (k + 1)), add_assoc, ← succ_nsmul]

/-- For every drift `ν : ℝ`, there exist a bounded noise sequence `ω : ℕ → ℝ` with values in
`[-1/2, 1/2]` and an initial point `x : AddCircle (2 * Real.pi)` for which
`circleRotationPaperRecurrence ν` violates the two-step RDS cocycle identity. -/
theorem exists_not_cocycle_circleRotationPaperRecurrence (ν : ℝ) :
    ∃ (ω : ℕ → ℝ) (x : AddCircle (2 * Real.pi)),
      (∀ k, ω k ∈ Icc (-1 / 2 : ℝ) (1 / 2)) ∧
      circleRotationPaperRecurrence ν 2 ω x ≠
        circleRotationPaperRecurrence ν 1 (fun k ↦ ω (k + 1))
          (circleRotationPaperRecurrence ν 1 ω x) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let ω : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1 / 2
  refine ⟨ω, 0, fun k ↦ ?_, ?_⟩
  · dsimp only [ω]; split_ifs <;> constructor <;> norm_num
  · rw [circleRotationPaperRecurrence_succ_eq ν 1 ω 0,
      circleRotationPaperRecurrence_succ_eq ν 0 (fun k ↦ ω (k + 1)),
      circleRotationPaperRecurrence_succ_eq ν 0 ω 0]
    simp only [ω, zero_add, one_nsmul, Nat.one_ne_zero, ↓reduceIte, add_zero]
    rw [show (1 + 1 : ℕ) = 2 by rfl, two_nsmul]
    intro heq
    have hsub :
        ((ν + 1 / 2 : ℝ) : AddCircle (2 * Real.pi)) - (ν : AddCircle (2 * Real.pi)) = 0 :=
      sub_eq_zero.mpr (add_right_cancel heq)
    rw [← AddCircle.coe_sub, add_sub_cancel_left] at hsub
    have hmem : (1 / 2 : ℝ) ∈ Ico 0 (2 * Real.pi) := ⟨by norm_num, by linarith [Real.two_le_pi]⟩
    have hhalf_zero : (1 / 2 : ℝ) = 0 := (AddCircle.coe_eq_zero_iff_of_mem_Ico hmem).mp hsub
    norm_num at hhalf_zero

/-! ### 2. Analytical SKO and DKO Eigenfunctions, Eigenvalues, and Spectral Completeness -/

/-- The `k`-th Fourier exponential observable $x \mapsto e^{\mathrm{i} k x}$ on `AddCircle (2π)`. -/
noncomputable def circleFourierObs (k : ℤ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  @fourier (2 * Real.pi) k x

/-- Function-level unfolding of `circleFourierObs`. -/
theorem circleFourierObs_def (k : ℤ) : circleFourierObs k = ⇑(@fourier (2 * Real.pi) k) := by rfl

/-- Pointwise unfolding of `circleFourierObs`. -/
@[simp, grind =]
theorem circleFourierObs_apply (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    circleFourierObs k x = @fourier (2 * Real.pi) k x := by rfl

/-- Continuity of `circleFourierObs k` on `AddCircle (2 * Real.pi)`. -/
@[fun_prop]
theorem continuous_circleFourierObs (k : ℤ) : Continuous (circleFourierObs k) :=
  (@fourier (2 * Real.pi) k).continuous

/-- Unit pointwise modulus `‖circleFourierObs k x‖ = 1` everywhere on `AddCircle (2 * Real.pi)`. -/
theorem norm_circleFourierObs (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    ‖circleFourierObs k x‖ = 1 := by rw [circleFourierObs_apply, fourier_apply, Circle.norm_coe]

/-- Every Fourier observable `circleFourierObs k` is bounded and Borel measurable. -/
theorem isBoundedMeasurable_circleFourierObs (k : ℤ) :
    IsBoundedMeasurable (circleFourierObs k) := by
  rw [isBoundedMeasurable_iff]
  exact ⟨(continuous_circleFourierObs k).measurable, ⟨1, fun x ↦ (norm_circleFourierObs k x).le⟩⟩

/-- Evaluating `circleFourierObs k` at `0 : AddCircle (2 * Real.pi)` yields `1`. -/
theorem circleFourierObs_eval_zero (k : ℤ) :
    circleFourierObs k (0 : AddCircle (2 * Real.pi)) = 1 := fourier_eval_zero k

/-- At frequency `k = 0`, `circleFourierObs 0` is the constant function `1`. -/
@[simp]
theorem circleFourierObs_zero_mode :
    circleFourierObs 0 = fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℂ) := by ext x; exact fourier_zero

/-- Every Fourier mode `circleFourierObs k` is a nonzero function on `AddCircle (2 * Real.pi)`. -/
theorem circleFourierObs_ne_zero (k : ℤ) : circleFourierObs k ≠ 0 := fun h0 ↦
  one_ne_zero (by simpa only [circleFourierObs_eval_zero, Pi.zero_apply] using congrFun h0 0)

/-- Character law `circleFourierObs k (x + y) = circleFourierObs k x * circleFourierObs k y`. -/
theorem circleFourierObs_add_state (k : ℤ) (x y : AddCircle (2 * Real.pi)) :
    circleFourierObs k (x + y) = circleFourierObs k x * circleFourierObs k y := by
  simp only [circleFourierObs_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul]

/-- On `x : ℝ` modulo `2π`, `circleFourierObs k ↑x = Complex.exp (Complex.I * k * x)`. -/
theorem circleFourierObs_coe (k : ℤ) (x : ℝ) :
    circleFourierObs k (x : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * k * x) := by
  rw [circleFourierObs_apply, fourier_coe_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1; push_cast; field_simp [hpi]

/-- Analytical SKO and DKO eigenvalue $\lambda_k$ of `circleRotationRDS (1 / 2)` at step `1`, equal
to `1` for `k = 0` and `(Complex.I - Complex.I * Complex.exp (Complex.I * k)) / k` for `k ≠ 0`. -/
noncomputable def circleRotationEigenvalue (k : ℤ) : ℂ :=
  if k = 0 then 1 else (Complex.I - Complex.I * Complex.exp (Complex.I * k)) / k

/-- Definitional unfolding of `circleRotationEigenvalue`. -/
theorem circleRotationEigenvalue_def (k : ℤ) :
    circleRotationEigenvalue k =
      if k = 0 then 1 else (Complex.I - Complex.I * Complex.exp (Complex.I * k)) / k := by rfl

/-- At `k = 0`, `circleRotationEigenvalue 0 = 1`. -/
@[simp, grind =]
theorem circleRotationEigenvalue_zero : circleRotationEigenvalue 0 = 1 := by
  simp [circleRotationEigenvalue]

/-- For `k ≠ 0`, `circleRotationEigenvalue k = (I - I * exp (I * k)) / k`. -/
@[simp]
theorem circleRotationEigenvalue_of_ne_zero {k : ℤ} (hk : k ≠ 0) :
    circleRotationEigenvalue k = (Complex.I - Complex.I * Complex.exp (Complex.I * k)) / k := by
  simp [circleRotationEigenvalue, hk]

/-- Alternate exponential-difference form `(Complex.exp (Complex.I * k) - 1) / (Complex.I * k)` of
`circleRotationEigenvalue k` for `k ≠ 0`. -/
theorem circleRotationEigenvalue_eq_exp_sub_div {k : ℤ} (hk : k ≠ 0) :
    circleRotationEigenvalue k = (Complex.exp (Complex.I * k) - 1) / (Complex.I * k) := by
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [circleRotationEigenvalue_of_ne_zero hk,
    div_eq_div_iff hkC (mul_ne_zero Complex.I_ne_zero hkC)]
  calc
    (Complex.I - Complex.I * Complex.exp (Complex.I * k)) * (Complex.I * k)
      = (Complex.I ^ 2 - Complex.I ^ 2 * Complex.exp (Complex.I * k)) * k := by ring
    _ = (Complex.exp (Complex.I * k) - 1) * k := by rw [Complex.I_sq]; ring

private theorem circleRotationEigenvalue_num_eq (k : ℤ) :
    Complex.I - Complex.I * Complex.exp (Complex.I * k) =
      (Real.sin k : ℂ) + ((1 - Real.cos k : ℝ) : ℂ) * Complex.I := by
  have hexp : Complex.exp (Complex.I * k) = (Real.cos k : ℂ) + (Real.sin k : ℂ) * Complex.I := by
    rw [mul_comm, ← Complex.ofReal_intCast, Complex.exp_ofReal_mul_I]
  rw [hexp, Complex.ofReal_sub, Complex.ofReal_one]
  calc
    Complex.I - Complex.I * (↑(Real.cos ↑k) + ↑(Real.sin ↑k) * Complex.I)
      = -Complex.I ^ 2 * ↑(Real.sin ↑k) + (1 - ↑(Real.cos ↑k)) * Complex.I := by ring
    _ = ↑(Real.sin ↑k) + (1 - ↑(Real.cos ↑k)) * Complex.I := by rw [Complex.I_sq]; ring

/-- Cartesian trigonometric decomposition of `circleRotationEigenvalue k` for `k ≠ 0`. -/
theorem circleRotationEigenvalue_eq_sin_cos {k : ℤ} (hk : k ≠ 0) :
    circleRotationEigenvalue k =
      ((Real.sin k / k : ℝ) : ℂ) + ((1 - Real.cos k) / k : ℝ) * Complex.I := by
  rw [circleRotationEigenvalue_of_ne_zero hk, circleRotationEigenvalue_num_eq,
    ← Complex.ofReal_intCast, add_div, mul_div_right_comm, ← Complex.ofReal_div,
    ← Complex.ofReal_div]

/-- Real part of `circleRotationEigenvalue k` for `k ≠ 0`. -/
theorem re_circleRotationEigenvalue {k : ℤ} (hk : k ≠ 0) :
    (circleRotationEigenvalue k).re = Real.sin k / k := by
  rw [circleRotationEigenvalue_eq_sin_cos hk]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]
  ring

/-- Imaginary part of `circleRotationEigenvalue k` for `k ≠ 0`. -/
theorem im_circleRotationEigenvalue {k : ℤ} (hk : k ≠ 0) :
    (circleRotationEigenvalue k).im = (1 - Real.cos k) / k := by
  rw [circleRotationEigenvalue_eq_sin_cos hk]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_one, mul_zero, add_zero, zero_add]

/-- Squared modulus formula `‖circleRotationEigenvalue k‖ ^ 2 = 2 * (1 - Real.cos k) / k ^ 2` for
`k ≠ 0`. -/
theorem norm_sq_circleRotationEigenvalue {k : ℤ} (hk : k ≠ 0) :
    ‖circleRotationEigenvalue k‖ ^ 2 = 2 * (1 - Real.cos k) / (k : ℝ) ^ 2 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, re_circleRotationEigenvalue hk,
    im_circleRotationEigenvalue hk]
  have htrig : Real.sin k ^ 2 + Real.cos k ^ 2 = 1 := Real.sin_sq_add_cos_sq k
  field_simp [hkR]; nlinarith [htrig]

/-- Every eigenvalue `circleRotationEigenvalue k` is nonzero, using irrationality of `π`. -/
theorem circleRotationEigenvalue_ne_zero (k : ℤ) : circleRotationEigenvalue k ≠ 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [circleRotationEigenvalue_eq_exp_sub_div hk]
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    refine div_ne_zero (sub_ne_zero.mpr fun hexp ↦ ?_) (mul_ne_zero Complex.I_ne_zero hkC)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
    have hk_eq : (k : ℂ) = (2 * n : ℤ) * (Real.pi : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero; push_cast; linear_combination hn
    have hk_real : (k : ℝ) = ((2 * n : ℤ) : ℝ) * Real.pi := by exact_mod_cast hk_eq
    by_cases hn0 : n = 0
    · simp [hn0, hk] at hk_real
    · have h2n : ((2 * n : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mul_ne_zero two_ne_zero hn0)
      let q : ℚ := (k : ℚ) / (2 * n : ℤ)
      have hpi_rat : Real.pi = (q : ℝ) := by
        rw [(eq_div_iff h2n).mpr (by linarith : Real.pi * ((2 * n : ℤ) : ℝ) = (k : ℝ))]
        simp [q]
      exact irrational_pi.ne_rat q hpi_rat

/-- Strict spectral contraction `‖circleRotationEigenvalue k‖ < 1` for every nonzero frequency
`k ≠ 0`. -/
theorem norm_circleRotationEigenvalue_lt_one {k : ℤ} (hk : k ≠ 0) :
    ‖circleRotationEigenvalue k‖ < 1 := by
  have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hcos : 1 - (k : ℝ) ^ 2 / 2 < Real.cos k := Real.one_sub_sq_div_two_lt_cos hkR
  have hsq_lt : ‖circleRotationEigenvalue k‖ ^ 2 < 1 ^ 2 := by
    rw [norm_sq_circleRotationEigenvalue hk, one_pow, div_lt_one (sq_pos_of_ne_zero hkR)]
    linarith
  exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp hsq_lt

/-- Uniform spectral bound `‖circleRotationEigenvalue k‖ ≤ 1` for all `k : ℤ`. -/
theorem norm_circleRotationEigenvalue_le_one (k : ℤ) :
    ‖circleRotationEigenvalue k‖ ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  · exact (norm_circleRotationEigenvalue_lt_one hk).le

/-- Injectivity of `k ↦ circleRotationEigenvalue k` across all integer Fourier frequencies `k : ℤ`,
so every eigenspace of `circleRotationRDS (1 / 2)` has multiplicity one. -/
theorem circleRotationEigenvalue_injective : Function.Injective circleRotationEigenvalue := by
  intro j k hjk
  by_cases hj : j = 0
  · subst hj
    by_contra hk
    have hlt := norm_circleRotationEigenvalue_lt_one (Ne.symm hk)
    rw [← hjk, circleRotationEigenvalue_zero, norm_one] at hlt
    exact lt_irrefl 1 hlt
  · by_cases hk : k = 0
    · subst hk
      have hlt := norm_circleRotationEigenvalue_lt_one hj
      rw [hjk, circleRotationEigenvalue_zero, norm_one] at hlt
      exact (lt_irrefl 1 hlt).elim
    · have hrel : ∀ {m : ℤ}, m ≠ 0 →
          (m : ℝ) * ‖circleRotationEigenvalue m‖ ^ 2 = 2 * (circleRotationEigenvalue m).im := by
        intro m hm
        have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
        rw [norm_sq_circleRotationEigenvalue hm, im_circleRotationEigenvalue hm]
        field_simp [hmR]
      have hnorm_pos : ‖circleRotationEigenvalue k‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (circleRotationEigenvalue_ne_zero k))
      have hmul : (j : ℝ) * ‖circleRotationEigenvalue k‖ ^ 2 =
          (k : ℝ) * ‖circleRotationEigenvalue k‖ ^ 2 := by
        rw [← hjk, hrel hj, hjk, ← hrel hk]
      exact Int.cast_inj.mp (mul_right_cancel₀ hnorm_pos hmul)

/-- Integral representation of `(circleRotationRDS ν).sko 1 f x` against `uniformSymmetricHalf` for
any measurable observable `f : AddCircle (2 * Real.pi) → ℂ`. -/
theorem sko_one_circleRotationRDS_apply (ν : ℝ) {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : Measurable f) (x : AddCircle (2 * Real.pi)) :
    (circleRotationRDS ν).sko 1 f x =
      ∫ u, f (x + (↑(ν + u) : AddCircle (2 * Real.pi))) ∂(uniformSymmetricHalf : Measure ℝ) := by
  have hm0 : Measurable (fun ω : ℕ → ℝ ↦ ω 0) := measurable_pi_apply 0
  have hg : Measurable (fun u : ℝ ↦ f (x + (↑(ν + u) : AddCircle (2 * Real.pi)))) :=
    hf.comp (continuous_const.add
      ((AddCircle.continuous_mk' (2 * Real.pi)).comp
        (continuous_const.add continuous_id))).measurable
  rw [RandomDynamicalSystem.sko_apply, ← map_eval_zero_circleRotationRDS ν,
    integral_map hm0.aemeasurable hg.aestronglyMeasurable]
  simp only [circleRotationRDS_Φ_one]

private theorem intervalIntegral_cexp_symmetric_half (k : ℤ) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (Complex.I * k * u) =
      Complex.exp (-Complex.I * k / 2) * circleRotationEigenvalue k := by
  by_cases hk : k = 0
  · simp [hk]; norm_num
  · let c : ℂ := Complex.I * k
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ u ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * t) / c) (Complex.exp (c * u)) u := by
      intro u _
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c u := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
      simpa only [mul_div_cancel_right₀ _ hc] using hlin.cexp.div_const c
    have hint : IntervalIntegrable (fun u : ℝ ↦ Complex.exp (c * u)) volume (-1 / 2) (1 / 2) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable (-1 / 2) (1 / 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    change (∫ u in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (c * u)) = _
    rw [hftc, circleRotationEigenvalue_eq_exp_sub_div hk]
    change Complex.exp (c * (1 / 2 : ℝ)) / c - Complex.exp (c * (-1 / 2 : ℝ)) / c =
      Complex.exp (-Complex.I * k / 2) * ((Complex.exp c - 1) / c)
    rw [← mul_div_assoc, mul_sub, mul_one, ← Complex.exp_add]
    push_cast
    have heq₁ : c * (1 / 2 : ℂ) = -Complex.I * k / 2 + c := by dsimp [c]; ring
    have heq₂ : c * (-1 / 2 : ℂ) = -Complex.I * k / 2 := by dsimp [c]; ring
    rw [heq₁, heq₂, sub_div]

/-- Action of `(circleRotationRDS ν).sko 1` on `circleFourierObs k` for an arbitrary drift angle
`ν : ℝ`. -/
theorem sko_one_circleFourierObs_general (ν : ℝ) (k : ℤ) :
    (circleRotationRDS ν).sko 1 (circleFourierObs k) =
      (Complex.exp (Complex.I * k * (ν - 1 / 2)) * circleRotationEigenvalue k) •
        circleFourierObs k := by
  ext x
  rw [sko_one_circleRotationRDS_apply ν (continuous_circleFourierObs k).measurable x]
  have hsplit : (fun u : ℝ ↦ circleFourierObs k (x + (↑(ν + u) : AddCircle (2 * Real.pi)))) =
      fun u : ℝ ↦ (Complex.exp (Complex.I * k * ν) * Complex.exp (Complex.I * k * u)) *
        circleFourierObs k x := by
    ext u
    rw [circleFourierObs_add_state, circleFourierObs_coe, mul_comm (circleFourierObs k x)]
    congr 1; push_cast; rw [← Complex.exp_add]; congr 1; ring
  rw [hsplit, integral_mul_const, integral_const_mul,
    integral_uniformSymmetricHalf_eq_intervalIntegral, intervalIntegral_cexp_symmetric_half k]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2; congr 1; ring

/-- Analytical SKO eigenfunction identity at drift `ν = 1 / 2`:
`(circleRotationRDS (1 / 2)).sko 1 (circleFourierObs k) =
circleRotationEigenvalue k • circleFourierObs k`. -/
theorem sko_one_circleFourierObs (k : ℤ) :
    (circleRotationRDS (1 / 2)).sko 1 (circleFourierObs k) =
      circleRotationEigenvalue k • circleFourierObs k := by
  simpa using sko_one_circleFourierObs_general (1 / 2) k

/-- Analytical DKO eigenfunction identity on linear Fourier observables at drift `ν = 1 / 2`. -/
theorem dkoRaw_one_linearObservable_circleFourierObs (k : ℤ) :
    (circleRotationRDS (1 / 2)).dkoRaw 1 (linearObservable (circleFourierObs k)) =
      circleRotationEigenvalue k • linearObservable (circleFourierObs k) := by
  rw [dkoRaw_linearObservable_eq (circleRotationRDS (1 / 2)) 1
    (isBoundedMeasurable_circleFourierObs k), sko_one_circleFourierObs k, linearObservable_smul]

/-- Every Fourier mode `circleFourierObs k` is a bounded measurable SKO eigenfunction of
`circleRotationRDS (1 / 2)` at step `1` with eigenvalue `circleRotationEigenvalue k`. -/
theorem isSKOEigenfunction_circleFourierObs (k : ℤ) :
    IsSKOEigenfunction (circleRotationRDS (1 / 2)) 1 (circleFourierObs k)
      (circleRotationEigenvalue k) := by
  rw [isSKOEigenfunction_iff]
  exact ⟨isBoundedMeasurable_circleFourierObs k, circleFourierObs_ne_zero k,
    sko_one_circleFourierObs k⟩

/-- Every lifted Fourier observable `linearObservable (circleFourierObs k)` is a DKO eigenfunction
of `circleRotationRDS (1 / 2)` at step `1` with eigenvalue `circleRotationEigenvalue k`. -/
theorem isDKOEigenfunction_circleFourierObs (k : ℤ) :
    IsDKOEigenfunction (circleRotationRDS (1 / 2)) 1
      (linearObservable (circleFourierObs k)) (circleRotationEigenvalue k) :=
  (isSKOEigenfunction_circleFourierObs k).isDKOEigenfunction_linearObservable

/-- Smoothing / a.e.-invariance of `(circleRotationRDS ν).sko 1`: if two measurable observables
agree almost everywhere with respect to normalized Haar measure on `AddCircle (2 * Real.pi)`, then
their one-step SKO images agree **pointwise everywhere** on `AddCircle (2 * Real.pi)`. -/
theorem sko_one_circleRotationRDS_congr_ae (ν : ℝ) {f₁ f₂ : AddCircle (2 * Real.pi) → ℂ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hae : f₁ =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩] f₂) :
    (circleRotationRDS ν).sko 1 f₁ = (circleRotationRDS ν).sko 1 f₂ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  ext x
  rw [sko_one_circleRotationRDS_apply ν hf₁ x, sko_one_circleRotationRDS_apply ν hf₂ x]
  refine integral_congr_ae ?_
  let N : Set (AddCircle (2 * Real.pi)) := {y | f₁ y ≠ f₂ y}
  have hN_meas : MeasurableSet N := (measurableSet_eq_fun hf₁ hf₂).compl
  have hN_haar : (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) N = 0 := hae
  have hN_vol : (volume : Measure (AddCircle (2 * Real.pi))) N = 0 := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, hN_haar, smul_zero]
  let M : Set (AddCircle (2 * Real.pi)) := (x + ·) ⁻¹' N
  have hM_meas : MeasurableSet M := hN_meas.preimage (measurable_const_add x)
  have hM_vol : (volume : Measure (AddCircle (2 * Real.pi))) M = 0 := by
    rw [measure_preimage_add _ x N, hN_vol]
  have hproj : volume (((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' M ∩
      Ioc (ν - 1) (ν - 1 + 2 * Real.pi)) = 0 := by
    rw [← AddCircle.add_projection_respects_measure (2 * Real.pi) (ν - 1) hM_meas, hM_vol]
  have hshift : volume ((ν + ·) ⁻¹' (((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' M ∩
      Ioc (ν - 1) (ν - 1 + 2 * Real.pi))) = 0 := by
    rw [measure_preimage_add volume ν, hproj]
  rw [EventuallyEq, toMeasure_uniformSymmetricHalf, ae_restrict_iff' measurableSet_Icc, ae_iff]
  refine measure_mono_null (fun u hu ↦ ?_) hshift
  push Not at hu
  rcases hu with ⟨hu_mem, hu_ne⟩
  exact ⟨hu_ne, by linarith [hu_mem.1], by linarith [hu_mem.2, Real.two_le_pi]⟩

/-- Diagonalization of `(circleRotationRDS (1 / 2)).sko 1` in the Fourier basis: taking the `m`-th
Fourier coefficient multiplies by `circleRotationEigenvalue m`. -/
theorem fourierCoeff_sko_one_circleRotationRDS {f : AddCircle (2 * Real.pi) → ℂ}
    (hf : IsBoundedMeasurable f) (m : ℤ) :
    fourierCoeff (hT := ⟨Real.two_pi_pos⟩) ((circleRotationRDS (1 / 2)).sko 1 f) m =
      circleRotationEigenvalue m * fourierCoeff (hT := ⟨Real.two_pi_pos⟩) f m := by
  have hTFact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let haar : Measure (AddCircle (2 * Real.pi)) := @AddCircle.haarAddCircle (2 * Real.pi) hTFact
  change (∫ x, @fourier (2 * Real.pi) (-m) x • (circleRotationRDS (1 / 2)).sko 1 f x ∂haar) =
    circleRotationEigenvalue m * (∫ y, @fourier (2 * Real.pi) (-m) y • f y ∂haar)
  simp only [smul_eq_mul]
  have hstep (x : AddCircle (2 * Real.pi)) :
      @fourier (2 * Real.pi) (-m) x * (circleRotationRDS (1 / 2)).sko 1 f x =
        ∫ u, @fourier (2 * Real.pi) (-m) x *
          f (x + (↑((1 / 2 : ℝ) + u) : AddCircle (2 * Real.pi)))
          ∂(uniformSymmetricHalf : Measure ℝ) := by
    rw [sko_one_circleRotationRDS_apply (1 / 2) hf.measurable x, ← integral_const_mul]
  simp_rw [hstep]
  let F : ℝ × AddCircle (2 * Real.pi) → ℂ :=
    fun q ↦ @fourier (2 * Real.pi) (-m) q.2 *
      f (q.2 + (↑((1 / 2 : ℝ) + q.1) : AddCircle (2 * Real.pi)))
  have hF_bm : IsBoundedMeasurable F :=
    ((isBoundedMeasurable_circleFourierObs (-m)).comp_measurable measurable_snd).mul
      (hf.comp_measurable (continuous_snd.add ((AddCircle.continuous_mk' (2 * Real.pi)).comp
        (continuous_const.add continuous_fst))).measurable)
  change (∫ x, ∫ u, F (u, x) ∂(uniformSymmetricHalf : Measure ℝ) ∂haar) = _
  rw [← integral_prod_symm F (hF_bm.integrable _), integral_prod F (hF_bm.integrable _)]
  have hinner (u : ℝ) :
      (∫ x, F (u, x) ∂haar) =
        circleFourierObs m (↑((1 / 2 : ℝ) + u) : AddCircle (2 * Real.pi)) *
          ∫ y, @fourier (2 * Real.pi) (-m) y * f y ∂haar := by
    let a : AddCircle (2 * Real.pi) := ↑((1 / 2 : ℝ) + u)
    have hchar (x : AddCircle (2 * Real.pi)) :
        @fourier (2 * Real.pi) (-m) x * f (x + a) =
          circleFourierObs m a * (@fourier (2 * Real.pi) (-m) (x + a) * f (x + a)) := by
      have hneg : circleFourierObs (-m) (-a) = circleFourierObs m a := by
        simp only [circleFourierObs_apply, fourier_apply, smul_neg, neg_smul, neg_neg]
      have hx_char : @fourier (2 * Real.pi) (-m) x =
          circleFourierObs m a * @fourier (2 * Real.pi) (-m) (x + a) := by
        calc
          @fourier (2 * Real.pi) (-m) x
            = circleFourierObs (-m) ((x + a) + (-a)) := by
              rw [circleFourierObs_apply]; congr 1; abel
          _ = circleFourierObs (-m) (x + a) * circleFourierObs (-m) (-a) :=
              circleFourierObs_add_state (-m) (x + a) (-a)
          _ = circleFourierObs m a * @fourier (2 * Real.pi) (-m) (x + a) := by
              rw [hneg, circleFourierObs_apply, mul_comm]
      rw [hx_char, mul_assoc]
    change (∫ x, @fourier (2 * Real.pi) (-m) x * f (x + a) ∂haar) = _
    simp_rw [hchar]
    rw [integral_const_mul,
      integral_add_right_eq_self (μ := haar) (fun y ↦ @fourier (2 * Real.pi) (-m) y * f y) a]
  rw [integral_congr_ae (ae_of_all _ hinner), integral_mul_const]
  have hu_eval :
      (∫ u, circleFourierObs m (↑((1 / 2 : ℝ) + u) : AddCircle (2 * Real.pi))
        ∂(uniformSymmetricHalf : Measure ℝ)) = circleRotationEigenvalue m := by
    have hsko0 := congrFun (sko_one_circleFourierObs m) 0
    rw [sko_one_circleRotationRDS_apply (1 / 2) (continuous_circleFourierObs m).measurable 0,
      Pi.smul_apply, circleFourierObs_eval_zero, smul_eq_mul, mul_one] at hsko0
    refine (integral_congr_ae (ae_of_all _ fun u ↦ ?_)).trans hsko0
    rw [zero_add]
  rw [hu_eval]

/-- **Spectral completeness of SKO eigenfunctions on the circle**: if a bounded measurable
observable `ĝ : AddCircle (2 * Real.pi) → ℂ` is not `haarAddCircle`-a.e. zero and satisfies
`(circleRotationRDS (1 / 2)).sko 1 ĝ = lam • ĝ`, then there exists a unique integer frequency
`k : ℤ` such that `lam = circleRotationEigenvalue k`, and `ĝ` equals
`fourierCoeff ĝ k • circleFourierObs k` (with `fourierCoeff ĝ k ≠ 0`) **pointwise everywhere** on
`AddCircle (2 * Real.pi)`. -/
theorem existsUnique_circleFourierObs_of_sko_eq_smul
    {ĝ : AddCircle (2 * Real.pi) → ℂ} {lam : ℂ}
    (hĝ : IsBoundedMeasurable ĝ)
    (hne : ¬ (ĝ =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩] 0))
    (heig : (circleRotationRDS (1 / 2)).sko 1 ĝ = lam • ĝ) :
    ∃! k : ℤ, ∃ c : ℂ, c ≠ 0 ∧ lam = circleRotationEigenvalue k ∧
      ĝ = c • circleFourierObs k := by
  have hTFact : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let haar : Measure (AddCircle (2 * Real.pi)) := @AddCircle.haarAddCircle (2 * Real.pi) hTFact
  have hL2 : MemLp ĝ 2 haar := (hĝ.memLp_top haar).mono_exponent le_top
  let gLp : Lp ℂ 2 haar := hL2.toLp ĝ
  have hgLp_ae : (gLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[haar] ĝ := hL2.coeFn_toLp
  have hgLp_ne : gLp ≠ 0 := fun h0 ↦ hne (hgLp_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 haar))
  have hrepr_ne : (@fourierBasis (2 * Real.pi) hTFact).repr gLp ≠ 0 := fun h0 ↦
    hgLp_ne ((@fourierBasis (2 * Real.pi) hTFact).repr.injective (h0.trans (map_zero _).symm))
  have hex_k : ∃ k : ℤ, fourierCoeff (hT := hTFact) ĝ k ≠ 0 := by
    by_contra hall; push Not at hall; apply hrepr_ne; ext m
    rw [fourierBasis_repr, fourierCoeff_congr_ae hgLp_ae, hall m, lp.coeFn_zero, Pi.zero_apply]
  obtain ⟨k, hk_coeff⟩ := hex_k
  have hcoeff_eq (m : ℤ) :
      circleRotationEigenvalue m * fourierCoeff (hT := hTFact) ĝ m =
        lam * fourierCoeff (hT := hTFact) ĝ m := by
    rw [← fourierCoeff_sko_one_circleRotationRDS hĝ m, heig, fourierCoeff.const_smul, smul_eq_mul]
  have hlam : lam = circleRotationEigenvalue k :=
    (mul_right_cancel₀ hk_coeff (hcoeff_eq k)).symm
  have hother (m : ℤ) (hm : m ≠ k) : fourierCoeff (hT := hTFact) ĝ m = 0 := by
    have hne_lam : circleRotationEigenvalue m ≠ lam :=
      hlam ▸ fun heq ↦ hm (circleRotationEigenvalue_injective heq)
    have hsub : (circleRotationEigenvalue m - lam) * fourierCoeff (hT := hTFact) ĝ m = 0 := by
      rw [sub_mul, hcoeff_eq m, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne_lam)
  let c : ℂ := fourierCoeff (hT := hTFact) ĝ k
  have hgLp_eq : gLp = c • (@fourierBasis (2 * Real.pi) hTFact) k := by
    apply (@fourierBasis (2 * Real.pi) hTFact).repr.injective; ext m
    rw [map_smul, HilbertBasis.repr_self, fourierBasis_repr, fourierCoeff_congr_ae hgLp_ae]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
    by_cases hmk : m = k
    · subst hmk; simp [c]
    · simp [Ne.symm hmk, hother m hmk]
  have hae_eq : ĝ =ᵐ[haar] c • circleFourierObs k := by
    refine hgLp_ae.symm.trans ?_; rw [hgLp_eq]
    refine (Lp.coeFn_smul c ((@fourierBasis (2 * Real.pi) hTFact) k)).trans ?_
    rw [coe_fourierBasis]
    filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) (hT := hTFact) 2 k] with x hx
    simp only [Pi.smul_apply, hx, circleFourierObs_apply]
  have hsko_eq :
      (circleRotationRDS (1 / 2)).sko 1 ĝ =
        (circleRotationRDS (1 / 2)).sko 1 (c • circleFourierObs k) :=
    sko_one_circleRotationRDS_congr_ae (1 / 2) hĝ.measurable
      ((isBoundedMeasurable_circleFourierObs k).smul c).measurable hae_eq
  have hpt : ĝ = c • circleFourierObs k := by
    rw [heig, RandomDynamicalSystem.sko_smul_fun, sko_one_circleFourierObs k,
      smul_comm c (circleRotationEigenvalue k), ← hlam] at hsko_eq
    have hlam_ne : lam ≠ 0 := hlam ▸ circleRotationEigenvalue_ne_zero k
    ext x; exact mul_left_cancel₀ hlam_ne (congrFun hsko_eq x)
  exact ⟨k, ⟨c, hk_coeff, hlam, hpt⟩,
    fun k' ⟨_, _, hlam', _⟩ ↦ circleRotationEigenvalue_injective (hlam'.symm.trans hlam)⟩

/-- Complete characterization of SKO eigenfunctions with nonzero eigenvalue `lam ≠ 0` for
`circleRotationRDS (1 / 2)` at step `1`: they are precisely the nonzero scalar multiples of
`circleFourierObs k` with `lam = circleRotationEigenvalue k`. -/
theorem isSKOEigenfunction_circleRotationRDS_iff_of_ne_zero
    {ĝ : AddCircle (2 * Real.pi) → ℂ} {lam : ℂ} (hlam : lam ≠ 0) :
    IsSKOEigenfunction (circleRotationRDS (1 / 2)) 1 ĝ lam ↔
      ∃ k : ℤ, ∃ c : ℂ, c ≠ 0 ∧ lam = circleRotationEigenvalue k ∧
        ĝ = c • circleFourierObs k := by
  rw [isSKOEigenfunction_iff]
  refine ⟨fun ⟨hĝ, hne_pt, heig⟩ ↦ ?_, ?_⟩
  · have hne_ae : ¬ (ĝ =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩] 0) := by
      intro hae0
      have hsko0 : (circleRotationRDS (1 / 2)).sko 1 ĝ = 0 :=
        (sko_one_circleRotationRDS_congr_ae (1 / 2) hĝ.measurable measurable_const hae0).trans
          ((circleRotationRDS (1 / 2)).sko_const 1 0)
      rw [heig] at hsko0
      exact hne_pt (funext fun x ↦ (mul_eq_zero.mp (congrFun hsko0 x)).resolve_left hlam)
    obtain ⟨k, ⟨c, hc, hlam_eq, hpt⟩, _⟩ :=
      existsUnique_circleFourierObs_of_sko_eq_smul hĝ hne_ae heig
    exact ⟨k, c, hc, hlam_eq, hpt⟩
  · rintro ⟨k, c, hc, rfl, rfl⟩
    refine ⟨(isBoundedMeasurable_circleFourierObs k).smul c, ?_, ?_⟩
    · intro h0
      exact hc (by simpa [circleFourierObs_eval_zero] using congrFun h0 0)
    · rw [RandomDynamicalSystem.sko_smul_fun, sko_one_circleFourierObs k, smul_comm]

/-! ### 3. Sub-Arc Indicator Observables, Conditional Uniform Measures, and Full-Rank DMD -/

/-- Half-open angular sub-interval `[2π j / m, 2π (j + 1) / m) ⊆ [0, 2π)` in `ℝ`. -/
noncomputable def circleSubArcReal (m : ℕ) (j : Fin m) : Set ℝ :=
  Ico (2 * Real.pi * (j : ℝ) / m) (2 * Real.pi * ((j : ℝ) + 1) / m)

/-- Definitional unfolding of `circleSubArcReal`. -/
theorem circleSubArcReal_def (m : ℕ) (j : Fin m) :
    circleSubArcReal m j =
      Ico (2 * Real.pi * (j : ℝ) / m) (2 * Real.pi * ((j : ℝ) + 1) / m) := by rfl

private theorem measurableSet_circleSubArcReal (m : ℕ) (j : Fin m) :
    MeasurableSet (circleSubArcReal m j) := measurableSet_Ico

/-- Every `circleSubArcReal m j` lies inside the fundamental domain `Ico 0 (2 * Real.pi)`. -/
theorem circleSubArcReal_subset_Ico (m : ℕ) (j : Fin m) :
    circleSubArcReal m j ⊆ Ico 0 (2 * Real.pi) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr j.pos
  have hj_le : (j : ℝ) + 1 ≤ m := by exact_mod_cast j.is_lt
  intro x hx
  refine ⟨le_trans (by positivity) hx.1, hx.2.trans_le ?_⟩
  calc
    2 * Real.pi * ((j : ℝ) + 1) / m ≤ 2 * Real.pi * m / m := by gcongr
    _ = 2 * Real.pi := mul_div_cancel_right₀ _ hm.ne'

/-- Pairwise disjointness of the real sub-intervals `circleSubArcReal m j` for `j : Fin m`. -/
theorem pairwise_disjoint_circleSubArcReal (m : ℕ) :
    Pairwise (Disjoint on circleSubArcReal m) := by
  have haux : ∀ {i j : Fin m}, i < j → Disjoint (circleSubArcReal m i) (circleSubArcReal m j) := by
    intro i j hij
    have hij_le : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hbound : 2 * Real.pi * ((i : ℝ) + 1) / m ≤ 2 * Real.pi * (j : ℝ) / m := by gcongr
    exact Set.disjoint_left.mpr fun x hxi hxj ↦ by linarith [hxi.2, hxj.1, hbound]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact haux hlt
  · exact (haux hgt).symm

/-- For `0 < m`, the intervals `circleSubArcReal m j` partition `Ico 0 (2 * Real.pi)`. -/
theorem iUnion_circleSubArcReal {m : ℕ} (hm : 0 < m) :
    (⋃ j : Fin m, circleSubArcReal m j) = Ico 0 (2 * Real.pi) := by
  refine Subset.antisymm (iUnion_subset (circleSubArcReal_subset_Ico m)) fun x hx ↦ ?_
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let t : ℝ := x * m / (2 * Real.pi)
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hx.1 hmR.le) h2pi.le
  have htm : t < m := (div_lt_iff₀ h2pi).mpr (by nlinarith [hx.2, hmR])
  let j : Fin m := ⟨⌊t⌋₊, (Nat.floor_lt ht0).mpr htm⟩
  refine mem_iUnion.mpr ⟨j, ?_, ?_⟩
  · have hmul : (j : ℝ) * (2 * Real.pi) ≤ x * m := (le_div_iff₀ h2pi).mp (Nat.floor_le ht0)
    exact (div_le_iff₀ hmR).mpr (by linarith)
  · have hmul : x * m < ((j : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one t)
    exact (lt_div_iff₀ hmR).mpr (by linarith)

/-- Lebesgue volume of `circleSubArcReal m j` equals `ENNReal.ofReal (2 * Real.pi / m)`. -/
theorem volume_circleSubArcReal (m : ℕ) (j : Fin m) :
    volume (circleSubArcReal m j) = ENNReal.ofReal (2 * Real.pi / m) := by
  rw [circleSubArcReal_def, Real.volume_Ico]; congr 1; ring

/-- The `j`-th half-open sub-arc of `AddCircle (2 * Real.pi)` obtained as the quotient image of
`circleSubArcReal m j`. -/
noncomputable def circleSubArc (m : ℕ) (j : Fin m) : Set (AddCircle (2 * Real.pi)) :=
  ((↑) : ℝ → AddCircle (2 * Real.pi)) '' circleSubArcReal m j

/-- Definitional unfolding of `circleSubArc`. -/
theorem circleSubArc_def (m : ℕ) (j : Fin m) :
    circleSubArc m j = ((↑) : ℝ → AddCircle (2 * Real.pi)) '' circleSubArcReal m j := by rfl

private theorem mem_circleSubArc_iff_equivIco (m : ℕ) (j : Fin m)
    (z : AddCircle (2 * Real.pi)) :
    z ∈ circleSubArc m j ↔
      ((AddCircle.equivIco (hp := ⟨Real.two_pi_pos⟩) (2 * Real.pi) 0 z :
        Ico (0 : ℝ) (0 + 2 * Real.pi)) : ℝ) ∈ circleSubArcReal m j := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  refine ⟨?_, fun hz ↦ ⟨_, hz, AddCircle.coe_equivIco⟩⟩
  rintro ⟨y, hy, rfl⟩
  have hy_Ico : y ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by
    simpa only [zero_add] using circleSubArcReal_subset_Ico m j hy
  rwa [AddCircle.equivIco_coe_of_mem hy_Ico]

/-- Within the fundamental domain `Ico 0 (2 * Real.pi)`, `(y : AddCircle (2 * Real.pi))` belongs to
`circleSubArc m j` if and only if `y ∈ circleSubArcReal m j`. -/
theorem coe_mem_circleSubArc_iff_of_mem_Ico (m : ℕ) (j : Fin m) {y : ℝ}
    (hy : y ∈ Ico 0 (2 * Real.pi)) :
    (y : AddCircle (2 * Real.pi)) ∈ circleSubArc m j ↔ y ∈ circleSubArcReal m j := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hy' : y ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := by simpa only [zero_add] using hy
  rw [mem_circleSubArc_iff_equivIco, AddCircle.equivIco_coe_of_mem hy']

/-- Borel measurability of every sub-arc `circleSubArc m j` on `AddCircle (2 * Real.pi)`. -/
theorem measurableSet_circleSubArc (m : ℕ) (j : Fin m) :
    MeasurableSet (circleSubArc m j) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hpre : circleSubArc m j =
      (fun z : AddCircle (2 * Real.pi) ↦
        (AddCircle.measurableEquivIco (2 * Real.pi) 0 z : ℝ)) ⁻¹' circleSubArcReal m j := by
    ext z; exact mem_circleSubArc_iff_equivIco m j z
  rw [hpre]
  exact measurableSet_Ico.preimage
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable)

/-- Pairwise disjointness of the sub-arcs `circleSubArc m j` on `AddCircle (2 * Real.pi)`. -/
theorem pairwise_disjoint_circleSubArc (m : ℕ) :
    Pairwise (Disjoint on circleSubArc m) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
  rw [mem_circleSubArc_iff_equivIco] at hzi hzj
  exact Set.disjoint_left.mp (pairwise_disjoint_circleSubArcReal m hij) hzi hzj

/-- For `0 < m`, the sub-arcs `circleSubArc m j` partition `AddCircle (2 * Real.pi)`. -/
theorem iUnion_circleSubArc {m : ℕ} (hm : 0 < m) :
    (⋃ j : Fin m, circleSubArc m j) = univ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  simp_rw [circleSubArc_def]
  rw [← image_iUnion, iUnion_circleSubArcReal hm]
  simpa only [zero_add] using AddCircle.coe_image_Ico_eq (2 * Real.pi) 0

/-- State-space sub-arc indicator observable $\hat{h}_i = \mathbf{1}_{A_i}$ on
`AddCircle (2 * Real.pi)`. -/
noncomputable def circleArcIndicatorObs (n : ℕ) (i : Fin n) : AddCircle (2 * Real.pi) → ℝ :=
  (circleSubArc n i).indicator (fun _ ↦ 1)

/-- Definitional unfolding of `circleArcIndicatorObs`. -/
theorem circleArcIndicatorObs_def (n : ℕ) (i : Fin n) :
    circleArcIndicatorObs n i = (circleSubArc n i).indicator (fun _ ↦ 1) := by rfl

/-- Pointwise evaluation of `circleArcIndicatorObs`. -/
@[simp, grind =]
theorem circleArcIndicatorObs_apply (n : ℕ) (i : Fin n) (x : AddCircle (2 * Real.pi)) :
    circleArcIndicatorObs n i x =
      (circleSubArc n i).indicator (fun _ : AddCircle (2 * Real.pi) ↦ (1 : ℝ)) x := by rfl

/-- Every `circleArcIndicatorObs n i` is Borel measurable and uniformly bounded by `1`. -/
theorem isBoundedMeasurable_circleArcIndicatorObs (n : ℕ) (i : Fin n) :
    IsBoundedMeasurable (circleArcIndicatorObs n i) := by
  classical
  rw [isBoundedMeasurable_iff]
  refine ⟨measurable_const.indicator (measurableSet_circleSubArc n i), ⟨1, fun x ↦ ?_⟩⟩
  rw [circleArcIndicatorObs_apply, indicator_apply]; split_ifs <;> norm_num

/-- Pointwise partition of unity `∑ i : Fin n, circleArcIndicatorObs n i x = 1` for `0 < n`. -/
theorem sum_circleArcIndicatorObs {n : ℕ} (hn : 0 < n) (x : AddCircle (2 * Real.pi)) :
    ∑ i : Fin n, circleArcIndicatorObs n i x = 1 := by
  have hx : x ∈ ⋃ j : Fin n, circleSubArc n j := iUnion_circleSubArc hn ▸ mem_univ x
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  rw [Finset.sum_eq_single j]
  · simp [circleArcIndicatorObs_apply, hj]
  · intro i _ hij
    have hnot : x ∉ circleSubArc n i :=
      Set.disjoint_right.mp (pairwise_disjoint_circleSubArc n hij) hj
    simp [circleArcIndicatorObs_apply, hnot]
  · exact fun hj_abs ↦ (hj_abs (Finset.mem_univ j)).elim

/-- Distributional sub-arc probability observable $h_i(\pi) = \mathbb{E}_{X \sim \pi}[\hat{h}_i(X)]$
on `ProbabilityMeasure (AddCircle (2 * Real.pi))`. -/
noncomputable def circleArcDKOObs (n : ℕ) (i : Fin n) :
    ProbabilityMeasure (AddCircle (2 * Real.pi)) → ℝ :=
  linearObservable (circleArcIndicatorObs n i)

/-- Definitional unfolding of `circleArcDKOObs`. -/
theorem circleArcDKOObs_def (n : ℕ) (i : Fin n) :
    circleArcDKOObs n i = linearObservable (circleArcIndicatorObs n i) := by rfl

/-- Pointwise evaluation of `circleArcDKOObs` as the integral of `circleArcIndicatorObs n i`. -/
@[simp, grind =]
theorem circleArcDKOObs_apply (n : ℕ) (i : Fin n)
    (π : ProbabilityMeasure (AddCircle (2 * Real.pi))) :
    circleArcDKOObs n i π = ∫ x, circleArcIndicatorObs n i x ∂(π : Measure _) := by
  rw [circleArcDKOObs_def, linearObservable_apply]

/-- Membership of `circleArcDKOObs n i` in the measurable linear-observable subspace
`H1Meas (AddCircle (2 * Real.pi))`. -/
theorem circleArcDKOObs_mem_H1Meas (n : ℕ) (i : Fin n) :
    circleArcDKOObs n i ∈ H1Meas (AddCircle (2 * Real.pi)) :=
  mem_H1Meas_iff.mpr ⟨circleArcIndicatorObs n i, isBoundedMeasurable_circleArcIndicatorObs n i, rfl⟩

/-- Distributional partition of unity `∑ i : Fin n, circleArcDKOObs n i π = 1` for `0 < n`. -/
theorem sum_circleArcDKOObs {n : ℕ} (hn : 0 < n)
    (π : ProbabilityMeasure (AddCircle (2 * Real.pi))) :
    ∑ i : Fin n, circleArcDKOObs n i π = 1 := by
  simp_rw [circleArcDKOObs_apply]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    (isBoundedMeasurable_circleArcIndicatorObs n i).integrable _]
  simp_rw [sum_circleArcIndicatorObs hn]
  simp

/-- Uniform probability measure on the real sub-interval `circleSubArcReal m j` with constant
Lebesgue density `m / (2π)`. -/
noncomputable def circleSubArcRealProba (m : ℕ) (j : Fin m) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal ((m : ℝ) / (2 * Real.pi)) • volume.restrict (circleSubArcReal m j),
    ⟨by
      have hm : (0 : ℝ) < m := Nat.cast_pos.mpr j.pos
      have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
      rw [smul_apply, Measure.restrict_apply_univ, volume_circleSubArcReal, smul_eq_mul,
        ← ENNReal.ofReal_mul (by positivity), div_mul_div_cancel₀ h2pi.ne',
        div_self hm.ne', ENNReal.ofReal_one]⟩⟩

/-- Underlying `Measure ℝ` of `circleSubArcRealProba m j`. -/
@[simp, grind =]
theorem toMeasure_circleSubArcRealProba (m : ℕ) (j : Fin m) :
    (circleSubArcRealProba m j : Measure ℝ) =
      ENNReal.ofReal ((m : ℝ) / (2 * Real.pi)) • volume.restrict (circleSubArcReal m j) := by rfl

/-- Conditional uniform probability distribution $\pi_j \in \mathcal{P}(\mathbb{S}^1)$ supported on
the `j`-th sub-arc `circleSubArc m j` with uniform density `m / (2π)`. -/
noncomputable def circleSubArcUniformProba (m : ℕ) (j : Fin m) :
    ProbabilityMeasure (AddCircle (2 * Real.pi)) :=
  (circleSubArcRealProba m j).map ((↑) : ℝ → AddCircle (2 * Real.pi))

/-- Definitional unfolding of `circleSubArcUniformProba`. -/
theorem circleSubArcUniformProba_def (m : ℕ) (j : Fin m) :
    circleSubArcUniformProba m j =
      (circleSubArcRealProba m j).map ((↑) : ℝ → AddCircle (2 * Real.pi)) := by rfl

/-- Integral of a measurable function `f : AddCircle (2 * Real.pi) → ℝ` against
`circleSubArcUniformProba m j`. -/
theorem integral_circleSubArcUniformProba (m : ℕ) (j : Fin m)
    {f : AddCircle (2 * Real.pi) → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(circleSubArcUniformProba m j : Measure (AddCircle (2 * Real.pi))) =
      ((m : ℝ) / (2 * Real.pi)) * ∫ y in circleSubArcReal m j, f ↑y := by
  have hm_nonneg : 0 ≤ (m : ℝ) / (2 * Real.pi) := by positivity
  rw [circleSubArcUniformProba_def, ProbabilityMeasure.toMeasure_map,
    integral_map AddCircle.measurable_mk'.aemeasurable hf.aestronglyMeasurable,
    toMeasure_circleSubArcRealProba, integral_smul_measure, ENNReal.toReal_ofReal hm_nonneg,
    smul_eq_mul]

/-- Exact biorthogonality `circleArcDKOObs n i (circleSubArcUniformProba n j) =
if i = j then 1 else 0` between the sub-arc DKO observables and uniform sub-arc distributions. -/
theorem circleArcDKOObs_subArcUniformProba (n : ℕ) (i j : Fin n) :
    circleArcDKOObs n i (circleSubArcUniformProba n j) = if i = j then 1 else 0 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr j.pos
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [circleArcDKOObs_apply,
    integral_circleSubArcUniformProba n j
      (isBoundedMeasurable_circleArcIndicatorObs n i).measurable]
  by_cases hij : i = j
  · subst hij
    have hcongr : EqOn (fun y : ℝ ↦ circleArcIndicatorObs n i (y : AddCircle (2 * Real.pi)))
        (fun _ : ℝ ↦ (1 : ℝ)) (circleSubArcReal n i) := by
      intro y hy
      have hy_arc : (y : AddCircle (2 * Real.pi)) ∈ circleSubArc n i :=
        (coe_mem_circleSubArc_iff_of_mem_Ico n i (circleSubArcReal_subset_Ico n i hy)).mpr hy
      simp [circleArcIndicatorObs_apply, hy_arc]
    rw [setIntegral_congr_fun (measurableSet_circleSubArcReal n i) hcongr, setIntegral_const,
      Measure.real_def, volume_circleSubArcReal, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, mul_one, div_mul_div_cancel₀ h2pi.ne', div_self hn.ne']
    simp
  · have hcongr : EqOn (fun y : ℝ ↦ circleArcIndicatorObs n i (y : AddCircle (2 * Real.pi)))
        (fun _ : ℝ ↦ (0 : ℝ)) (circleSubArcReal n j) := by
      intro y hy
      have hy_not_real : y ∉ circleSubArcReal n i :=
        Set.disjoint_right.mp (pairwise_disjoint_circleSubArcReal n hij) hy
      have hy_not_arc : (y : AddCircle (2 * Real.pi)) ∉ circleSubArc n i := by
        rwa [coe_mem_circleSubArc_iff_of_mem_Ico n i (circleSubArcReal_subset_Ico n j hy)]
      simp [circleArcIndicatorObs_apply, hy_not_arc]
    rw [setIntegral_congr_fun (measurableSet_circleSubArcReal n j) hcongr]
    simp [hij]

/-- On `n` uniform sub-arc distributions, the DKO snapshot matrix `Ψ_n` of `circleArcDKOObs n` is
the `n × n` identity matrix. -/
@[simp]
theorem dkoPsiMatrix_circleArcDKOObs_subArcUniformProba (n : ℕ) :
    dkoPsiMatrix (circleArcDKOObs n) (circleSubArcUniformProba n) =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; rw [dkoPsiMatrix_apply, circleArcDKOObs_subArcUniformProba, Matrix.one_apply]

/-- Full row rank `(dkoPsiMatrix (circleArcDKOObs n) (circleSubArcUniformProba n)).rank = n` of the
sub-arc DKO snapshot matrix. -/
theorem rank_dkoPsiMatrix_circleArcDKOObs (n : ℕ) :
    (dkoPsiMatrix (circleArcDKOObs n) (circleSubArcUniformProba n)).rank = n := by
  rw [dkoPsiMatrix_circleArcDKOObs_subArcUniformProba, Matrix.rank_one, Fintype.card_fin]

/-- Linear independence over `ℝ` of the distributional sub-arc observables `circleArcDKOObs n`. -/
theorem linearIndependent_circleArcDKOObs (n : ℕ) :
    LinearIndependent ℝ (circleArcDKOObs n) := by
  rw [linearIndependent_iff']; intro s c hc j hj
  have heval := congrFun hc (circleSubArcUniformProba n j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    circleArcDKOObs_subArcUniformProba] at heval
  simpa [hj] using heval

/-- Linear independence over `ℝ` of the state-space sub-arc indicators `circleArcIndicatorObs n`. -/
theorem linearIndependent_circleArcIndicatorObs (n : ℕ) :
    LinearIndependent ℝ (circleArcIndicatorObs n) := by
  rw [linearIndependent_iff']; intro s c hc j hj
  have hlin : ∑ i ∈ s, c i • circleArcDKOObs n i = 0 := by
    ext π
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simp_rw [circleArcDKOObs_apply, ← integral_const_mul]
    rw [← integral_finsetSum s (f := fun i x ↦ c i * circleArcIndicatorObs n i x) fun i _ ↦
      ((isBoundedMeasurable_circleArcIndicatorObs n i).smul (c i)).integrable _]
    have hsum : ∀ x, ∑ i ∈ s, c i * circleArcIndicatorObs n i x = 0 := fun x ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc x
    simp_rw [hsum]
    simp
  exact linearIndependent_iff'.mp (linearIndependent_circleArcDKOObs n) s c hlin j hj

/-- Exact population DKO DMD matrix on the uniform sub-arc distributions: because `Ψ_n = 1`,
`dkoDMDMatrix` equals the output snapshot matrix `dkoPhiMatrix` directly. -/
theorem dkoDMDMatrix_circleArcDKOObs_subArcUniformProba (n : ℕ)
    (μ : Fin n → ProbabilityMeasure (AddCircle (2 * Real.pi))) :
    dkoDMDMatrix (circleArcDKOObs n) (circleSubArcUniformProba n) μ =
      dkoPhiMatrix (circleArcDKOObs n) μ := by
  have hmp1 : matrixMoorePenrose (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (eq_matrixMoorePenrose_of_penrose (by simp) (by simp) (by simp) (by simp)).symm
  rw [dkoDMDMatrix_def, dmdLeastSquares_def, dkoPsiMatrix_circleArcDKOObs_subArcUniformProba,
    hmp1, Matrix.mul_one]

/-! ### 4. Eigenvalue Mean-Squared Error and Additive Gaussian-Noise Circle Rotation -/

/-- Mean-squared error $\frac{1}{n} \sum_{k=1}^n |\lambda^{\mathrm{true}}_k -
\lambda^{\mathrm{approx}}_k|^2$ between true and approximated Koopman eigenvalues. -/
noncomputable def eigenvalueMSE {n : ℕ} (lamTrue lamApprox : Fin n → ℂ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, ‖lamTrue k - lamApprox k‖ ^ 2

/-- Definitional unfolding of `eigenvalueMSE`. -/
theorem eigenvalueMSE_def {n : ℕ} (lamTrue lamApprox : Fin n → ℂ) :
    eigenvalueMSE lamTrue lamApprox =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ‖lamTrue k - lamApprox k‖ ^ 2 := by rfl

/-- Nonnegativity of `eigenvalueMSE`. -/
theorem eigenvalueMSE_nonneg {n : ℕ} (lamTrue lamApprox : Fin n → ℂ) :
    0 ≤ eigenvalueMSE lamTrue lamApprox :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero self-error `eigenvalueMSE lam lam = 0`. -/
@[simp, grind =]
theorem eigenvalueMSE_self {n : ℕ} (lam : Fin n → ℂ) : eigenvalueMSE lam lam = 0 := by
  simp [eigenvalueMSE]

/-- Symmetry `eigenvalueMSE lamTrue lamApprox = eigenvalueMSE lamApprox lamTrue`. -/
theorem eigenvalueMSE_comm {n : ℕ} (lamTrue lamApprox : Fin n → ℂ) :
    eigenvalueMSE lamTrue lamApprox = eigenvalueMSE lamApprox lamTrue := by
  simp only [eigenvalueMSE_def, norm_sub_rev]

/-- For `0 < n`, `eigenvalueMSE lamTrue lamApprox = 0` if and only if `lamTrue = lamApprox`. -/
theorem eigenvalueMSE_eq_zero_iff {n : ℕ} (hn : 0 < n) {lamTrue lamApprox : Fin n → ℂ} :
    eigenvalueMSE lamTrue lamApprox = 0 ↔ lamTrue = lamApprox := by
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [eigenvalueMSE_def, mul_eq_zero, or_iff_right hn_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact ⟨fun h ↦ funext fun k ↦
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k)))),
    fun h k _ ↦ by simp [h]⟩

/-- Product single-step noise law `uniformSymmetricHalf ⊗ 𝒩(0, σ²)` on `ℝ × ℝ`. -/
noncomputable def noisyCircleStepLaw (σ : ℝ≥0) : ProbabilityMeasure (ℝ × ℝ) :=
  uniformSymmetricHalf.prod ⟨gaussianReal 0 (σ ^ 2), inferInstance⟩

/-- Underlying `Measure (ℝ × ℝ)` of `noisyCircleStepLaw σ`. -/
@[simp, grind =]
theorem toMeasure_noisyCircleStepLaw (σ : ℝ≥0) :
    (noisyCircleStepLaw σ : Measure (ℝ × ℝ)) =
      (uniformSymmetricHalf : Measure ℝ).prod (gaussianReal 0 (σ ^ 2)) := by rfl

/-- Single-step state transition `(q, x) ↦ x + ↑(ν + q.1 + q.2)` under Gaussian noise `q.2`. -/
noncomputable def noisyCircleRotationStep (ν : ℝ) (q : ℝ × ℝ) (x : AddCircle (2 * Real.pi)) :
    AddCircle (2 * Real.pi) := x + (↑(ν + q.1 + q.2) : AddCircle (2 * Real.pi))

/-- Evaluation of `noisyCircleRotationStep`. -/
@[simp, grind =]
theorem noisyCircleRotationStep_apply (ν : ℝ) (q : ℝ × ℝ) (x : AddCircle (2 * Real.pi)) :
    noisyCircleRotationStep ν q x = x + (↑(ν + q.1 + q.2) : AddCircle (2 * Real.pi)) := by rfl

private theorem measurable_uncurry_noisyCircleRotationStep (ν : ℝ) :
    Measurable (Function.uncurry (noisyCircleRotationStep ν)) :=
  (continuous_snd.add ((AddCircle.continuous_mk' (2 * Real.pi)).comp
    ((continuous_const.add (continuous_fst.comp continuous_fst)).add
      (continuous_snd.comp continuous_fst)))).measurable

/-- Discrete-time Markov RDS on `AddCircle (2 * Real.pi)` with drift `ν`, i.i.d. uniform increments
in `[-1/2, 1/2]`, and independent additive Gaussian perturbations `𝒩(0, σ²)`. -/
noncomputable def noisyCircleRotationRDS (ν : ℝ) (σ : ℝ≥0) :
    RandomDynamicalSystem ℕ (ℕ → ℝ × ℝ) (AddCircle (2 * Real.pi)) :=
  mkIIDStepRDS (noisyCircleStepLaw σ) (noisyCircleRotationStep ν)
    (measurable_uncurry_noisyCircleRotationStep ν)

/-- `noisyCircleRotationRDS ν σ` satisfies `IsMarkovRDS` for all `ν : ℝ` and `σ : ℝ≥0`. -/
instance isMarkovRDS_noisyCircleRotationRDS (ν : ℝ) (σ : ℝ≥0) :
    IsMarkovRDS (noisyCircleRotationRDS ν σ) := isMarkovRDS_mkIIDStepRDS _ _ _

/-- Underlying infinite-product measure of `noisyCircleRotationRDS ν σ`. -/
@[simp, grind =]
theorem toMeasure_p_noisyCircleRotationRDS (ν : ℝ) (σ : ℝ≥0) :
    ((noisyCircleRotationRDS ν σ).p : Measure (ℕ → ℝ × ℝ)) =
      Measure.infinitePi fun _ : ℕ ↦ (noisyCircleStepLaw σ : Measure (ℝ × ℝ)) := by rfl

/-- Cocycle `(noisyCircleRotationRDS ν σ).Φ` equals `iidIterate (noisyCircleRotationStep ν)`. -/
theorem noisyCircleRotationRDS_Φ_def (ν : ℝ) (σ : ℝ≥0) :
    (noisyCircleRotationRDS ν σ).Φ =
      RandomDynamicalSystem.iidIterate (noisyCircleRotationStep ν) := by rfl

/-- Initial-time identity `(noisyCircleRotationRDS ν σ).Φ 0 ω x = x`. -/
@[grind =]
theorem noisyCircleRotationRDS_Φ_zero (ν : ℝ) (σ : ℝ≥0) (ω : ℕ → ℝ × ℝ)
    (x : AddCircle (2 * Real.pi)) : (noisyCircleRotationRDS ν σ).Φ 0 ω x = x := by simp

/-- Step recurrence `(noisyCircleRotationRDS ν σ).Φ (n + 1) ω x = Φ n ω x + ↑(ν + ω_n + ε_n)`. -/
@[simp, grind =]
theorem noisyCircleRotationRDS_Φ_succ (ν : ℝ) (σ : ℝ≥0) (n : ℕ) (ω : ℕ → ℝ × ℝ)
    (x : AddCircle (2 * Real.pi)) :
    (noisyCircleRotationRDS ν σ).Φ (n + 1) ω x =
      (noisyCircleRotationRDS ν σ).Φ n ω x +
        (↑(ν + (ω n).1 + (ω n).2) : AddCircle (2 * Real.pi)) := by
  simp [noisyCircleRotationRDS_Φ_def]

/-- Time-`1` state evolution `(noisyCircleRotationRDS ν σ).Φ 1 ω x = x + ↑(ν + (ω 0).1 + (ω 0).2)`.
-/
@[grind =]
theorem noisyCircleRotationRDS_Φ_one (ν : ℝ) (σ : ℝ≥0) (ω : ℕ → ℝ × ℝ)
    (x : AddCircle (2 * Real.pi)) :
    (noisyCircleRotationRDS ν σ).Φ 1 ω x =
      x + (↑(ν + (ω 0).1 + (ω 0).2) : AddCircle (2 * Real.pi)) := by simp

/-- Closed-form sum representation of `(noisyCircleRotationRDS ν σ).Φ n ω x`. -/
theorem noisyCircleRotationRDS_Φ_eq_sum (ν : ℝ) (σ : ℝ≥0) (n : ℕ) (ω : ℕ → ℝ × ℝ)
    (x : AddCircle (2 * Real.pi)) :
    (noisyCircleRotationRDS ν σ).Φ n ω x =
      x + ∑ k ∈ Finset.range n, (↑(ν + (ω k).1 + (ω k).2) : AddCircle (2 * Real.pi)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [noisyCircleRotationRDS_Φ_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Weak (Feller) continuity of `(noisyCircleRotationRDS ν σ).transferOp n` for all `n : ℕ`. -/
theorem continuous_transferOp_noisyCircleRotationRDS (ν : ℝ) (σ : ℝ≥0) (n : ℕ) :
    Continuous ((noisyCircleRotationRDS ν σ).transferOp n) :=
  (noisyCircleRotationRDS ν σ).continuous_transferOp_of_ae_continuous n (ae_of_all _ fun ω ↦ by
    rw [funext (noisyCircleRotationRDS_Φ_eq_sum ν σ n ω)]; exact continuous_id.add continuous_const)

private theorem map_eval_zero_noisyCircleRotationRDS (ν : ℝ) (σ : ℝ≥0) :
    ((noisyCircleRotationRDS ν σ).p : Measure (ℕ → ℝ × ℝ)).map (fun ω ↦ ω 0) =
      (noisyCircleStepLaw σ : Measure (ℝ × ℝ)) := by
  rw [toMeasure_p_noisyCircleRotationRDS]; exact Measure.infinitePi_map_eval _ 0

/-- At zero Gaussian noise level `σ = 0`, the transfer operator of `noisyCircleRotationRDS ν 0`
coincides identically with `(circleRotationRDS ν).transferOp` at every step `n : ℕ`. -/
theorem transferOp_noisyCircleRotationRDS_zero (ν : ℝ) (n : ℕ) :
    (noisyCircleRotationRDS ν 0).transferOp n = (circleRotationRDS ν).transferOp n := by
  have hone : (noisyCircleRotationRDS ν 0).transferOp 1 = (circleRotationRDS ν).transferOp 1 := by
    ext π B hB
    rw [(noisyCircleRotationRDS ν 0).transferOp_apply 1 π hB,
      (circleRotationRDS ν).transferOp_apply 1 π hB]
    have hm0_noisy : Measurable (fun ω : ℕ → ℝ × ℝ ↦ ω 0) := measurable_pi_apply 0
    have hm0_clean : Measurable (fun ω : ℕ → ℝ ↦ ω 0) := measurable_pi_apply 0
    let gNoisy : ℝ × ℝ → ℝ≥0∞ := fun q ↦ (π : Measure _) (noisyCircleRotationStep ν q ⁻¹' B)
    let gClean : ℝ → ℝ≥0∞ := fun u ↦ (π : Measure _) (circleRotationStep ν u ⁻¹' B)
    have hgNoisy_meas : Measurable gNoisy :=
      measurable_measure_preimage_uncurry (measurable_uncurry_noisyCircleRotationStep ν)
        (π : Measure _) hB
    have hgClean_meas : Measurable gClean :=
      measurable_measure_preimage_uncurry (measurable_uncurry_circleRotationStep ν)
        (π : Measure _) hB
    have hΦn (ω : ℕ → ℝ × ℝ) :
        (noisyCircleRotationRDS ν 0).Φ 1 ω = noisyCircleRotationStep ν (ω 0) :=
      funext (noisyCircleRotationRDS_Φ_one ν 0 ω)
    have hΦc (ω : ℕ → ℝ) : (circleRotationRDS ν).Φ 1 ω = circleRotationStep ν (ω 0) :=
      funext (circleRotationRDS_Φ_one ν ω)
    calc
      ∫⁻ ω, (π : Measure _) ((noisyCircleRotationRDS ν 0).Φ 1 ω ⁻¹' B)
          ∂((noisyCircleRotationRDS ν 0).p : Measure (ℕ → ℝ × ℝ))
        = ∫⁻ ω, gNoisy (ω 0) ∂((noisyCircleRotationRDS ν 0).p : Measure (ℕ → ℝ × ℝ)) :=
          lintegral_congr fun ω ↦ by rw [hΦn ω]
      _ = ∫⁻ q, gNoisy q ∂(noisyCircleStepLaw 0 : Measure (ℝ × ℝ)) := by
          rw [← map_eval_zero_noisyCircleRotationRDS ν 0, lintegral_map hgNoisy_meas hm0_noisy]
      _ = ∫⁻ u, gClean u ∂(uniformSymmetricHalf : Measure ℝ) := by
          rw [toMeasure_noisyCircleStepLaw, sq, zero_mul, gaussianReal_zero_var,
            lintegral_prod gNoisy hgNoisy_meas.aemeasurable]
          refine lintegral_congr fun u ↦ ?_
          rw [lintegral_dirac 0 (fun y ↦ gNoisy (u, y))]
          have hstep0 : noisyCircleRotationStep ν (u, 0) = circleRotationStep ν u := by
            ext x; simp
          simp only [gNoisy, gClean, hstep0]
      _ = ∫⁻ ω, (π : Measure _) ((circleRotationRDS ν).Φ 1 ω ⁻¹' B)
            ∂((circleRotationRDS ν).p : Measure (ℕ → ℝ)) := by
          rw [← map_eval_zero_circleRotationRDS ν, lintegral_map hgClean_meas hm0_clean]
          exact lintegral_congr fun ω ↦ by rw [hΦc ω]
  induction n with
  | zero =>
    rw [(noisyCircleRotationRDS ν 0).transferOp_zero_eq_id,
      (circleRotationRDS ν).transferOp_zero_eq_id]
  | succ n ih =>
    rw [Nat.add_comm n 1,
      (noisyCircleRotationRDS ν 0).transferOp_add (Nat.zero_le 1) (Nat.zero_le n),
      (circleRotationRDS ν).transferOp_add (Nat.zero_le 1) (Nat.zero_le n), hone, ih]

/-- At zero noise `σ = 0`, the raw DKO of `noisyCircleRotationRDS ν 0` coincides with
`(circleRotationRDS ν).dkoRaw` at all steps `n : ℕ`. -/
theorem dkoRaw_noisyCircleRotationRDS_zero {α : Type*} (ν : ℝ) (n : ℕ)
    (h : ProbabilityMeasure (AddCircle (2 * Real.pi)) → α) :
    (noisyCircleRotationRDS ν 0).dkoRaw n h = (circleRotationRDS ν).dkoRaw n h := by
  ext π; simp [transferOp_noisyCircleRotationRDS_zero ν n]

/-- Exact damped Fourier eigenfunction action of `noisyCircleRotationRDS (1 / 2) σ` at step `1`:
additive Gaussian noise `𝒩(0, σ²)` multiplies the `k`-th eigenvalue `circleRotationEigenvalue k`
by the Gaussian characteristic-function factor `Complex.exp (-(σ : ℝ) ^ 2 * k ^ 2 / 2)`. -/
theorem sko_one_noisyCircleRotationRDS_circleFourierObs (σ : ℝ≥0) (k : ℤ) :
    (noisyCircleRotationRDS (1 / 2) σ).sko 1 (circleFourierObs k) =
      (Complex.exp (-(σ : ℝ) ^ 2 * (k : ℝ) ^ 2 / 2) * circleRotationEigenvalue k) •
        circleFourierObs k := by
  ext x
  have hm0 : Measurable (fun ω : ℕ → ℝ × ℝ ↦ ω 0) := measurable_pi_apply 0
  let g : ℝ × ℝ → ℂ :=
    fun q ↦ circleFourierObs k (x + (↑((1 / 2 : ℝ) + q.1 + q.2) : AddCircle (2 * Real.pi)))
  have hg : Measurable g :=
    (continuous_circleFourierObs k).measurable.comp
      ((measurable_uncurry_noisyCircleRotationStep (1 / 2)).comp
        (measurable_id.prodMk measurable_const))
  have hsko_map : (noisyCircleRotationRDS (1 / 2) σ).sko 1 (circleFourierObs k) x =
      ∫ q, g q ∂(noisyCircleStepLaw σ : Measure (ℝ × ℝ)) := by
    rw [RandomDynamicalSystem.sko_apply, ← map_eval_zero_noisyCircleRotationRDS (1 / 2) σ,
      integral_map hm0.aemeasurable hg.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [g]; rw [noisyCircleRotationRDS_Φ_one])
  rw [hsko_map, toMeasure_noisyCircleStepLaw]
  have hprod : g = fun q : ℝ × ℝ ↦ Complex.exp ((k : ℝ) * q.2 * Complex.I) *
      circleFourierObs k (x + (↑((1 / 2 : ℝ) + q.1) : AddCircle (2 * Real.pi))) := by
    ext q
    have hadd : x + (↑((1 / 2 : ℝ) + q.1 + q.2) : AddCircle (2 * Real.pi)) =
        (x + (↑((1 / 2 : ℝ) + q.1) : AddCircle (2 * Real.pi))) +
          (q.2 : AddCircle (2 * Real.pi)) := by
      rw [AddCircle.coe_add (2 * Real.pi) ((1 / 2 : ℝ) + q.1) q.2, ← add_assoc]
    dsimp only [g]
    rw [hadd, circleFourierObs_add_state, circleFourierObs_coe, mul_comm]
    congr 2; push_cast; ring
  rw [hprod]
  let f₁ : ℝ → ℂ :=
    fun u ↦ circleFourierObs k (x + (↑((1 / 2 : ℝ) + u) : AddCircle (2 * Real.pi)))
  let f₂ : ℝ → ℂ := fun e ↦ Complex.exp ((k : ℝ) * e * Complex.I)
  have hcomm : (∫ q : ℝ × ℝ, f₂ q.2 * f₁ q.1
      ∂((uniformSymmetricHalf : Measure ℝ).prod (gaussianReal 0 (σ ^ 2)))) =
        (∫ e, f₂ e ∂gaussianReal 0 (σ ^ 2)) *
          (∫ u, f₁ u ∂(uniformSymmetricHalf : Measure ℝ)) := by
    simp_rw [mul_comm (f₂ _) (f₁ _)]; rw [integral_prod_mul, mul_comm]
  change (∫ q : ℝ × ℝ, f₂ q.2 * f₁ q.1
    ∂((uniformSymmetricHalf : Measure ℝ).prod (gaussianReal 0 (σ ^ 2)))) = _
  rw [hcomm]
  have hclean : (∫ u, f₁ u ∂(uniformSymmetricHalf : Measure ℝ)) =
      circleRotationEigenvalue k * circleFourierObs k x := by
    rw [← sko_one_circleRotationRDS_apply (1 / 2) (continuous_circleFourierObs k).measurable x,
      sko_one_circleFourierObs k, Pi.smul_apply, smul_eq_mul]
  have hgauss : (∫ e, f₂ e ∂gaussianReal 0 (σ ^ 2)) =
      Complex.exp (-(σ : ℝ) ^ 2 * (k : ℝ) ^ 2 / 2) := by
    change (∫ e, Complex.exp ((k : ℝ) * e * Complex.I) ∂gaussianReal 0 (σ ^ 2)) = _
    rw [← MeasureTheory.charFun_apply_real, charFun_gaussianReal]
    congr 1; push_cast; ring
  rw [hclean, hgauss, Pi.smul_apply, smul_eq_mul, mul_assoc]

end Papers.arxiv_2504_11643
