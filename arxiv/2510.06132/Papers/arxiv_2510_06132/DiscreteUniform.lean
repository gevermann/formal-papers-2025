module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soufiane Atouani, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for 3-mass distributions", arXiv:2510.06132,
   https://arxiv.org/abs/2510.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06132.Prop01Zeros
public import Papers.arxiv_2510_06132.BoundedSupport
public import TauCeti.Probability.Distributions.Uniform.IntegerInterval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Moments.Tilted

/-!
# Optimal Variance Proxy for the Discrete Uniform Distribution

Formalization of Section 4 (`TheoRDisceteDistribution`) and Appendix C of `arXiv:2510.06132`:
every discrete uniform distribution on `N ≥ 2` equally spaced points `{a k + b | 1 ≤ k ≤ N}`
(`a ≠ 0`) is strictly sub-Gaussian, with optimal variance proxy `a ^ 2 * (N ^ 2 - 1) / 12`.

## Main declarations

* `Papers.arxiv_2510_06132.unifStdMeasure`, `Papers.arxiv_2510_06132.unifAffineMeasure`:
  standard discrete uniform measure on `{1, ..., N}` and its affine image on `ℝ`, with moments
  and `HasLaw` bridges to `ProbabilityTheory.uniformOn`.
* `Papers.arxiv_2510_06132.unifLogPart`: log-partition function `u(λ)` and its closed-form,
  centered-CGF, `gFun`, and bounded-support asymptotic relations.
* `Papers.arxiv_2510_06132.unifTilted`: exponential-family tilted measure `P_λ`, point masses,
  symmetry identities (`λ ↦ -λ`), moment derivative formula, and `lem_log_partition_moments`.
* `Papers.arxiv_2510_06132.lemma_neg_third_deriv`: closed-form formula and strict negativity
  of `u'''(λ)` (and of the third central moment of `P_λ`) for `N ≥ 2` and `λ > 0`.
* `Papers.arxiv_2510_06132.theoDiscreteUniform`,
  `Papers.arxiv_2510_06132.theoDiscreteUniform_uniformOn`: strict sub-Gaussianity and exact
  optimal variance proxy `a ^ 2 * (N ^ 2 - 1) / 12` for `N ≥ 2` and `a ≠ 0`.

## Source correspondence

* `arxive.tex` (Section 4, `TheoRDisceteDistribution`;
  Appendix C, `lem:log_partition_moments` and `lemma:neg_third_deriv`).

## Formalization Notes

* Proof of `lemma:neg_third_deriv` (`arxive.tex`, Appendix C): the source proof multiplies
  `e^{λ N}(1 + e^{λ N}) / (1 - e^{λ N})^3 < 0` by `N^3 ≥ 8` to conclude the strict inequality;
  the statement itself holds and is proved here via the strict monotonicity of
  `s ↦ 2 * s ^ 3 * Real.cosh s / Real.sinh s ^ 3` on `(0, ∞)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_06132

section DiscreteUniformMeasures

/-- The standard discrete uniform probability measure on `{1, ..., N} ⊆ ℤ`. -/
def unifStdMeasure (N : ℕ) : Measure ℤ := uniformOn (Set.Icc (1 : ℤ) N)

/-- Unfolding lemma for `unifStdMeasure`. -/
lemma unifStdMeasure_def (N : ℕ) : unifStdMeasure N = uniformOn (Set.Icc (1 : ℤ) N) := rfl

/-- The affine discrete uniform measure on `{a k + b | 1 ≤ k ≤ N} ⊆ ℝ`. -/
def unifAffineMeasure (N : ℕ) (a b : ℝ) : Measure ℝ :=
  (unifStdMeasure N).map (fun k : ℤ ↦ a * (k : ℝ) + b)

/-- Unfolding lemma for `unifAffineMeasure`. -/
lemma unifAffineMeasure_def (N : ℕ) (a b : ℝ) :
    unifAffineMeasure N a b = (unifStdMeasure N).map (fun k : ℤ ↦ a * (k : ℝ) + b) := rfl

/-- For `N ≥ 1`, `unifStdMeasure N` is a probability measure. -/
lemma isProbabilityMeasure_unifStdMeasure {N : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (unifStdMeasure N) :=
  TauCeti.Probability.isProbabilityMeasure_uniformOn_Icc_int (by exact_mod_cast hN)

/-- For `N ≥ 1`, `unifAffineMeasure N a b` is a probability measure. -/
lemma isProbabilityMeasure_unifAffineMeasure {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) :
    IsProbabilityMeasure (unifAffineMeasure N a b) :=
  have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr ‹_›

/-- Every function on `ℤ` is integrable against `unifStdMeasure N`. -/
lemma integrable_unifStd {E : Type*} [SeminormedAddGroup E] (N : ℕ) (f : ℤ → E) :
    Integrable f (unifStdMeasure N) :=
  TauCeti.Probability.integrable_uniformOn_Icc_int 1 N f

/-- Integration against `unifStdMeasure N` evaluates to the average over `Finset.Icc 1 N`. -/
lemma integral_unifStd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (N : ℕ) (f : ℤ → E) :
    ∫ k, f k ∂unifStdMeasure N = (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc (1 : ℤ) N, f k := by
  have hN : ((N : ℤ) + 1 - 1).toNat = N := by omega
  simpa [unifStdMeasure_def, hN] using TauCeti.Probability.integral_uniformOn_Icc_int 1 N f

/-- Mean of `Int.cast` under `unifStdMeasure N`: `E[Y] = (N + 1) / 2`. -/
lemma integral_intCast_unifStd {N : ℕ} (hN : 1 ≤ N) :
    ∫ k : ℤ, (k : ℝ) ∂unifStdMeasure N = ((N : ℝ) + 1) / 2 := by
  rw [unifStdMeasure_def, TauCeti.Probability.integral_intCast_uniformOn_Icc (by exact_mod_cast hN)]
  push_cast; ring

/-- Variance of `Int.cast` under `unifStdMeasure N`: `Var[Y] = (N ^ 2 - 1) / 12`. -/
lemma variance_intCast_unifStd {N : ℕ} (hN : 1 ≤ N) :
    Var[Int.cast; unifStdMeasure N] = ((N : ℝ) ^ 2 - 1) / 12 := by
  rw [unifStdMeasure_def, TauCeti.Probability.variance_intCast_uniformOn_Icc (by exact_mod_cast hN)]
  push_cast; ring

/-- Almost every sample of `unifStdMeasure N` lies in `Set.Icc 1 N`. -/
lemma ae_mem_Icc_unifStd (N : ℕ) : ∀ᵐ k : ℤ ∂unifStdMeasure N, k ∈ Set.Icc (1 : ℤ) N := by
  rw [ae_iff, unifStdMeasure_def, ← uniformOn_inter_self (Set.finite_Icc (1 : ℤ) N)]
  rw [show Set.Icc (1 : ℤ) N ∩ {k : ℤ | k ∉ Set.Icc (1 : ℤ) N} = ∅ by ext; simp, measure_empty]

/-- Under `unifStdMeasure N`, `|(k : ℝ)| ≤ N` almost surely. -/
lemma ae_abs_intCast_le_unifStd (N : ℕ) : ∀ᵐ k : ℤ ∂unifStdMeasure N, |(k : ℝ)| ≤ N := by
  filter_upwards [ae_mem_Icc_unifStd N] with k hk
  rw [Set.mem_Icc] at hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  rw [abs_of_nonneg (by linarith)]; exact_mod_cast hk.2

/-- When `a ≠ 0`, `unifAffineMeasure N a b` equals `uniformOn` on the image of `Set.Icc 1 N`. -/
lemma uniformOn_setImage_eq_unifAffineMeasure {N : ℕ} {a b : ℝ} (ha : a ≠ 0) :
    uniformOn ((fun k : ℤ ↦ a * (k : ℝ) + b) '' Set.Icc (1 : ℤ) N) = unifAffineMeasure N a b := by
  rw [unifAffineMeasure_def, unifStdMeasure_def]; symm
  refine Set.BijOn.map_uniformOn ⟨fun _ hk ↦ ⟨_, hk, rfl⟩,
    fun _ _ _ _ hEq ↦ Int.cast_injective (mul_left_cancel₀ ha (by linarith)), ?_⟩
  rintro _ ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

/-- When `a ≠ 0`, `unifAffineMeasure N a b` equals `uniformOn` on
`Finset.image (fun k : ℤ ↦ a * (k : ℝ) + b) (Finset.Icc 1 N)`. -/
lemma uniformOn_image_eq_unifAffineMeasure [DecidableEq ℝ] {N : ℕ} {a b : ℝ} (ha : a ≠ 0) :
    uniformOn ((Finset.image (fun k : ℤ ↦ a * (k : ℝ) + b) (Finset.Icc (1 : ℤ) N) : Finset ℝ) :
        Set ℝ) = unifAffineMeasure N a b := by
  rw [Finset.coe_image, Finset.coe_Icc]; exact uniformOn_setImage_eq_unifAffineMeasure ha

/-- Equivalence between `HasLaw X (unifAffineMeasure N a b) P` and `HasLaw` for the uniform
counting measure on `Finset.image (fun k : ℤ ↦ a * (k : ℝ) + b) (Finset.Icc 1 N)`. -/
lemma hasLaw_unifAffineMeasure_iff_uniformOn_image {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [DecidableEq ℝ] {X : Ω → ℝ} {N : ℕ} {a b : ℝ} (ha : a ≠ 0) :
    HasLaw X (unifAffineMeasure N a b) P ↔ HasLaw X (uniformOn ((Finset.image
      (fun k : ℤ ↦ a * (k : ℝ) + b) (Finset.Icc (1 : ℤ) N) : Finset ℝ) : Set ℝ)) P :=
  uniformOn_image_eq_unifAffineMeasure ha ▸ Iff.rfl

/-- Equivalence between `HasLaw X (unifAffineMeasure N a b) P` and `HasLaw` for the uniform
counting measure on `(fun k : ℤ ↦ a * (k : ℝ) + b) '' Set.Icc 1 N`. -/
lemma hasLaw_unifAffineMeasure_iff_uniformOn_setImage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {N : ℕ} {a b : ℝ} (ha : a ≠ 0) :
    HasLaw X (unifAffineMeasure N a b) P ↔
      HasLaw X (uniformOn ((fun k : ℤ ↦ a * (k : ℝ) + b) '' Set.Icc (1 : ℤ) N)) P :=
  uniformOn_setImage_eq_unifAffineMeasure ha ▸ Iff.rfl

/-- Normalization `Y := (X - b) / a` maps `HasLaw X (unifAffineMeasure N a b) P` to the real-cast
standard discrete uniform law `(unifStdMeasure N).map Int.cast`. -/
lemma hasLaw_div_sub_of_hasLaw_unifAffineMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {N : ℕ} {a b : ℝ} (ha : a ≠ 0)
    (hX : HasLaw X (unifAffineMeasure N a b) P) :
    HasLaw (fun ω ↦ (X ω - b) / a) ((unifStdMeasure N).map Int.cast) P := by
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun ω ↦ (X ω - b) / a) = (fun x : ℝ ↦ (x - b) / a) ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX.aemeasurable, hX.map_eq,
    unifAffineMeasure_def, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (by fun_prop)]
  congr 1 with k; simp [field]

end DiscreteUniformMeasures

section LogPartitionAndAsymptotics

/-- The log-partition function `u(λ) = log ((1 / N) ∑_{k=1}^N exp (λ k))` of `unifStdMeasure N`. -/
def unifLogPart (N : ℕ) (lam : ℝ) : ℝ := cgf (Int.cast : ℤ → ℝ) (unifStdMeasure N) lam

/-- Unfolding lemma for `unifLogPart`. -/
lemma unifLogPart_def (N : ℕ) (lam : ℝ) :
    unifLogPart N lam = cgf (Int.cast : ℤ → ℝ) (unifStdMeasure N) lam := rfl

/-- At `λ = 0`, `unifLogPart N 0 = 0`. -/
@[simp]
lemma unifLogPart_zero (N : ℕ) : unifLogPart N 0 = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [unifLogPart_def, unifStdMeasure_def]
  · have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN
    exact cgf_zero

/-- Explicit sum formula for `unifLogPart N lam`. -/
lemma unifLogPart_eq_log_sum (N : ℕ) (lam : ℝ) :
    unifLogPart N lam =
      Real.log ((N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc (1 : ℤ) N, Real.exp (lam * (k : ℝ))) := by
  rw [unifLogPart_def, cgf, mgf, integral_unifStd, smul_eq_mul]

/-- Away from `λ = 0`, `unifLogPart N lam` evaluates via the finite geometric sum. -/
lemma unifLogPart_eq_add_log_of_ne_zero {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : lam ≠ 0) :
    unifLogPart N lam =
      lam + Real.log ((Real.exp (lam * N) - 1) / (N * (Real.exp lam - 1))) := by
  rw [unifLogPart_def, unifStdMeasure_def,
    TauCeti.Probability.cgf_intCast_uniformOn_Icc (by exact_mod_cast hN) hlam]
  push_cast; ring_nf

/-- All exponential moments of `Int.cast` under `unifStdMeasure N` are finite. -/
@[simp]
lemma integrableExpSet_intCast_unifStd (N : ℕ) :
    integrableExpSet (Int.cast : ℤ → ℝ) (unifStdMeasure N) = Set.univ :=
  TauCeti.Probability.integrableExpSet_intCast_uniformOn_Icc 1 N

/-- The log-partition function `unifLogPart N` is `C^∞` on `ℝ`. -/
lemma contDiff_unifLogPart (N : ℕ) : ContDiff ℝ ⊤ (unifLogPart N) := by
  rw [← contDiffOn_univ]
  exact (analyticOnNhd_cgf.mono
    (by rw [integrableExpSet_intCast_unifStd, interior_univ])).contDiffOn uniqueDiffOn_univ

/-- Centered-CGF exponential integrability, `o(λ^2)` growth, sub-Gaussianity, and second-derivative
asymptotics for `unifStdMeasure N` (`N ≥ 1`), via `asymptInf_bounded`. -/
lemma asymptInf_unifStd {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    integrableExpSet (fun k : ℤ ↦ (k : ℝ) - (unifStdMeasure N)[Int.cast])
        (unifStdMeasure N) = Set.univ ∧
      Tendsto (fun lam ↦ centeredCGF (Int.cast : ℤ → ℝ) (unifStdMeasure N) lam / lam ^ 2)
        (atBot ⊔ atTop) (𝓝 0) ∧
      IsSubgaussian (Int.cast : ℤ → ℝ) (unifStdMeasure N) ∧
      Tendsto (iteratedDeriv 2 (gFun (Int.cast : ℤ → ℝ) (unifStdMeasure N) s))
        (atBot ⊔ atTop) (𝓝 s) :=
  have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN
  asymptInf_bounded (by fun_prop) ⟨N, ae_abs_intCast_le_unifStd N⟩ s

/-- Centered CGF of `Int.cast` under `unifStdMeasure N` in terms of `unifLogPart`. -/
lemma centeredCGF_unifStd {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    centeredCGF (Int.cast : ℤ → ℝ) (unifStdMeasure N) lam =
      unifLogPart N lam - lam * (((N : ℝ) + 1) / 2) := by
  have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN
  rw [centeredCGF_eq_cgf_sub (by rw [integrableExpSet_intCast_unifStd]; trivial),
    unifLogPart_def, integral_intCast_unifStd hN]

/-- Discrepancy function `g_{σ,N}(λ)` of `unifStdMeasure N` in terms of `unifLogPart`. -/
lemma gFun_unifStd {N : ℕ} (hN : 1 ≤ N) (s lam : ℝ) :
    gFun (Int.cast : ℤ → ℝ) (unifStdMeasure N) s lam =
      1 / 2 * lam ^ 2 * s - unifLogPart N lam + lam * (((N : ℝ) + 1) / 2) := by
  rw [gFun_def, centeredCGF_unifStd hN]; ring

end LogPartitionAndAsymptotics

section TiltedUniformFamily

/-- The exponential-family tilted distribution `P_λ` on `{1, ..., N}` with parameter `λ`. -/
def unifTilted (N : ℕ) (lam : ℝ) : Measure ℤ :=
  (unifStdMeasure N).tilted (fun k : ℤ ↦ lam * (k : ℝ))

/-- Unfolding lemma for `unifTilted`. -/
lemma unifTilted_def (N : ℕ) (lam : ℝ) :
    unifTilted N lam = (unifStdMeasure N).tilted (fun k : ℤ ↦ lam * (k : ℝ)) := rfl

private lemma unifTilted_zero_nat (t : ℝ) : unifTilted 0 t = 0 := by
  rw [Measure.ext_iff_singleton]; intro k
  have h0 : unifStdMeasure 0 = 0 := TauCeti.Probability.uniformOn_Icc_int_of_lt (by omega)
  simp [unifTilted_def, h0]

/-- For `N ≥ 1`, `unifTilted N lam` is a probability measure. -/
lemma isProbabilityMeasure_unifTilted {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    IsProbabilityMeasure (unifTilted N lam) :=
  have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN
  isProbabilityMeasure_tilted (integrable_unifStd N _)

/-- At `λ = 0`, `unifTilted N 0` reduces to `unifStdMeasure N` for `N ≥ 1`. -/
@[simp]
lemma unifTilted_zero {N : ℕ} (hN : 1 ≤ N) : unifTilted N 0 = unifStdMeasure N :=
  have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN
  by simp [unifTilted_def]

/-- Every function on `ℤ` is integrable against `unifTilted N lam`. -/
lemma integrable_unifTilted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (lam : ℝ) (g : ℤ → E) : Integrable g (unifTilted N lam) := by
  rw [unifTilted_def, integrable_tilted_iff (integrable_unifStd N _)]; exact integrable_unifStd N _

/-- Explicit point-mass formula `P_λ({k}) = exp(λ k) / ∑_{j=1}^N exp(λ j)` for `k ∈ [1, N]`. -/
lemma unifTilted_apply_singleton (N : ℕ) (lam : ℝ) (k : ℤ) :
    (unifTilted N lam) {k} = if k ∈ Set.Icc (1 : ℤ) N then ENNReal.ofReal
      (Real.exp (lam * (k : ℝ)) / ∑ j ∈ Finset.Icc (1 : ℤ) N, Real.exp (lam * (j : ℝ))) else 0 := by
  rw [unifTilted_def, tilted_apply_eq_ofReal_integral' _ (measurableSet_singleton k),
    Measure.restrict_singleton (unifStdMeasure N) k, integral_smul_measure, integral_dirac,
    smul_eq_mul]
  by_cases hk : k ∈ Set.Icc (1 : ℤ) N
  · have hN1 : 1 ≤ N := by exact_mod_cast (hk.1.trans hk.2)
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hk_meas : (unifStdMeasure N {k}).toReal = (N : ℝ)⁻¹ := by
      rw [unifStdMeasure_def, TauCeti.Probability.uniformOn_Icc_int_apply_singleton]
      simp only [hk, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]; congr 2; omega
    simp only [hk, ↓reduceIte, hk_meas, integral_unifStd, smul_eq_mul]; congr 1; field_simp [hN0]
  · simp [unifStdMeasure_def, TauCeti.Probability.uniformOn_Icc_int_apply_singleton, hk]

/-- Real-valued point-mass formula for `unifTilted N lam`. -/
lemma unifTilted_real_apply_singleton (N : ℕ) (lam : ℝ) (k : ℤ) :
    (unifTilted N lam).real {k} = if k ∈ Set.Icc (1 : ℤ) N then
      Real.exp (lam * (k : ℝ)) / ∑ j ∈ Finset.Icc (1 : ℤ) N, Real.exp (lam * (j : ℝ)) else 0 := by
  rw [measureReal_def, unifTilted_apply_singleton]
  split_ifs with hk
  · exact ENNReal.toReal_ofReal (by positivity)
  · simp

/-- Symmetry of tilted point masses: `P_{-λ}({k}) = P_λ({N + 1 - k})`. -/
lemma unifTilted_neg_apply_singleton (N : ℕ) (lam : ℝ) (k : ℤ) :
    (unifTilted N (-lam)) {k} = (unifTilted N lam) {(N : ℤ) + 1 - k} := by
  have hiff : k ∈ Set.Icc (1 : ℤ) N ↔ (N : ℤ) + 1 - k ∈ Set.Icc (1 : ℤ) N := by
    simp only [Set.mem_Icc]; omega
  rw [unifTilted_apply_singleton, unifTilted_apply_singleton]
  by_cases hk : k ∈ Set.Icc (1 : ℤ) N
  · simp only [hk, hiff.mp hk, ↓reduceIte]; congr 1
    have hsum : ∑ j ∈ Finset.Icc (1 : ℤ) N, Real.exp ((-lam) * (j : ℝ)) =
        Real.exp (-(lam * ((N : ℝ) + 1))) *
          ∑ j ∈ Finset.Icc (1 : ℤ) N, Real.exp (lam * (j : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ (N : ℤ) + 1 - j)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨(N : ℤ) + 1 - j, by simp only [Finset.mem_Icc] at hj ⊢; omega, by ring⟩)
        (fun j _ ↦ by rw [← Real.exp_add]; congr 1; push_cast; ring)
    have hnum : Real.exp ((-lam) * (k : ℝ)) = Real.exp (-(lam * ((N : ℝ) + 1))) *
        Real.exp (lam * (((N : ℤ) + 1 - k : ℤ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hnum, hsum, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  · simp [hk, mt hiff.mpr hk]

/-- Measure-level symmetry identity: `P_{-λ} = (P_λ).map (k ↦ N + 1 - k)`. -/
lemma unifTilted_neg_eq_map (N : ℕ) (lam : ℝ) :
    unifTilted N (-lam) = (unifTilted N lam).map (fun k : ℤ ↦ (N : ℤ) + 1 - k) := by
  rw [Measure.ext_iff_singleton]; intro k
  have hpre : (fun j : ℤ ↦ (N : ℤ) + 1 - j) ⁻¹' {k} = {(N : ℤ) + 1 - k} := by ext; simp; omega
  rw [Measure.map_apply measurable_from_top (measurableSet_singleton k), hpre]
  exact unifTilted_neg_apply_singleton N lam k

/-- Expectation symmetry identity: `E[Z_{-λ}] = N + 1 - E[Z_λ]` for `N ≥ 1`. -/
lemma integral_unifTilted_neg {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    ∫ k : ℤ, (k : ℝ) ∂unifTilted N (-lam) = (N : ℝ) + 1 - ∫ k : ℤ, (k : ℝ) ∂unifTilted N lam := by
  have : IsProbabilityMeasure (unifTilted N lam) := isProbabilityMeasure_unifTilted hN lam
  rw [unifTilted_neg_eq_map, integral_map (by fun_prop) (by fun_prop),
    show (fun k : ℤ ↦ (((N : ℤ) + 1 - k : ℤ) : ℝ)) = fun k : ℤ ↦ ((N : ℝ) + 1) - (k : ℝ) by
      ext; push_cast; ring,
    integral_sub (integrable_const _) (integrable_unifTilted N lam _), integral_const,
    probReal_univ, smul_eq_mul, one_mul]

/-- Variance symmetry identity: `Var[Z_{-λ}] = Var[Z_λ]`. -/
lemma variance_unifTilted_neg (N : ℕ) (lam : ℝ) :
    Var[Int.cast; unifTilted N (-lam)] = Var[Int.cast; unifTilted N lam] := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [unifTilted_zero_nat (-lam), unifTilted_zero_nat lam]
  · have : IsProbabilityMeasure (unifTilted N lam) := isProbabilityMeasure_unifTilted hN lam
    rw [unifTilted_neg_eq_map, variance_map (by fun_prop) (by fun_prop),
      show (Int.cast ∘ fun k : ℤ ↦ (N : ℤ) + 1 - k) = fun k : ℤ ↦ ((N : ℝ) + 1) - (k : ℝ) by
        ext; simp,
      variance_const_sub (by fun_prop)]

/-- Moment derivative identity: `(d/dλ) E[Z_λ^m] = E[Z_λ^{m+1}] - E[Z_λ^m] E[Z_λ]`. -/
lemma hasDerivAt_integral_pow_unifTilted (N : ℕ) (m : ℕ) (lam : ℝ) :
    HasDerivAt (fun t ↦ ∫ k : ℤ, (k : ℝ) ^ m ∂unifTilted N t)
      ((∫ k : ℤ, (k : ℝ) ^ (m + 1) ∂unifTilted N lam) -
        (∫ k : ℤ, (k : ℝ) ^ m ∂unifTilted N lam) * (∫ k : ℤ, (k : ℝ) ∂unifTilted N lam)) lam := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp_rw [unifTilted_zero_nat, integral_zero_measure, mul_zero, sub_self]
    exact hasDerivAt_const lam 0
  · have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN
    have hmem : lam ∈ interior (integrableExpSet (Int.cast : ℤ → ℝ) (unifStdMeasure N)) := by
      rw [integrableExpSet_intCast_unifStd, interior_univ]; trivial
    have heq (t : ℝ) (n : ℕ) : ∫ k : ℤ, (k : ℝ) ^ n ∂unifTilted N t =
        (∫ k : ℤ, (k : ℝ) ^ n * Real.exp (t * (k : ℝ)) ∂unifStdMeasure N) /
          mgf (Int.cast : ℤ → ℝ) (unifStdMeasure N) t := by
      rw [unifTilted_def, integral_tilted_mul_eq_mgf, ← integral_div]
      congr 1 with k; simp only [smul_eq_mul]; ring
    have hmgf_ne : mgf (Int.cast : ℤ → ℝ) (unifStdMeasure N) lam ≠ 0 :=
      (mgf_pos (integrable_unifStd N _)).ne'
    rw [show (fun t ↦ ∫ k : ℤ, (k : ℝ) ^ m ∂unifTilted N t) =
        fun t ↦ (∫ k : ℤ, (k : ℝ) ^ m * Real.exp (t * (k : ℝ)) ∂unifStdMeasure N) /
          mgf (Int.cast : ℤ → ℝ) (unifStdMeasure N) t from funext fun t ↦ heq t m]
    refine ((hasDerivAt_integral_pow_mul_exp_real hmem m).div
      (hasDerivAt_mgf hmem) hmgf_ne).congr_deriv ?_
    rw [heq lam (m + 1), heq lam m, show ∫ k : ℤ, (k : ℝ) ∂unifTilted N lam =
      (∫ k : ℤ, (k : ℝ) * Real.exp (lam * (k : ℝ)) ∂unifStdMeasure N) /
        mgf (Int.cast : ℤ → ℝ) (unifStdMeasure N) lam by simpa using heq lam 1]
    field_simp [hmgf_ne]

/-- First derivative of `unifLogPart N` equals the expectation under `unifTilted N lam`. -/
lemma deriv_unifLogPart {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    deriv (unifLogPart N) lam = ∫ k : ℤ, (k : ℝ) ∂unifTilted N lam :=
  have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN
  (integral_tilted_mul_self (by rw [integrableExpSet_intCast_unifStd, interior_univ]; trivial)).symm

/-- Second derivative of `unifLogPart N` equals the variance under `unifTilted N lam`. -/
lemma iteratedDeriv_two_unifLogPart {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    iteratedDeriv 2 (unifLogPart N) lam = Var[Int.cast; unifTilted N lam] :=
  have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN
  (variance_tilted_mul (by rw [integrableExpSet_intCast_unifStd, interior_univ]; trivial)).symm

/-- Second derivative of `gFun (Int.cast) (unifStdMeasure N) s` equals `s - Var[Z_λ]`. -/
lemma iteratedDeriv_two_gFun_unifStd {N : ℕ} (hN : 1 ≤ N) (s lam : ℝ) :
    iteratedDeriv 2 (gFun (Int.cast : ℤ → ℝ) (unifStdMeasure N) s) lam =
      s - Var[Int.cast; unifTilted N lam] := by
  have hfn : centeredCGF (Int.cast : ℤ → ℝ) (unifStdMeasure N) =
      unifLogPart N - fun t ↦ t * (((N : ℝ) + 1) / 2) := funext (centeredCGF_unifStd hN)
  have hlin : iteratedDeriv 2 (fun t : ℝ ↦ t * (((N : ℝ) + 1) / 2)) lam = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun t : ℝ ↦ t * (((N : ℝ) + 1) / 2)) =
      fun _ ↦ ((N : ℝ) + 1) / 2 from funext fun _ ↦ by simp, deriv_const]
  have hlin_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t * (((N : ℝ) + 1) / 2)) lam :=
    (contDiff_id.mul contDiff_const).contDiffAt
  have hsub := iteratedDeriv_sub ((contDiff_unifLogPart N).contDiffAt.of_le (by simp)) hlin_cd
    (x := lam)
  dsimp only at hsub
  rw [iteratedDeriv_two_gFun (asymptInf_unifStd hN s).1 s lam, hfn, hsub, hlin, sub_zero,
    iteratedDeriv_two_unifLogPart hN lam]

/-- Derivative of `t ↦ Var[Int.cast; unifTilted N t]` equals the third central moment of
`unifTilted N lam`. -/
lemma hasDerivAt_variance_unifTilted {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    HasDerivAt (fun t ↦ Var[Int.cast; unifTilted N t])
      (∫ k : ℤ, ((k : ℝ) - ∫ j : ℤ, (j : ℝ) ∂unifTilted N lam) ^ 3 ∂unifTilted N lam) lam := by
  have hvar (t : ℝ) : Var[Int.cast; unifTilted N t] =
      (∫ k : ℤ, (k : ℝ) ^ 2 ∂unifTilted N t) - (∫ k : ℤ, (k : ℝ) ∂unifTilted N t) ^ 2 := by
    have : IsProbabilityMeasure (unifTilted N t) := isProbabilityMeasure_unifTilted hN t
    have hmem : MemLp (Int.cast : ℤ → ℝ) 2 (unifTilted N t) :=
      memLp_tilted_mul (by rw [integrableExpSet_intCast_unifStd N, interior_univ]; trivial) 2
    simpa using variance_eq_sub hmem
  have hd1' : HasDerivAt (fun t ↦ ∫ k : ℤ, (k : ℝ) ∂unifTilted N t)
      ((∫ k : ℤ, (k : ℝ) ^ 2 ∂unifTilted N lam) - (∫ k : ℤ, (k : ℝ) ∂unifTilted N lam) ^ 2)
      lam := by simpa [pow_one, sq] using hasDerivAt_integral_pow_unifTilted N 1 lam
  rw [show (fun t ↦ Var[Int.cast; unifTilted N t]) = fun t ↦
      (∫ k : ℤ, (k : ℝ) ^ 2 ∂unifTilted N t) - (∫ k : ℤ, (k : ℝ) ∂unifTilted N t) ^ 2 from
    funext hvar]
  refine ((hasDerivAt_integral_pow_unifTilted N 2 lam).sub (hd1'.pow 2)).congr_deriv ?_
  set μ := ∫ j : ℤ, (j : ℝ) ∂unifTilted N lam
  have : IsProbabilityMeasure (unifTilted N lam) := isProbabilityMeasure_unifTilted hN lam
  have hi3 := integrable_unifTilted N lam (fun k : ℤ ↦ (k : ℝ) ^ 3)
  have hi2 := (integrable_unifTilted N lam (fun k : ℤ ↦ (k : ℝ) ^ 2)).const_mul (3 * μ)
  have hi1 := (integrable_unifTilted N lam (fun k : ℤ ↦ (k : ℝ))).const_mul (3 * μ ^ 2)
  have hrhs : ∫ k : ℤ, ((k : ℝ) - μ) ^ 3 ∂unifTilted N lam =
      (∫ k : ℤ, (k : ℝ) ^ 3 ∂unifTilted N lam) -
        3 * μ * (∫ k : ℤ, (k : ℝ) ^ 2 ∂unifTilted N lam) + 2 * μ ^ 3 := by
    rw [show (fun k : ℤ ↦ ((k : ℝ) - μ) ^ 3) = fun k : ℤ ↦
        ((k : ℝ) ^ 3 - 3 * μ * (k : ℝ) ^ 2) + (3 * μ ^ 2 * (k : ℝ) - μ ^ 3) by ext k; ring,
      integral_add (integrable_unifTilted N lam _) (integrable_unifTilted N lam _),
      integral_sub hi3 hi2, integral_sub hi1 (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  rw [hrhs]; simp only [Nat.add_one_sub_one, pow_one]; ring

/-- Third derivative of `unifLogPart N` equals the third central moment of `unifTilted N lam`. -/
lemma iteratedDeriv_three_unifLogPart {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    iteratedDeriv 3 (unifLogPart N) lam =
      ∫ k : ℤ, ((k : ℝ) - ∫ j : ℤ, (j : ℝ) ∂unifTilted N lam) ^ 3 ∂unifTilted N lam := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (unifLogPart N) =
      fun t ↦ Var[Int.cast; unifTilted N t] from funext (iteratedDeriv_two_unifLogPart hN)]
  exact (hasDerivAt_variance_unifTilted hN lam).deriv

/-- Lemma `lem:log_partition_moments` (`arxive.tex`, Appendix C): the first three derivatives of
`u(λ)` equal the mean, variance, and third central moment (and `(d/dλ) Var[Z_λ]`) of `Z_λ`. -/
lemma lem_log_partition_moments {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    deriv (unifLogPart N) lam = ∫ k : ℤ, (k : ℝ) ∂unifTilted N lam ∧
      iteratedDeriv 2 (unifLogPart N) lam = Var[Int.cast; unifTilted N lam] ∧
      iteratedDeriv 3 (unifLogPart N) lam =
        ∫ k : ℤ, ((k : ℝ) - ∫ j : ℤ, (j : ℝ) ∂unifTilted N lam) ^ 3 ∂unifTilted N lam ∧
      iteratedDeriv 3 (unifLogPart N) lam = deriv (fun t ↦ Var[Int.cast; unifTilted N t]) lam :=
  ⟨deriv_unifLogPart hN lam, iteratedDeriv_two_unifLogPart hN lam,
    iteratedDeriv_three_unifLogPart hN lam,
    (iteratedDeriv_three_unifLogPart hN lam).trans
      (hasDerivAt_variance_unifTilted hN lam).deriv.symm⟩

/-- Oddness of the third central moment of `unifTilted N` under `λ ↦ -λ`. -/
lemma thirdCentralMoment_unifTilted_neg {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) :
    ∫ k : ℤ, ((k : ℝ) - ∫ j : ℤ, (j : ℝ) ∂unifTilted N (-lam)) ^ 3 ∂unifTilted N (-lam) =
      -(∫ k : ℤ, ((k : ℝ) - ∫ j : ℤ, (j : ℝ) ∂unifTilted N lam) ^ 3 ∂unifTilted N lam) := by
  rw [unifTilted_neg_eq_map, integral_map (by fun_prop) (by fun_prop),
    ← unifTilted_neg_eq_map, integral_unifTilted_neg hN,
    show (fun k : ℤ ↦ ((((N : ℤ) + 1 - k : ℤ) : ℝ) -
        ((N : ℝ) + 1 - ∫ j : ℤ, (j : ℝ) ∂unifTilted N lam)) ^ 3) =
      fun k : ℤ ↦ -(((k : ℝ) - ∫ j : ℤ, (j : ℝ) ∂unifTilted N lam) ^ 3) by ext; push_cast; ring,
    integral_neg]

/-- The third central moment of `Int.cast` under `unifStdMeasure N` vanishes (`κ_3[Y] = 0`). -/
lemma thirdCentralMoment_intCast_unifStd {N : ℕ} (hN : 1 ≤ N) :
    ∫ k : ℤ, ((k : ℝ) - ∫ j : ℤ, (j : ℝ) ∂unifStdMeasure N) ^ 3 ∂unifStdMeasure N = 0 := by
  have h0 := thirdCentralMoment_unifTilted_neg hN 0
  rw [neg_zero, unifTilted_zero hN] at h0; linarith

end TiltedUniformFamily

section NegativityThirdDeriv

private def hAux (s : ℝ) : ℝ := Real.log (Real.exp s - 1)
private def hAux1 (s : ℝ) : ℝ := Real.exp s / (Real.exp s - 1)
private def hAux2 (s : ℝ) : ℝ := -Real.exp s / (Real.exp s - 1) ^ 2
private def hAux3 (s : ℝ) : ℝ := -Real.exp s * (1 + Real.exp s) / (1 - Real.exp s) ^ 3

private lemma hasDerivAt_hAux {s : ℝ} (hs : 0 < s) : HasDerivAt hAux (hAux1 s) s :=
  ((Real.hasDerivAt_exp s).sub_const 1).log (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'

private lemma hasDerivAt_hAux1 {s : ℝ} (hs : 0 < s) : HasDerivAt hAux1 (hAux2 s) s := by
  have hexp : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  refine ((Real.hasDerivAt_exp s).fun_div ((Real.hasDerivAt_exp s).sub_const 1)
    hexp).congr_deriv (by simp only [hAux2]; ring)

private lemma hasDerivAt_hAux2 {s : ℝ} (hs : 0 < s) : HasDerivAt hAux2 (hAux3 s) s := by
  have hexp : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  have h1exp : 1 - Real.exp s ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hs]
  refine (((Real.hasDerivAt_exp s).fun_neg).fun_div
    (((Real.hasDerivAt_exp s).sub_const 1).fun_pow 2) (pow_ne_zero 2 hexp)).congr_deriv ?_
  simp only [hAux3]; field_simp [hexp, h1exp]; ring

private lemma hasDerivAt_mul_left {f : ℝ → ℝ} {f' c t : ℝ} (hf : HasDerivAt f f' (c * t)) :
    HasDerivAt (fun x ↦ f (c * x)) (c * f') t := by
  simpa [Function.comp_def, id, mul_comm] using hf.comp t ((hasDerivAt_id t).const_mul c)

private lemma unifLogPart_eq_hAux {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    unifLogPart N t = -Real.log N + t + hAux ((N : ℝ) * t) - hAux t := by
  have hNpos : (0 : ℝ) < N := by positivity
  have h1 : 0 < Real.exp ((N : ℝ) * t) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hNpos ht))
  have h2 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  rw [unifLogPart_eq_add_log_of_ne_zero hN ht.ne', hAux, hAux, mul_comm t (N : ℝ),
    Real.log_div h1.ne' (mul_pos hNpos h2).ne', Real.log_mul hNpos.ne' h2.ne']; ring

/-- Closed-form third derivative of `unifLogPart N` on `(0, ∞)` (`arxive.tex:817`). -/
lemma iteratedDeriv_three_unifLogPart_eq {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 3 (unifLogPart N) lam =
      -(N : ℝ) ^ 3 * Real.exp (lam * N) * (1 + Real.exp (lam * N)) /
          (1 - Real.exp (lam * N)) ^ 3 +
        Real.exp lam * (1 + Real.exp lam) / (1 - Real.exp lam) ^ 3 := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by positivity
  have hd1 : ∀ t ∈ Ioi (0 : ℝ),
      deriv (unifLogPart N) t = 1 + (N : ℝ) * hAux1 ((N : ℝ) * t) - hAux1 t := fun t ht ↦ by
    rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioi.mem_nhds ht)
      fun _ hx ↦ unifLogPart_eq_hAux hN1 hx)]
    exact ((((hasDerivAt_id t).const_add (-Real.log N)).fun_add
      (hasDerivAt_mul_left (hasDerivAt_hAux (mul_pos hNpos ht)))).fun_sub
      (hasDerivAt_hAux ht)).deriv
  have hd2 : ∀ t ∈ Ioi (0 : ℝ),
      iteratedDeriv 2 (unifLogPart N) t = (N : ℝ) ^ 2 * hAux2 ((N : ℝ) * t) - hAux2 t :=
    fun t (ht : 0 < t) ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioi.mem_nhds ht) hd1)]
    simpa [mul_assoc, sq] using
      ((((hasDerivAt_mul_left (hasDerivAt_hAux1 (mul_pos hNpos ht))).const_mul (N : ℝ)).const_add
        (1 : ℝ)).fun_sub (hasDerivAt_hAux1 ht)).deriv
  rw [iteratedDeriv_succ,
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioi.mem_nhds hlam) hd2)]
  have hd := (((hasDerivAt_mul_left (hasDerivAt_hAux2 (mul_pos hNpos hlam))).const_mul
    ((N : ℝ) ^ 2)).fun_sub (hasDerivAt_hAux2 hlam)).deriv
  simp only [hAux3] at hd; rw [hd, mul_comm lam (N : ℝ)]; ring

private def dAux (u : ℝ) : ℝ := u * (Real.cosh u + 2) - 3 * Real.sinh u

private lemma pos_of_deriv_pos {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (hpos : ∀ x > 0, 0 < f' x) : ∀ x > 0, 0 < f x := by
  have hs : StrictMonoOn f (Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt)
    fun x hx ↦ by rw [interior_Ici, mem_Ioi] at hx; exact hpos x hx
  exact fun x hx ↦ h0 ▸ hs (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx

private lemma dAux_pos {u : ℝ} (hu : 0 < u) : 0 < dAux u := by
  let d1 : ℝ → ℝ := fun x ↦ x * Real.sinh x - 2 * Real.cosh x + 2
  let d2 : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hd2 : ∀ x > 0, 0 < d2 x := pos_of_deriv_pos
    (fun x ↦ (((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
      (Real.hasDerivAt_sinh x)).congr_deriv (by simp [id]))
    (by simp [d2]) fun x hx ↦ mul_pos hx (Real.sinh_pos_iff.mpr hx)
  have hd1 : ∀ x > 0, 0 < d1 x := pos_of_deriv_pos
    (fun x ↦ ((((hasDerivAt_id x).fun_mul (Real.hasDerivAt_sinh x)).fun_sub
      ((Real.hasDerivAt_cosh x).const_mul 2)).add_const 2).congr_deriv (by simp [d2]; ring))
    (by simp [d1]) hd2
  exact pos_of_deriv_pos
    (fun x ↦ (((hasDerivAt_id x).fun_mul ((Real.hasDerivAt_cosh x).add_const 2)).fun_sub
      ((Real.hasDerivAt_sinh x).const_mul 3)).congr_deriv (by simp [d1]; ring))
    (by simp) hd1 u hu

private def phiAux (s : ℝ) : ℝ := 2 * s ^ 3 * Real.cosh s / Real.sinh s ^ 3

private lemma phiAux_eq_cube_mul_hAux3 {s : ℝ} (hs : 0 < s) :
    phiAux s = (2 * s) ^ 3 * hAux3 (2 * s) := by
  have hes : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have h1exp : 1 - Real.exp (2 * s) ≠ 0 := by
    linarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * s)]
  have hsinh : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs).ne'
  have hexp2 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add, two_mul]
  have hcore : hAux3 (2 * s) = Real.cosh s / (4 * Real.sinh s ^ 3) := by
    rw [hAux3, Real.cosh_eq, Real.sinh_eq, hexp2, Real.exp_neg,
      div_eq_div_iff (pow_ne_zero 3 (by rw [← hexp2]; exact h1exp)) (mul_ne_zero four_ne_zero
        (by rw [← Real.exp_neg, ← Real.sinh_eq]; exact pow_ne_zero 3 hsinh))]
    field_simp [hes]; ring
  rw [phiAux, hcore]; field_simp [hsinh]; ring

private lemma phiAux_strictAntiOn_Ioi : StrictAntiOn phiAux (Ioi 0) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi 0)
  · intro s (hs : 0 < s)
    exact (((continuousAt_const.mul (continuousAt_id.pow 3)).mul
      Real.continuous_cosh.continuousAt).div (Real.continuous_sinh.continuousAt.pow 3)
        (pow_ne_zero 3 (Real.sinh_pos_iff.mpr hs).ne')).continuousWithinAt
  · intro s hs; rw [interior_Ioi, mem_Ioi] at hs
    have hnum : HasDerivAt (fun x ↦ 2 * x ^ 3 * Real.cosh x)
        ((2 * (3 * s ^ 2)) * Real.cosh s + (2 * s ^ 3) * Real.sinh s) s := by
      simpa using ((hasDerivAt_pow 3 s).const_mul 2).fun_mul (Real.hasDerivAt_cosh s)
    have hden : HasDerivAt (fun x ↦ Real.sinh x ^ 3) (3 * Real.sinh s ^ 2 * Real.cosh s) s := by
      simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_sinh s).fun_pow 3
    exact (hnum.fun_div hden (pow_ne_zero 3 (Real.sinh_pos_iff.mpr hs).ne')).hasDerivWithinAt
  · intro s hs; rw [interior_Ioi, mem_Ioi] at hs
    have hsinh_pos : 0 < Real.sinh s := Real.sinh_pos_iff.mpr hs
    have hnum_neg : ((2 * (3 * s ^ 2)) * Real.cosh s + (2 * s ^ 3) * Real.sinh s) *
        Real.sinh s ^ 3 - (2 * s ^ 3 * Real.cosh s) * (3 * Real.sinh s ^ 2 * Real.cosh s) =
        -(s ^ 2 * dAux (2 * s)) * Real.sinh s ^ 2 := by
      simp only [dAux, Real.cosh_two_mul, Real.sinh_two_mul]
      linear_combination -(4 * s ^ 3 * Real.sinh s ^ 2) * Real.cosh_sq_sub_sinh_sq s
    rw [show (((2 * (3 * s ^ 2)) * Real.cosh s + (2 * s ^ 3) * Real.sinh s) * Real.sinh s ^ 3 -
          (2 * s ^ 3 * Real.cosh s) * (3 * Real.sinh s ^ 2 * Real.cosh s)) / (Real.sinh s ^ 3) ^ 2
        = -(s ^ 2 * dAux (2 * s)) / Real.sinh s ^ 4 by
      rw [hnum_neg]; have hne := hsinh_pos.ne'; field_simp [hne]]
    exact div_neg_of_neg_of_pos
      (neg_neg_of_pos (mul_pos (sq_pos_of_pos hs) (dAux_pos (by linarith))))
      (pow_pos hsinh_pos 4)

/-- Strict negativity of `iteratedDeriv 3 (unifLogPart N) lam` for `N ≥ 2` and `lam > 0`. -/
lemma iteratedDeriv_three_unifLogPart_neg {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 3 (unifLogPart N) lam < 0 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hphi := phiAux_strictAntiOn_Ioi (mem_Ioi.mpr (by positivity))
    (mem_Ioi.mpr (by positivity)) (by nlinarith : lam / 2 < (N : ℝ) * lam / 2)
  rw [phiAux_eq_cube_mul_hAux3 (by positivity), phiAux_eq_cube_mul_hAux3 (by positivity),
    show 2 * ((N : ℝ) * lam / 2) = lam * N by ring, show 2 * (lam / 2) = lam by ring] at hphi
  have hcubed : lam ^ 3 * iteratedDeriv 3 (unifLogPart N) lam =
      (lam * N) ^ 3 * hAux3 (lam * N) - lam ^ 3 * hAux3 lam := by
    rw [iteratedDeriv_three_unifLogPart_eq hN hlam]; simp only [hAux3]; ring
  have hprod : lam ^ 3 * iteratedDeriv 3 (unifLogPart N) lam < 0 := by linarith
  exact ((mul_neg_iff.mp hprod).resolve_right fun h ↦ not_lt_of_gt (pow_pos hlam 3) h.1).2

/-- Lemma `lemma:neg_third_deriv` (`arxive.tex`, Appendix C): for `N ≥ 2` and `λ > 0`, the third
derivative of `u(λ)` satisfies the closed-form formula and is strictly negative; consequently,
`κ_3[Z_λ] < 0`. -/
lemma lemma_neg_third_deriv {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 3 (unifLogPart N) lam =
        -(N : ℝ) ^ 3 * Real.exp (lam * N) * (1 + Real.exp (lam * N)) /
            (1 - Real.exp (lam * N)) ^ 3 +
          Real.exp lam * (1 + Real.exp lam) / (1 - Real.exp lam) ^ 3 ∧
      iteratedDeriv 3 (unifLogPart N) lam < 0 ∧
      ∫ k : ℤ, ((k : ℝ) - ∫ j : ℤ, (j : ℝ) ∂unifTilted N lam) ^ 3 ∂unifTilted N lam < 0 := by
  have hneg := iteratedDeriv_three_unifLogPart_neg hN hlam
  exact ⟨iteratedDeriv_three_unifLogPart_eq hN hlam, hneg,
    by rwa [← iteratedDeriv_three_unifLogPart (by omega : 1 ≤ N) lam]⟩

end NegativityThirdDeriv

section MainTheorem

/-- For `N ≥ 2`, `λ ↦ Var[Z_λ]` is strictly decreasing on `[0, ∞)`. -/
lemma variance_unifTilted_strictAntiOn_Ici {N : ℕ} (hN : 2 ≤ N) :
    StrictAntiOn (fun t ↦ Var[Int.cast; unifTilted N t]) (Ici 0) := by
  have hN1 : 1 ≤ N := by omega
  have hcont : Continuous (fun t ↦ Var[Int.cast; unifTilted N t]) := by
    rw [show (fun t ↦ Var[Int.cast; unifTilted N t]) = iteratedDeriv 2 (unifLogPart N) from
      funext (fun t ↦ (iteratedDeriv_two_unifLogPart hN1 t).symm)]
    exact (contDiff_unifLogPart N).continuous_iteratedDeriv 2 (by simp)
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hcont.continuousOn
    (fun t _ ↦ (hasDerivAt_variance_unifTilted hN1 t).hasDerivWithinAt) fun t ht ↦ ?_
  rw [interior_Ici, mem_Ioi] at ht; rw [← iteratedDeriv_three_unifLogPart hN1 t]
  exact iteratedDeriv_three_unifLogPart_neg hN ht

/-- For `N ≥ 2`, `λ ↦ Var[Z_λ]` is strictly increasing on `(-∞, 0]`. -/
lemma variance_unifTilted_strictMonoOn_Iic {N : ℕ} (hN : 2 ≤ N) :
    StrictMonoOn (fun t ↦ Var[Int.cast; unifTilted N t]) (Iic 0) := by
  intro x hx y hy hxy
  simpa [variance_unifTilted_neg] using variance_unifTilted_strictAntiOn_Ici hN
    (mem_Ici.mpr (neg_nonneg.mpr hy)) (mem_Ici.mpr (neg_nonneg.mpr hx)) (neg_lt_neg hxy)

/-- For `N ≥ 2` and every `λ ≠ 0`, `Var[Z_λ] < Var[Z_0] = Var[Y]`. -/
lemma variance_unifTilted_lt_variance_unifStd {N : ℕ} (hN : 2 ≤ N) {lam : ℝ} (hlam : lam ≠ 0) :
    Var[Int.cast; unifTilted N lam] < Var[Int.cast; unifStdMeasure N] := by
  rcases hlam.lt_or_gt with hlt | hgt
  · simpa [unifTilted_zero (by omega : 1 ≤ N)] using
      variance_unifTilted_strictMonoOn_Iic hN (mem_Iic.mpr hlt.le) (mem_Iic.mpr le_rfl) hlt
  · simpa [unifTilted_zero (by omega : 1 ≤ N)] using
      variance_unifTilted_strictAntiOn_Ici hN (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgt.le) hgt

/-- For `N ≥ 2`, the standard discrete uniform variable `Int.cast` under `unifStdMeasure N` is
strictly sub-Gaussian. -/
lemma isStrictlySubgaussian_intCast_unifStd {N : ℕ} (hN : 2 ≤ N) :
    IsStrictlySubgaussian (Int.cast : ℤ → ℝ) (unifStdMeasure N) := by
  have hN1 : 1 ≤ N := by omega
  have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN1
  set s : ℝ := Var[Int.cast; unifStdMeasure N]
  have hasymp := asymptInf_unifStd hN1 s
  have hno (lam : ℝ) (hlam : lam ≠ 0) :
      iteratedDeriv 2 (gFun (Int.cast : ℤ → ℝ) (unifStdMeasure N) s) lam ≠ 0 := by
    rw [iteratedDeriv_two_gFun_unifStd hN1 s lam]
    exact sub_ne_zero.mpr (variance_unifTilted_lt_variance_unifStd hN hlam).ne'
  have hg_pos := prop01Zeros_no_zero_pos hasymp.1 hasymp.2.1 le_rfl fun t ht ↦ hno t ht.ne'
  have hg_neg := prop01Zeros_no_zero_neg hasymp.1 hasymp.2.1 le_rfl fun t ht ↦ hno t ht.ne
  have hg_all : ∀ lam : ℝ, 0 ≤ gFun (Int.cast : ℤ → ℝ) (unifStdMeasure N) s lam := fun lam ↦ by
    rcases lt_trichotomy lam 0 with hlt | rfl | hgt
    · exact (hg_neg lam hlt).le
    · simp
    · exact (hg_pos lam hgt).le
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [s]; rw [variance_intCast_unifStd hN1]; nlinarith
  exact ⟨hasymp.2.2.1, le_antisymm (csInf_le bddBelow_isVarianceProxy
    ((isVarianceProxy_iff_gFun_nonneg hasymp.1 hs_pos).mpr hg_all))
    (variance_le_optimalVarianceProxy hasymp.2.2.1)⟩

/-- Theorem `TheoRDisceteDistribution` (`arxive.tex`, Section 4): any random variable `X` with
affine discrete uniform law `unifAffineMeasure N a b` (`N ≥ 2`, `a ≠ 0`) is strictly
sub-Gaussian, with optimal variance proxy equal to `Var[X] = a ^ 2 * (N ^ 2 - 1) / 12`. -/
theorem theoDiscreteUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : a ≠ 0)
    (hX : HasLaw X (unifAffineMeasure N a b) P) :
    IsStrictlySubgaussian X P ∧ optimalVarianceProxy X P = variance X P ∧
      variance X P = a ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 := by
  have hN1 : 1 ≤ N := by omega
  have : IsProbabilityMeasure (unifStdMeasure N) := isProbabilityMeasure_unifStdMeasure hN1
  have : IsProbabilityMeasure (unifAffineMeasure N a b) :=
    isProbabilityMeasure_unifAffineMeasure hN1 a b
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hId : IdentDistrib X (fun k : ℤ ↦ a * (k : ℝ) + b) P (unifStdMeasure N) :=
    ⟨hX.aemeasurable, by fun_prop, hX.map_eq⟩
  have hstrict : IsStrictlySubgaussian X P := (isStrictlySubgaussian_congr_identDistrib hId).mpr
    ((isStrictlySubgaussian_const_mul_add_iff (integrable_unifStd N Int.cast) ha).mpr
      (isStrictlySubgaussian_intCast_unifStd hN))
  have hvar : variance X P = a ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 := by
    rw [← variance_id_map hX.aemeasurable, hX.map_eq, unifAffineMeasure_def,
      variance_id_map (by fun_prop), variance_add_const (by fun_prop) b,
      variance_const_mul a _ _, variance_intCast_unifStd hN1]
    ring
  exact ⟨hstrict, hstrict.2, hvar⟩

/-- Counting-measure formulation of Theorem `TheoRDisceteDistribution`: for `N ≥ 2` and `a ≠ 0`,
any random variable `X` with law `uniformOn ((fun k : ℤ ↦ a * k + b) '' Set.Icc 1 N)` is
strictly sub-Gaussian with `σ_opt^2[X] = Var[X] = a ^ 2 * (N ^ 2 - 1) / 12`. -/
theorem theoDiscreteUniform_uniformOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : a ≠ 0)
    (hX : HasLaw X (uniformOn ((fun k : ℤ ↦ a * (k : ℝ) + b) '' Set.Icc (1 : ℤ) N)) P) :
    IsStrictlySubgaussian X P ∧ optimalVarianceProxy X P = variance X P ∧
      variance X P = a ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 :=
  theoDiscreteUniform hN ha ((hasLaw_unifAffineMeasure_iff_uniformOn_setImage ha).mpr hX)

/-- `Finset.image` formulation of Theorem `TheoRDisceteDistribution`. -/
theorem theoDiscreteUniform_uniformOn_image {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DecidableEq ℝ] {X : Ω → ℝ} {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : a ≠ 0)
    (hX : HasLaw X (uniformOn ((Finset.image (fun k : ℤ ↦ a * (k : ℝ) + b)
      (Finset.Icc (1 : ℤ) N) : Finset ℝ) : Set ℝ)) P) :
    IsStrictlySubgaussian X P ∧ optimalVarianceProxy X P = variance X P ∧
      variance X P = a ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 :=
  theoDiscreteUniform hN ha ((hasLaw_unifAffineMeasure_iff_uniformOn_image ha).mpr hX)

end MainTheorem

end Papers.arxiv_2510_06132
