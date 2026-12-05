module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengxiang Xue, Yuankui Ma, Taekyun Kim, Dae
   San Kim, Wenpeng Zhang, "Probabilistic degenerate poly-Bell polynomials associated with
   random variables", arXiv:2503.06616, https://arxiv.org/abs/2503.06616. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.MGFAnalytic
public import Papers.arxiv_2503_06616.SeriesPreliminaries

import Mathlib.Analysis.Analytic.Order
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Probability.Moments.Basic

/-!
# Probabilistic Stirling, Bell, and Degenerate Poly-Bell Objects

Probabilistic moment-generating infrastructure, probabilistic Stirling numbers of the second kind
${n \brace k}_Y$, probabilistic Bell polynomials $\phi_n^Y(x)$, probabilistic degenerate Stirling
numbers of the second kind ${n \brace k}_{Y, \lambda}$, probabilistic degenerate Bell polynomials
$\phi_{n, \lambda}^Y(x)$, and probabilistic degenerate poly-Bell polynomials
$\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x)$ associated with a real random variable $Y$ satisfying
$0 \in \mathrm{int}(\mathcal{D}_{Y, \mu})$, together with the analytic generating-function bridge
around $t = 0$.

## Main declarations

- `Papers.arxiv_2503_06616.degExpMoment`: expectation $E[e_\lambda^Y(t)]$.
- `Papers.arxiv_2503_06616.mgfPowerSeries`, `Papers.arxiv_2503_06616.degExpMomentSeries`:
  formal power series $\sum_{n=0}^\infty E[Y^n] \frac{X^n}{n!}$ and
  $\sum_{n=0}^\infty E[(Y)_{n, \lambda}] \frac{X^n}{n!}$, together with the analytic Taylor-series
  identifications near $t = 0$.
- `Papers.arxiv_2503_06616.probStirlingSecond`,
  `Papers.arxiv_2503_06616.probDegStirlingSecond`,
  `Papers.arxiv_2503_06616.probBellPoly`,
  `Papers.arxiv_2503_06616.probDegBellPoly`,
  `Papers.arxiv_2503_06616.probDegPolyBellPoly`,
  `Papers.arxiv_2503_06616.probDegPolyBellNum`: probabilistic Stirling numbers, Bell
  polynomials, degenerate poly-Bell polynomials $\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x)$, and
  degenerate poly-Bell numbers $\mathrm{Bel}_{n, \lambda}^{(k, Y)}$.
- `Papers.arxiv_2503_06616.analyticAt_degExpMoment_zero`,
  `Papers.arxiv_2503_06616.taylorSeries_degExpMoment_zero`,
  `Papers.arxiv_2503_06616.analyticAt_degPolyExp_degExpMoment_zero`,
  `Papers.arxiv_2503_06616.taylorSeries_degPolyExp_degExpMoment_zero`: analyticity and Taylor
  expansions of $E[e_\lambda^Y(t)]$ and
  $\mathrm{Ei}_{k, \lambda}\bigl(x(E[e_\lambda^Y(t)] - 1)\bigr)$ at $t = 0$.

## Source correspondence

Formalizes Definitions (1)--(2), (6)--(7), (12), and (17) in Sections 1 and 2 of
`main.tex` (`arXiv:2503.06616v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_06616

open Filter MeasureTheory ProbabilityTheory
open scoped PowerSeries Topology

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma constantCoeff_pow_eq_zero {R : Type*} [CommRing R] (f : R⟦X⟧)
    (hf : PowerSeries.constantCoeff f = 0) {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.constantCoeff (f ^ k) = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [map_pow, hf, zero_pow (Nat.succ_ne_zero k')]

private lemma coeff_pow_eq_zero_of_lt' {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) {n k : ℕ} (h : n < k) :
    PowerSeries.coeff n (f ^ k) = 0 :=
  PowerSeries.coeff_of_lt_order n
    (lt_of_lt_of_le (Nat.cast_lt.mpr h) (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hf))

section CoreDefinitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The degenerate exponential expectation $E[e_\lambda^Y(t)] = \int e_\lambda^{Y(\omega)}(t)\,
\mathrm{d}\mu(\omega)$ of a real random variable $Y$ under a measure $\mu$. -/
noncomputable def degExpMoment (Y : Ω → ℝ) (μ : Measure Ω) (lam t : ℝ) : ℝ :=
  ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ

/-- Unfolding identity for `degExpMoment`. -/
theorem degExpMoment_def (Y : Ω → ℝ) (μ : Measure Ω) (lam t : ℝ) :
    degExpMoment Y μ lam t = ∫ ω, Real.degenerateExp lam (Y ω) t ∂μ :=
  rfl

@[simp, grind =] theorem degExpMoment_zero_left (Y : Ω → ℝ) (μ : Measure Ω) (t : ℝ) :
    degExpMoment Y μ 0 t = mgf Y μ t := by
  simp [degExpMoment_def, mgf, mul_comm]

@[simp, grind =] theorem degExpMoment_zero_arg (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) :
    degExpMoment Y μ lam 0 = 1 := by
  simp [degExpMoment_def]

/-- Almost-everywhere equal random variables have equal `degExpMoment`. -/
theorem degExpMoment_congr_ae {Y₁ Y₂ : Ω → ℝ} {μ : Measure Ω} (h : Y₁ =ᵐ[μ] Y₂) (lam t : ℝ) :
    degExpMoment Y₁ μ lam t = degExpMoment Y₂ μ lam t := by
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

/-- Transfer of `degExpMoment` to the pushforward distribution `μ.map Y`. -/
theorem degExpMoment_eq_map {Y : Ω → ℝ} {μ : Measure Ω} (hY : AEMeasurable Y μ)
    (lam t : ℝ) :
    degExpMoment Y μ lam t = ∫ y, Real.degenerateExp lam y t ∂(μ.map Y) := by
  rw [degExpMoment_def]
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ Real.degenerateExp lam y t) (μ.map Y) := by
    by_cases hlam : lam = 0
    · simp_rw [Real.degenerateExp_def, ite_eq_left hlam]
      fun_prop
    · simp_rw [Real.degenerateExp_def, ite_eq_right hlam]
      exact (Measurable.pow measurable_const (measurable_id'.div_const _)).aestronglyMeasurable
  exact (integral_map hY hm).symm

/-- Formal moment-generating series $\sum_{n=0}^\infty E[Y^n] \frac{X^n}{n!} \in
\mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def mgfPowerSeries (Y : Ω → ℝ) (μ : Measure Ω) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * moment Y n μ

/-- Unfolding identity for `mgfPowerSeries`. -/
theorem mgfPowerSeries_def (Y : Ω → ℝ) (μ : Measure Ω) :
    mgfPowerSeries Y μ = PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * moment Y n μ :=
  rfl

@[simp, grind =] theorem coeff_mgfPowerSeries (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    PowerSeries.coeff n (mgfPowerSeries Y μ) = (n.factorial : ℝ)⁻¹ * moment Y n μ :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_mgfPowerSeries (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    PowerSeries.constantCoeff (mgfPowerSeries Y μ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mgfPowerSeries]
  simp [moment_def]

/-- Formal degenerate exponential moment series
$\sum_{n=0}^\infty E[(Y)_{n, \lambda}] \frac{X^n}{n!} \in \mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def degExpMomentSeries (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (n.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (Y ω) n ∂μ

/-- Unfolding identity for `degExpMomentSeries`. -/
theorem degExpMomentSeries_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    degExpMomentSeries Y μ lam =
      PowerSeries.mk fun n ↦
        (n.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (Y ω) n ∂μ :=
  rfl

@[simp, grind =] theorem coeff_degExpMomentSeries (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    PowerSeries.coeff n (degExpMomentSeries Y μ lam) =
      (n.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (Y ω) n ∂μ :=
  PowerSeries.coeff_mk _ _

@[simp] theorem constantCoeff_degExpMomentSeries (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam : ℝ) :
    PowerSeries.constantCoeff (degExpMomentSeries Y μ lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degExpMomentSeries]
  simp

@[simp] theorem degExpMomentSeries_zero_left (Y : Ω → ℝ) (μ : Measure Ω) :
    degExpMomentSeries Y μ 0 = mgfPowerSeries Y μ := by
  ext n
  simp [moment_def]

/-- Formal expression of `degExpMomentSeries` as the Stirling linear combination of
`mgfPowerSeries` whenever all moments of `Y` are integrable. -/
theorem coeff_degExpMomentSeries_eq_sum_degenerateStirlingFirst {Y : Ω → ℝ} {μ : Measure Ω}
    (hInt : ∀ m : ℕ, Integrable (fun ω ↦ Y ω ^ m) μ) (lam : ℝ) (n : ℕ) :
    PowerSeries.coeff n (degExpMomentSeries Y μ lam) =
      (n.factorial : ℝ)⁻¹ *
        ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * moment Y m μ := by
  rw [coeff_degExpMomentSeries]
  congr 1
  have hfun : (fun ω ↦ degenerateDescFactorial lam (Y ω) n) =
      fun ω ↦ ∑ m ∈ Finset.range (n + 1), degenerateStirlingFirst lam n m * Y ω ^ m := by
    ext ω
    exact degenerateDescFactorial_eq_sum_degenerateStirlingFirst lam (Y ω) n
  rw [hfun, integral_finset_sum' _ fun m _ ↦ (hInt m).const_mul _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul]
  rfl

/-- Probabilistic Stirling numbers of the second kind ${n \brace k}_Y$ associated with $Y$:
${n \brace k}_Y = n!\, [X^n]\, \frac{1}{k!} (M_{Y}(X) - 1)^k$. -/
noncomputable def probStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (mgfPowerSeries Y μ - 1) ^ k)

/-- Unfolding identity for `probStirlingSecond`. -/
theorem probStirlingSecond_def (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probStirlingSecond Y μ n k =
      (n.factorial : ℝ) *
        PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (mgfPowerSeries Y μ - 1) ^ k) :=
  rfl

/-- Probabilistic Bell polynomials $\phi_n^Y(x)$ associated with $Y$:
$\phi_n^Y(x) = n!\, [X^n]\, \exp(x (M_Y(X) - 1))$. -/
noncomputable def probBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.C x * (mgfPowerSeries Y μ - 1)))

/-- Unfolding identity for `probBellPoly`. -/
theorem probBellPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) (n : ℕ) :
    probBellPoly Y μ x n =
      (n.factorial : ℝ) *
        PowerSeries.coeff n
          ((PowerSeries.exp ℝ).subst (PowerSeries.C x * (mgfPowerSeries Y μ - 1))) :=
  rfl

/-- Probabilistic degenerate Stirling numbers of the second kind ${n \brace k}_{Y, \lambda}$
associated with $Y$:
${n \brace k}_{Y, \lambda} = n!\, [X^n]\, \frac{1}{k!} (E[e_\lambda^Y(X)] - 1)^k$. -/
noncomputable def probDegStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (degExpMomentSeries Y μ lam - 1) ^ k)

/-- Unfolding identity for `probDegStirlingSecond`. -/
theorem probDegStirlingSecond_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond Y μ lam n k =
      (n.factorial : ℝ) *
        PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (degExpMomentSeries Y μ lam - 1) ^ k) :=
  rfl

/-- Probabilistic degenerate Bell polynomials $\phi_{n, \lambda}^Y(x)$ associated with $Y$:
$\phi_{n, \lambda}^Y(x) = n!\, [X^n]\, \exp(x (E[e_\lambda^Y(X)] - 1))$. -/
noncomputable def probDegBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n
      ((PowerSeries.exp ℝ).subst (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)))

/-- Unfolding identity for `probDegBellPoly`. -/
theorem probDegBellPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) :
    probDegBellPoly Y μ lam x n =
      (n.factorial : ℝ) *
        PowerSeries.coeff n
          ((PowerSeries.exp ℝ).subst (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1))) :=
  rfl

/-- Probabilistic degenerate poly-Bell polynomials $\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x)$
associated with $Y$, defined as the exponential generating coefficients of
$\mathrm{Ei}_{k, \lambda}\bigl(x(E[e_\lambda^Y(t)] - 1)\bigr)$ with
$\mathrm{Bel}_{0, \lambda}^{(k, Y)}(x) = 1$. -/
noncomputable def probDegPolyBellPoly (k : ℤ) (Y : Ω → ℝ) (μ : Measure Ω)
    (lam x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1
  else (n.factorial : ℝ) *
    PowerSeries.coeff n
      ((degPolyExpSeries ℝ k lam).subst (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)))

/-- Unfolding identity for `probDegPolyBellPoly`. -/
theorem probDegPolyBellPoly_def (k : ℤ) (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) (n : ℕ) :
    probDegPolyBellPoly k Y μ lam x n =
      if n = 0 then 1
      else (n.factorial : ℝ) *
        PowerSeries.coeff n
          ((degPolyExpSeries ℝ k lam).subst
            (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1))) :=
  rfl

/-- Probabilistic degenerate poly-Bell numbers
$\mathrm{Bel}_{n, \lambda}^{(k, Y)} = \mathrm{Bel}_{n, \lambda}^{(k, Y)}(1)$. -/
noncomputable def probDegPolyBellNum (k : ℤ) (Y : Ω → ℝ) (μ : Measure Ω)
    (lam : ℝ) (n : ℕ) : ℝ :=
  probDegPolyBellPoly k Y μ lam 1 n

/-- Unfolding identity for `probDegPolyBellNum`. -/
theorem probDegPolyBellNum_def (k : ℤ) (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probDegPolyBellNum k Y μ lam n = probDegPolyBellPoly k Y μ lam 1 n :=
  rfl

end CoreDefinitions

section BasicAlgebraicIdentities

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {μ : Measure Ω}

private lemma mgfPowerSeries_const_coeff [IsProbabilityMeasure μ] (c : ℝ) :
    mgfPowerSeries (fun _ : Ω ↦ c) μ = PowerSeries.rescale c (PowerSeries.exp ℝ) := by
  ext n
  simp [mgfPowerSeries_def, moment_def, mul_comm, PowerSeries.coeff_exp]

/-- Degenerate exponential moment series of a constant random variable $c$ under a probability
measure equals `PowerSeries.degExp lam c`. -/
theorem degExpMomentSeries_const [IsProbabilityMeasure μ] (lam c : ℝ) :
    degExpMomentSeries (fun _ : Ω ↦ c) μ lam = PowerSeries.degExp lam c := by
  ext n
  simp [degExpMomentSeries_def, Algebra.smul_def, PowerSeries.coeff_degExp]

@[simp, grind =] theorem probDegPolyBellPoly_zero (k : ℤ) (Y : Ω → ℝ) (μ : Measure Ω)
    (lam x : ℝ) :
    probDegPolyBellPoly k Y μ lam x 0 = 1 := by
  simp [probDegPolyBellPoly_def]

@[simp, grind =] theorem probStirlingSecond_zero_zero :
    probStirlingSecond Y μ 0 0 = 1 := by
  simp [probStirlingSecond_def]

@[simp, grind =] theorem probStirlingSecond_zero_succ [IsProbabilityMeasure μ] (k : ℕ) :
    probStirlingSecond Y μ 0 (k + 1) = 0 := by
  rw [probStirlingSecond_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_pow_eq_zero _ (by simp) (Nat.succ_ne_zero k), smul_zero]

@[simp, grind =] theorem probStirlingSecond_succ_zero (n : ℕ) :
    probStirlingSecond Y μ (n + 1) 0 = 0 := by
  simp [probStirlingSecond_def]

@[simp, grind =] theorem probDegStirlingSecond_zero_zero (lam : ℝ) :
    probDegStirlingSecond Y μ lam 0 0 = 1 := by
  simp [probDegStirlingSecond_def]

@[simp, grind =] theorem probDegStirlingSecond_zero_succ [IsProbabilityMeasure μ] (lam : ℝ)
    (k : ℕ) :
    probDegStirlingSecond Y μ lam 0 (k + 1) = 0 := by
  rw [probDegStirlingSecond_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_pow_eq_zero _ (by simp) (Nat.succ_ne_zero k), smul_zero]

@[simp, grind =] theorem probDegStirlingSecond_succ_zero (lam : ℝ)
    (n : ℕ) :
    probDegStirlingSecond Y μ lam (n + 1) 0 = 0 := by
  simp [probDegStirlingSecond_def]

/-- Vanishing above the diagonal: ${n \brace k}_Y = 0$ for $n < k$ under a probability measure. -/
theorem probStirlingSecond_eq_zero_of_lt [IsProbabilityMeasure μ] {n k : ℕ} (h : n < k) :
    probStirlingSecond Y μ n k = 0 := by
  have h0 : PowerSeries.constantCoeff (mgfPowerSeries Y μ - 1) = 0 := by simp
  have hc : PowerSeries.coeff n ((mgfPowerSeries Y μ - 1) ^ k) = 0 :=
    coeff_pow_eq_zero_of_lt' h0 h
  simp [probStirlingSecond_def, hc]

/-- Vanishing above the diagonal: ${n \brace k}_{Y, \lambda} = 0$ for $n < k$ under a probability
measure. -/
theorem probDegStirlingSecond_eq_zero_of_lt [IsProbabilityMeasure μ] (lam : ℝ) {n k : ℕ}
    (h : n < k) :
    probDegStirlingSecond Y μ lam n k = 0 := by
  have h0 : PowerSeries.constantCoeff (degExpMomentSeries Y μ lam - 1) = 0 := by simp
  have hc : PowerSeries.coeff n ((degExpMomentSeries Y μ lam - 1) ^ k) = 0 :=
    coeff_pow_eq_zero_of_lt' h0 h
  simp [probDegStirlingSecond_def, hc]

/-- Deterministic specialization $Y = 1$ recovers `Nat.stirlingSecond`. -/
@[simp] theorem probStirlingSecond_const_one [IsProbabilityMeasure μ] (n k : ℕ) :
    probStirlingSecond (fun _ : Ω ↦ (1 : ℝ)) μ n k = (n.stirlingSecond k : ℝ) := by
  have hmgf : mgfPowerSeries (fun _ : Ω ↦ (1 : ℝ)) μ = PowerSeries.exp ℝ := by
    rw [mgfPowerSeries_const_coeff, PowerSeries.rescale_one]
    rfl
  have hcast : (k.factorial : ℝ)⁻¹ = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by
    simp
  rw [probStirlingSecond_def, hmgf, hcast,
    ← PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
    PowerSeries.coeff_stirlingSecondPow, eq_ratCast]
  push_cast
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- Deterministic specialization $Y = 1$ recovers `degenerateStirlingSecond`. -/
@[simp] theorem probDegStirlingSecond_const_one [IsProbabilityMeasure μ] (lam : ℝ) (n k : ℕ) :
    probDegStirlingSecond (fun _ : Ω ↦ (1 : ℝ)) μ lam n k = degenerateStirlingSecond lam n k := by
  have hcast : (k.factorial : ℝ)⁻¹ = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by
    simp
  rw [probDegStirlingSecond_def, degExpMomentSeries_const, hcast,
    ← PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul,
    PowerSeries.coeff_degStirlingSecondPow, eq_ratCast]
  push_cast
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- Classical limit $\lambda = 0$ recovers `probStirlingSecond`. -/
@[simp] theorem probDegStirlingSecond_zero_left (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probDegStirlingSecond Y μ 0 n k = probStirlingSecond Y μ n k := by
  simp [probDegStirlingSecond_def, probStirlingSecond_def]

/-- Classical limit $\lambda = 0$ recovers `probBellPoly`. -/
@[simp] theorem probDegBellPoly_zero_left (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) (n : ℕ) :
    probDegBellPoly Y μ 0 x n = probBellPoly Y μ x n := by
  simp [probDegBellPoly_def, probBellPoly_def]

/-- Deterministic specialization $Y = 1$ recovers `degeneratePolyBellPoly`
($\mathrm{Bel}_{n, \lambda}^{(k, 1)}(x) = \mathrm{Bel}_{n, \lambda}^{(k)}(x)$). -/
@[simp] theorem probDegPolyBellPoly_const_one [IsProbabilityMeasure μ] (k : ℤ) (lam x : ℝ)
    (n : ℕ) :
    probDegPolyBellPoly k (fun _ : Ω ↦ (1 : ℝ)) μ lam x n =
      degeneratePolyBellPoly k lam x n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [probDegPolyBellPoly_def, ite_eq_right (Nat.succ_ne_zero n), degExpMomentSeries_const,
      subst_degPolyExpSeries_degExp_sub_one, PowerSeries.coeff_mk,
      ite_eq_right (Nat.succ_ne_zero n), eq_ratCast, one_div]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))),
      one_mul]

/-- The power-series coefficient identity characterizing `probDegStirlingSecond`:
$\frac{1}{k!} \bigl(E[e_\lambda^Y(X)] - 1\bigr)^k =
\sum_{n=0}^\infty {n \brace k}_{Y, \lambda} \frac{X^n}{n!}$. -/
theorem inv_factorial_smul_degExpMomentSeries_sub_one_pow (Y : Ω → ℝ) (μ : Measure Ω)
    (lam : ℝ) (k : ℕ) :
    (k.factorial : ℝ)⁻¹ • (degExpMomentSeries Y μ lam - 1) ^ k =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegStirlingSecond Y μ lam n k := by
  ext n
  rw [PowerSeries.coeff_mk, probDegStirlingSecond_def, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- The power-series coefficient identity characterizing `probStirlingSecond`:
$\frac{1}{k!} (M_Y(X) - 1)^k = \sum_{n=0}^\infty {n \brace k}_Y \frac{X^n}{n!}$. -/
theorem inv_factorial_smul_mgfPowerSeries_sub_one_pow (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    (k.factorial : ℝ)⁻¹ • (mgfPowerSeries Y μ - 1) ^ k =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probStirlingSecond Y μ n k := by
  ext n
  rw [PowerSeries.coeff_mk, probStirlingSecond_def, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- The power-series coefficient identity characterizing `probDegBellPoly`:
$\exp\bigl(x (E[e_\lambda^Y(X)] - 1)\bigr) =
\sum_{n=0}^\infty \phi_{n, \lambda}^Y(x) \frac{X^n}{n!}$. -/
theorem subst_exp_degExpMomentSeries_sub_one (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) :
    (PowerSeries.exp ℝ).subst (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)) =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probDegBellPoly Y μ lam x n := by
  ext n
  rw [PowerSeries.coeff_mk, probDegBellPoly_def, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-- The power-series coefficient identity characterizing `probDegPolyBellPoly`:
$\mathrm{Ei}_{k, \lambda}\bigl(x (E[e_\lambda^Y(X)] - 1)\bigr) =
\sum_{n=1}^\infty \mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) \frac{X^n}{n!}$ whenever $\mu$ is a
probability measure. -/
theorem subst_degPolyExpSeries_degExpMomentSeries_sub_one
    (k : ℤ) (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (lam x : ℝ) :
    (degPolyExpSeries ℝ k lam).subst (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)) =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else (n.factorial : ℝ)⁻¹ * probDegPolyBellPoly k Y μ lam x n := by
  ext n
  rw [PowerSeries.coeff_mk]
  cases n with
  | zero =>
    rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h0 : PowerSeries.constantCoeff (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)) =
        0 := by
      rw [map_mul, map_sub, constantCoeff_degExpMomentSeries, map_one, sub_self, mul_zero]
    have hsub : PowerSeries.HasSubst (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' h0
    change MvPowerSeries.constantCoeff
      ((degPolyExpSeries ℝ k lam).subst (PowerSeries.C x * (degExpMomentSeries Y μ lam - 1))) = 0
    rw [PowerSeries.constantCoeff_subst hsub]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    cases d with
    | zero => simp
    | succ d =>
      have hpow0 : MvPowerSeries.constantCoeff
          ((PowerSeries.C x * (degExpMomentSeries Y μ lam - 1)) ^ (d + 1)) = 0 :=
        constantCoeff_pow_eq_zero _ h0 (Nat.succ_ne_zero d)
      rw [hpow0, smul_zero]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), probDegPolyBellPoly_def,
      ite_eq_right (Nat.succ_ne_zero n), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))), one_mul]

/-- Finite alternating-sum formula for `probStirlingSecond` via independent copies $(Y_j)$ with
partial sums $S_j = \sum_{i=0}^{j-1} Y_i$. -/
theorem probStirlingSecond_eq_sum_indep [IsProbabilityMeasure μ] {ι : Type*}
    {Z : ι → Ω → ℝ} (hIndep : iIndepFun Z μ)
    (hIdent : ∀ j, IdentDistrib (Z j) Y μ μ)
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (idx : ℕ → ι) (hInj : Function.Injective idx)
    (n k : ℕ) :
    probStirlingSecond Y μ n k =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
          moment (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) n μ := by
  have hMomZ : ∀ i, ∀ m : ℕ, Integrable (fun ω ↦ Z i ω ^ m) μ := fun i m ↦
    ((hIdent i).symm.pow.integrable_snd
      (integrable_pow_of_mem_interior_integrableExpSet hY m))
  have hpow : ∀ j : ℕ,
      (mgfPowerSeries Y μ) ^ j =
        mgfPowerSeries (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) μ := by
    intro j
    induction j with
    | zero =>
      simpa using (mgfPowerSeries_const_coeff (μ := μ) 0).symm
    | succ j ih =>
      have hZ_split : (fun ω ↦ ∑ i ∈ Finset.range (j + 1), Z (idx i) ω) =
          (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) + Z (idx j) := by
        ext ω
        simp [Finset.sum_range_succ]
      have h_indep_pair : IndepFun (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) (Z (idx j)) μ := by
        have h' := (hIndep.precomp hInj).indepFun_finsetSum_of_notMem₀
          (fun i ↦ (hIdent (idx i)).aemeasurable_fst) (Finset.notMem_range_self (n := j))
        convert h' using 1
        ext ω
        simp [Finset.sum_apply]
      have hZ_mgf : mgfPowerSeries (Z (idx j)) μ = mgfPowerSeries Y μ := by
        ext m
        rw [coeff_mgfPowerSeries, coeff_mgfPowerSeries, moment_def, moment_def]
        exact congrArg ((m.factorial : ℝ)⁻¹ * ·) ((hIdent (idx j)).pow.integral_eq)
      rw [pow_succ, ih, ← hZ_mgf, hZ_split]
      ext m
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        coeff_mgfPowerSeries, moment_def]
      have hpow_int :
          (fun ω ↦ (∑ i ∈ Finset.range j, Z (idx i) ω + Z (idx j) ω) ^ m) =
            fun ω ↦ ∑ r ∈ Finset.range (m + 1),
              (m.choose r : ℝ) * (∑ i ∈ Finset.range j, Z (idx i) ω) ^ r *
                Z (idx j) ω ^ (m - r) := by
        ext ω
        rw [add_pow]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      have hS_aem : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) μ := by
        have h1 := Finset.aemeasurable_sum (Finset.range j) fun l _ ↦
          (hIdent (idx l)).aemeasurable_fst
        convert h1 using 1
        ext ω
        simp [Finset.sum_apply]
      have hS_pow : ∀ r ≤ m,
          Integrable (fun ω ↦ (∑ i ∈ Finset.range j, Z (idx i) ω) ^ r) μ := by
        intro r hr
        have hsum_mem : ∀ s : Finset ℕ,
            Integrable (fun ω ↦ (∑ i ∈ s, |Z (idx i) ω|) ^ m) μ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert l s hls ihs =>
            simp_rw [Finset.sum_insert hls]
            have hadd : ∀ ω, (|Z (idx l) ω| + ∑ i ∈ s, |Z (idx i) ω|) ^ m ≤
                (2 : ℝ) ^ m * (|Z (idx l) ω| ^ m + (∑ i ∈ s, |Z (idx i) ω|) ^ m) := fun ω ↦ by
              have ha : 0 ≤ |Z (idx l) ω| := abs_nonneg _
              have hb : 0 ≤ ∑ i ∈ s, |Z (idx i) ω| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
              have hm1 : |Z (idx l) ω| + ∑ i ∈ s, |Z (idx i) ω| ≤
                  2 * max (|Z (idx l) ω|) (∑ i ∈ s, |Z (idx i) ω|) := by
                linarith [le_max_left (|Z (idx l) ω|) (∑ i ∈ s, |Z (idx i) ω|),
                  le_max_right (|Z (idx l) ω|) (∑ i ∈ s, |Z (idx i) ω|)]
              have hm2 : (|Z (idx l) ω| + ∑ i ∈ s, |Z (idx i) ω|) ^ m ≤
                  (2 * max (|Z (idx l) ω|) (∑ i ∈ s, |Z (idx i) ω|)) ^ m :=
                pow_le_pow_left₀ (add_nonneg ha hb) hm1 m
              rw [mul_pow] at hm2
              rcases le_total (|Z (idx l) ω|) (∑ i ∈ s, |Z (idx i) ω|) with hle | hle
              · rw [max_eq_right hle] at hm2
                refine hm2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                exact le_add_of_nonneg_left (pow_nonneg ha m)
              · rw [max_eq_left hle] at hm2
                refine hm2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                exact le_add_of_nonneg_right (pow_nonneg hb m)
            have hint_a : Integrable (fun ω ↦ |Z (idx l) ω| ^ m) μ := by
              simpa [abs_pow] using (hMomZ (idx l) m).abs
            have haes_sum : AEStronglyMeasurable
                (fun ω ↦ (|Z (idx l) ω| + ∑ i ∈ s, |Z (idx i) ω|) ^ m) μ := by
              have hl : AEMeasurable (fun ω ↦ |Z (idx l) ω|) μ :=
                (hIdent (idx l)).aemeasurable_fst.norm
              have hs_m : AEMeasurable (fun ω ↦ ∑ i ∈ s, |Z (idx i) ω|) μ := by
                have h1 := Finset.aemeasurable_sum s fun i _ ↦
                  (hIdent (idx i)).aemeasurable_fst.norm
                convert h1 using 1
                ext ω
                simp [Finset.sum_apply]
              exact ((hl.add hs_m).pow_const m).aestronglyMeasurable
            exact ((hint_a.add ihs).const_mul ((2 : ℝ) ^ m)).mono haes_sum
              (ae_of_all _ fun ω ↦ by
                have hnn : 0 ≤ (|Z (idx l) ω| + ∑ i ∈ s, |Z (idx i) ω|) ^ m :=
                  pow_nonneg (add_nonneg (abs_nonneg _)
                    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) m
                have hnn2 :
                    0 ≤ (2 : ℝ) ^ m * (|Z (idx l) ω| ^ m + (∑ i ∈ s, |Z (idx i) ω|) ^ m) :=
                  mul_nonneg (by positivity)
                    (add_nonneg (pow_nonneg (abs_nonneg _) m)
                      (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) m))
                change ‖(|Z (idx l) ω| + ∑ i ∈ s, |Z (idx i) ω|) ^ m‖ ≤
                    ‖(2 : ℝ) ^ m * (|Z (idx l) ω| ^ m + (∑ i ∈ s, |Z (idx i) ω|) ^ m)‖
                rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hnn2]
                exact hadd ω)
        have hSm_norm : Integrable (fun ω ↦ ‖∑ i ∈ Finset.range j, Z (idx i) ω‖ ^ m) μ := by
          refine (hsum_mem (Finset.range j)).mono (hS_aem.aestronglyMeasurable.norm.pow m)
            (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m),
            Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) m),
            Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) m
        have hr_norm : Integrable (fun ω ↦ ‖∑ i ∈ Finset.range j, Z (idx i) ω‖ ^ r) μ :=
          integrable_norm_pow_of_le hS_aem.aestronglyMeasurable hr hSm_norm
        refine hr_norm.mono (hS_aem.aestronglyMeasurable.pow r) (ae_of_all _ fun ω ↦ ?_)
        simp [Real.norm_eq_abs]
      have hterm_int : ∀ r ∈ Finset.range (m + 1),
          Integrable (fun ω ↦ (m.choose r : ℝ) *
            (∑ i ∈ Finset.range j, Z (idx i) ω) ^ r * Z (idx j) ω ^ (m - r)) μ := by
        intro r hr
        have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hind : IndepFun (fun ω ↦ (∑ i ∈ Finset.range j, Z (idx i) ω) ^ r)
            (fun ω ↦ Z (idx j) ω ^ (m - r)) μ :=
          h_indep_pair.comp (measurable_id'.pow_const r) (measurable_id'.pow_const (m - r))
        have hmul := ProbabilityTheory.IndepFun.integrable_mul hind
          (hS_pow r hr_le) (hMomZ (idx j) (m - r))
        exact (hmul.const_mul (m.choose r : ℝ)).congr (ae_of_all _ fun ω ↦ by
          simp only [Pi.mul_apply]; ring)
      have hlhs :
          ∑ r ∈ Finset.range (m + 1),
              PowerSeries.coeff r (mgfPowerSeries (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) μ) *
                PowerSeries.coeff (m - r) (mgfPowerSeries (Z (idx j)) μ) =
            ∑ r ∈ Finset.range (m + 1),
              ((r.factorial : ℝ)⁻¹ * moment (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) r μ) *
                (((m - r).factorial : ℝ)⁻¹ * moment (Z (idx j)) (m - r) μ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [coeff_mgfPowerSeries, coeff_mgfPowerSeries]
      have hrhs :
          ∫ ω, (((fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) + Z (idx j)) ^ m) ω ∂μ =
            ∫ ω, (∑ i ∈ Finset.range j, Z (idx i) ω + Z (idx j) ω) ^ m ∂μ := by
        rfl
      rw [hlhs, hrhs, hpow_int, integral_finset_sum' _ hterm_int, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hind_eval : ∫ ω, (∑ i ∈ Finset.range j, Z (idx i) ω) ^ r * Z (idx j) ω ^ (m - r) ∂μ =
          moment (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) r μ *
            moment (Z (idx j)) (m - r) μ := by
        have hind : IndepFun (fun ω ↦ (∑ i ∈ Finset.range j, Z (idx i) ω) ^ r)
            (fun ω ↦ Z (idx j) ω ^ (m - r)) μ :=
          h_indep_pair.comp (measurable_id'.pow_const r) (measurable_id'.pow_const (m - r))
        exact ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
          (hS_aem.pow_const r).aestronglyMeasurable
          ((hIdent (idx j)).aemeasurable_fst.pow_const (m - r)).aestronglyMeasurable
      have hmul_eq :
          ∫ ω, (m.choose r : ℝ) * (∑ i ∈ Finset.range j, Z (idx i) ω) ^ r *
              Z (idx j) ω ^ (m - r) ∂μ =
            (m.choose r : ℝ) *
              (moment (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) r μ *
                moment (Z (idx j)) (m - r) μ) := by
        simp_rw [mul_assoc]
        rw [integral_const_mul, hind_eval]
      rw [hmul_eq]
      have hfac_nat : m.choose r * r.factorial * (m - r).factorial = m.factorial :=
        Nat.choose_mul_factorial_mul_factorial hr_le
      have hfac_r : (m.choose r : ℝ) * (r.factorial : ℝ) * ((m - r).factorial : ℝ) =
          (m.factorial : ℝ) := by exact_mod_cast hfac_nat
      have hr0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hmr0 : ((m - r).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
      have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hchoose : (m.factorial : ℝ)⁻¹ * (m.choose r : ℝ) =
          (r.factorial : ℝ)⁻¹ * ((m - r).factorial : ℝ)⁻¹ := by
        field_simp [hm0, hr0, hmr0]
        linarith [hfac_r]
      calc ((r.factorial : ℝ)⁻¹ * moment (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) r μ) *
            (((m - r).factorial : ℝ)⁻¹ * moment (Z (idx j)) (m - r) μ)
          = ((r.factorial : ℝ)⁻¹ * ((m - r).factorial : ℝ)⁻¹) *
              (moment (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) r μ *
                moment (Z (idx j)) (m - r) μ) := by ring
        _ = (m.factorial : ℝ)⁻¹ * ((m.choose r : ℝ) *
              (moment (fun ω ↦ ∑ i ∈ Finset.range j, Z (idx i) ω) r μ *
                moment (Z (idx j)) (m - r) μ)) := by rw [← hchoose]; ring
  rw [probStirlingSecond_def, PowerSeries.coeff_smul, smul_eq_mul, sub_eq_add_neg, add_pow,
    map_sum, mul_comm (n.factorial : ℝ) ((k.factorial : ℝ)⁻¹ * _), mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (-1 : ℝ⟦X⟧) ^ (k - j) = PowerSeries.C ((-1 : ℝ) ^ (k - j)) by simp,
    show (k.choose j : ℝ⟦X⟧) = PowerSeries.C (k.choose j : ℝ) by simp,
    hpow j, mul_assoc, ← map_mul, mul_comm (mgfPowerSeries _ μ), PowerSeries.coeff_C_mul,
    coeff_mgfPowerSeries]
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

end BasicAlgebraicIdentities

section AnalyticBridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Y : Ω → ℝ} {μ : Measure Ω}

private lemma hasFPowerSeriesAt_of_taylorSeries_eq {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ
      fun n ↦ PowerSeries.coeff n (TauCeti.taylorSeries f 0)) 0 := by
  convert hf.hasFPowerSeriesAt using 2
  ext n
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]

private lemma coeff_pow_eq_sum_composition {q : ℝ⟦X⟧}
    (hq0 : PowerSeries.constantCoeff q = 0) (d n : ℕ) :
    PowerSeries.coeff n (q ^ d) =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp only [pow_zero, PowerSeries.coeff_one, ↓reduceIte]
      have hu : Finset.univ.filter (fun c : Composition 0 ↦ c.length = 0) =
          {⟨[], by simp, by simp⟩} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Composition.ext (List.eq_nil_of_length_eq_zero h),
          fun h ↦ by subst h; rfl⟩
      rw [hu, Finset.sum_singleton]
      simp
    | succ n =>
      simp only [pow_zero, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      refine (Finset.sum_eq_zero fun c hc ↦ ?_).symm
      have hs := c.blocks_sum
      rw [List.eq_nil_of_length_eq_zero (Finset.mem_filter.mp hc).2] at hs
      simp at hs
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    have hterm : ∑ x ∈ Finset.antidiagonal n,
        PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun x ↦ 0 < x.2),
          PowerSeries.coeff x.1 (q ^ d) * PowerSeries.coeff x.2 q := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_).symm
      have hx0 : x.2 = 0 := by
        simpa only [Finset.mem_filter, hx, true_and, not_lt, Nat.le_zero] using hnot
      rw [hx0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq0, mul_zero]
    rw [hterm]
    simp_rw [ih, Finset.sum_mul, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun s hs ↦
        { blocks := s.2.blocks ++ [s.1.2]
          blocks_pos := fun {i} hi ↦ by
            rcases List.mem_append.mp hi with h1 | h2
            · exact s.2.blocks_pos h1
            · rw [List.mem_singleton.mp h2]
              exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
          blocks_sum := by
            rw [List.sum_append, List.sum_singleton, s.2.blocks_sum]
            exact Finset.mem_antidiagonal.mp
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).1 })
      (fun s hs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change (s.2.blocks ++ [s.1.2]).length = d + 1
        rw [List.length_append, List.length_singleton]
        exact congrArg (· + 1) (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ by
        have hb : s₁.2.blocks ++ [s₁.1.2] = s₂.2.blocks ++ [s₂.1.2] :=
          congrArg Composition.blocks heq
        have hb1 : s₁.2.blocks = s₂.2.blocks := List.append_inj_left' hb rfl
        have hs12 : s₁.1.2 = s₂.1.2 := List.singleton_inj.mp (List.append_inj_right' hb rfl)
        have hsum1 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₁).1).1
        have hsum2 := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp
          (Finset.mem_sigma.mp hs₂).1).1
        have hfst : s₁.1 = s₂.1 := Prod.ext (by omega) hs12
        cases s₁; cases s₂; dsimp only at hfst hb1; subst hfst
        exact congrArg _ (Composition.ext hb1)) ?_ ?_
    · intro c hc
      have hlen : c.length = d + 1 := (Finset.mem_filter.mp hc).2
      have hne : c.blocks ≠ [] := fun hnil ↦ by simp [Composition.length, hnil] at hlen
      let a := c.blocks.dropLast
      let b := c.blocks.getLast hne
      have hblocks : c.blocks = a ++ [b] := (List.dropLast_append_getLast hne).symm
      have hasum : a.sum + b = n := by simpa [hblocks, List.sum_append] using c.blocks_sum
      refine ⟨⟨(a.sum, b),
          ⟨a, fun hi ↦ c.blocks_pos (hblocks ▸ List.mem_append_left _ hi), rfl⟩⟩, ?_,
        Composition.ext hblocks.symm⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr hasum,
        c.blocks_pos (List.getLast_mem hne)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hl := congrArg List.length hblocks
      simp only [List.length_append, List.length_singleton] at hl
      change a.length = d
      change c.blocks.length = d + 1 at hlen
      omega
    · intro s _
      have h1 (m : List ℕ) : (∏ i : Fin m.length, PowerSeries.coeff (m.get i) q) =
          (m.map fun k ↦ PowerSeries.coeff k q).prod := by
        rw [← List.prod_ofFn]
        congr 1
        exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      have hprod : (∏ i : Fin (s.2.blocks ++ [s.1.2]).length,
            PowerSeries.coeff ((s.2.blocks ++ [s.1.2]).get i) q) =
          (∏ i : Fin s.2.blocks.length, PowerSeries.coeff (s.2.blocks.get i) q) *
            PowerSeries.coeff s.1.2 q := by
        rw [h1, h1, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      simpa [Composition.blocksFun, Composition.length] using hprod.symm

private lemma coeff_subst_eq_sum_range' (p : ℝ⟦X⟧) {q : ℝ⟦X⟧}
    (hq0 : PowerSeries.constantCoeff q = 0) (n : ℕ) :
    PowerSeries.coeff n (p.subst q) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d p * PowerSeries.coeff n (q ^ d) := by
  have hsub : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq0
  rw [PowerSeries.coeff_subst' hsub]
  refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
  rw [Function.mem_support] at hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnd
  have hlt : n < d := by omega
  have hc0 : PowerSeries.coeff n (q ^ d) = 0 := coeff_pow_eq_zero_of_lt' hq0 hlt
  exact hd (by simp [hc0])

private lemma taylorSeries_comp_zero {g u : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hu : AnalyticAt ℝ u 0) (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (g ∘ u) 0 =
      (TauCeti.taylorSeries g 0).subst (TauCeti.taylorSeries u 0) := by
  let p := TauCeti.taylorSeries g 0
  let q := TauCeti.taylorSeries u 0
  have hq := hasFPowerSeriesAt_of_taylorSeries_eq hu
  have hq0 : PowerSeries.constantCoeff q = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hq.coeff_taylorSeries,
      FormalMultilinearSeries.coeff, hq.coeff_zero, hu0]
  have hp : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ PowerSeries.coeff n p) (u 0) :=
    hu0.symm ▸ hasFPowerSeriesAt_of_taylorSeries_eq hg
  have hcomp := hp.comp hq
  rw [FormalMultilinearSeries.ofScalars_comp_ofScalars] at hcomp
  ext n
  rw [hcomp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  change ∑ c : Composition n, PowerSeries.coeff c.length p *
      ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q = PowerSeries.coeff n (p.subst q)
  rw [coeff_subst_eq_sum_range' p hq0 n,
    ← Finset.sum_fiberwise_of_maps_to (g := fun c : Composition n ↦ c.length)
      (t := Finset.range (n + 1))
      (fun c _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hcongr : ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
      PowerSeries.coeff c.length p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q =
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = d),
        PowerSeries.coeff d p * ∏ i : Fin c.length, PowerSeries.coeff (c.blocksFun i) q :=
    Finset.sum_congr rfl fun c hc ↦ congrArg (fun k ↦ PowerSeries.coeff k p * _)
      (Finset.mem_filter.mp hc).2
  rw [hcongr, ← Finset.mul_sum, coeff_pow_eq_sum_composition hq0 d n]

/-- The moment-generating function `mgf Y μ` has Taylor series `mgfPowerSeries Y μ` at $0$
whenever $0 \in \mathrm{int}(\mathcal{D}_{Y, \mu})$. -/
theorem taylorSeries_mgf_zero (hY : 0 ∈ interior (integrableExpSet Y μ)) :
    TauCeti.taylorSeries (mgf Y μ) 0 = mgfPowerSeries Y μ := by
  ext n
  rw [(hasFPowerSeriesAt_mgf hY).coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    coeff_mgfPowerSeries, moment_def]
  simp [div_eq_inv_mul, mul_comm]

/-- For $\lambda \neq 0$, the degenerate exponential expectation $t \mapsto E[e_\lambda^Y(t)]$
agrees near $t = 0$ with $t \mapsto M_Y(\lambda^{-1} \log(1 + \lambda t))$. -/
theorem degExpMoment_eventuallyEq_mgf {lam : ℝ} (hlam : lam ≠ 0) :
    degExpMoment Y μ lam =ᶠ[𝓝 0]
      fun t ↦ mgf Y μ (lam⁻¹ * Real.log (1 + lam * t)) := by
  have hlt : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + lam * t := by
    have hcont : Continuous fun t : ℝ ↦ 1 + lam * t := by fun_prop
    exact hcont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  filter_upwards [hlt] with t ht
  rw [degExpMoment_def, mgf]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  change Real.degenerateExp lam (Y ω) t = Real.exp (lam⁻¹ * Real.log (1 + lam * t) * Y ω)
  rw [Real.degenerateExp_def, ite_eq_right hlam, Real.rpow_def_of_pos ht]
  congr 1
  field_simp [hlam]

/-- Real analyticity of $t \mapsto E[e_\lambda^Y(t)]$ at $t = 0$ whenever
$0 \in \mathrm{int}(\mathcal{D}_{Y, \mu})$. -/
theorem analyticAt_degExpMoment_zero (hY : 0 ∈ interior (integrableExpSet Y μ)) (lam : ℝ) :
    AnalyticAt ℝ (degExpMoment Y μ lam) 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    have hfun : degExpMoment Y μ 0 = mgf Y μ := by
      ext t; exact degExpMoment_zero_left Y μ t
    rw [hfun]
    exact analyticAt_mgf hY
  · have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ mgf Y μ (lam⁻¹ * Real.log (1 + lam * t))) 0 := by
      have hu : AnalyticAt ℝ (fun t : ℝ ↦ lam⁻¹ * Real.log (1 + lam * t)) 0 := by
        refine analyticAt_const.mul (AnalyticAt.log ?_ (by norm_num))
        exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
      have h0 : lam⁻¹ * Real.log (1 + lam * (0 : ℝ)) = 0 := by simp
      change AnalyticAt ℝ (mgf Y μ ∘ fun t : ℝ ↦ lam⁻¹ * Real.log (1 + lam * t)) 0
      exact (analyticAt_mgf (h0.symm ▸ hY)).comp hu
    exact hcomp.congr (degExpMoment_eventuallyEq_mgf hlam).symm

/-- For $0 \in \mathrm{int}(\mathcal{D}_{Y, \mu})$, the Taylor series of
$t \mapsto E[e_\lambda^Y(t)]$ at $t = 0$ equals `degExpMomentSeries Y μ lam`. -/
theorem taylorSeries_degExpMoment_zero (hY : 0 ∈ interior (integrableExpSet Y μ))
    (lam : ℝ) :
    TauCeti.taylorSeries (degExpMoment Y μ lam) 0 = degExpMomentSeries Y μ lam := by
  by_cases hlam : lam = 0
  · subst hlam
    have hfun : degExpMoment Y μ 0 = mgf Y μ := by
      ext t; exact degExpMoment_zero_left Y μ t
    rw [hfun, taylorSeries_mgf_zero hY, degExpMomentSeries_zero_left]
  · let u : ℝ → ℝ := fun t ↦ lam⁻¹ * Real.log (1 + lam * t)
    have hu : AnalyticAt ℝ u 0 :=
      analyticAt_const.mul (AnalyticAt.log (analyticAt_const.add
        (analyticAt_const.mul analyticAt_id)) (by norm_num))
    have hu0 : u 0 = 0 := by simp [u]
    have hts_u : TauCeti.taylorSeries u 0 = PowerSeries.degLog lam := by
      let f : ℝ → ℝ := fun s ↦ Real.log (1 + s)
      have hf : AnalyticAt ℝ f 0 :=
        AnalyticAt.log (analyticAt_const.add analyticAt_id) (by norm_num)
      have hf_ts : TauCeti.taylorSeries f 0 = PowerSeries.log ℝ := by
        ext n
        rw [hasFPowerSeriesAt_log_one_add.coeff_taylorSeries,
          FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_log]
        cases n with
        | zero => simp
        | succ n => simp [pow_add]
      have hsc : TauCeti.taylorSeries (fun t : ℝ ↦ f (lam * t)) 0 =
          PowerSeries.rescale lam (TauCeti.taylorSeries f 0) := by
        have hlin : TauCeti.taylorSeries (fun t : ℝ ↦ lam * t) 0 =
            PowerSeries.C lam * PowerSeries.X := by
          have hmul := TauCeti.taylorSeries_mul
            (analyticAt_const (𝕜 := ℝ) (v := lam) (x := (0 : ℝ)))
            (analyticAt_id (𝕜 := ℝ) (z := (0 : ℝ)))
          have hid : TauCeti.taylorSeries (id : ℝ → ℝ) 0 = PowerSeries.X := by
            change TauCeti.taylorSeries (fun z : ℝ ↦ z) 0 = PowerSeries.X
            simpa only [sub_zero] using TauCeti.taylorSeries_sub_const (𝕜 := ℝ) (a := (0 : ℝ))
          have hleft : (fun _ : ℝ ↦ lam) * id = fun t : ℝ ↦ lam * t := rfl
          rw [hleft, TauCeti.taylorSeries_const, hid] at hmul
          exact hmul
        change TauCeti.taylorSeries (f ∘ fun t : ℝ ↦ lam * t) 0 = _
        have hmul_an : AnalyticAt ℝ (fun t : ℝ ↦ lam * t) 0 :=
          analyticAt_const.mul analyticAt_id
        rw [taylorSeries_comp_zero hf hmul_an (by simp), hlin,
          ← PowerSeries.smul_eq_C_mul, ← PowerSeries.rescale_eq_subst]
      have hsc_u : TauCeti.taylorSeries u 0 =
          PowerSeries.C lam⁻¹ * PowerSeries.rescale lam (PowerSeries.log ℝ) := by
        have hcomp_an : AnalyticAt ℝ (fun t : ℝ ↦ f (lam * t)) 0 :=
          (show AnalyticAt ℝ f (lam * 0) from by simpa using hf).comp
            (analyticAt_const.mul analyticAt_id)
        have hmul := TauCeti.taylorSeries_mul
          (analyticAt_const (𝕜 := ℝ) (v := lam⁻¹) (x := (0 : ℝ))) hcomp_an
        have hu_eq : (fun _ : ℝ ↦ lam⁻¹) * (fun t : ℝ ↦ f (lam * t)) = u := rfl
        rw [hu_eq, TauCeti.taylorSeries_const, hsc, hf_ts] at hmul
        exact hmul
      ext n
      rw [hsc_u, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
      cases n with
      | zero => simp
      | succ n =>
        rw [PowerSeries.coeff_degLog_succ, PowerSeries.coeff_log,
          ite_eq_right (Nat.succ_ne_zero n), eq_ratCast, eq_ratCast]
        simp only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_pow,
          Rat.cast_neg]
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [pow_succ', pow_add, pow_one, mul_assoc, neg_pow]
        field_simp [hlam, hn1]
        push_cast
        ring
    have hcomp_eq : TauCeti.taylorSeries (degExpMoment Y μ lam) 0 =
        (mgfPowerSeries Y μ).subst (PowerSeries.degLog lam) := by
      rw [TauCeti.taylorSeries_congr (degExpMoment_eventuallyEq_mgf hlam)]
      change TauCeti.taylorSeries ((mgf Y μ) ∘ u) 0 = _
      rw [taylorSeries_comp_zero (analyticAt_mgf hY) hu hu0, taylorSeries_mgf_zero hY, hts_u]
    rw [hcomp_eq]
    have hMomY : ∀ m : ℕ, Integrable (fun ω ↦ Y ω ^ m) μ := fun m ↦
      integrable_pow_of_mem_interior_integrableExpSet hY m
    ext n
    rw [coeff_degExpMomentSeries_eq_sum_degenerateStirlingFirst hMomY lam n]
    have hsub : PowerSeries.HasSubst (PowerSeries.degLog lam) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    rw [PowerSeries.coeff_subst' hsub]
    have hfin : (fun d : ℕ ↦ PowerSeries.coeff d (mgfPowerSeries Y μ) •
          PowerSeries.coeff n ((PowerSeries.degLog lam) ^ d)).support ⊆
        (Finset.range (n + 1) : Set ℕ) := by
      intro m hm
      rw [Function.mem_support] at hm
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hnm
      have hgt : n < m := by omega
      have hpow0 : PowerSeries.coeff n ((PowerSeries.degLog lam) ^ m) = 0 := by
        rw [degLog_pow_eq_factorial_smul_degStirlingFirstPow, PowerSeries.coeff_smul,
          coeff_degStirlingFirstPow, degenerateStirlingFirst_eq_zero_of_lt lam hgt, mul_zero,
          smul_zero]
      exact hm (by simp [hpow0])
    rw [finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_eq_mul, coeff_mgfPowerSeries, degLog_pow_eq_factorial_smul_degStirlingFirstPow,
      PowerSeries.coeff_smul, coeff_degStirlingFirstPow, smul_eq_mul, eq_ratCast]
    push_cast
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hm0, hn0]

/-- Real analyticity of $t \mapsto \mathrm{Ei}_{k, \lambda}\bigl(x(E[e_\lambda^Y(t)] - 1)\bigr)$
at $t = 0$ whenever $0 \in \mathrm{int}(\mathcal{D}_{Y, \mu})$ and $\mu$ is a probability
measure. -/
theorem analyticAt_degPolyExp_degExpMoment_zero [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (k : ℤ) (lam x : ℝ) :
    AnalyticAt ℝ (fun t ↦ degPolyExp k lam (x * (degExpMoment Y μ lam t - 1))) 0 := by
  let u : ℝ → ℝ := fun t ↦ x * (degExpMoment Y μ lam t - 1)
  have hu : AnalyticAt ℝ u 0 :=
    analyticAt_const.mul ((analyticAt_degExpMoment_zero hY lam).sub analyticAt_const)
  have hu0 : u 0 = 0 := by simp [u]
  change AnalyticAt ℝ (degPolyExp k lam ∘ u) 0
  exact AnalyticAt.comp (hu0.symm ▸ analyticAt_degPolyExp_zero k lam) hu

/-- For a probability measure $\mu$ and $0 \in \mathrm{int}(\mathcal{D}_{Y, \mu})$, the Taylor
series at $t = 0$ of $t \mapsto \mathrm{Ei}_{k, \lambda}\bigl(x(E[e_\lambda^Y(t)] - 1)\bigr)$
equals $\sum_{n=1}^\infty \mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) \frac{X^n}{n!}$. -/
theorem taylorSeries_degPolyExp_degExpMoment_zero [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (k : ℤ) (lam x : ℝ) :
    TauCeti.taylorSeries (fun t ↦ degPolyExp k lam (x * (degExpMoment Y μ lam t - 1))) 0 =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else (n.factorial : ℝ)⁻¹ * probDegPolyBellPoly k Y μ lam x n := by
  let u : ℝ → ℝ := fun t ↦ x * (degExpMoment Y μ lam t - 1)
  have hu : AnalyticAt ℝ u 0 :=
    analyticAt_const.mul ((analyticAt_degExpMoment_zero hY lam).sub analyticAt_const)
  have hu0 : u 0 = 0 := by simp [u]
  have hts_u : TauCeti.taylorSeries u 0 = PowerSeries.C x * (degExpMomentSeries Y μ lam - 1) := by
    have hsub_an : AnalyticAt ℝ (fun t ↦ degExpMoment Y μ lam t - 1) 0 :=
      (analyticAt_degExpMoment_zero hY lam).sub analyticAt_const
    have hsub : TauCeti.taylorSeries (fun t ↦ degExpMoment Y μ lam t - 1) 0 =
        degExpMomentSeries Y μ lam - 1 := by
      change TauCeti.taylorSeries (degExpMoment Y μ lam + fun _ ↦ (-1 : ℝ)) 0 = _
      rw [TauCeti.taylorSeries_add (analyticAt_degExpMoment_zero hY lam) analyticAt_const,
        taylorSeries_degExpMoment_zero hY lam, TauCeti.taylorSeries_const, map_neg, map_one,
        sub_eq_add_neg]
    have hmul := TauCeti.taylorSeries_mul
      (analyticAt_const (𝕜 := ℝ) (v := x) (x := (0 : ℝ))) hsub_an
    have hu_eq : (fun _ : ℝ ↦ x) * (fun t ↦ degExpMoment Y μ lam t - 1) = u := rfl
    rw [hu_eq, TauCeti.taylorSeries_const, hsub] at hmul
    exact hmul
  change TauCeti.taylorSeries (degPolyExp k lam ∘ u) 0 = _
  rw [taylorSeries_comp_zero (analyticAt_degPolyExp_zero k lam) hu hu0,
    taylorSeries_degPolyExp_zero k lam, hts_u,
    subst_degPolyExpSeries_degExpMomentSeries_sub_one]

/-- Iterated derivative identification for probabilistic degenerate poly-Bell polynomials:
for a probability measure $\mu$ with $0 \in \mathrm{int}(\mathcal{D}_{Y, \mu})$ and $n \ge 1$,
$\mathrm{Bel}_{n, \lambda}^{(k, Y)}(x) =
\left.\frac{\mathrm{d}^n}{\mathrm{d}t^n}\right|_{t=0}
\mathrm{Ei}_{k, \lambda}\bigl(x (E[e_\lambda^Y(t)] - 1)\bigr)$. -/
theorem iteratedDeriv_degPolyExp_degExpMoment_zero [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (k : ℤ) (lam x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv n
        (fun t ↦ degPolyExp k lam (x * (degExpMoment Y μ lam t - 1))) 0 =
      probDegPolyBellPoly k Y μ lam x n := by
  have han := analyticAt_degPolyExp_degExpMoment_zero hY k lam x
  have hts := taylorSeries_degPolyExp_degExpMoment_zero hY k lam x
  have hcoeff := congrArg (PowerSeries.coeff n) hts
  rw [han.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_mk, ite_eq_right hn] at hcoeff
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_inv_mul] at hcoeff
  exact mul_left_cancel₀ (inv_ne_zero hn0) hcoeff

end AnalyticBridge

end Papers.arxiv_2503_06616
