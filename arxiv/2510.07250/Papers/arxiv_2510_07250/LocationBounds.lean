module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.Defs
public import Papers.arxiv_2510_07250.FaaDiBruno

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Location-Model Constants, Proposal Kernel, and Auxiliary Bounds (`arXiv:2510.07250`)

Supporting definitions (`constCB`, `goodSet`, `truncErr`, `envBound`, `locationProposalKernel`),
Assumption 1 verification (`targetRegularity_locationTarget`), and signed-kernel sign and tail
estimates (`aux_px_qx_nongaussian`) used for Theorem 1.

## Source correspondence

- `concrete-reduction.tex`
- `appendix.tex`

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2510_07250

/-! ### Constants, good derivative locus, truncation error, and envelope bound -/

/-- Constant $\overline{C}_\psi = 16\pi^2 (2e)^{4(1 + C_\psi)} e^{4(1 + C_\psi)^2}$. -/
def constCB (cPsi : ℕ) : ℝ :=
  16 * Real.pi ^ 2 * (2 * Real.exp 1) ^ (4 * (1 + cPsi)) * Real.exp (4 * (1 + cPsi) ^ 2)

/-- Definitional unfolding of `constCB`. -/
theorem constCB_eq (cPsi : ℕ) : constCB cPsi = 16 * Real.pi ^ 2 *
    (2 * Real.exp 1) ^ (4 * (1 + cPsi)) * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2) := rfl

/-- Strict positivity of `constCB`. -/
theorem constCB_pos (cPsi : ℕ) : 0 < constCB cPsi := by rw [constCB_eq]; positivity

/-- Lower bound `3 < constCB cPsi`, ensuring `1 ≤ N` whenever `constCB cPsi ≤ 2 * N + 1`. -/
theorem three_lt_constCB (cPsi : ℕ) : 3 < constCB cPsi := by
  rw [constCB_eq]
  have he1 : 1 ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : 1 ≤ (2 * Real.exp 1) ^ (4 * (1 + cPsi)) * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ he1) (Real.one_le_exp (by positivity))
  nlinarith [Real.pi_gt_three]

/-- Lower bound `(2e)^{2(1+C_\psi)} e^{4(1+C_\psi)^2} ≤ constCB cPsi`. -/
theorem two_mul_exp_pow_le_constCB (cPsi : ℕ) :
    (2 * Real.exp 1) ^ (2 * (1 + cPsi)) * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2) ≤
      constCB cPsi := by
  rw [constCB_eq]
  have hpow := pow_le_pow_right₀ (by linarith [Real.add_one_le_exp (1 : ℝ)] : 1 ≤ 2 * Real.exp 1)
    (show 2 * (1 + cPsi) ≤ 4 * (1 + cPsi) by omega)
  have h1 : 1 ≤ 16 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  calc (2 * Real.exp 1) ^ (2 * (1 + cPsi)) * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2)
      ≤ (2 * Real.exp 1) ^ (4 * (1 + cPsi)) * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ 16 * Real.pi ^ 2 *
          ((2 * Real.exp 1) ^ (4 * (1 + cPsi)) * Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2)) :=
        le_mul_of_one_le_left (by positivity) h1
    _ = _ := by ring

/-- Lower bound `(2e(1+C_\psi))^{2(1+C_\psi)} ≤ constCB cPsi`. -/
theorem two_mul_exp_mul_pow_le_constCB (cPsi : ℕ) :
    (2 * Real.exp 1 * (1 + (cPsi : ℝ))) ^ (2 * (1 + cPsi)) ≤ constCB cPsi := by
  have hm : 1 + (cPsi : ℝ) ≤ Real.exp (1 + (cPsi : ℝ)) := by
    linarith [Real.add_one_le_exp (1 + (cPsi : ℝ))]
  have h2 : (Real.exp (1 + (cPsi : ℝ))) ^ (2 * (1 + cPsi)) =
      Real.exp (2 * (1 + (cPsi : ℝ)) ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hmpow : (1 + (cPsi : ℝ)) ^ (2 * (1 + cPsi)) ≤ Real.exp (4 * (1 + (cPsi : ℝ)) ^ 2) :=
    (pow_le_pow_left₀ (by positivity) hm _).trans
      (h2 ▸ Real.exp_le_exp.mpr (by linarith [sq_nonneg (1 + (cPsi : ℝ))]))
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hmpow (by positivity)).trans (two_mul_exp_pow_le_constCB cPsi)

/-- Good derivative-control set $\mathcal{A}(\psi, n, \lambda)$. -/
def goodSet (ψ : ℝ → ℝ) (n : ℕ) (lam : ℝ) : Set ℝ :=
  {t : ℝ | ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ)) ≤ 1}

/-- Membership characterization for `goodSet`. -/
@[simp]
theorem mem_goodSet {ψ : ℝ → ℝ} {n : ℕ} {lam t : ℝ} :
    t ∈ goodSet ψ n lam ↔
      ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ)) ≤ 1 := Iff.rfl

/-- Measurability of `goodSet ψ n lam` when `ψ` is smooth. -/
theorem measurableSet_goodSet {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) (n : ℕ) (lam : ℝ) :
    MeasurableSet (goodSet ψ n lam) := by
  have hd : ∀ j, Continuous fun t ↦ |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ)) := fun j ↦
    ((hψ.continuous_iteratedDeriv j (by simp)).abs).div_const _
  exact measurableSet_le (by fun_prop : Continuous fun t ↦ ∑ j ∈ Finset.Icc 1 n,
    |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))).measurable measurable_const

/-- Tail truncation error $\mathsf{Err}(\psi, n, \lambda)$ on $\mathcal{A}(\psi, n, \lambda)^c$. -/
def truncErr (ψ : ℝ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  (∫ t in (goodSet ψ n lam)ᶜ, Real.exp (-ψ t)) +
    sSup ((fun k : ℕ ↦ ∫ t in (goodSet ψ n lam)ᶜ, Real.exp (-ψ t) *
      (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k) ''
      Set.Icc 1 n)

/-- Definitional unfolding of `truncErr`. -/
theorem truncErr_eq (ψ : ℝ → ℝ) (n : ℕ) (lam : ℝ) : truncErr ψ n lam =
    (∫ t in (goodSet ψ n lam)ᶜ, Real.exp (-ψ t)) +
      sSup ((fun k : ℕ ↦ ∫ t in (goodSet ψ n lam)ᶜ, Real.exp (-ψ t) *
        (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k) ''
        Set.Icc 1 n) := rfl

private lemma truncErr_sSup_nonneg (ψ : ℝ → ℝ) (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ sSup ((fun k : ℕ ↦ ∫ t in (goodSet ψ n lam)ᶜ, Real.exp (-ψ t) *
      (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k) ''
      Set.Icc 1 n) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (by positivity)) _)

/-- Nonnegativity of `truncErr` for `lam ≥ 0`. -/
theorem truncErr_nonneg (ψ : ℝ → ℝ) (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ truncErr ψ n lam :=
  truncErr_eq ψ n lam ▸ add_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    (truncErr_sSup_nonneg ψ n hlam)

/-- The zero-order complement integral is bounded by `truncErr` for `lam ≥ 0`. -/
theorem integral_compl_goodSet_le_truncErr (ψ : ℝ → ℝ) (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫ t in (goodSet ψ n lam)ᶜ, Real.exp (-ψ t) ≤ truncErr ψ n lam := by
  rw [truncErr_eq]; linarith [truncErr_sSup_nonneg ψ n hlam]

/-- Each `k`-th complement integral with `1 ≤ k ≤ n` is bounded by `truncErr`. -/
theorem integral_compl_goodSet_pow_le_truncErr (ψ : ℝ → ℝ) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (lam : ℝ) :
    ∫ t in (goodSet ψ n lam)ᶜ, Real.exp (-ψ t) *
      (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k ≤
      truncErr ψ n lam := by
  rw [truncErr_eq]
  have hmem := le_csSup ((Set.finite_Icc 1 n).image fun k : ℕ ↦
    ∫ t in (goodSet ψ n lam)ᶜ, Real.exp (-ψ t) *
      (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k).bddAbove
    ⟨k, ⟨hk1, hkn⟩, rfl⟩
  linarith [integral_nonneg (μ := volume.restrict (goodSet ψ n lam)ᶜ) fun t ↦
    (Real.exp_pos (-ψ t)).le]

/-- Pointwise rejection-sampling envelope quantity $M(\psi, n, \lambda)$. -/
def envBound (ψ : ℝ → ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  sSup ((fun p : ℕ × ℝ ↦ Real.exp (-ψ p.2 + ψ (p.2 / 2)) *
    (1 + (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ p.2| / (lam ^ j * (j ! : ℝ))) ^ p.1)) ''
    (Set.Icc 1 n ×ˢ Set.univ))

/-- Definitional unfolding of `envBound`. -/
theorem envBound_eq (ψ : ℝ → ℝ) (n : ℕ) (lam : ℝ) :
    envBound ψ n lam = sSup ((fun p : ℕ × ℝ ↦ Real.exp (-ψ p.2 + ψ (p.2 / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ p.2| / (lam ^ j * (j ! : ℝ))) ^ p.1)) ''
      (Set.Icc 1 n ×ˢ Set.univ)) := rfl

/-- Nonnegativity of `envBound` for `lam ≥ 0`. -/
theorem envBound_nonneg (ψ : ℝ → ℝ) (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ envBound ψ n lam :=
  envBound_eq ψ n lam ▸ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ mul_nonneg (Real.exp_pos _).le
    (add_nonneg zero_le_one (pow_nonneg (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (abs_nonneg _) (by positivity)) _))

/-- Upper bound for `envBound` from a uniform pointwise bound. -/
theorem envBound_le_of_forall {ψ : ℝ → ℝ} {n : ℕ} {lam B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k ∈ Set.Icc 1 n, ∀ t : ℝ, Real.exp (-ψ t + ψ (t / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k) ≤ B) :
    envBound ψ n lam ≤ B :=
  envBound_eq ψ n lam ▸ Real.sSup_le (fun _ ⟨p, hp, hr⟩ ↦ hr ▸ h p.1 (Set.mem_prod.mp hp).1 p.2) hB

/-- Pointwise domination by `envBound` when the defining image is bounded above. -/
theorem le_envBound {ψ : ℝ → ℝ} {n k : ℕ} {lam : ℝ}
    (hbdd : BddAbove ((fun p : ℕ × ℝ ↦ Real.exp (-ψ p.2 + ψ (p.2 / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ p.2| / (lam ^ j * (j ! : ℝ))) ^ p.1)) ''
      (Set.Icc 1 n ×ˢ Set.univ))) (hk : k ∈ Set.Icc 1 n) (t : ℝ) :
    Real.exp (-ψ t + ψ (t / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k) ≤
      envBound ψ n lam :=
  envBound_eq ψ n lam ▸ le_csSup hbdd ⟨(k, t), ⟨hk, Set.mem_univ t⟩, rfl⟩

/-- When `1 ≤ n`, `0 ≤ lam`, and the defining image is bounded above, `1 ≤ envBound ψ n lam`. -/
theorem one_le_envBound {ψ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam)
    (hbdd : BddAbove ((fun p : ℕ × ℝ ↦ Real.exp (-ψ p.2 + ψ (p.2 / 2)) *
      (1 + (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ p.2| / (lam ^ j * (j ! : ℝ))) ^ p.1)) ''
      (Set.Icc 1 n ×ˢ Set.univ))) : 1 ≤ envBound ψ n lam := by
  have h := le_envBound hbdd ⟨le_rfl, hn⟩ 0
  simp only [zero_div, neg_add_cancel, Real.exp_zero, one_mul, pow_one] at h
  linarith [Finset.sum_nonneg (s := Finset.Icc 1 n) fun j _ ↦
    div_nonneg (abs_nonneg (iteratedDeriv j ψ 0)) (by positivity : 0 ≤ lam ^ j * (j ! : ℝ))]

/-! ### Location target and proposal kernels -/

/-- Definitional unfolding of `locationTargetDensity`. -/
theorem locationTargetDensity_eq (ψ : ℝ → ℝ) (τ y θ : ℝ) :
    locationTargetDensity ψ τ y θ = τ⁻¹ * Real.exp (-ψ ((y - θ) / τ)) := rfl

/-- Definitional unfolding of `locationTargetMeasure`. -/
theorem locationTargetMeasure_eq_withDensity (ψ : ℝ → ℝ) (τ θ : ℝ) :
    locationTargetMeasure ψ τ θ =
      volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (locationTargetDensity ψ τ y θ) := rfl

/-- Nonnegativity of `locationTargetDensity` for `τ > 0`. -/
theorem locationTargetDensity_nonneg {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (y θ : ℝ) :
    0 ≤ locationTargetDensity ψ τ y θ := by rw [locationTargetDensity_eq]; positivity

/-- Joint measurability of `(y, x) ↦ locationTargetDensity ψ τ y x` when `ψ` is measurable. -/
theorem measurable_uncurry_locationTargetDensity {ψ : ℝ → ℝ} (hψ : Measurable ψ) (τ : ℝ) :
    Measurable (Function.uncurry (locationTargetDensity ψ τ)) :=
  measurable_const.mul ((hψ.comp ((measurable_fst.sub measurable_snd).div_const τ)).neg.exp)

/-- Integrability of `y ↦ locationTargetDensity ψ τ y θ` from `integrableExp`. -/
theorem integrable_locationTargetDensity {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume) (θ : ℝ) :
    Integrable (fun y : ℝ ↦ locationTargetDensity ψ τ y θ) volume :=
  (((integrable_comp_div_iff (fun t : ℝ ↦ Real.exp (-ψ t)) hτ.ne').mpr
    hint).const_mul τ⁻¹).comp_sub_right θ

/-- Unit normalization `(∫ y, locationTargetDensity ψ τ y θ) = 1` from `integralExpEqOne`. -/
theorem integral_locationTargetDensity {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1) (θ : ℝ) :
    (∫ y : ℝ, locationTargetDensity ψ τ y θ) = 1 := by
  rw [show (∫ y : ℝ, locationTargetDensity ψ τ y θ) = ∫ u : ℝ, τ⁻¹ * Real.exp (-ψ (u / τ)) from
      integral_sub_right_eq_self (fun u ↦ τ⁻¹ * Real.exp (-ψ (u / τ))) θ,
    integral_const_mul, Measure.integral_comp_div (fun t : ℝ ↦ Real.exp (-ψ t)) τ,
    abs_of_pos hτ, smul_eq_mul, hone, mul_one, inv_mul_cancel₀ hτ.ne']

/-- Probability measure instance verification for `locationTargetMeasure ψ τ θ`. -/
theorem isProbabilityMeasure_locationTargetMeasure {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1) (θ : ℝ) :
    IsProbabilityMeasure (locationTargetMeasure ψ τ θ) := ⟨by
  rw [locationTargetMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_locationTargetDensity hτ hint θ)
      (ae_of_all _ fun y ↦ locationTargetDensity_nonneg hτ y θ),
    integral_locationTargetDensity hτ hone θ, ENNReal.ofReal_one]⟩

/-- Proposal Markov kernel $x \mapsto \mathcal{D}(\cdot \mid x)$ with density
$d(y \mid x) = \frac{1}{2\tau} \exp(-\psi((y - x)/(2\tau)))$, falling back to standard Gaussian
when density regularity fails. -/
def locationProposalKernel (ψ : ℝ → ℝ) (τ : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  @dite _ (0 < τ ∧ Measurable ψ ∧ Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume ∧
      (∫ t : ℝ, Real.exp (-ψ t)) = 1) (Classical.propDecidable _)
    (fun _ ↦ ProbabilityTheory.Kernel.withDensity (ProbabilityTheory.Kernel.const ℝ volume)
      fun x y ↦ ENNReal.ofReal (locationTargetDensity ψ (2 * τ) y x))
    (fun _ ↦ ProbabilityTheory.Kernel.const ℝ (ProbabilityTheory.gaussianReal 0 1))

/-- `locationProposalKernel ψ τ` is always a Markov kernel. -/
instance instIsMarkovKernelLocationProposalKernel (ψ : ℝ → ℝ) (τ : ℝ) :
    IsMarkovKernel (locationProposalKernel ψ τ) := by
  by_cases h : 0 < τ ∧ Measurable ψ ∧ Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume ∧
      (∫ t : ℝ, Real.exp (-ψ t)) = 1
  · rw [locationProposalKernel, dite_eq_left h]
    have hdens : Measurable (Function.uncurry fun x y : ℝ ↦
        ENNReal.ofReal (locationTargetDensity ψ (2 * τ) y x)) :=
      ((measurable_uncurry_locationTargetDensity h.2.1 (2 * τ)).comp
        measurable_swap).ennreal_ofReal
    refine ⟨fun x ↦ ?_⟩
    have hprob := isProbabilityMeasure_locationTargetMeasure
      (τ := 2 * τ) (by linarith [h.1]) h.2.2.1 h.2.2.2 x
    rw [locationTargetMeasure_eq_withDensity] at hprob
    rwa [ProbabilityTheory.Kernel.withDensity_apply _ hdens, ProbabilityTheory.Kernel.const_apply]
  · rw [locationProposalKernel, dite_eq_right h]; infer_instance

/-- Density evaluation of `locationProposalKernel ψ τ` under regularity hypotheses. -/
theorem locationProposalKernel_apply {ψ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ) (hψ : Measurable ψ)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume)
    (hone : (∫ t : ℝ, Real.exp (-ψ t)) = 1) (x : ℝ) :
    locationProposalKernel ψ τ x =
      volume.withDensity fun y : ℝ ↦ ENNReal.ofReal (locationTargetDensity ψ (2 * τ) y x) := by
  have h : 0 < τ ∧ Measurable ψ ∧ Integrable (fun t : ℝ ↦ Real.exp (-ψ t)) volume ∧
      (∫ t : ℝ, Real.exp (-ψ t)) = 1 := ⟨hτ, hψ, hint, hone⟩
  rw [locationProposalKernel, dite_eq_left h, ProbabilityTheory.Kernel.withDensity_apply _
    (((measurable_uncurry_locationTargetDensity hψ (2 * τ)).comp measurable_swap).ennreal_ofReal),
    ProbabilityTheory.Kernel.const_apply]

/-! ### Affine Faà di Bruno bounds, Assumption 1, and auxiliary Lemma (`aux-px-qx-nongaussian`) -/

private lemma integrable_finset_sum_fun {s : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) : Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Upper bound `∑ k ∈ Finset.Icc 1 n, (1 / k!) ≤ Real.exp 1`. -/
theorem sum_Icc_inv_factorial_le_exp (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k ! : ℝ)) ≤ Real.exp 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ ↦ 1 / (k ! : ℝ))
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
    (fun _ _ _ ↦ by positivity)).trans ?_
  simpa using Real.sum_le_exp_of_nonneg zero_le_one (n + 1)

/-- Master pointwise Faà di Bruno bound for `x ↦ s⁻¹ * Real.exp (-ψ (a * x + b))` at scale
`r > 0`. -/
theorem abs_iteratedDeriv_exp_neg_comp_affine_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |iteratedDeriv n (fun t ↦ s⁻¹ * Real.exp (-ψ (a * t + b))) x| ≤
      (n ! : ℝ) * (s⁻¹ * Real.exp (-ψ (a * x + b))) * (|a| * r) ^ n *
        ∑ k ∈ Finset.Icc 1 n, (1 / (k ! : ℝ)) *
          ordBellPoly n k (fun j ↦ |iteratedDeriv j ψ (a * x + b)| / (r ^ j * (j ! : ℝ))) := by
  let h : ℝ → ℝ := fun t ↦ ψ (a * t + b)
  have hh : ContDiff ℝ ⊤ h := hψ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  rw [iteratedDeriv_exp_neg_comp hh s n x]; dsimp only [h]
  have h0 : 0 ≤ (n ! : ℝ) * (s⁻¹ * Real.exp (-ψ (a * x + b))) := by positivity
  rw [abs_mul, abs_of_nonneg h0]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum :
      |∑ k ∈ Finset.range (m + 2), ((-1 : ℝ) ^ k / (k ! : ℝ)) *
          ordBellPoly (m + 1) k (fun j ↦ iteratedDeriv j h x / (j ! : ℝ))| ≤
        (|a| * r) ^ (m + 1) * ∑ k ∈ Finset.Icc 1 (m + 1), (1 / (k ! : ℝ)) *
          ordBellPoly (m + 1) k
            (fun j ↦ |iteratedDeriv j ψ (a * x + b)| / (r ^ j * (j ! : ℝ))) := by
    rw [Finset.sum_range_succ', ordBellPoly_succ_zero, mul_zero, add_zero, Finset.mul_sum]
    have hbij : ∑ k ∈ Finset.Icc 1 (m + 1), (|a| * r) ^ (m + 1) * ((1 / (k ! : ℝ)) *
          ordBellPoly (m + 1) k
            (fun j ↦ |iteratedDeriv j ψ (a * x + b)| / (r ^ j * (j ! : ℝ)))) =
        ∑ k ∈ Finset.range (m + 1), (1 / ((k + 1)! : ℝ)) * ((|a| * r) ^ (m + 1) *
          ordBellPoly (m + 1) (k + 1)
            (fun j ↦ |iteratedDeriv j ψ (a * x + b)| / (r ^ j * (j ! : ℝ)))) := by
      symm; exact Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ heq ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩) (fun _ _ ↦ by ring)
    rw [hbij]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((k + 1)! : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← ordBellPoly_pow_mul]
    refine (abs_ordBellPoly_le (m + 1) (k + 1) _).trans (ordBellPoly_le_of_le fun j _ _ ↦ ?_)
    rw [show iteratedDeriv j h x = a ^ j * iteratedDeriv j ψ (a * x + b) from
        iteratedDeriv_comp_affine hψ j a b x,
      abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (j ! : ℝ))]
    exact ⟨by positivity, le_of_eq (by rw [mul_pow]; field_simp [hr.ne'])⟩
  exact (mul_le_mul_of_nonneg_left hsum h0).trans_eq (by ring)

/-- Pointwise domination of `|iteratedDeriv n (fun t ↦ s⁻¹ * exp (-ψ (a * t + b))) x|` in terms
of powers of the derivative sum. -/
theorem abs_iteratedDeriv_exp_neg_comp_affine_sum_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    |iteratedDeriv n (fun t ↦ s⁻¹ * Real.exp (-ψ (a * t + b))) x| ≤
      (n ! : ℝ) * (s⁻¹ * Real.exp (-ψ (a * x + b))) * (|a| * r) ^ n *
        ∑ k ∈ Finset.Icc 1 n, (1 / (k ! : ℝ)) *
          (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ (a * x + b)| / (r ^ j * (j ! : ℝ))) ^ k :=
  (abs_iteratedDeriv_exp_neg_comp_affine_le hψ hs hr a b hn x).trans (by
    gcongr with k _; exact ordBellPoly_le_sum_Icc_pow fun j _ ↦ div_nonneg (abs_nonneg _)
      (by positivity))

/-- Integrability and `L¹`-norm bound for `x ↦ iteratedDeriv n (fun t ↦ s⁻¹ * exp (-ψ (a * t + b)))
x` for all `a ≠ 0`, `s > 0`, `n : ℕ`. -/
theorem integrable_and_integral_abs_iteratedDeriv_exp_neg_affine {ψ : ℝ → ℝ} {cPsi : ℕ}
    {cTildePsi : ℝ} (hLog : LogDensityAssumptions ψ cPsi cTildePsi) {s : ℝ} (hs : 0 < s)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ iteratedDeriv n (fun t ↦ s⁻¹ * Real.exp (-ψ (a * t + b))) x) volume ∧
      ∫ x : ℝ, |iteratedDeriv n (fun t ↦ s⁻¹ * Real.exp (-ψ (a * t + b))) x| ≤
        (s⁻¹ / |a|) * (n ! : ℝ) * (|a| * cTildePsi) ^ n *
          Real.exp 1 * ((cPsi * n)! : ℝ) := by
  have ha0 : 0 < |a| := abs_pos.mpr ha; have hc0 : 0 < cTildePsi := hLog.cTildePos
  let f : ℝ → ℝ := fun x ↦ iteratedDeriv n (fun t ↦ s⁻¹ * Real.exp (-ψ (a * t + b))) x
  have hcomp : ContDiff ℝ ⊤ (fun t : ℝ ↦ s⁻¹ * Real.exp (-ψ (a * t + b))) := contDiff_const.mul
    ((hLog.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).neg.exp)
  have hf_cont : Continuous f := hcomp.continuous_iteratedDeriv n (by simp)
  cases n with
  | zero =>
    have h0 : f = fun x ↦ s⁻¹ * Real.exp (-ψ (a * x + b)) := funext fun x ↦ by simp [f]
    have haff : Integrable (fun x : ℝ ↦ Real.exp (-ψ (a * x + b))) volume := by
      simpa [add_comm] using ((integrable_comp_mul_left_iff (fun z ↦ Real.exp (-ψ (z + b))) ha).mpr
        (hLog.integrableExp.comp_add_right b))
    have hval : ∫ x : ℝ, |f x| = s⁻¹ / |a| := by
      rw [h0]
      simp_rw [show ∀ x : ℝ, |s⁻¹ * Real.exp (-ψ (a * x + b))| =
        s⁻¹ * Real.exp (-ψ (a * x + b)) from fun x ↦ abs_of_nonneg (by positivity)]
      rw [integral_const_mul, show (fun x : ℝ ↦ Real.exp (-ψ (a * x + b))) =
          fun x ↦ (fun z : ℝ ↦ Real.exp (-ψ (z + b))) (a * x) from rfl,
        Measure.integral_comp_mul_left (fun z ↦ Real.exp (-ψ (z + b))) a,
        integral_add_right_eq_self (fun t ↦ Real.exp (-ψ t)) b, hLog.integralExpEqOne,
        smul_eq_mul, mul_one, abs_inv, ← div_eq_mul_inv]
    refine ⟨h0 ▸ haff.const_mul s⁻¹, hval.le.trans ?_⟩
    simpa using le_mul_of_one_le_right (by positivity : 0 ≤ s⁻¹ / |a|)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    let S : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.Icc 1 (m + 1),
      |iteratedDeriv j ψ t| / (cTildePsi ^ j * (j ! : ℝ))
    let g : ℝ → ℝ := fun t ↦ Real.exp (-ψ t) * ∑ k ∈ Finset.Icc 1 (m + 1), (1 / (k ! : ℝ)) * S t ^ k
    have hg_eq : g = fun t ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
        (1 / (k ! : ℝ)) * (Real.exp (-ψ t) * S t ^ k) := funext fun t ↦ by
      simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hg_int : Integrable g volume := hg_eq ▸ integrable_finset_sum_fun fun k hk ↦
      (hLog.derivIntegrable (m + 1) k hn (Finset.mem_Icc.mp hk).1
        (Finset.mem_Icc.mp hk).2).const_mul _
    have hg_val : ∫ t : ℝ, g t ≤ Real.exp 1 * ((cPsi * (m + 1))! : ℝ) := by
      rw [hg_eq, integral_finsetSum _ fun k hk ↦ (hLog.derivIntegrable (m + 1) k hn
        (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).const_mul _]
      simp_rw [integral_const_mul]
      exact (((Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (hLog.derivBound (m + 1) k hn (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
        (by positivity)).trans_eq (Finset.sum_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right (sum_Icc_inv_factorial_le_exp (m + 1)) (by positivity)))
    let C : ℝ := ((m + 1)! : ℝ) * s⁻¹ * (|a| * cTildePsi) ^ (m + 1)
    have hg_aff : Integrable (fun x : ℝ ↦ g (a * x + b)) volume := by
      simpa [add_comm] using
        ((integrable_comp_mul_left_iff (fun z ↦ g (z + b)) ha).mpr (hg_int.comp_add_right b))
    have hpt : ∀ x : ℝ, ‖f x‖ ≤ C * g (a * x + b) := fun x ↦ by
      rw [Real.norm_eq_abs]; exact (abs_iteratedDeriv_exp_neg_comp_affine_sum_le hLog.smooth hs hc0
        a b hn x).trans_eq (by dsimp [C, g, S]; ring)
    have hf_int : Integrable f volume := (hg_aff.const_mul C).mono' hf_cont.aestronglyMeasurable
      (ae_of_all _ hpt)
    have hint_gaff : ∫ x : ℝ, C * g (a * x + b) =
        (s⁻¹ / |a|) * ((m + 1)! : ℝ) * (|a| * cTildePsi) ^ (m + 1) * ∫ t : ℝ, g t := by
      rw [integral_const_mul, show (fun x : ℝ ↦ g (a * x + b)) =
          fun x ↦ (fun z : ℝ ↦ g (z + b)) (a * x) from rfl,
        Measure.integral_comp_mul_left (fun z ↦ g (z + b)) a,
        integral_add_right_eq_self g b, smul_eq_mul, abs_inv]; dsimp [C]; field_simp [ha0.ne']
    exact ⟨hf_int, (integral_mono hf_int.abs (hg_aff.const_mul C) fun x ↦ by
      simpa [Real.norm_eq_abs] using hpt x).trans (hint_gaff ▸
      (mul_le_mul_of_nonneg_left hg_val (by positivity)).trans_eq (by ring))⟩

private lemma contDiff_iteratedDeriv_top {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    ∀ k : ℕ, ContDiff ℝ ⊤ (iteratedDeriv k g)
  | 0 => by simpa using hg
  | k + 1 => by
    rw [iteratedDeriv_succ']
    exact contDiff_iteratedDeriv_top (contDiff_succ_iff_deriv.mp hg).2.2 k

/-- Verification of `TargetRegularityAssumptions` (`assump_1:target`) on `Set.univ` for
`locationTargetDensity ψ τ` under `LogDensityAssumptions` for all `σ > 0` and `τ > 0`. -/
theorem targetRegularity_locationTarget {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hτ : 0 < τ) :
    TargetRegularityAssumptions Set.univ σ (locationTargetDensity ψ τ) := by
  have heq_all : ∀ y : ℝ, (fun t : ℝ ↦ locationTargetDensity ψ τ y t) =
      fun t ↦ τ⁻¹ * Real.exp (-ψ ((-τ⁻¹) * t + y / τ)) := fun y ↦ funext fun t ↦ by
    rw [locationTargetDensity_eq, show (-τ⁻¹) * t + y / τ = (y - t) / τ by ring]
  have hsmooth : ∀ y : ℝ, ContDiff ℝ ⊤ (fun x ↦ locationTargetDensity ψ τ y x) := fun y ↦ by
    rw [heq_all y]
    exact contDiff_const.mul
      ((hLog.smooth.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).neg.exp)
  refine ⟨hsmooth, fun k y θ _ ↦ ?_, fun y θ _ ↦ ?_⟩
  · have ha : (-τ⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hτ.ne')
    have h0 := (integrable_and_integral_abs_iteratedDeriv_exp_neg_affine hLog hτ ha (y / τ) k).1
    have h1 :=
      (integrable_and_integral_abs_iteratedDeriv_exp_neg_affine hLog hτ ha (y / τ) (k + 1)).1
    rw [← heq_all y] at h0 h1
    obtain ⟨htop, hbot, _⟩ := tendsto_atTop_atBot_zero_of_integrable_deriv
      ((contDiff_iteratedDeriv_top (hsmooth y) k).of_le le_top) h0
      (by simpa [iteratedDeriv_succ] using h1)
    have hbd : ∀ x : ℝ,
        ‖iteratedDeriv k (fun t ↦ locationTargetDensity ψ τ y t) x *
            Real.exp (-((x - θ) ^ 2 / (2 * σ ^ 2)))‖ ≤
          ‖iteratedDeriv k (fun t ↦ locationTargetDensity ψ τ y t) x‖ := fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    exact ⟨squeeze_zero_norm hbd (by simpa [Real.norm_eq_abs] using htop.abs),
      squeeze_zero_norm hbd (by simpa [Real.norm_eq_abs] using hbot.abs)⟩
  · let a : ℝ := -(Real.sqrt 2 * σ / τ); let b : ℝ := (y - θ) / τ
    have ha : a ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hσ).ne' hτ.ne')
    have haff : Integrable (fun x : ℝ ↦ Real.exp (-2 * ψ (a * x + b))) volume := by
      simpa [add_comm] using
        ((integrable_comp_mul_left_iff (fun z ↦ Real.exp (-2 * ψ (z + b))) ha).mpr
          (hLog.integrableExpTwo.comp_add_right b))
    have h2_int : Integrable
        (fun x : ℝ ↦ (locationTargetDensity ψ τ y (Real.sqrt 2 * σ * x + θ)) ^ 2) volume :=
      (haff.const_mul (τ⁻¹ ^ 2)).congr (ae_of_all _ fun x ↦ by
        dsimp only; rw [locationTargetDensity_eq, mul_pow, ← Real.exp_nat_mul,
          show a * x + b = (y - (Real.sqrt 2 * σ * x + θ)) / τ by dsimp [a, b]; ring]
        congr 2; push_cast; ring)
    refine h2_int.mono' (((hsmooth y).continuous.comp (by fun_prop)).pow 2 |>.mul
      (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private lemma setIntegral_location_change_var {A : Set ℝ} (hA : MeasurableSet A) (τ x : ℝ)
    (hτ : 0 < τ) (g : ℝ → ℝ) :
    ∫ y in {y : ℝ | (y - x) / τ ∈ A}, τ⁻¹ * g ((y - x) / τ) = ∫ t in A, g t := by
  let B : Set ℝ := {y : ℝ | (y - x) / τ ∈ A}
  have hB : MeasurableSet B := hA.preimage ((measurable_id.sub_const x).div_const τ)
  change ∫ y in B, τ⁻¹ * g ((y - x) / τ) = ∫ t in A, g t
  rw [← integral_indicator hB, ← integral_indicator hA]
  have hind : ∀ y : ℝ, B.indicator (fun y ↦ τ⁻¹ * g ((y - x) / τ)) y =
      τ⁻¹ * A.indicator g ((y - x) / τ) := fun y ↦ by
    by_cases hy : (y - x) / τ ∈ A
    · have hyB : y ∈ B := hy; simp [hy, hyB]
    · have hyB : y ∉ B := hy; simp [hy, hyB]
  simp_rw [hind, integral_const_mul, show (fun y : ℝ ↦ A.indicator g ((y - x) / τ)) =
      fun y ↦ (fun u : ℝ ↦ A.indicator g (u / τ)) (y - x) from rfl,
    integral_sub_right_eq_self (fun u ↦ A.indicator g (u / τ)) x,
    Measure.integral_comp_div (A.indicator g) τ, abs_of_pos hτ, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hτ.ne', one_mul]

private lemma integrable_exp_neg_mul_sum_lam {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) {lam : ℝ} (hlam : 0 < lam)
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Integrable (fun t : ℝ ↦ Real.exp (-ψ t) *
      (∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))) ^ k) volume := by
  let M : ℝ := max 1 (cTildePsi / lam); have hcT : 0 < cTildePsi := hLog.cTildePos
  have hd : ∀ j, Continuous fun t ↦ |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ)) := fun j ↦
    ((hLog.smooth.continuous_iteratedDeriv j (by simp)).abs).div_const _
  refine ((hLog.derivIntegrable n k hn hk1 hkn).const_mul ((M ^ n) ^ k)).mono'
    ((Real.continuous_exp.comp hLog.smooth.continuous.neg).mul ((by fun_prop : Continuous fun t ↦
      ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))).pow
        k)).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (by positivity)) k))]
  have hsum : ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ)) ≤
      M ^ n * ∑ j ∈ Finset.Icc 1 n, |iteratedDeriv j ψ t| / (cTildePsi ^ j * (j ! : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hpow : (cTildePsi / lam) ^ j ≤ M ^ n := (pow_le_pow_left₀ (by positivity)
      (le_max_right _ _) j).trans (pow_le_pow_right₀ (le_max_left _ _) (Finset.mem_Icc.mp hj).2)
    rw [show |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ)) = (cTildePsi / lam) ^ j *
      (|iteratedDeriv j ψ t| / (cTildePsi ^ j * (j ! : ℝ))) by
      rw [div_pow]; field_simp [hlam.ne', hcT.ne']]
    exact mul_le_mul_of_nonneg_right hpow (div_nonneg (abs_nonneg _) (by positivity))
  have hpow_k := pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (by positivity)) hsum k
  rw [mul_pow] at hpow_k
  exact (mul_le_mul_of_nonneg_left hpow_k (Real.exp_pos _).le).trans_eq (by ring)

private lemma geom_Icc_four_le_one (N : ℕ) : ∑ k ∈ Finset.Icc 1 N, (1 / 4 : ℝ) ^ k ≤ 1 := by
  have hsub : Finset.Icc 1 N ⊆ (Finset.range (N + 1)).erase 0 := fun k hk ↦ Finset.mem_erase.mpr
    ⟨by have := (Finset.mem_Icc.mp hk).1; omega,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) hsub
    (fun _ _ _ ↦ pow_nonneg (by norm_num) _)
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr (Nat.succ_pos N)), pow_zero] at hle
  have hm := mul_geom_sum (1 / 4 : ℝ) (N + 1)
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (N + 1)]

/-- Pointwise derivative bound for `locationTargetDensity ψ τ y` at scale `lam > 0`. -/
theorem abs_iteratedDeriv_locationTarget_le {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) {τ lam : ℝ}
    (hτ : 0 < τ) (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) (y x : ℝ) :
    |iteratedDeriv n (fun t ↦ locationTargetDensity ψ τ y t) x| ≤
      (n ! : ℝ) * (τ⁻¹ * Real.exp (-ψ ((y - x) / τ))) * (lam / τ) ^ n *
        ∑ k ∈ Finset.Icc 1 n, (1 / (k ! : ℝ)) *
          (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j ψ ((y - x) / τ)| / (lam ^ j * (j ! : ℝ))) ^ k := by
  have hbd := abs_iteratedDeriv_exp_neg_comp_affine_sum_le hψ hτ hlam (-τ⁻¹) (y / τ) hn x
  simpa only [show (fun t ↦ τ⁻¹ * Real.exp (-ψ ((-τ⁻¹) * t + y / τ))) =
      fun t ↦ locationTargetDensity ψ τ y t from funext fun t ↦ by
        rw [locationTargetDensity_eq, show (-τ⁻¹) * t + y / τ = (y - t) / τ by ring],
    show (-τ⁻¹) * x + y / τ = (y - x) / τ by ring,
    show |(-τ⁻¹ : ℝ)| * lam = lam / τ by rw [abs_neg, abs_of_pos (inv_pos.mpr hτ)]; ring] using hbd

/-- Auxiliary Lemma:
(i) Nonnegativity of `truncSignedKernel` on `goodSet ψ (2 * N) lam` when `τ ≥ 8 e λ σ N`;
(ii) Zero integral of higher derivatives of `exp (-ψ)` and tail bound on `goodSetᶜ`. -/
theorem aux_px_qx_nongaussian {ψ : ℝ → ℝ} {cPsi : ℕ} {cTildePsi σ τ lam : ℝ}
    (hLog : LogDensityAssumptions ψ cPsi cTildePsi) (hσ : 0 < σ) (hτ : 0 < τ) (hlam : 0 < lam)
    (N : ℕ) :
    (8 * Real.exp 1 * lam * σ * (N : ℝ) ≤ τ → ∀ x y : ℝ,
      (y - x) / τ ∈ goodSet ψ (2 * N) lam →
      0 ≤ truncSignedKernel N σ (locationTargetDensity ψ τ) y x) ∧
    (∀ n : ℕ, 1 ≤ n →
      Integrable (fun t : ℝ ↦ iteratedDeriv n (fun u : ℝ ↦ Real.exp (-ψ u)) t) volume ∧
        (∫ t : ℝ, iteratedDeriv n (fun u : ℝ ↦ Real.exp (-ψ u)) t) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 2 * N → ∀ x : ℝ,
      ∫ y in {y : ℝ | (y - x) / τ ∈ (goodSet ψ (2 * N) lam)ᶜ},
        |iteratedDeriv n (fun t ↦ locationTargetDensity ψ τ y t) x| ≤
          (n ! : ℝ) * lam ^ n * Real.exp n / τ ^ n * truncErr ψ (2 * N) lam) := by
  have heq_fn : ∀ y : ℝ, (fun t : ℝ ↦ locationTargetDensity ψ τ y t) =
      fun t ↦ τ⁻¹ * Real.exp (-ψ ((-τ⁻¹) * t + y / τ)) := fun y ↦ funext fun t ↦ by
    rw [locationTargetDensity_eq, show (-τ⁻¹) * t + y / τ = (y - t) / τ by ring]
  have h0d : ((0‼ : ℕ) : ℝ) = 1 := by exact_mod_cast (rfl : 0‼ = 1)
  refine ⟨fun hτ_ge x y hy ↦ ?_, fun n hn ↦ ?_, fun n hn hn2 x ↦ ?_⟩
  · by_cases hN0 : N = 0
    · subst hN0; rw [truncSignedKernel_eq]; simpa [h0d] using locationTargetDensity_nonneg hτ y x
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hterm : ∀ k ∈ Finset.Icc 1 N, (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
            |iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x| ≤
          (τ⁻¹ * Real.exp (-ψ ((y - x) / τ))) * (1 / 4 : ℝ) ^ k := fun k hk ↦ by
        obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
        have hsum_le : ∑ j ∈ Finset.Icc 1 (2 * k),
            |iteratedDeriv j ψ ((y - x) / τ)| / (lam ^ j * (j ! : ℝ)) ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
            fun _ _ _ ↦ div_nonneg (abs_nonneg _) (by positivity)).trans (mem_goodSet.mp hy)
        have hinner : ∑ j ∈ Finset.Icc 1 (2 * k), (1 / (j ! : ℝ)) * (∑ m ∈ Finset.Icc 1 (2 * k),
              |iteratedDeriv m ψ ((y - x) / τ)| / (lam ^ m * (m ! : ℝ))) ^ j ≤ Real.exp 1 :=
          (Finset.sum_le_sum fun _ _ ↦ mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (by positivity))
              hsum_le)).trans (sum_Icc_inv_factorial_le_exp (2 * k))
        have hmul1 := (mul_le_mul_of_nonneg_left (abs_iteratedDeriv_locationTarget_le hLog.smooth hτ
          hlam (by omega : 1 ≤ 2 * k) y x) (by positivity :
          0 ≤ σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ))).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinner (by positivity)) (by positivity))
        have hfac : ((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ) ≤ (2 * (N : ℝ)) ^ (2 * k) :=
          (factorial_div_doubleFactorial_le k).trans
            ((pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 2 * k)) (by omega)).trans
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * k ≤ 2 * N)) _))
        have hrat : (2 * (N : ℝ) * Real.exp 1 * lam * σ / τ) ^ (2 * k) ≤ (1 / 4 : ℝ) ^ k :=
          (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hτ).mpr (by linarith)) (2 * k)).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        have he1 : Real.exp 1 ≤ (Real.exp 1) ^ (2 * k) :=
          le_self_pow₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by omega)
        calc (σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
              |iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x|
            ≤ (τ⁻¹ * Real.exp (-ψ ((y - x) / τ))) * ((σ ^ (2 * k) *
                (((2 * k)! : ℝ) / (((2 * k)‼ : ℕ) : ℝ)) * (lam / τ) ^ (2 * k)) * Real.exp 1) :=
              hmul1.trans_eq (by ring)
          _ ≤ (τ⁻¹ * Real.exp (-ψ ((y - x) / τ))) * ((σ ^ (2 * k) * (2 * (N : ℝ)) ^ (2 * k) *
                (lam / τ) ^ (2 * k)) * (Real.exp 1) ^ (2 * k)) := by gcongr
          _ = (τ⁻¹ * Real.exp (-ψ ((y - x) / τ))) *
                (2 * (N : ℝ) * Real.exp 1 * lam * σ / τ) ^ (2 * k) := by
              field_simp [hτ.ne']; ring
          _ ≤ (τ⁻¹ * Real.exp (-ψ ((y - x) / τ))) * (1 / 4 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
      have hsum_k : ∑ k ∈ Finset.Icc 1 N, (-((-1 : ℝ) ^ k * σ ^ (2 * k) /
            (((2 * k)‼ : ℕ) : ℝ)) * iteratedDeriv (2 * k)
              (fun t ↦ locationTargetDensity ψ τ y t) x) ≤
          τ⁻¹ * Real.exp (-ψ ((y - x) / τ)) := by
        refine ((Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans_eq (by
          rw [abs_mul, abs_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (pow_nonneg hσ.le _), abs_of_nonneg (Nat.cast_nonneg _)])).trans
          (Finset.sum_le_sum hterm)).trans ?_
        rw [← Finset.mul_sum]; exact mul_le_of_le_one_right (by positivity) (geom_Icc_four_le_one N)
      rw [truncSignedKernel_eq, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, Nat.mul_zero, iteratedDeriv_zero, h0d, div_one]
      have hshift : ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ (k + 1) * σ ^ (2 * (k + 1)) /
            (((2 * (k + 1))‼ : ℕ) : ℝ)) *
            iteratedDeriv (2 * (k + 1)) (fun t ↦ locationTargetDensity ψ τ y t) x =
          -∑ k ∈ Finset.Icc 1 N, (-((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) *
            iteratedDeriv (2 * k) (fun t ↦ locationTargetDensity ψ τ y t) x) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k,
          by rw [Finset.mem_range] at hk; omega⟩) (fun _ _ _ _ heq ↦ by omega) (fun k hk ↦
          ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
            by rw [Finset.mem_Icc] at hk; omega⟩) (fun _ _ ↦ by ring)
      rw [hshift, locationTargetDensity_eq]; linarith
  · have heq_exp : (fun t : ℝ ↦ Real.exp (-ψ t)) =
        fun t ↦ (1 : ℝ)⁻¹ * Real.exp (-ψ (1 * t + 0)) := funext fun t ↦ by simp
    have h0 := heq_exp.symm ▸ (integrable_and_integral_abs_iteratedDeriv_exp_neg_affine
      hLog one_pos one_ne_zero 0 (n - 1)).1
    have h1 := heq_exp.symm ▸ (integrable_and_integral_abs_iteratedDeriv_exp_neg_affine
      hLog one_pos one_ne_zero 0 n).1
    have hd_eq : deriv (iteratedDeriv (n - 1) (fun u : ℝ ↦ Real.exp (-ψ u))) =
        iteratedDeriv n (fun u : ℝ ↦ Real.exp (-ψ u)) := by
      rw [← iteratedDeriv_succ, Nat.sub_add_cancel hn]
    exact ⟨h1, by simpa [hd_eq] using (tendsto_atTop_atBot_zero_of_integrable_deriv
      ((contDiff_iteratedDeriv_top hLog.smooth.neg.exp (n - 1)).of_le le_top)
      h0 (hd_eq ▸ h1)).2.2⟩
  · have h2N : 1 ≤ 2 * N := by omega
    let A : Set ℝ := (goodSet ψ (2 * N) lam)ᶜ; let B : Set ℝ := {y : ℝ | (y - x) / τ ∈ A}
    have hA : MeasurableSet A := (measurableSet_goodSet hLog.smooth (2 * N) lam).compl
    have hB : MeasurableSet B := hA.preimage ((measurable_id.sub_const x).div_const τ)
    let S : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.Icc 1 (2 * N),
      |iteratedDeriv j ψ t| / (lam ^ j * (j ! : ℝ))
    let g : ℝ → ℝ := fun t ↦ Real.exp (-ψ t) * ∑ k ∈ Finset.Icc 1 n, (1 / (k ! : ℝ)) * S t ^ k
    have hg_eq : g = fun t ↦ ∑ k ∈ Finset.Icc 1 n, (1 / (k ! : ℝ)) * (Real.exp (-ψ t) * S t ^ k) :=
      funext fun t ↦ by simp only [g, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hg_int : Integrable g volume := hg_eq ▸ integrable_finset_sum_fun fun k hk ↦
      (integrable_exp_neg_mul_sum_lam hLog hlam h2N (Finset.mem_Icc.mp hk).1
        ((Finset.mem_Icc.mp hk).2.trans hn2)).const_mul _
    have hpt : ∀ y : ℝ, |iteratedDeriv n (fun t ↦ locationTargetDensity ψ τ y t) x| ≤
        (n ! : ℝ) * lam ^ n / τ ^ n * (τ⁻¹ * g ((y - x) / τ)) := fun y ↦ by
      have hsum_le : ∑ j ∈ Finset.Icc 1 n,
          |iteratedDeriv j ψ ((y - x) / τ)| / (lam ^ j * (j ! : ℝ)) ≤ S ((y - x) / τ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hn2)
          fun _ _ _ ↦ div_nonneg (abs_nonneg _) (by positivity)
      have hinner : ∑ k ∈ Finset.Icc 1 n, (1 / (k ! : ℝ)) * (∑ j ∈ Finset.Icc 1 n,
            |iteratedDeriv j ψ ((y - x) / τ)| / (lam ^ j * (j ! : ℝ))) ^ k ≤
          ∑ k ∈ Finset.Icc 1 n, (1 / (k ! : ℝ)) * S ((y - x) / τ) ^ k := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦
          div_nonneg (abs_nonneg _) (by positivity)) hsum_le k) (by positivity)
      exact ((abs_iteratedDeriv_locationTarget_le hLog.smooth hτ hlam hn y x).trans
        (mul_le_mul_of_nonneg_left hinner (by positivity))).trans_eq
        (by dsimp only [g]; rw [div_pow]; ring)
    have hg_aff : Integrable (fun y : ℝ ↦ τ⁻¹ * g ((y - x) / τ)) volume := by
      simpa [sub_eq_add_neg] using
        (((integrable_comp_div_iff g hτ.ne').mpr hg_int).const_mul τ⁻¹).comp_sub_right x
    have hf_cont : Continuous fun y : ℝ ↦
        |iteratedDeriv n (fun t ↦ locationTargetDensity ψ τ y t) x| := by
      rw [show (fun y : ℝ ↦ |iteratedDeriv n (fun t ↦ locationTargetDensity ψ τ y t) x|) =
          fun y ↦ |τ⁻¹ * (-τ⁻¹) ^ n * iteratedDeriv n (fun u : ℝ ↦ Real.exp (-ψ u))
            ((y - x) / τ)| from funext fun y ↦ by
        congr 1; rw [heq_fn y, iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine
          hLog.smooth.neg.exp n (-τ⁻¹) (y / τ) x, show (-τ⁻¹) * x + y / τ = (y - x) / τ by ring]
        ring]
      exact (((hLog.smooth.neg.exp.continuous_iteratedDeriv n (by simp)).comp
        ((continuous_id.sub continuous_const).div_const τ)).const_mul _).abs
    have hf_int : IntegrableOn
        (fun y : ℝ ↦ |iteratedDeriv n (fun t ↦ locationTargetDensity ψ τ y t) x|) B volume :=
      ((hg_aff.const_mul _).mono' hf_cont.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hpt y)).integrableOn
    have hset_le : ∫ y in B, τ⁻¹ * g ((y - x) / τ) ≤ Real.exp n * truncErr ψ (2 * N) lam := by
      rw [setIntegral_location_change_var hA τ x hτ g, hg_eq, integral_finsetSum _ fun k hk ↦
        ((integrable_exp_neg_mul_sum_lam hLog hlam h2N (Finset.mem_Icc.mp hk).1
          ((Finset.mem_Icc.mp hk).2.trans hn2)).const_mul _).integrableOn]
      simp_rw [integral_const_mul]
      exact (((Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (integral_compl_goodSet_pow_le_truncErr ψ (Finset.mem_Icc.mp hk).1
          ((Finset.mem_Icc.mp hk).2.trans hn2) lam) (by positivity)).trans_eq
        (Finset.sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right
        (sum_Icc_inv_factorial_le_exp n) (truncErr_nonneg ψ (2 * N) hlam.le))).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by exact_mod_cast hn))
          (truncErr_nonneg ψ (2 * N) hlam.le))
    exact ((setIntegral_mono_on hf_int (hg_aff.const_mul _).integrableOn hB
      fun y _ ↦ hpt y).trans_eq (integral_const_mul _ _)).trans
      ((mul_le_mul_of_nonneg_left hset_le (by positivity)).trans_eq (by ring))

/-- Zero-order tail bound for `locationTargetDensity ψ τ` over the complement of `goodSet`. -/
theorem integral_compl_goodSet_locationTarget {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ⊤ ψ) {τ lam : ℝ}
    (hτ : 0 < τ) (hlam : 0 ≤ lam) (N : ℕ) (x : ℝ) :
    ∫ y in {y : ℝ | (y - x) / τ ∈ (goodSet ψ (2 * N) lam)ᶜ},
      locationTargetDensity ψ τ y x ≤ truncErr ψ (2 * N) lam := by
  have hA : MeasurableSet (goodSet ψ (2 * N) lam)ᶜ :=
    (measurableSet_goodSet hψ (2 * N) lam).compl
  simpa only [locationTargetDensity_eq] using (setIntegral_location_change_var hA τ x hτ
    (fun t ↦ Real.exp (-ψ t))).le.trans (integral_compl_goodSet_le_truncErr ψ (2 * N) hlam)

end Papers.arxiv_2510_07250
