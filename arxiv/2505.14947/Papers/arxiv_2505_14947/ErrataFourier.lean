module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianhong Zhao, "A finite dimensional trace
   formula", arXiv:2505.14947 (v1), https://arxiv.org/abs/2505.14947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2505_14947.Defs
public import Papers.arxiv_2505_14947.ErrataCounterexample

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fourier-Trace Summability for the Smooth Unitary Dipole Counterexample

This module proves under standard Lean axioms that for every Schwartz test function
`g : 𝓢(ℝ, ℂ)`, the Fourier trace coefficients
`weightedTraceDist counterexampleU counterexampleA m g` of the counterexample pair constructed
in `Papers/arxiv-2505.14947/ErrataCounterexample.lean` are absolutely summable over `m : ℤ`.

The proof changes variables on each eigenphase branch (`k = ψ₁(u)` and `k = ψ₂(u)`), combines
them into a dipole difference `diffPairMap (deriv ψ₁) (deriv ψ₂) g`, bounds all derivatives of
`ψ₁'`, `ψ₂'`, and `ψ₁' - ψ₂'` against `exp(k (u² + 1)^5)` and `exp(-(u² + 1)^7)`, and applies two
integrations by parts to obtain `O(m⁻²)` decay.

## Main declarations

* `Papers.«arxiv-2505.14947».summable_norm_weightedTraceDist_counterexample`

## Source correspondence

* `document.tex` (`arXiv:2505.14947v1`):
  Introduction (lines 99–103) and Proof section (lines 185–192).
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped Matrix InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2505_14947

section GrowthBounds

private lemma abs_le_sq_add_one (u : ℝ) : |u| ≤ u ^ 2 + 1 := by nlinarith [sq_abs u, abs_nonneg u]
private lemma one_le_sq_add_one (u : ℝ) : 1 ≤ u ^ 2 + 1 := by nlinarith [sq_nonneg u]

private def HasBoundWith (w f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
    ∀ u : ℝ, |f u| ≤ C * Real.exp ((k : ℝ) * (u ^ 2 + 1) ^ 5) * w u

private abbrev HasExpBound (f : ℝ → ℝ) : Prop := HasBoundWith (fun _ ↦ 1) f
private abbrev HasExpShiftBound (f : ℝ → ℝ) : Prop := HasBoundWith shiftCore f

private lemma hasBoundWith_neg {w f : ℝ → ℝ} (hf : HasBoundWith w f) :
    HasBoundWith w (fun u ↦ -f u) := by
  obtain ⟨hc, C, k, hC, hbd⟩ := hf; exact ⟨hc.neg, C, k, hC, fun u ↦ by simpa using hbd u⟩

private lemma hasBoundWith_add {w f g : ℝ → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hf : HasBoundWith w f) (hg : HasBoundWith w g) : HasBoundWith w (fun u ↦ f u + g u) := by
  obtain ⟨hcf, C₁, k₁, hC₁, hf₁⟩ := hf; obtain ⟨hcg, C₂, k₂, hC₂, hg₂⟩ := hg
  refine ⟨hcf.add hcg, C₁ + C₂, max k₁ k₂, add_nonneg hC₁ hC₂, fun u ↦ ?_⟩
  have hexp : ∀ k ≤ max k₁ k₂, Real.exp ((k : ℝ) * (u ^ 2 + 1) ^ 5) ≤
      Real.exp (((max k₁ k₂ : ℕ) : ℝ) * (u ^ 2 + 1) ^ 5) := fun k hk ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
  have h1 : C₁ * Real.exp ((k₁ : ℝ) * (u ^ 2 + 1) ^ 5) * w u ≤
      C₁ * Real.exp (((max k₁ k₂ : ℕ) : ℝ) * (u ^ 2 + 1) ^ 5) * w u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hexp k₁ (le_max_left _ _)) hC₁) (hw u)
  have h2 : C₂ * Real.exp ((k₂ : ℝ) * (u ^ 2 + 1) ^ 5) * w u ≤
      C₂ * Real.exp (((max k₁ k₂ : ℕ) : ℝ) * (u ^ 2 + 1) ^ 5) * w u :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hexp k₂ (le_max_right _ _)) hC₂) (hw u)
  linarith [abs_add_le (f u) (g u), hf₁ u, hg₂ u]

private lemma hasBoundWith_mul {w₁ w₂ f g : ℝ → ℝ} (hw₁ : ∀ u, 0 ≤ w₁ u)
    (hf : HasBoundWith w₁ f) (hg : HasBoundWith w₂ g) :
    HasBoundWith (fun u ↦ w₁ u * w₂ u) (fun u ↦ f u * g u) := by
  obtain ⟨hcf, C₁, k₁, hC₁, hf₁⟩ := hf; obtain ⟨hcg, C₂, k₂, hC₂, hg₂⟩ := hg
  refine ⟨hcf.mul hcg, C₁ * C₂, k₁ + k₂, mul_nonneg hC₁ hC₂, fun u ↦ ?_⟩
  have hexp : Real.exp ((k₁ : ℝ) * (u ^ 2 + 1) ^ 5) * Real.exp ((k₂ : ℝ) * (u ^ 2 + 1) ^ 5) =
      Real.exp (((k₁ + k₂ : ℕ) : ℝ) * (u ^ 2 + 1) ^ 5) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hm := mul_le_mul (hf₁ u) (hg₂ u) (abs_nonneg _)
    (mul_nonneg (mul_nonneg hC₁ (Real.exp_pos _).le) (hw₁ u))
  rw [← abs_mul] at hm; refine hm.trans_eq ?_; rw [← hexp]; ring

private lemma hasExpBound_const (c : ℝ) : HasExpBound (fun _ ↦ c) :=
  ⟨contDiff_const, |c|, 0, abs_nonneg c, fun _ ↦ by simp⟩

private lemma hasExpBound_add {f g : ℝ → ℝ} (hf : HasExpBound f) (hg : HasExpBound g) :
    HasExpBound (fun u ↦ f u + g u) := hasBoundWith_add (fun _ ↦ zero_le_one) hf hg

private lemma hasExpBound_mul {f g : ℝ → ℝ} (hf : HasExpBound f) (hg : HasExpBound g) :
    HasExpBound (fun u ↦ f u * g u) := by
  simpa only [mul_one] using hasBoundWith_mul (fun _ ↦ zero_le_one) hf hg

private inductive IsSpikeTerm : (ℝ → ℝ) → Prop
  | const (c : ℝ) : IsSpikeTerm (fun _ ↦ c)
  | id : IsSpikeTerm (fun u ↦ u)
  | sinHalf : IsSpikeTerm (fun u ↦ Real.sin (u / 2))
  | cosHalf : IsSpikeTerm (fun u ↦ Real.cos (u / 2))
  | expPowTen : IsSpikeTerm (fun u ↦ Real.exp (u ^ 10))
  | add {f g : ℝ → ℝ} : IsSpikeTerm f → IsSpikeTerm g → IsSpikeTerm (fun u ↦ f u + g u)
  | mul {f g : ℝ → ℝ} : IsSpikeTerm f → IsSpikeTerm g → IsSpikeTerm (fun u ↦ f u * g u)
  | pow {f : ℝ → ℝ} (k : ℕ) : IsSpikeTerm f → IsSpikeTerm (fun u ↦ f u ^ k)

private lemma IsSpikeTerm.hasExpBound {f : ℝ → ℝ} (hf : IsSpikeTerm f) : HasExpBound f := by
  induction hf with
  | const c => exact hasExpBound_const c
  | id =>
    refine ⟨contDiff_id, 1, 1, zero_le_one, fun u ↦ ?_⟩
    have h := (abs_le_sq_add_one u).trans
      (le_self_pow₀ (one_le_sq_add_one u) (by norm_num : 5 ≠ 0))
    simpa using h.trans (by linarith [Real.add_one_le_exp ((u ^ 2 + 1) ^ 5)])
  | sinHalf => exact ⟨Real.contDiff_sin.comp (contDiff_id.div_const 2), 1, 0, zero_le_one,
      fun u ↦ by simpa using Real.abs_sin_le_one (u / 2)⟩
  | cosHalf => exact ⟨Real.contDiff_cos.comp (contDiff_id.div_const 2), 1, 0, zero_le_one,
      fun u ↦ by simpa using Real.abs_cos_le_one (u / 2)⟩
  | expPowTen =>
    refine ⟨Real.contDiff_exp.comp (contDiff_id.pow 10), 1, 1, zero_le_one, fun u ↦ ?_⟩
    rw [abs_of_pos (Real.exp_pos _), one_mul, Nat.cast_one, one_mul, mul_one, Real.exp_le_exp,
      show u ^ 10 = (u ^ 2) ^ 5 by ring]
    exact pow_le_pow_left₀ (sq_nonneg u) (by linarith) 5
  | add _ _ ihf ihg => exact hasExpBound_add ihf ihg
  | mul _ _ ihf ihg => exact hasExpBound_mul ihf ihg
  | @pow f k _ ihf =>
    obtain ⟨hcf, C, m, hC, hf⟩ := ihf
    refine ⟨hcf.pow k, C ^ k, m * k, pow_nonneg hC k, fun u ↦ ?_⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) (hf u) k
    rw [← abs_pow] at h; refine h.trans_eq ?_
    rw [mul_one, mul_one, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma IsSpikeTerm.deriv_isSpikeTerm {f : ℝ → ℝ} (hf : IsSpikeTerm f) :
    IsSpikeTerm (deriv f) := by
  induction hf with
  | const _ => simpa only [deriv_const'] using IsSpikeTerm.const 0
  | id => simpa only [deriv_id''] using IsSpikeTerm.const 1
  | sinHalf =>
    have hfun : deriv (fun u : ℝ ↦ Real.sin (u / 2)) =
        fun u ↦ (1 / 2 : ℝ) * Real.cos (u / 2) := funext fun u ↦
      ((((hasDerivAt_id u).div_const 2).sin).congr_deriv (by dsimp [id_eq]; ring)).deriv
    rw [hfun]; exact (IsSpikeTerm.const _).mul IsSpikeTerm.cosHalf
  | cosHalf =>
    have hfun : deriv (fun u : ℝ ↦ Real.cos (u / 2)) =
        fun u ↦ (-(1 / 2 : ℝ)) * Real.sin (u / 2) := funext fun u ↦
      ((((hasDerivAt_id u).div_const 2).cos).congr_deriv (by dsimp [id_eq]; ring)).deriv
    rw [hfun]; exact (IsSpikeTerm.const _).mul IsSpikeTerm.sinHalf
  | expPowTen =>
    have hfun : deriv (fun u : ℝ ↦ Real.exp (u ^ 10)) =
        fun u ↦ ((10 : ℝ) * u ^ 9) * Real.exp (u ^ 10) := funext fun u ↦
      (((by simpa using hasDerivAt_pow 10 u :
        HasDerivAt (fun t : ℝ ↦ t ^ 10) (10 * u ^ 9) u).exp).congr_deriv (by ring)).deriv
    rw [hfun]; exact ((IsSpikeTerm.const 10).mul (IsSpikeTerm.id.pow 9)).mul IsSpikeTerm.expPowTen
  | @add f g hf hg ihf ihg =>
    rw [show deriv (fun u ↦ f u + g u) = fun u ↦ deriv f u + deriv g u from funext fun u ↦
      deriv_add (hf.hasExpBound.1.differentiable (by simp) u)
        (hg.hasExpBound.1.differentiable (by simp) u)]
    exact ihf.add ihg
  | @mul f g hf hg ihf ihg =>
    rw [show deriv (fun u ↦ f u * g u) = fun u ↦ deriv f u * g u + f u * deriv g u from funext
      fun u ↦ deriv_mul (hf.hasExpBound.1.differentiable (by simp) u)
        (hg.hasExpBound.1.differentiable (by simp) u)]
    exact (ihf.mul hg).add (hf.mul ihg)
  | @pow f k hf ihf =>
    rw [show deriv (fun u ↦ f u ^ k) = fun u ↦ ((k : ℝ) * f u ^ (k - 1)) * deriv f u
      from funext fun u ↦ ((hf.hasExpBound.1.differentiable (by simp) u).hasDerivAt.pow k).deriv]
    exact ((IsSpikeTerm.const (k : ℝ)).mul (hf.pow (k - 1))).mul ihf

private lemma isSpikeTerm_spikeExponent : IsSpikeTerm spikeExponent := by
  rw [show spikeExponent = fun u ↦ u ^ 4 * (1 + (-2 : ℝ) * Real.exp (u ^ 10) *
    (Real.sin (u / 2)) ^ 2) from funext fun u ↦ by rw [spikeExponent_def]; ring]
  exact (IsSpikeTerm.id.pow 4).mul ((IsSpikeTerm.const 1).add
    (((IsSpikeTerm.const (-2)).mul IsSpikeTerm.expPowTen).mul (IsSpikeTerm.sinHalf.pow 2)))

private lemma hasExpBound_spikeFn : HasExpBound spikeFn := by
  refine ⟨contDiff_spikeFn, 1, 1, zero_le_one, fun u ↦ ?_⟩
  rw [abs_of_pos (spikeFn_pos u), one_mul, Nat.cast_one, one_mul, mul_one]
  refine (spikeFn_le_exp_pow_four u).trans (Real.exp_le_exp.mpr ?_)
  have h1 : (1 : ℝ) ≤ (u ^ 2 + 1) ^ 3 := one_le_pow₀ (one_le_sq_add_one u)
  have h2 : u ^ 4 ≤ (u ^ 2 + 1) ^ 2 := by nlinarith [sq_nonneg u]
  nlinarith

private lemma hasExpBound_stepDeriv : HasExpBound stepDeriv := by
  rw [show stepDeriv = fun u ↦ 1 + spikeFn u from funext stepDeriv_def]
  exact hasExpBound_add (hasExpBound_const 1) hasExpBound_spikeFn

end GrowthBounds

section FourierSummability

private def HasShiftDecay (f : ℝ → ℝ) : Prop :=
  ∃ p : ℝ → ℝ, IsSpikeTerm p ∧ ∀ u : ℝ, f u = p u * shiftCore u

private lemma hasShiftDecay_shiftFn : HasShiftDecay shiftFn :=
  ⟨fun _ ↦ (1 / 100 : ℝ), IsSpikeTerm.const _, fun u ↦ shiftFn_def u⟩

private lemma HasShiftDecay.deriv {f : ℝ → ℝ} (hf : HasShiftDecay f) :
    HasShiftDecay (_root_.deriv f) := by
  obtain ⟨p, hp, hfeq⟩ := hf
  refine ⟨_, hp.deriv_isSpikeTerm.add (((((IsSpikeTerm.const (-14)).mul IsSpikeTerm.id).mul
    (((IsSpikeTerm.id.pow 2).add (IsSpikeTerm.const 1)).pow 6)).mul hp)), fun u ↦ ?_⟩
  rw [show f = fun t ↦ p t * shiftCore t from funext hfeq]
  have hd : HasDerivAt (fun t ↦ p t * shiftCore t)
      (_root_.deriv p u * shiftCore u + p u * (-14 * u * (u ^ 2 + 1) ^ 6 * shiftCore u)) u :=
    (hp.hasExpBound.1.differentiable (by simp) u).hasDerivAt.mul (hasDerivAt_shiftCore u)
  rw [hd.deriv]; ring

private lemma HasShiftDecay.hasExpShiftBound {f : ℝ → ℝ} (hf : HasShiftDecay f) :
    HasExpShiftBound f := by
  obtain ⟨p, hp, hfeq⟩ := hf; obtain ⟨hc, C, k, hC, hpbd⟩ := hp.hasExpBound
  refine ⟨(funext hfeq) ▸ (hc.mul contDiff_shiftCore), C, k, hC, fun u ↦ ?_⟩
  rw [hfeq u, abs_mul, abs_of_pos (shiftCore_pos u)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_right (hpbd u) (shiftCore_pos u).le

private lemma HasShiftDecay.hasExpBound {f : ℝ → ℝ} (hf : HasShiftDecay f) : HasExpBound f := by
  obtain ⟨hc, C, k, hC, hbd⟩ := hf.hasExpShiftBound
  exact ⟨hc, C, k, hC, fun u ↦ (hbd u).trans (by
    simpa only [mul_one] using mul_le_of_le_one_right
      (mul_nonneg hC (Real.exp_pos _).le) (shiftCore_le_one u))⟩

private lemma exp_powFive_mul_shiftCore_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      Real.exp ((k : ℝ) * (u ^ 2 + 1) ^ 5) * shiftCore u ≤ C * Real.exp (-(u ^ 2)) := by
  set A : ℝ := (k : ℝ) + 2
  refine ⟨Real.exp (A ^ 6 + A), (Real.exp_pos _).le, fun u ↦ ?_⟩
  rw [shiftCore_def, ← Real.exp_add]
  have hle : (k : ℝ) * (u ^ 2 + 1) ^ 5 + -((u ^ 2 + 1) ^ 7) ≤ (A ^ 6 + A) - u ^ 2 := by
    set t : ℝ := u ^ 2 + 1; have ht : 1 ≤ t := one_le_sq_add_one u
    have hA : 0 ≤ A ^ 6 + A := by positivity
    by_cases hbig : A ≤ t ^ 2
    · have h1 : (k : ℝ) * t ^ 5 - t ^ 7 ≤ -2 * t ^ 5 := by
        nlinarith [show (k : ℝ) - t ^ 2 ≤ -2 by linarith, one_le_pow₀ ht (n := 5)]
      have h2 : u ^ 2 ≤ t ^ 5 := by linarith [le_self_pow₀ ht (by norm_num : 5 ≠ 0)]
      linarith
    · have htA : t < A := by nlinarith [show t ≤ t ^ 2 by nlinarith]
      have hmul : (k : ℝ) * t ^ 5 ≤ A * A ^ 5 :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) htA.le 5)
          (by positivity) (by positivity)
      linarith [show 0 ≤ t ^ 7 by positivity, show u ^ 2 ≤ A by linarith,
        show A * A ^ 5 = A ^ 6 by ring]
  refine (Real.exp_le_exp.mpr hle).trans_eq ?_; rw [sub_eq_add_neg, Real.exp_add]

private lemma hasExpShiftBound_le_exp_neg_sq {f : ℝ → ℝ} (hf : HasExpShiftBound f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |f u| ≤ C * Real.exp (-(u ^ 2)) := by
  obtain ⟨_, C₁, k, hC₁, hbd⟩ := hf; obtain ⟨C₂, _, hsc⟩ := exp_powFive_mul_shiftCore_le k
  refine ⟨C₁ * C₂, by positivity, fun u ↦ (hbd u).trans ?_⟩
  rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left (hsc u) hC₁

private lemma hasExpBound_mul_shiftCore_le_exp_neg_sq {f : ℝ → ℝ} (hf : HasExpBound f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |f u| * shiftCore u ≤ C * Real.exp (-(u ^ 2)) := by
  obtain ⟨_, C₁, k, hC₁, hbd⟩ := hf; obtain ⟨C₂, _, hsc⟩ := exp_powFive_mul_shiftCore_le k
  refine ⟨C₁ * C₂, by positivity, fun u ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (hbd u) (shiftCore_pos u).le
  rw [mul_one, mul_assoc] at h1
  exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hsc u) hC₁)

private def HasNicePair (p₁ p₂ : ℝ → ℝ) : Prop :=
  HasExpBound p₁ ∧ HasExpBound p₂ ∧ HasExpShiftBound (fun u ↦ p₁ u - p₂ u)

private lemma HasNicePair.add {p₁ p₂ q₁ q₂ : ℝ → ℝ}
    (hp : HasNicePair p₁ p₂) (hq : HasNicePair q₁ q₂) :
    HasNicePair (fun u ↦ p₁ u + q₁ u) (fun u ↦ p₂ u + q₂ u) := by
  refine ⟨hasExpBound_add hp.1 hq.1, hasExpBound_add hp.2.1 hq.2.1, ?_⟩
  rw [show (fun u ↦ (p₁ u + q₁ u) - (p₂ u + q₂ u)) = fun u ↦ (p₁ u - p₂ u) + (q₁ u - q₂ u)
    from funext fun _ ↦ by ring]
  exact hasBoundWith_add (fun u ↦ (shiftCore_pos u).le) hp.2.2 hq.2.2

private lemma HasNicePair.mul {p₁ p₂ q₁ q₂ : ℝ → ℝ}
    (hp : HasNicePair p₁ p₂) (hq : HasNicePair q₁ q₂) :
    HasNicePair (fun u ↦ p₁ u * q₁ u) (fun u ↦ p₂ u * q₂ u) := by
  refine ⟨hasExpBound_mul hp.1 hq.1, hasExpBound_mul hp.2.1 hq.2.1, ?_⟩
  rw [show (fun u ↦ p₁ u * q₁ u - p₂ u * q₂ u) =
    fun u ↦ (p₁ u - p₂ u) * q₁ u + p₂ u * (q₁ u - q₂ u) from funext fun _ ↦ by ring]
  exact hasBoundWith_add (fun u ↦ (shiftCore_pos u).le)
    (by simpa only [mul_one] using hasBoundWith_mul (fun u ↦ (shiftCore_pos u).le) hp.2.2 hq.1)
    (by simpa only [one_mul] using hasBoundWith_mul (fun _ ↦ zero_le_one) hp.2.1 hq.2.2)

private lemma hasNicePair_add_shift {f s : ℝ → ℝ} (hf : HasExpBound f) (hs : HasShiftDecay s) :
    HasNicePair f (fun u ↦ f u + s u) := by
  refine ⟨hf, hasExpBound_add hf hs.hasExpBound, ?_⟩
  rw [show (fun u ↦ f u - (f u + s u)) = fun u ↦ -s u from funext fun _ ↦ by ring]
  exact hasBoundWith_neg hs.hasExpShiftBound

private lemma deriv_stepDeriv_eq :
    deriv stepDeriv = fun u ↦ deriv spikeExponent u * spikeFn u := funext fun u ↦ by
  have hd1 : HasDerivAt stepDeriv (deriv spikeFn u) u := by
    rw [show stepDeriv = fun t ↦ 1 + spikeFn t from funext stepDeriv_def]
    exact (contDiff_spikeFn.differentiable (by simp) u).hasDerivAt.const_add (1 : ℝ)
  exact hd1.deriv.trans (hasDerivAt_spikeFn u).deriv

private lemma hasExpBound_deriv_stepDeriv : HasExpBound (deriv stepDeriv) := by
  rw [deriv_stepDeriv_eq]
  exact hasExpBound_mul isSpikeTerm_spikeExponent.deriv_isSpikeTerm.hasExpBound hasExpBound_spikeFn

private lemma hasExpBound_deriv2_stepDeriv :
    HasExpBound (deriv (deriv stepDeriv)) := by
  have hfun : deriv (deriv stepDeriv) =
      fun u ↦ (deriv (deriv spikeExponent) u +
        deriv spikeExponent u * deriv spikeExponent u) * spikeFn u := by
    funext u; rw [deriv_stepDeriv_eq]
    have hd1 := (isSpikeTerm_spikeExponent.deriv_isSpikeTerm.hasExpBound.1.differentiable
      (by simp) u).hasDerivAt
    exact ((hd1.mul (hasDerivAt_spikeFn u)).congr_deriv (by ring)).deriv
  rw [hfun]; have hsp1 := isSpikeTerm_spikeExponent.deriv_isSpikeTerm
  exact hasExpBound_mul (hsp1.deriv_isSpikeTerm.add (hsp1.mul hsp1)).hasExpBound hasExpBound_spikeFn

private lemma hasNicePair_deriv_psi :
    HasNicePair (deriv counterexamplePsi1) (deriv counterexamplePsi2) := by
  rw [show deriv counterexamplePsi1 = stepDeriv from funext deriv_counterexamplePsi1,
    show deriv counterexamplePsi2 = fun u ↦ stepDeriv u + deriv shiftFn u
      from funext deriv_counterexamplePsi2]
  exact hasNicePair_add_shift hasExpBound_stepDeriv hasShiftDecay_shiftFn.deriv

private lemma hasNicePair_deriv2_psi :
    HasNicePair (deriv (deriv counterexamplePsi1)) (deriv (deriv counterexamplePsi2)) := by
  rw [show deriv counterexamplePsi1 = stepDeriv from funext deriv_counterexamplePsi1,
    show deriv counterexamplePsi2 = fun u ↦ stepDeriv u + deriv shiftFn u
      from funext deriv_counterexamplePsi2,
    show deriv (fun u ↦ stepDeriv u + deriv shiftFn u) =
      fun u ↦ deriv stepDeriv u + deriv (deriv shiftFn) u from
      funext fun u ↦ deriv_add (hasExpBound_stepDeriv.1.differentiable (by simp) u)
        (hasShiftDecay_shiftFn.deriv.hasExpBound.1.differentiable (by simp) u)]
  exact hasNicePair_add_shift hasExpBound_deriv_stepDeriv hasShiftDecay_shiftFn.deriv.deriv

private lemma hasNicePair_deriv3_psi :
    HasNicePair (deriv (deriv (deriv counterexamplePsi1)))
      (deriv (deriv (deriv counterexamplePsi2))) := by
  have hd2 : deriv (deriv counterexamplePsi2) =
      fun u ↦ deriv stepDeriv u + deriv (deriv shiftFn) u := by
    rw [show deriv counterexamplePsi2 = fun u ↦ stepDeriv u + deriv shiftFn u
      from funext deriv_counterexamplePsi2]
    exact funext fun u ↦ deriv_add (hasExpBound_stepDeriv.1.differentiable (by simp) u)
      (hasShiftDecay_shiftFn.deriv.hasExpBound.1.differentiable (by simp) u)
  rw [show deriv counterexamplePsi1 = stepDeriv from funext deriv_counterexamplePsi1, hd2,
    show deriv (fun u ↦ deriv stepDeriv u + deriv (deriv shiftFn) u) =
      fun u ↦ deriv (deriv stepDeriv) u + deriv (deriv (deriv shiftFn)) u from
      funext fun u ↦ deriv_add (hasExpBound_deriv_stepDeriv.1.differentiable (by simp) u)
        (hasShiftDecay_shiftFn.deriv.deriv.hasExpBound.1.differentiable (by simp) u)]
  exact hasNicePair_add_shift hasExpBound_deriv2_stepDeriv hasShiftDecay_shiftFn.deriv.deriv.deriv

private def diffPairMap (p₁ p₂ : ℝ → ℝ) (h : 𝓢(ℝ, ℂ)) (u : ℝ) : ℂ :=
  (p₁ u : ℂ) * h (counterexamplePsi1 u) - (p₂ u : ℂ) * h (counterexamplePsi2 u)

private lemma diffPairMap_integrable {p₁ p₂ : ℝ → ℝ} (hp : HasNicePair p₁ p₂) (h : 𝓢(ℝ, ℂ)) :
    Integrable (diffPairMap p₁ p₂ h) volume := by
  set M₀ : ℝ := (SchwartzMap.seminorm ℝ 0 0) h; set h' : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℝ ℂ h
  set M₁ : ℝ := (SchwartzMap.seminorm ℝ 0 0) h'
  have hM₀ : ∀ x : ℝ, ‖h x‖ ≤ M₀ := fun x ↦ h.norm_le_seminorm ℝ x
  have hM₁ : ∀ x : ℝ, ‖deriv h x‖ ≤ M₁ := fun x ↦ by
    simpa [h', SchwartzMap.derivCLM_apply] using h'.norm_le_seminorm ℝ x
  obtain ⟨C₁, hC₁, hbd1⟩ := hasExpShiftBound_le_exp_neg_sq hp.2.2
  obtain ⟨C₂, hC₂, hbd2⟩ := hasExpBound_mul_shiftCore_le_exp_neg_sq hp.2.1
  set C : ℝ := C₁ * M₀ + C₂ * (M₁ / 100)
  have hcont : Continuous (diffPairMap p₁ p₂ h) :=
    ((Complex.ofRealCLM.continuous.comp hp.1.1.continuous).mul
      (h.continuous.comp contDiff_counterexamplePsi1.continuous)).sub
      ((Complex.ofRealCLM.continuous.comp hp.2.1.1.continuous).mul
        (h.continuous.comp contDiff_counterexamplePsi2.continuous))
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg (h 0)).trans (hM₀ 0)
  have hM₁_nonneg : 0 ≤ M₁ := (norm_nonneg (deriv h 0)).trans (hM₁ 0)
  have hC_nonneg : 0 ≤ C := by positivity
  refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul C).mono
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  have hsplit : diffPairMap p₁ p₂ h u = ((p₁ u - p₂ u : ℝ) : ℂ) * h (counterexamplePsi1 u) +
      (p₂ u : ℂ) * (h (counterexamplePsi1 u) - h (counterexamplePsi2 u)) := by
    unfold diffPairMap; push_cast; ring
  have hdiff_h : ‖h (counterexamplePsi1 u) - h (counterexamplePsi2 u)‖ ≤
      M₁ * (1 / 100 : ℝ) * shiftCore u := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := (h : ℝ → ℂ))
      (x := counterexamplePsi2 u) (y := counterexamplePsi1 u)
      (fun _ _ ↦ h.differentiableAt) (fun x _ ↦ hM₁ x) convex_univ (Set.mem_univ _)
      (Set.mem_univ _)
    have hdist : ‖counterexamplePsi1 u - counterexamplePsi2 u‖ = (1 / 100 : ℝ) * shiftCore u := by
      rw [counterexamplePsi2_eq, Real.norm_eq_abs, sub_add_cancel_left, abs_neg,
        abs_of_pos (shiftFn_pos u), shiftFn_def]
    exact hmv.trans (by rw [hdist]; ring_nf; rfl)
  rw [hsplit]
  have hterm1 : |p₁ u - p₂ u| * ‖h (counterexamplePsi1 u)‖ ≤ C₁ * Real.exp (-(u ^ 2)) * M₀ :=
    mul_le_mul (hbd1 u) (hM₀ _) (norm_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
  have hterm2 : |p₂ u| * ‖h (counterexamplePsi1 u) - h (counterexamplePsi2 u)‖ ≤
      C₂ * Real.exp (-(u ^ 2)) * (M₁ / 100) := by
    have hm := mul_le_mul_of_nonneg_left hdiff_h (abs_nonneg (p₂ u))
    have hbd := mul_le_mul_of_nonneg_right (hbd2 u) (by positivity : 0 ≤ M₁ / 100)
    linarith
  have hadd := norm_add_le (((p₁ u - p₂ u : ℝ) : ℂ) * h (counterexamplePsi1 u))
    ((p₂ u : ℂ) * (h (counterexamplePsi1 u) - h (counterexamplePsi2 u)))
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at hadd
  have hCeq : C₁ * Real.exp (-(u ^ 2)) * M₀ + C₂ * Real.exp (-(u ^ 2)) * (M₁ / 100) =
      C * Real.exp (-1 * u ^ 2) := by simp only [C]; ring_nf
  rw [Real.norm_of_nonneg (mul_nonneg hC_nonneg (Real.exp_pos _).le)]; linarith

private lemma hasDerivAt_diffPairMap {p₁ p₂ : ℝ → ℝ} (hp₁ : Differentiable ℝ p₁)
    (hp₂ : Differentiable ℝ p₂) (h : 𝓢(ℝ, ℂ)) (u : ℝ) :
    HasDerivAt (diffPairMap p₁ p₂ h)
      (diffPairMap (deriv p₁) (deriv p₂) h u +
        diffPairMap (fun t ↦ p₁ t * deriv counterexamplePsi1 t)
          (fun t ↦ p₂ t * deriv counterexamplePsi2 t) (SchwartzMap.derivCLM ℝ ℂ h) u) u := by
  have hp1c : HasDerivAt (fun t : ℝ ↦ (p₁ t : ℂ)) ((deriv p₁ u : ℝ) : ℂ) u :=
    (hp₁ u).hasDerivAt.ofReal_comp
  have hp2c : HasDerivAt (fun t : ℝ ↦ (p₂ t : ℂ)) ((deriv p₂ u : ℝ) : ℂ) u :=
    (hp₂ u).hasDerivAt.ofReal_comp
  have hcomp1 := ((h.differentiableAt.hasDerivAt.scomp u
    ((contDiff_counterexamplePsi1.differentiable (by simp) u).hasDerivAt)).congr_deriv
      Complex.real_smul)
  have hcomp2 := ((h.differentiableAt.hasDerivAt.scomp u
    ((contDiff_counterexamplePsi2.differentiable (by simp) u).hasDerivAt)).congr_deriv
      Complex.real_smul)
  refine ((hp1c.mul hcomp1).sub (hp2c.mul hcomp2)).congr_deriv ?_
  simp only [diffPairMap, SchwartzMap.derivCLM_apply, Function.comp_apply, Complex.ofReal_mul]
  ring

private lemma matrix_diagonal_zpow {d : Fin 2 → ℂ} (hd : ∀ i, d i ≠ 0) (m : ℤ) :
    Matrix.diagonal d ^ m = Matrix.diagonal (fun i ↦ d i ^ m) := by
  cases m with
  | ofNat r => simp only [Int.ofNat_eq_natCast, zpow_natCast, Matrix.diagonal_pow]; rfl
  | negSucc r =>
    rw [zpow_negSucc, Matrix.diagonal_pow]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [zpow_negSucc, hd]

private lemma integrable_exp_I_mul_schwartz {θ : ℝ → ℝ} (hθ : Continuous θ)
    (m : ℤ) (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun k : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ k : ℂ)) * g k) volume := by
  refine (g.integrable (μ := volume)).mono ?_ (Filter.Eventually.of_forall fun k ↦ ?_)
  · exact ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hθ))).mul g.continuous).aestronglyMeasurable
  · rw [norm_mul, show Complex.I * (m : ℂ) * (θ k : ℂ) = (((m : ℝ) * θ k : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma fourier_cov_eq_and_integrable {ψ θ : ℝ → ℝ}
    (hψ_diff : Differentiable ℝ ψ) (hψ_pos : ∀ u, 0 < deriv ψ u)
    (hψ_mono : StrictMono ψ) (hψ_surj : Function.Surjective ψ)
    (hθ_cont : Continuous θ) (hθψ : ∀ u, θ (ψ u) = u) (m : ℤ) (g : 𝓢(ℝ, ℂ)) :
    (∫ k : ℝ, Complex.exp (Complex.I * (m : ℂ) * (θ k : ℂ)) * g k =
      ∫ u : ℝ, Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) *
        (((deriv ψ u : ℝ) : ℂ) * g (ψ u))) ∧
      Integrable (fun u : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) *
        (((deriv ψ u : ℝ) : ℂ) * g (ψ u))) volume := by
  have hi := integrable_exp_I_mul_schwartz hθ_cont m g
  have himg : ψ '' Set.univ = Set.univ := Set.image_univ_of_surjective hψ_surj
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := ψ)
    (f' := deriv ψ) MeasurableSet.univ (fun u _ ↦ (hψ_diff u).hasDerivAt.hasDerivWithinAt)
    hψ_mono.injective.injOn (fun k ↦ Complex.exp (Complex.I * (m : ℂ) * (θ k : ℂ)) * g k)
  rw [himg, setIntegral_univ, setIntegral_univ] at hcov
  have heqv := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul (f := ψ)
    (f' := deriv ψ) MeasurableSet.univ (fun u _ ↦ (hψ_diff u).hasDerivAt.hasDerivWithinAt)
    hψ_mono.injective.injOn (fun k ↦ Complex.exp (Complex.I * (m : ℂ) * (θ k : ℂ)) * g k)).mp
    (himg ▸ hi.integrableOn)
  rw [integrableOn_univ] at heqv
  have hcongr : ∀ u : ℝ, |deriv ψ u| •
      (Complex.exp (Complex.I * (m : ℂ) * (θ (ψ u) : ℂ)) * g (ψ u)) =
      Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) * (((deriv ψ u : ℝ) : ℂ) * g (ψ u)) :=
    fun u ↦ by rw [abs_of_pos (hψ_pos u), Complex.real_smul, hθψ u]; ring
  exact ⟨hcov.trans (integral_congr_ae (Filter.Eventually.of_forall hcongr)),
    heqv.congr (Filter.Eventually.of_forall hcongr)⟩

private lemma weightedTraceDist_counterexample_eq_fourier (m : ℤ) (g : 𝓢(ℝ, ℂ)) :
    weightedTraceDist counterexampleU counterexampleA m g =
      ∫ u : ℝ, Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) *
        diffPairMap (deriv counterexamplePsi1) (deriv counterexamplePsi2) g u := by
  have hUc : Continuous counterexampleU := by
    rw [show counterexampleU = fun k : ℝ ↦ Matrix.diagonal
      ![Complex.exp (Complex.I * (counterexampleTheta1 k : ℂ)),
        Complex.exp (Complex.I * (counterexampleTheta2 k : ℂ))] from
      funext counterexampleU_def]
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_counterexampleTheta1))
    · exact continuous_const
    · exact continuous_const
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_counterexampleTheta2))
  have hAc : Continuous counterexampleA := by
    rw [show counterexampleA = fun _ ↦ Matrix.diagonal ![(1 : ℂ), (-1 : ℂ)] from
      funext counterexampleA_def]
    exact continuous_const
  rw [weightedTraceDist_apply hUc counterexampleU_mem_unitaryGroup hAc
    isUniformlyBoundedMatrix_counterexampleA m g]
  have htr : ∀ k : ℝ, (counterexampleU k ^ m * counterexampleA k).trace =
      Complex.exp (Complex.I * (m : ℂ) * (counterexampleTheta1 k : ℂ)) -
        Complex.exp (Complex.I * (m : ℂ) * (counterexampleTheta2 k : ℂ)) := fun k ↦ by
    rw [counterexampleU_def, counterexampleA_def,
      matrix_diagonal_zpow (fun i ↦ by fin_cases i <;> exact Complex.exp_ne_zero _),
      Matrix.diagonal_mul_diagonal]
    simp only [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_neg_one, ← Complex.exp_int_mul]
    rw [show (m : ℂ) * (Complex.I * (counterexampleTheta1 k : ℂ)) =
        Complex.I * (m : ℂ) * (counterexampleTheta1 k : ℂ) by ring,
      show (m : ℂ) * (Complex.I * (counterexampleTheta2 k : ℂ)) =
        Complex.I * (m : ℂ) * (counterexampleTheta2 k : ℂ) by ring, ← sub_eq_add_neg]
  simp_rw [htr, sub_mul]
  have hi1 := integrable_exp_I_mul_schwartz continuous_counterexampleTheta1 m g
  have hi2 := integrable_exp_I_mul_schwartz continuous_counterexampleTheta2 m g
  have hc1 := fourier_cov_eq_and_integrable (contDiff_counterexamplePsi1.differentiable (by simp))
    (fun u ↦ lt_trans zero_lt_one (one_lt_deriv_counterexamplePsi1 u))
    strictMono_counterexamplePsi1 surjective_counterexamplePsi1 continuous_counterexampleTheta1
    counterexampleTheta1_psi1 m g
  have hc2 := fourier_cov_eq_and_integrable (contDiff_counterexamplePsi2.differentiable (by simp))
    (fun u ↦ by linarith [half_lt_deriv_counterexamplePsi2 u])
    strictMono_counterexamplePsi2 surjective_counterexamplePsi2 continuous_counterexampleTheta2
    counterexampleTheta2_psi2 m g
  rw [integral_sub hi1 hi2, hc1.1, hc2.1, ← integral_sub hc1.2 hc2.2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp only [diffPairMap]; ring)

private lemma integrable_exp_mul_of_integrable {f : ℝ → ℂ} (hf : Integrable f volume) (m : ℤ) :
    Integrable (fun u : ℝ ↦ f u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))) volume := by
  refine hf.mono ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · exact hf.aestronglyMeasurable.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
  · rw [norm_mul, show Complex.I * (m : ℂ) * (u : ℂ) = (((m : ℝ) * u : ℝ) : ℂ) * Complex.I
      by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma ibp_exp_mul {f f' : ℝ → ℂ} (hd : ∀ u : ℝ, HasDerivAt f (f' u) u)
    (hf : Integrable f volume) (hf' : Integrable f' volume) {m : ℤ} (hm : m ≠ 0) :
    ∫ u : ℝ, f u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) =
      -((Complex.I * (m : ℂ))⁻¹) *
        ∫ u : ℝ, f' u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) := by
  let c : ℂ := Complex.I * (m : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
  let e : ℝ → ℂ := fun u ↦ Complex.exp (c * (u : ℂ))
  let v : ℝ → ℂ := fun u ↦ c⁻¹ * e u
  have hv : ∀ u : ℝ, HasDerivAt v (e u) u := fun u ↦
    ((Complex.ofRealCLM.hasDerivAt.const_mul c).cexp.const_mul c⁻¹).congr_deriv (by
      change c⁻¹ * (Complex.exp (c * (u : ℂ)) * (c * (1 : ℂ))) = Complex.exp (c * (u : ℂ))
      rw [mul_one, ← mul_assoc, mul_comm c⁻¹ (Complex.exp (c * (u : ℂ))), mul_assoc,
        inv_mul_cancel₀ hc, mul_one])
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun u _ ↦ hd u) (fun u _ ↦ hv u) (integrable_exp_mul_of_integrable hf m)
    ((integrable_exp_mul_of_integrable hf' m).const_mul c⁻¹ |>.congr
      (Filter.Eventually.of_forall fun u ↦ by simp [v, e, c]; ring))
    ((integrable_exp_mul_of_integrable hf m).const_mul c⁻¹ |>.congr
      (Filter.Eventually.of_forall fun u ↦ by simp [v, e, c]; ring))
  have hrhs : ∫ u : ℝ, f' u * v u = c⁻¹ * ∫ u : ℝ, f' u * e u := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [v]; ring)
  simpa [e, c, hrhs] using hibp

/-- For every Schwartz test function `g : 𝓢(ℝ, ℂ)`, the Fourier trace coefficients of
`(counterexampleU, counterexampleA)` are absolutely summable. -/
theorem summable_norm_weightedTraceDist_counterexample (g : 𝓢(ℝ, ℂ)) :
    Summable (fun m : ℤ ↦ ‖weightedTraceDist counterexampleU counterexampleA m g‖) := by
  set p1 := deriv counterexamplePsi1; set p2 := deriv counterexamplePsi2
  set dp1 := deriv p1; set dp2 := deriv p2
  set q1 := fun u ↦ p1 u * p1 u; set q2 := fun u ↦ p2 u * p2 u
  set g' := SchwartzMap.derivCLM ℝ ℂ g; set g'' := SchwartzMap.derivCLM ℝ ℂ g'
  let F₀ : ℝ → ℂ := diffPairMap p1 p2 g
  let F₁ : ℝ → ℂ := fun u ↦ diffPairMap dp1 dp2 g u + diffPairMap q1 q2 g' u
  let F₂ : ℝ → ℂ := fun u ↦
    (diffPairMap (deriv dp1) (deriv dp2) g u +
      diffPairMap (fun t ↦ dp1 t * p1 t) (fun t ↦ dp2 t * p2 t) g' u) +
    (diffPairMap (deriv q1) (deriv q2) g' u +
      diffPairMap (fun t ↦ q1 t * p1 t) (fun t ↦ q2 t * p2 t) g'' u)
  have hnp1 := hasNicePair_deriv_psi; have hnp2 := hasNicePair_deriv2_psi
  have hnp3 := hasNicePair_deriv3_psi; have hnp_q := hnp1.mul hnp1
  have hnp_dq : HasNicePair (deriv q1) (deriv q2) := by
    have hq1 : deriv q1 = fun u ↦ dp1 u * p1 u + p1 u * dp1 u := funext fun u ↦
      deriv_mul (hnp1.1.1.differentiable (by simp) u) (hnp1.1.1.differentiable (by simp) u)
    have hq2 : deriv q2 = fun u ↦ dp2 u * p2 u + p2 u * dp2 u := funext fun u ↦
      deriv_mul (hnp1.2.1.1.differentiable (by simp) u) (hnp1.2.1.1.differentiable (by simp) u)
    rw [hq1, hq2]; exact (hnp2.mul hnp1).add (hnp1.mul hnp2)
  have hI0 : Integrable F₀ volume := diffPairMap_integrable hnp1 g
  have hI1 : Integrable F₁ volume :=
    (diffPairMap_integrable hnp2 g).add (diffPairMap_integrable hnp_q g')
  have hI2 : Integrable F₂ volume :=
    ((diffPairMap_integrable hnp3 g).add (diffPairMap_integrable (hnp2.mul hnp1) g')).add
      ((diffPairMap_integrable hnp_dq g').add (diffPairMap_integrable (hnp_q.mul hnp1) g''))
  have hd0 : ∀ u : ℝ, HasDerivAt F₀ (F₁ u) u := fun u ↦
    hasDerivAt_diffPairMap (hnp1.1.1.differentiable (by simp))
      (hnp1.2.1.1.differentiable (by simp)) g u
  have hd1 : ∀ u : ℝ, HasDerivAt F₁ (F₂ u) u := fun u ↦
    (hasDerivAt_diffPairMap (hnp2.1.1.differentiable (by simp))
      (hnp2.2.1.1.differentiable (by simp)) g u).add
      (hasDerivAt_diffPairMap (hnp_q.1.1.differentiable (by simp))
        (hnp_q.2.1.1.differentiable (by simp)) g' u)
  set C : ℝ := ∫ u : ℝ, ‖F₂ u‖
  have hbound : ∀ m : ℤ, ‖weightedTraceDist counterexampleU counterexampleA m g‖ ≤
      (if m = 0 then ‖weightedTraceDist counterexampleU counterexampleA 0 g‖ else 0) +
        C * (1 / (m : ℝ) ^ 2) := fun m ↦ by
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), zero_add,
        weightedTraceDist_counterexample_eq_fourier m g]
      have h1 : ∫ u : ℝ, Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) * F₀ u =
          -((Complex.I * (m : ℂ))⁻¹) *
            ∫ u : ℝ, F₁ u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) := by
        rw [show (fun u : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) * F₀ u) =
            fun u ↦ F₀ u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ)) from
              funext fun _ ↦ mul_comm _ _]
        exact ibp_exp_mul hd0 hI0 hI1 hm
      rw [h1, ibp_exp_mul hd1 hI1 hI2 hm]
      have hnorm_inv : ‖-((Complex.I * (m : ℂ))⁻¹)‖ = 1 / |(m : ℝ)| := by
        rw [norm_neg, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_div]
      have hint_norm : ‖∫ u : ℝ, F₂ u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))‖ ≤ C := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
        rw [norm_mul, show Complex.I * (m : ℂ) * (u : ℂ) = (((m : ℝ) * u : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [norm_mul, norm_mul, hnorm_inv]
      have hmul : (1 / |(m : ℝ)|) * ((1 / |(m : ℝ)|) *
          ‖∫ u : ℝ, F₂ u * Complex.exp (Complex.I * (m : ℂ) * (u : ℂ))‖) ≤
          (1 / |(m : ℝ)|) * ((1 / |(m : ℝ)|) * C) := by gcongr
      refine hmul.trans_eq ?_; rw [← mul_assoc, ← sq_abs (m : ℝ)]; ring
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    ((summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp at hm; simp [hm]).add
      ((Real.summable_one_div_int_pow.mpr one_lt_two).mul_left C))

end FourierSummability

end Papers.arxiv_2505_14947

end

end
