module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Jaure, Christopher Maulen, "Existence
   and uniqueness of Remotely Almost Periodic solutions of differential equations and
   applications", arXiv:2509.11069, https://arxiv.org/abs/2509.11069. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11069.RemotelyAlmostPeriodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Ergodic Means, Exponential Filtering, and Non-Ergodicity of Remotely Almost Periodic Functions

Formalizes under standard Lean axioms the ergodic-mean foundations, exponential filter estimates,
and a counterexample to universal ergodicity for remotely almost periodic (`RAP`) functions from
Diego Jaure and Christopher Maulén, `arXiv:2509.11069`.

## Main declarations & source correspondence

- `HasErgodicMean`, `IsErgodic`, `HasUniformMeanOn`, `HasUniformMeanOn.exists_hasFDerivAt`:
  symmetric ergodic mean, linearity, shift invariance, periodic-plus-decaying uniform means, and
  `C¹` regularity on balls.
- `rapNonErgodicWitness`, `counterexample_rap_not_ergodic`,
  `not_tendsto_integral_zero_rapNonErgodicWitness`: `RAP` witness `t ↦ sin (log (1 + |t|))`
  disproving universal ergodicity of `RAP` functions (see `README.md#formalization-notes` for the
  averaging factor).
- `expFilter`, `runningAvgSup`, `laplaceAvgModulus`, `uniformRunningAvg`,
  `uniformLaplaceModulus`: exponential filter estimates and uniform convergence of the Laplace
  average modulus as `ν → 0⁺`.
-/

@[expose] public section

namespace Papers.arxiv_2509_11069

open MeasureTheory

/-! ### Ergodic means, uniform means, and differentiability of averaged vector fields -/

section ErgodicMeans

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f : ℝ → E` has symmetric ergodic mean `m : E` if `(2 * T)⁻¹ • ∫ t in (-T)..T, f t → m`. -/
def HasErgodicMean (f : ℝ → E) (m : E) : Prop :=
  Filter.Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, f t) Filter.atTop (nhds m)
lemma hasErgodicMean_def (f : ℝ → E) (m : E) : HasErgodicMean f m =
    Filter.Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, f t) Filter.atTop (nhds m) := rfl
@[simp, grind =] lemma hasErgodicMean_iff {f : ℝ → E} {m : E} : HasErgodicMean f m ↔
    Filter.Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, f t) Filter.atTop (nhds m) := Iff.rfl

/-- `f : ℝ → E` is ergodic if it admits a symmetric ergodic mean `m : E`. -/
def IsErgodic (f : ℝ → E) : Prop := ∃ m : E, HasErgodicMean f m
lemma isErgodic_def (f : ℝ → E) : IsErgodic f = (∃ m : E, HasErgodicMean f m) := rfl
@[simp, grind =] lemma isErgodic_iff {f : ℝ → E} :
    IsErgodic f ↔ ∃ m : E, HasErgodicMean f m := Iff.rfl
lemma HasErgodicMean.isErgodic {f : ℝ → E} {m : E} (h : HasErgodicMean f m) : IsErgodic f := ⟨m, h⟩

/-- Uniqueness of the ergodic mean. -/
theorem HasErgodicMean.unique {f : ℝ → E} {m₁ m₂ : E}
    (h₁ : HasErgodicMean f m₁) (h₂ : HasErgodicMean f m₂) : m₁ = m₂ := tendsto_nhds_unique h₁ h₂
/-- Constant functions have themselves as ergodic mean. -/
theorem hasErgodicMean_const [CompleteSpace E] (c : E) : HasErgodicMean (fun _ : ℝ ↦ c) c := by
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T (hT : 0 < T)
  rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]
/-- Constant functions are ergodic. -/
theorem isErgodic_const [CompleteSpace E] (c : E) : IsErgodic (fun _ : ℝ ↦ c) :=
  (hasErgodicMean_const c).isErgodic
/-- Negation preserves ergodic means. -/
theorem HasErgodicMean.neg {f : ℝ → E} {m : E} (h : HasErgodicMean f m) :
    HasErgodicMean (fun t ↦ -f t) (-m) := by
  simpa only [HasErgodicMean, intervalIntegral.integral_neg, smul_neg] using Filter.Tendsto.neg h
/-- Negation preserves ergodicity. -/
theorem IsErgodic.neg {f : ℝ → E} (h : IsErgodic f) : IsErgodic (fun t ↦ -f t) :=
  let ⟨m, hm⟩ := h; ⟨-m, hm.neg⟩
/-- Constant scalar multiplication preserves ergodic means. -/
theorem HasErgodicMean.const_smul {f : ℝ → E} {m : E} (h : HasErgodicMean f m) (c : ℝ) :
    HasErgodicMean (fun t ↦ c • f t) (c • m) :=
  (Filter.Tendsto.const_smul h c).congr fun _ ↦ by rw [intervalIntegral.integral_smul, smul_comm]
/-- Constant scalar multiplication preserves ergodicity. -/
theorem IsErgodic.const_smul {f : ℝ → E} (h : IsErgodic f) (c : ℝ) : IsErgodic (fun t ↦ c • f t) :=
  let ⟨m, hm⟩ := h; ⟨c • m, hm.const_smul c⟩
/-- Addition preserves ergodic means for functions integrable on symmetric intervals. -/
theorem HasErgodicMean.add_of_intervalIntegrable {f g : ℝ → E} {mf mg : E}
    (hf_int : ∀ᶠ T in Filter.atTop, IntervalIntegrable f volume (-T) T)
    (hg_int : ∀ᶠ T in Filter.atTop, IntervalIntegrable g volume (-T) T)
    (hf : HasErgodicMean f mf) (hg : HasErgodicMean g mg) :
    HasErgodicMean (fun t ↦ f t + g t) (mf + mg) := by
  refine (Filter.Tendsto.add hf hg).congr' ?_; filter_upwards [hf_int, hg_int] with T hTf hTg
  rw [intervalIntegral.integral_add hTf hTg, smul_add]
/-- Addition preserves ergodic means for continuous functions. -/
theorem HasErgodicMean.add {f g : ℝ → E} {mf mg : E} (hf_cont : Continuous f)
    (hg_cont : Continuous g) (hf : HasErgodicMean f mf) (hg : HasErgodicMean g mg) :
    HasErgodicMean (fun t ↦ f t + g t) (mf + mg) :=
  hf.add_of_intervalIntegrable
    (Filter.Eventually.of_forall fun T ↦ hf_cont.intervalIntegrable (-T) T)
    (Filter.Eventually.of_forall fun T ↦ hg_cont.intervalIntegrable (-T) T) hg
/-- Addition preserves ergodicity for continuous functions. -/
theorem IsErgodic.add {f g : ℝ → E} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsErgodic f) (hg : IsErgodic g) : IsErgodic (fun t ↦ f t + g t) :=
  let ⟨mf, hmf⟩ := hf; let ⟨mg, hmg⟩ := hg; ⟨mf + mg, hmf.add hf_cont hg_cont hmg⟩
/-- Subtraction preserves ergodic means for functions integrable on symmetric intervals. -/
theorem HasErgodicMean.sub_of_intervalIntegrable {f g : ℝ → E} {mf mg : E}
    (hf_int : ∀ᶠ T in Filter.atTop, IntervalIntegrable f volume (-T) T)
    (hg_int : ∀ᶠ T in Filter.atTop, IntervalIntegrable g volume (-T) T)
    (hf : HasErgodicMean f mf) (hg : HasErgodicMean g mg) :
    HasErgodicMean (fun t ↦ f t - g t) (mf - mg) := by
  refine (Filter.Tendsto.sub hf hg).congr' ?_; filter_upwards [hf_int, hg_int] with T hTf hTg
  rw [intervalIntegral.integral_sub hTf hTg, smul_sub]
/-- Subtraction preserves ergodic means for continuous functions. -/
theorem HasErgodicMean.sub {f g : ℝ → E} {mf mg : E} (hf_cont : Continuous f)
    (hg_cont : Continuous g) (hf : HasErgodicMean f mf) (hg : HasErgodicMean g mg) :
    HasErgodicMean (fun t ↦ f t - g t) (mf - mg) :=
  hf.sub_of_intervalIntegrable
    (Filter.Eventually.of_forall fun T ↦ hf_cont.intervalIntegrable (-T) T)
    (Filter.Eventually.of_forall fun T ↦ hg_cont.intervalIntegrable (-T) T) hg
/-- Subtraction preserves ergodicity for continuous functions. -/
theorem IsErgodic.sub {f g : ℝ → E} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : IsErgodic f) (hg : IsErgodic g) : IsErgodic (fun t ↦ f t - g t) :=
  let ⟨mf, hmf⟩ := hf; let ⟨mg, hmg⟩ := hg; ⟨mf - mg, hmf.sub hf_cont hg_cont hmg⟩
/-- Time translation invariance of the ergodic mean for continuous bounded functions. -/
theorem HasErgodicMean.comp_add_right {f : ℝ → E} {m : E} (hf_cont : Continuous f)
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf : HasErgodicMean f m) (r : ℝ) :
    HasErgodicMean (fun t ↦ f (t + r)) m := by
  rcases hf_bdd with ⟨C, hC⟩
  have herr : Filter.Tendsto (fun T : ℝ ↦
      (2 * T)⁻¹ • ((∫ t in (-T)..T, f (t + r)) - ∫ t in (-T)..T, f t))
      Filter.atTop (nhds (0 : E)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using Filter.Tendsto.const_mul (C * |r|) tendsto_inv_atTop_zero)
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T (hT : 0 < T)
    have hdiff : (∫ t in (-T)..T, f (t + r)) - ∫ t in (-T)..T, f t =
        (∫ u in (-T + r)..(-T), f u) + ∫ u in T..(T + r), f u := by
      rw [intervalIntegral.integral_comp_add_right,
        ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hf_cont.intervalIntegrable (-T + r) (-T)) (hf_cont.intervalIntegrable (-T) (T + r)),
        ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hf_cont.intervalIntegrable (-T) T) (hf_cont.intervalIntegrable T (T + r))]; abel
    have hb1 : ‖∫ u in (-T + r)..(-T), f u‖ ≤ C * |r| := by
      simpa only [sub_add_cancel_left, abs_neg] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := -T + r) (b := -T) fun u _ ↦ hC u
    have hb2 : ‖∫ u in T..(T + r), f u‖ ≤ C * |r| := by
      simpa only [add_sub_cancel_left] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + r) fun u _ ↦ hC u
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb1 hb2))
      (by positivity)).trans_eq (by field_simp [hT.ne']; ring)
  exact (show Filter.Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • (∫ t in (-T)..T, f t) +
      (2 * T)⁻¹ • ((∫ t in (-T)..T, f (t + r)) - ∫ t in (-T)..T, f t)) Filter.atTop (nhds m) by
    simpa only [add_zero] using Filter.Tendsto.add hf herr).congr
    fun T ↦ by rw [← smul_add, add_sub_cancel]
/-- Ergodicity of a continuous bounded function is invariant under time shifts. -/
theorem IsErgodic.comp_add_right {f : ℝ → E} (hf_cont : Continuous f)
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hf : IsErgodic f) (r : ℝ) :
    IsErgodic (fun t ↦ f (t + r)) := let ⟨m, hm⟩ := hf; ⟨m, hm.comp_add_right hf_cont hf_bdd r⟩
/-- Shift-invariance equivalence for ergodic means of continuous bounded functions. -/
theorem hasErgodicMean_comp_add_right_iff {f : ℝ → E} {m : E} (hf_cont : Continuous f)
    (hf_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (r : ℝ) :
    HasErgodicMean (fun t ↦ f (t + r)) m ↔ HasErgodicMean f m := by
  refine ⟨fun hr ↦ ?_, fun h ↦ h.comp_add_right hf_cont hf_bdd r⟩
  rcases hf_bdd with ⟨C, hC⟩
  have hshift := hr.comp_add_right (hf_cont.comp (continuous_id.add continuous_const))
    ⟨C, fun t ↦ hC (t + r)⟩ (-r)
  rwa [show (fun t ↦ (f ∘ (id + fun _ ↦ r)) (t + -r)) = f from by ext t; simp] at hshift

/-- Uniform ergodic mean of `f : ℝ → X → E` on `W : Set X`. -/
def HasUniformMeanOn {X : Type*} (W : Set X) (f : ℝ → X → E) (f_avg : X → E) : Prop :=
  ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ s : ℝ, ∀ x ∈ W,
    ‖T⁻¹ • (∫ u in (0 : ℝ)..T, f (s - u) x) - f_avg x‖ ≤ ε
lemma hasUniformMeanOn_def {X : Type*} (W : Set X) (f : ℝ → X → E) (f_avg : X → E) :
    HasUniformMeanOn W f f_avg = (∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ s : ℝ, ∀ x ∈ W,
      ‖T⁻¹ • (∫ u in (0 : ℝ)..T, f (s - u) x) - f_avg x‖ ≤ ε) := rfl
@[simp, grind =] lemma hasUniformMeanOn_iff {X : Type*} {W : Set X} {f : ℝ → X → E}
    {f_avg : X → E} : HasUniformMeanOn W f f_avg ↔ ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ s : ℝ,
      ∀ x ∈ W, ‖T⁻¹ • (∫ u in (0 : ℝ)..T, f (s - u) x) - f_avg x‖ ≤ ε := Iff.rfl
lemma HasUniformMeanOn.mono {X : Type*} {W₁ W₂ : Set X} {f : ℝ → X → E} {f_avg : X → E}
    (hf : HasUniformMeanOn W₂ f f_avg) (hW : W₁ ⊆ W₂) : HasUniformMeanOn W₁ f f_avg :=
  fun ε hε ↦ let ⟨T₀, hT₀, h⟩ := hf ε hε; ⟨T₀, hT₀, fun T hT s x hx ↦ h T hT s x (hW hx)⟩
/-- Uniqueness of uniform ergodic means on `W`. -/
theorem HasUniformMeanOn.unique_on {X : Type*} {W : Set X} {f : ℝ → X → E} {g₁ g₂ : X → E}
    (h₁ : HasUniformMeanOn W f g₁) (h₂ : HasUniformMeanOn W f g₂) : ∀ x ∈ W, g₁ x = g₂ x := by
  intro x hx; refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rcases h₁ (ε / 2) (half_pos hε) with ⟨T₁, _, hb₁⟩
  rcases h₂ (ε / 2) (half_pos hε) with ⟨T₂, _, hb₂⟩
  let T : ℝ := max T₁ T₂
  rw [dist_eq_norm, show g₁ x - g₂ x = (T⁻¹ • (∫ u in (0 : ℝ)..T, f (0 - u) x) - g₂ x) -
      (T⁻¹ • (∫ u in (0 : ℝ)..T, f (0 - u) x) - g₁ x) by abel]
  exact (norm_sub_le _ _).trans (add_le_add (hb₂ T (le_max_right _ _) 0 x hx)
    (hb₁ T (le_max_left _ _) 0 x hx) |>.trans_eq (add_halves ε))
/-- A uniform mean on `W` specializes to the symmetric ergodic mean for every `x ∈ W`. -/
theorem HasUniformMeanOn.hasErgodicMean {X : Type*} {W : Set X} {f : ℝ → X → E} {f_avg : X → E}
    (hf : HasUniformMeanOn W f f_avg) {x : X} (hx : x ∈ W) :
    HasErgodicMean (fun t ↦ f t x) (f_avg x) := by
  rw [hasErgodicMean_iff, Metric.tendsto_atTop]; intro ε hε
  rcases hf (ε / 2) (half_pos hε) with ⟨T₀, _, hb⟩; refine ⟨T₀, fun T hT ↦ ?_⟩
  rw [dist_eq_norm, show ∫ t in (-T)..T, f t x = ∫ u in (0 : ℝ)..(2 * T), f (T - u) x by
    rw [intervalIntegral.integral_comp_sub_left (fun t ↦ f t x) T, sub_zero,
      show T - 2 * T = -T by ring]]
  exact (hb (2 * T) (by linarith) T x hx).trans_lt (half_lt_self hε)
/-- Symmetric shifted ergodic convergence follows from `HasUniformMeanOn`. -/
theorem HasUniformMeanOn.tendsto_symmetric {X : Type*} {W : Set X} {f : ℝ → X → E}
    {f_avg : X → E} (hf : HasUniformMeanOn W f f_avg) :
    ∀ ε > 0, ∃ T₀ > 0, ∀ T ≥ T₀, ∀ s : ℝ, ∀ x ∈ W,
      ‖(2 * T)⁻¹ • (∫ t in (-T)..T, f (t + s) x) - f_avg x‖ ≤ ε := by
  intro ε hε; rcases hf ε hε with ⟨T₀, hT₀, hb⟩; refine ⟨T₀, hT₀, fun T hT s x hx ↦ ?_⟩
  rw [show ∫ t in (-T)..T, f (t + s) x = ∫ u in (0 : ℝ)..(2 * T), f (s + T - u) x by
    rw [← show ∫ u in (0 : ℝ)..(2 * T), f (T - u + s) x = ∫ t in (-T)..T, f (t + s) x by
      rw [intervalIntegral.integral_comp_sub_left (fun t ↦ f (t + s) x) T, sub_zero,
        show T - 2 * T = -T by ring]]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring_nf]
  exact hb (2 * T) (by linarith) (s + T) x hx
/-- Subtracting the uniform mean from a `t`-continuous family yields uniform mean `0`. -/
theorem HasUniformMeanOn.sub_avg [CompleteSpace E] {X : Type*} {W : Set X}
    {f : ℝ → X → E} {f_avg : X → E} (hf_cont : ∀ x ∈ W, Continuous fun t ↦ f t x)
    (hf : HasUniformMeanOn W f f_avg) :
    HasUniformMeanOn W (fun t x ↦ f t x - f_avg x) (fun _ ↦ 0) := by
  intro ε hε; rcases hf ε hε with ⟨T₀, hT₀, hb⟩; refine ⟨T₀, hT₀, fun T hT s x hx ↦ ?_⟩
  have hint : IntervalIntegrable (fun u ↦ f (s - u) x) volume 0 T :=
    ((hf_cont x hx).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, sub_zero, smul_sub, smul_smul, inv_mul_cancel₀ (lt_of_lt_of_le hT₀ hT).ne', one_smul]
  exact hb T hT s x hx

private lemma periodic_integral_nat_mul {P : ℝ} {g : ℝ → E}
    (hper : Function.Periodic g P) (hcont : Continuous g) (a : ℝ) (k : ℕ) :
    ∫ v in a..(a + (k : ℝ) * P), g v = (k : ℝ) • ∫ v in (0 : ℝ)..P, g v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ∫ v in (a + (k : ℝ) * P)..(a + (k : ℝ) * P + P), g v = ∫ v in (0 : ℝ)..P, g v := by
      simpa only [zero_add] using hper.intervalIntegral_add_eq (a + (k : ℝ) * P) 0
    rw [show a + ((k + 1 : ℕ) : ℝ) * P = a + (k : ℝ) * P + P by push_cast; ring,
      ← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable a (a + (k : ℝ) * P))
        (hcont.intervalIntegrable (a + (k : ℝ) * P) (a + (k : ℝ) * P + P)),
      ih, hstep, Nat.cast_add, Nat.cast_one, add_smul, one_smul]

private lemma periodic_uniformMean_piece {P : ℝ} (hP : 0 < P) {g : ℝ → E} {B : ℝ} (hB : 0 ≤ B)
    (hper : Function.Periodic g P) (hcont : Continuous g) (hg_bdd : ∀ t : ℝ, ‖g t‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) {T : ℝ} (hT : 4 * B * P / ε ≤ T) (hT0 : 0 < T) (s : ℝ) :
    ‖T⁻¹ • (∫ u in (0 : ℝ)..T, g (s - u)) - P⁻¹ • ∫ t in (0 : ℝ)..P, g t‖ ≤ ε / 2 := by
  have heq_sub : ∫ u in (0 : ℝ)..T, g (s - u) = ∫ v in (s - T)..s, g v := by
    simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left g (a := (0 : ℝ)) (b := T) s
  let k : ℕ := ⌊T / P⌋₊; let a : ℝ := s - T; let b : ℝ := a + (k : ℝ) * P
  have hk_le : (k : ℝ) * P ≤ T := (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg hT0.le hP.le))
  have hk_lt : T < ((k : ℝ) + 1) * P :=
    (div_lt_iff₀ hP).mp (by exact_mod_cast Nat.lt_floor_add_one (T / P))
  have hr0 : 0 ≤ s - b := by dsimp [a, b]; linarith
  have hrP : s - b ≤ P := by dsimp [a, b]; linarith
  let I₀ : E := ∫ t in (0 : ℝ)..P, g t
  have hsplit : ∫ v in a..s, g v = (k : ℝ) • I₀ + ∫ v in b..s, g v := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b s),
      periodic_integral_nat_mul hper hcont a k]
  have hcoef : T⁻¹ * (k : ℝ) - P⁻¹ = -(T⁻¹ * (s - b) * P⁻¹) := by
    have hT_eq : (k : ℝ) * P - T = -(s - b) := by dsimp [a, b]; ring
    field_simp [hT0.ne', hP.ne']; nlinarith [hT_eq]
  have hdiff : T⁻¹ • (∫ u in (0 : ℝ)..T, g (s - u)) - P⁻¹ • I₀ =
      T⁻¹ • ((∫ v in b..s, g v) - (s - b) • (P⁻¹ • I₀)) := by
    have hR : T⁻¹ • ((∫ v in b..s, g v) - (s - b) • (P⁻¹ • I₀)) =
        (-(T⁻¹ * (s - b) * P⁻¹)) • I₀ + T⁻¹ • ∫ v in b..s, g v := by
      rw [smul_sub, smul_smul, smul_smul, neg_smul]; abel
    rw [heq_sub, hsplit, smul_add, smul_smul, hR,
      ← show (T⁻¹ * (k : ℝ) - P⁻¹) • I₀ + T⁻¹ • ∫ v in b..s, g v =
          ((T⁻¹ * (k : ℝ)) • I₀ + T⁻¹ • ∫ v in b..s, g v) - P⁻¹ • I₀ by rw [sub_smul]; abel,
      hcoef]
  have hI₀_bound : ‖P⁻¹ • I₀‖ ≤ B := by
    have hb : ‖I₀‖ ≤ B * P := by simpa only [sub_zero, abs_of_pos hP] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := P) fun t _ ↦ hg_bdd t
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hP.le)]
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hP.le)).trans_eq (by field_simp [hP.ne'])
  have hrem_bound : ‖∫ v in b..s, g v‖ ≤ B * P := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := s)
      fun v _ ↦ hg_bdd v
    rw [abs_of_nonneg hr0] at hb; exact hb.trans (mul_le_mul_of_nonneg_left hrP hB)
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT0.le)]
  calc T⁻¹ * ‖(∫ v in b..s, g v) - (s - b) • (P⁻¹ • I₀)‖ ≤ T⁻¹ * (B * P + P * B) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hrem_bound
          (by rw [norm_smul, Real.norm_of_nonneg hr0]
              exact mul_le_mul hrP hI₀_bound (norm_nonneg _) hP.le))) (inv_nonneg.mpr hT0.le)
    _ = (2 * B * P) / T := by ring
    _ ≤ ε / 2 := by rw [div_le_iff₀ hT0]; have hm := mul_le_mul_of_nonneg_right hT hε.le
                    rw [div_mul_cancel₀ _ hε.ne'] at hm; linarith

private lemma vanishing_uniformMean_piece {g : ℝ → E} {B R ε : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hε : 0 < ε) (hcont : Continuous g) (hg_bdd : ∀ t : ℝ, ‖g t‖ ≤ B)
    (hg_van : ∀ t : ℝ, R ≤ |t| → ‖g t‖ ≤ ε / 4)
    {T : ℝ} (hT : 8 * R * B / ε ≤ T) (hT0 : 0 < T) (s : ℝ) :
    ‖T⁻¹ • (∫ u in (0 : ℝ)..T, g (s - u))‖ ≤ ε / 2 := by
  have heq_sub : ∫ u in (0 : ℝ)..T, g (s - u) = ∫ v in (s - T)..s, g v := by
    simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left g (a := (0 : ℝ)) (b := T) s
  let a : ℝ := s - T; let u₁ : ℝ := max a (min s (-R)); let u₂ : ℝ := max a (min s R)
  have hau₁ : a ≤ u₁ := le_max_left _ _; have hu₁₂ : u₁ ≤ u₂ := max_le_max le_rfl
    (min_le_min le_rfl (by linarith)); have hu₂s : u₂ ≤ s := max_le (by linarith) (min_le_left _ _)
  have hsplit : ∫ v in a..s, g v =
      (∫ v in a..u₁, g v) + (∫ v in u₁..u₂, g v) + ∫ v in u₂..s, g v := by
    rw [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable a u₁) (hcont.intervalIntegrable u₁ u₂),
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable a u₂) (hcont.intervalIntegrable u₂ s)]
  have h1 : ‖∫ v in a..u₁, g v‖ ≤ (ε / 4) * (u₁ - a) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hau₁)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := u₁) fun v hv ↦ by
        rw [Set.uIoc_of_le hau₁, Set.mem_Ioc] at hv
        have hv_le : v ≤ -R := by
          rcases le_or_gt a (-R) with ha | ha
          · exact hv.2.trans (max_le ha (min_le_right _ _))
          · have hu1 : u₁ = a := max_eq_left ((min_le_right _ _).trans ha.le)
            exfalso; linarith [hv.1, hv.2]
        exact hg_van v (by rw [abs_of_nonpos (by linarith)]; linarith)
  have h2 : ‖∫ v in u₁..u₂, g v‖ ≤ B * (2 * R) := by
    have hlen : |u₂ - u₁| ≤ 2 * R := by
      rw [abs_of_nonneg (sub_nonneg.mpr hu₁₂)]
      dsimp [u₁, u₂]; simp only [max_def, min_def]; split_ifs <;> linarith
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (a := u₁) (b := u₂)
      fun v _ ↦ hg_bdd v).trans (mul_le_mul_of_nonneg_left hlen hB)
  have h3 : ‖∫ v in u₂..s, g v‖ ≤ (ε / 4) * (s - u₂) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr hu₂s)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := u₂) (b := s) fun v hv ↦ by
        rw [Set.uIoc_of_le hu₂s, Set.mem_Ioc] at hv
        have hv_ge : R ≤ v := by
          rcases le_or_gt R s with hs | hs
          · exact ((le_min hs le_rfl).trans (le_max_right _ _)).trans hv.1.le
          · have hu2 : u₂ = s := by
              dsimp [u₂]; rw [min_eq_left hs.le]; exact max_eq_right (sub_le_self s hT0.le)
            exfalso; linarith [hv.1, hv.2]
        exact hg_van v (by rw [abs_of_nonneg (by linarith)]; exact hv_ge)
  rw [heq_sub, hsplit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT0.le)]
  calc T⁻¹ * ‖(∫ v in a..u₁, g v) + (∫ v in u₁..u₂, g v) + ∫ v in u₂..s, g v‖ ≤
        T⁻¹ * ((ε / 4) * (u₁ - a) + B * (2 * R) + (ε / 4) * (s - u₂)) :=
        mul_le_mul_of_nonneg_left (((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)).trans (add_le_add (add_le_add h1 h2) h3))
          (inv_nonneg.mpr hT0.le)
    _ ≤ T⁻¹ * ((ε / 4) * T + 2 * R * B) := mul_le_mul_of_nonneg_left
        (by have hlen : (u₁ - a) + (s - u₂) ≤ T := by dsimp [a]; linarith
            nlinarith) (inv_nonneg.mpr hT0.le)
    _ = ε / 4 + (2 * R * B) / T := by field_simp [hT0.ne']
    _ ≤ ε / 2 := by
        have hdiv : (2 * R * B) / T ≤ ε / 4 := by
          rw [div_le_iff₀ hT0]; have hm := mul_le_mul_of_nonneg_right hT hε.le
          rw [div_mul_cancel₀ _ hε.ne'] at hm; linarith
        linarith

/-- Every periodic-plus-decaying family on `W` admits a uniform mean on `W`. -/
theorem hasUniformMeanOn_periodic_add_tendsto_zero {X : Type*} {W : Set X} {P : ℝ} (hP : 0 < P)
    {f_per f_van : ℝ → X → E} (hper : ∀ t : ℝ, ∀ x ∈ W, f_per (t + P) x = f_per t x)
    (hper_cont : ∀ x ∈ W, Continuous fun t ↦ f_per t x)
    (hper_bdd : ∃ C₁ : ℝ, ∀ t ∈ Set.Icc 0 P, ∀ x ∈ W, ‖f_per t x‖ ≤ C₁)
    (hvan_cont : ∀ x ∈ W, Continuous fun t ↦ f_van t x)
    (hvan_bdd : ∃ C₂ : ℝ, ∀ t : ℝ, ∀ x ∈ W, ‖f_van t x‖ ≤ C₂)
    (hvan_lim : ∀ ε > 0, ∃ R > 0, ∀ t : ℝ, R ≤ |t| → ∀ x ∈ W, ‖f_van t x‖ ≤ ε) :
    HasUniformMeanOn W (fun t x ↦ f_per t x + f_van t x)
      (fun x ↦ P⁻¹ • ∫ t in (0 : ℝ)..P, f_per t x) := by
  rcases hper_bdd with ⟨C₁, hC₁⟩; rcases hvan_bdd with ⟨C₂, hC₂⟩
  let B₁ : ℝ := max 0 C₁; let B₂ : ℝ := max 0 C₂
  have hper_global : ∀ t : ℝ, ∀ x ∈ W, ‖f_per t x‖ ≤ B₁ := fun t x hx ↦ by
    have hpx : Function.Periodic (fun s ↦ f_per s x) P := fun s ↦ hper s x hx
    let k : ℤ := ⌊t / P⌋
    have hk_le : (k : ℝ) * P ≤ t := (le_div_iff₀ hP).mp (Int.floor_le (t / P))
    have hk_lt : t < ((k : ℝ) + 1) * P := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))
    have hshift : f_per (t - (k : ℝ) * P) x = f_per t x := by
      simpa only [zsmul_eq_mul, sub_add_cancel] using (hpx.int_mul k (t - (k : ℝ) * P)).symm
    rw [← hshift]; exact (hC₁ _ ⟨by linarith, by linarith⟩ x hx).trans (le_max_right 0 C₁)
  intro ε hε; rcases hvan_lim (ε / 4) (by positivity) with ⟨R, hR, hR_van⟩
  refine ⟨max 1 (max (4 * B₁ * P / ε) (8 * R * B₂ / ε)), by positivity, fun T hT s x hx ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := periodic_uniformMean_piece hP (le_max_left 0 C₁) (fun t ↦ hper t x hx)
    (hper_cont x hx) (fun t ↦ hper_global t x hx) hε
    (((le_max_left _ _).trans (le_max_right _ _)).trans hT) hT_pos s
  have h2 := vanishing_uniformMean_piece (le_max_left 0 C₂) hR hε (hvan_cont x hx)
    (fun t ↦ (hC₂ t x hx).trans (le_max_right 0 C₂)) (fun t ht ↦ hR_van t ht x hx)
    (((le_max_right _ _).trans (le_max_right _ _)).trans hT) hT_pos s
  have hint1 : IntervalIntegrable (fun u ↦ f_per (s - u) x) volume 0 T :=
    ((hper_cont x hx).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun u ↦ f_van (s - u) x) volume 0 T :=
    ((hvan_cont x hx).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 T
  dsimp only; rw [intervalIntegral.integral_add hint1 hint2, smul_add]
  have heq : T⁻¹ • (∫ u in (0 : ℝ)..T, f_per (s - u) x) +
      T⁻¹ • (∫ u in (0 : ℝ)..T, f_van (s - u) x) - P⁻¹ • ∫ t in (0 : ℝ)..P, f_per t x =
    (T⁻¹ • (∫ u in (0 : ℝ)..T, f_per (s - u) x) - P⁻¹ • ∫ t in (0 : ℝ)..P, f_per t x) +
      T⁻¹ • (∫ u in (0 : ℝ)..T, f_van (s - u) x) := by abel_nf
  rw [heq]; exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_halves ε))

/-- Automatic `C¹` regularity of uniform ergodic means of equicontinuous `C¹` vector fields. -/
theorem HasUniformMeanOn.exists_hasFDerivAt
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {r_dom : ℝ} (_hr_dom : 0 < r_dom) {f : ℝ → E' → E'} {f_avg : E' → E'}
    {Df : ℝ → E' → E' →L[ℝ] E'}
    (hmean : HasUniformMeanOn (Metric.closedBall (0 : E') r_dom) f f_avg)
    (hf_cont : ∀ x ∈ Metric.closedBall (0 : E') r_dom, Continuous fun t ↦ f t x)
    (hderiv : ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E') r_dom, HasFDerivAt (f t) (Df t x) x)
    (hDf_cont : ∀ x ∈ Metric.ball (0 : E') r_dom, Continuous fun t ↦ Df t x)
    (hDf_equi : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.closedBall (0 : E') r_dom,
      ∀ y ∈ Metric.closedBall (0 : E') r_dom, ‖x - y‖ ≤ δ → ‖Df t x - Df t y‖ ≤ ε) :
    ∃ Df_avg : E' → E' →L[ℝ] E', ContinuousOn Df_avg (Metric.ball 0 r_dom) ∧
      ∀ x ∈ Metric.ball 0 r_dom,
        HasErgodicMean (fun t ↦ Df t x) (Df_avg x) ∧ HasFDerivAt f_avg (Df_avg x) x := by
  classical
  let W : Set E' := Metric.closedBall 0 r_dom
  let A : ℝ → E' → E' := fun T y ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, f t y
  let B : ℝ → E' → E' →L[ℝ] E' := fun T x ↦ (2 * T)⁻¹ • ∫ t in (-T)..T, Df t x
  have hball_sub : ∀ x ∈ Metric.ball (0 : E') r_dom, ∀ δ : ℝ,
      Metric.closedBall x (min δ ((r_dom - ‖x‖) / 2)) ⊆ Metric.ball 0 r_dom := fun x hx δ z hz ↦ by
    have hx_norm : ‖x‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hz; rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ = ‖x + (z - x)‖ := by abel_nf
      _ ≤ ‖x‖ + ‖z - x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + (r_dom - ‖x‖) / 2 := add_le_add le_rfl (hz.trans (min_le_right _ _))
      _ < r_dom := by linarith
  have hB_apply : ∀ T : ℝ, ∀ x ∈ Metric.ball (0 : E') r_dom, ∀ v : E',
      (B T x) v = (2 * T)⁻¹ • ∫ t in (-T)..T, Df t x v := fun T x hx v ↦ by
    dsimp [B]; rw [FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.intervalIntegral_apply ((hDf_cont x hx).intervalIntegrable (-T) T) v]
  have hmvt_uniform : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Metric.ball (0 : E') r_dom,
      ∀ v : E', ‖v‖ ≤ min δ ((r_dom - ‖x‖) / 2) →
      ∀ T > 0, ‖A T (x + v) - A T x - (B T x) v‖ ≤ ε * ‖v‖ := by
    intro ε hε; rcases hDf_equi ε hε with ⟨δ, hδ, hδ_equi⟩; refine ⟨δ, hδ, fun x hx v hv T hT ↦ ?_⟩
    have hx_norm : ‖x‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hv_mem : x + v ∈ Metric.closedBall x (min δ ((r_dom - ‖x‖) / 2)) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hv
    have hpt : ∀ t : ℝ, ‖f t (x + v) - f t x - Df t x v‖ ≤ ε * ‖v‖ := fun t ↦ by
      have hmvt := (convex_closedBall x
        (min δ ((r_dom - ‖x‖) / 2))).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun y ↦ f t y - Df t x y) (f' := fun y ↦ Df t y - Df t x)
        (fun z hz ↦ ((hderiv t z (hball_sub x hx δ hz)).sub (Df t x).hasFDerivAt).hasFDerivWithinAt)
        (fun z hz ↦ hδ_equi t z (Metric.ball_subset_closedBall (hball_sub x hx δ hz)) x
          (Metric.ball_subset_closedBall hx)
          ((by simpa [Metric.mem_closedBall, dist_eq_norm] using hz : ‖z - x‖ ≤ _).trans
            (min_le_left _ _)))
        (Metric.mem_closedBall_self (by positivity : 0 ≤ min δ ((r_dom - ‖x‖) / 2))) hv_mem
      simpa only [add_sub_cancel_left, map_add, show f t (x + v) - (Df t x x + Df t x v) -
        (f t x - Df t x x) = f t (x + v) - f t x - Df t x v by abel] using hmvt
    have hint1 : IntervalIntegrable (fun t ↦ f t (x + v)) volume (-T) T := (hf_cont (x + v)
      (Metric.ball_subset_closedBall (hball_sub x hx δ hv_mem))).intervalIntegrable (-T) T
    have hint2 : IntervalIntegrable (fun t ↦ f t x) volume (-T) T :=
      (hf_cont x (Metric.ball_subset_closedBall hx)).intervalIntegrable (-T) T
    have hint3 : IntervalIntegrable (fun t ↦ Df t x v) volume (-T) T :=
      ((hDf_cont x hx).clm_apply continuous_const).intervalIntegrable (-T) T
    have heq : A T (x + v) - A T x - (B T x) v =
        (2 * T)⁻¹ • ∫ t in (-T)..T, (f t (x + v) - f t x - Df t x v) := by
      dsimp [A]; rw [hB_apply T x hx v, intervalIntegral.integral_sub (hint1.sub hint2) hint3,
        intervalIntegral.integral_sub hint1 hint2, smul_sub, smul_sub]
    have hint_le : ‖∫ t in (-T)..T, (f t (x + v) - f t x - Df t x v)‖ ≤ (ε * ‖v‖) * (2 * T) := by
      simpa only [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * T)] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T) fun t _ ↦ hpt t
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by field_simp [hT.ne'])
  have hB_tendsto : ∀ x ∈ Metric.ball (0 : E') r_dom,
      ∃ L : E' →L[ℝ] E', HasErgodicMean (fun t ↦ Df t x) L := fun x hx ↦ by
    refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun η hη ↦ ?_⟩)
    rcases hmvt_uniform (η / 18) (by positivity) with ⟨δ, hδ, hmvt⟩
    have hx_norm : ‖x‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hx
    let h : ℝ := min δ ((r_dom - ‖x‖) / 2); have hh : 0 < h := lt_min hδ (by linarith)
    rcases hmean.tendsto_symmetric (η * h / 18) (by positivity) with ⟨T₀, hT₀, hT₀_bound⟩
    refine ⟨Metric.closedBall (B T₀ x) (η / 3),
      Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩), fun a ha b hb ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      by_cases hw : w = 0
      · simp [hw]
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw; let v : E' := (h / ‖w‖) • w
        have hv_norm : ‖v‖ = h := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw_pos.ne']
        have hxv_mem : x + v ∈ W := Metric.ball_subset_closedBall (hball_sub x hx δ
          (by simpa [Metric.mem_closedBall, dist_eq_norm, h] using hv_norm.le))
        have hm1 := hmvt x hx v hv_norm.le T (lt_of_lt_of_le hT₀ hT); rw [hv_norm] at hm1
        have hm2 := hmvt x hx v hv_norm.le T₀ hT₀; rw [hv_norm] at hm2
        have hA_bd : ∀ S ≥ T₀, ∀ z ∈ W, ‖A S z - f_avg z‖ ≤ η * h / 18 := fun S hS z hz ↦ by
          simpa [A] using hT₀_bound S hS 0 z hz
        have ha1 := hA_bd T hT (x + v) hxv_mem; have ha2 := hA_bd T₀ le_rfl (x + v) hxv_mem
        have hb1 := hA_bd T hT x (Metric.ball_subset_closedBall hx)
        have hb2 := hA_bd T₀ le_rfl x (Metric.ball_subset_closedBall hx)
        have hBv : ‖(B T x - B T₀ x) v‖ ≤ 6 * (η * h / 18) := by
          rw [show (B T x - B T₀ x) v = ((A T (x + v) - f_avg (x + v)) -
              (A T₀ (x + v) - f_avg (x + v))) - ((A T x - f_avg x) - (A T₀ x - f_avg x)) -
              (A T (x + v) - A T x - (B T x) v) + (A T₀ (x + v) - A T₀ x - (B T₀ x) v) by
            rw [FunLike.coe_sub, Pi.sub_apply]; abel]
          linarith [norm_add_le (((A T (x + v) - f_avg (x + v)) -
              (A T₀ (x + v) - f_avg (x + v))) - ((A T x - f_avg x) - (A T₀ x - f_avg x)) -
              (A T (x + v) - A T x - (B T x) v)) (A T₀ (x + v) - A T₀ x - (B T₀ x) v),
            norm_sub_le ((A T (x + v) - f_avg (x + v)) - (A T₀ (x + v) - f_avg (x + v)) -
              ((A T x - f_avg x) - (A T₀ x - f_avg x))) (A T (x + v) - A T x - (B T x) v),
            norm_sub_le ((A T (x + v) - f_avg (x + v)) - (A T₀ (x + v) - f_avg (x + v)))
              ((A T x - f_avg x) - (A T₀ x - f_avg x)),
            norm_sub_le (A T (x + v) - f_avg (x + v)) (A T₀ (x + v) - f_avg (x + v)),
            norm_sub_le (A T x - f_avg x) (A T₀ x - f_avg x)]
        have hscale : (h / ‖w‖) * ‖(B T x - B T₀ x) w‖ = ‖(B T x - B T₀ x) v‖ := by
          rw [show v = (h / ‖w‖) • w from rfl, map_smul, norm_smul,
            Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul_iff_right₀ hh).mp (calc h * ‖(B T x - B T₀ x) w‖ =
              ((h / ‖w‖) * ‖(B T x - B T₀ x) w‖) * ‖w‖ := by field_simp [hw_pos.ne']
          _ ≤ (6 * (η * h / 18)) * ‖w‖ := mul_le_mul_of_nonneg_right (hscale ▸ hBv) hw_pos.le
          _ = h * ((η / 3) * ‖w‖) := by ring)
    · rw [Metric.mem_closedBall] at ha hb
      linarith [dist_triangle a (B T₀ x) b, dist_comm b (B T₀ x)]
  choose Df_avg hDf_avg_lim using fun x : Metric.ball (0 : E') r_dom ↦ hB_tendsto x.1 x.2
  let D : E' → E' →L[ℝ] E' := fun x ↦ if hx : x ∈ Metric.ball 0 r_dom then Df_avg ⟨x, hx⟩ else 0
  have hD_lim : ∀ z (hz : z ∈ Metric.ball (0 : E') r_dom),
      Filter.Tendsto (fun T ↦ B T z) Filter.atTop (nhds (D z)) := fun z hz ↦ by
    simpa only [B, HasErgodicMean, D, hz, ↓reduceDIte] using hDf_avg_lim ⟨z, hz⟩
  refine ⟨D, ?_, fun x hx ↦ ⟨?_, ?_⟩⟩
  · rw [Metric.continuousOn_iff]; intro x hx ε hε
    rcases hDf_equi (ε / 2) (half_pos hε) with ⟨δ, hδ, hδ_equi⟩; refine ⟨δ, hδ, fun y hy hxy ↦ ?_⟩
    have hB_diff : ∀ T > 0, ‖B T y - B T x‖ ≤ ε / 2 := fun T hT ↦
      ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun w ↦ by
        rw [FunLike.coe_sub, Pi.sub_apply, hB_apply T y hy w, hB_apply T x hx w, ← smul_sub,
          ← intervalIntegral.integral_sub
            (((hDf_cont y hy).clm_apply continuous_const).intervalIntegrable (-T) T)
            (((hDf_cont x hx).clm_apply continuous_const).intervalIntegrable (-T) T),
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
          (f := fun t ↦ Df t y w - Df t x w) fun t _ ↦ by
            rw [← Pi.sub_apply, ← FunLike.coe_sub]
            exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
              (hδ_equi t y (Metric.ball_subset_closedBall hy) x (Metric.ball_subset_closedBall hx)
                (by simpa [dist_eq_norm] using hxy.le)) (norm_nonneg w))
        rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * T)] at hint
        exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp [hT.ne'])
    rw [dist_eq_norm]; exact (le_of_tendsto ((hD_lim y hy).sub (hD_lim x hx)).norm
      (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ hB_diff T (by linarith)⟩)).trans_lt
      (half_lt_self hε)
  · simpa only [D, hx, ↓reduceDIte] using hDf_avg_lim ⟨x, hx⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε; rcases hmvt_uniform ε hε with ⟨δ, hδ, hmvt⟩
    have hx_norm : ‖x‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hx
    refine Metric.mem_nhds_iff.mpr
      ⟨min δ ((r_dom - ‖x‖) / 2), lt_min hδ (by linarith), fun v hv ↦ ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hv
    exact le_of_tendsto ((Filter.Tendsto.sub (Filter.Tendsto.sub
      (hmean.hasErgodicMean (Metric.ball_subset_closedBall (hball_sub x hx δ
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv.le))))
      (hmean.hasErgodicMean (Metric.ball_subset_closedBall hx)))
      ((ContinuousLinearMap.apply ℝ E' v).continuous.continuousAt.tendsto.comp (hD_lim x hx))).norm)
      (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ hmvt x hx v hv.le T (by linarith)⟩)

/-- Automatic `C¹` regularity of the uniform ergodic average `f_avg` on `Metric.ball 0 r_dom`. -/
theorem HasUniformMeanOn.contDiffOn_one
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {r_dom : ℝ} (hr_dom : 0 < r_dom) {f : ℝ → E' → E'} {f_avg : E' → E'}
    {Df : ℝ → E' → E' →L[ℝ] E'}
    (hmean : HasUniformMeanOn (Metric.closedBall (0 : E') r_dom) f f_avg)
    (hf_cont : ∀ x ∈ Metric.closedBall (0 : E') r_dom, Continuous fun t ↦ f t x)
    (hderiv : ∀ t : ℝ, ∀ x ∈ Metric.ball (0 : E') r_dom, HasFDerivAt (f t) (Df t x) x)
    (hDf_cont : ∀ x ∈ Metric.ball (0 : E') r_dom, Continuous fun t ↦ Df t x)
    (hDf_equi : ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, ∀ x ∈ Metric.closedBall (0 : E') r_dom,
      ∀ y ∈ Metric.closedBall (0 : E') r_dom, ‖x - y‖ ≤ δ → ‖Df t x - Df t y‖ ≤ ε) :
    ContDiffOn ℝ 1 f_avg (Metric.ball 0 r_dom) := by
  rcases hmean.exists_hasFDerivAt hr_dom hf_cont hderiv hDf_cont hDf_equi with
    ⟨Df_avg, hcont, hdiff⟩
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1) by norm_num,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn]
  exact ⟨fun h ↦ by simp at h, Df_avg, contDiffOn_zero.mpr hcont,
    fun x hx ↦ (hdiff x hx).2.hasFDerivWithinAt⟩

end ErgodicMeans

/-! ### Non-ergodicity counterexample for `RAP` functions -/

section NonErgodicCounterexample

/-- Explicit bounded slowly oscillating witness `t ↦ sin (log (1 + |t|))`. -/
noncomputable def rapNonErgodicWitness (t : ℝ) : ℝ := Real.sin (Real.log (1 + |t|))

lemma rapNonErgodicWitness_def (t : ℝ) :
    rapNonErgodicWitness t = Real.sin (Real.log (1 + |t|)) := rfl

private lemma abs_log_sub_log_le_of_le {M x y : ℝ} (hM : 0 < M) (hx : M ≤ x) (hy : M ≤ y) :
    |Real.log x - Real.log y| ≤ M⁻¹ * |x - y| := by
  simpa only [Real.norm_eq_abs] using (convex_Ici M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (Real.hasDerivAt_log (lt_of_lt_of_le hM hz).ne').hasDerivWithinAt)
    (fun z hz ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hM hz).le)]
      exact inv_anti₀ hM hz) hy hx

private lemma abs_sin_log_sub_le {M x y : ℝ} (hM : 0 < M) (hx : M ≤ x) (hy : M ≤ y) :
    |Real.sin (Real.log x) - Real.sin (Real.log y)| ≤ M⁻¹ * |x - y| := by
  have hsin : |Real.sin (Real.log x) - Real.sin (Real.log y)| ≤ |Real.log x - Real.log y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (Real.log x) (Real.log y)
  exact hsin.trans (abs_log_sub_log_le_of_le hM hx hy)

/-- `rapNonErgodicWitness` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_rapNonErgodicWitness : LipschitzWith 1 rapNonErgodicWitness :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hle := abs_sin_log_sub_le (M := 1) (x := 1 + |x|) (y := 1 + |y|) zero_lt_one
      (by linarith [abs_nonneg x]) (by linarith [abs_nonneg y])
    rw [inv_one, one_mul, add_sub_add_left_eq_sub] at hle
    exact hle.trans (abs_abs_sub_abs_le_abs_sub x y)

/-- `rapNonErgodicWitness` is slowly oscillating on `ℝ`. -/
theorem isSlowlyOscillating_rapNonErgodicWitness : IsSlowlyOscillating rapNonErgodicWitness := by
  refine ⟨⟨lipschitzWith_rapNonErgodicWitness.uniformContinuous, 1, fun t ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩,
    fun a ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
    Filter.eventually_atTop]
  let R : ℝ := |a| + |a| / ε + 1; have hR_pos : 0 < R := by positivity
  have hbound : ∀ t : ℝ, R ≤ |t| →
      dist ‖rapNonErgodicWitness (t + a) - rapNonErgodicWitness t‖ 0 < ε := fun t ht ↦ by
    have hM_pos : 0 < 1 + |t| - |a| := by
      have : |a| ≤ R - 1 := by dsimp [R]; linarith [div_nonneg (abs_nonneg a) hε.le]
      linarith
    have h1 : 1 + |t| - |a| ≤ 1 + |t + a| := by
      have htri : |t| ≤ |t + a| + |a| := by
        simpa only [add_neg_cancel_right, abs_neg] using abs_add_le (t + a) (-a)
      linarith
    have hsin := abs_sin_log_sub_le hM_pos h1 (by linarith [abs_nonneg a] : 1 + |t| - |a| ≤ 1 + |t|)
    have hdiff : |(1 + |t + a|) - (1 + |t|)| ≤ |a| := by
      rw [add_sub_add_left_eq_sub]; simpa only [add_sub_cancel_left] using
        abs_abs_sub_abs_le_abs_sub (t + a) t
    have hnum : (1 + |t| - |a|)⁻¹ * |a| < ε := by
      rw [inv_mul_eq_div, div_lt_iff₀ hM_pos]
      have hge : |a| / ε + 1 ≤ 1 + |t| - |a| := by dsimp [R] at ht; linarith
      calc |a| = ε * (|a| / ε) := (mul_div_cancel₀ |a| hε.ne').symm
        _ < ε * (|a| / ε + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε
        _ ≤ ε * (1 + |t| - |a|) := mul_le_mul_of_nonneg_left hge hε.le
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs]
    exact hsin.trans_lt ((mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hM_pos.le)).trans_lt hnum)
  exact ⟨⟨-R, fun t ht ↦ hbound t (by rw [abs_of_nonpos (by linarith)]; linarith)⟩,
    ⟨R, fun t ht ↦ hbound t (by rw [abs_of_nonneg (by linarith)]; exact ht)⟩⟩

/-- `rapNonErgodicWitness` is remotely almost periodic on `ℝ`. -/
theorem isRemotelyAlmostPeriodic_rapNonErgodicWitness :
    IsRemotelyAlmostPeriodic rapNonErgodicWitness :=
  isSlowlyOscillating_rapNonErgodicWitness.isRemotelyAlmostPeriodic

private noncomputable def rapNonErgodicAntideriv (t : ℝ) : ℝ :=
  (1 + t) * (Real.sin (Real.log (1 + t)) - Real.cos (Real.log (1 + t))) / 2

private lemma hasDerivAt_rapNonErgodicAntideriv {t : ℝ} (ht : -1 < t) :
    HasDerivAt rapNonErgodicAntideriv (Real.sin (Real.log (1 + t))) t := by
  have h1t : 0 < 1 + t := by linarith
  have hd_lin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).const_add 1
  have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
    simpa only [Function.comp_def, mul_one] using (Real.hasDerivAt_log h1t.ne').comp t hd_lin
  have hd_sin : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.log (1 + s)))
      (Real.cos (Real.log (1 + t)) * (1 + t)⁻¹) t := (Real.hasDerivAt_sin _).comp t hd_log
  have hd_cos : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.log (1 + s)))
      (-Real.sin (Real.log (1 + t)) * (1 + t)⁻¹) t := (Real.hasDerivAt_cos _).comp t hd_log
  change HasDerivAt (fun s : ℝ ↦ (1 + s) *
      (Real.sin (Real.log (1 + s)) - Real.cos (Real.log (1 + s))) / 2) _ t
  convert (hd_lin.mul (hd_sin.sub hd_cos)).div_const 2 using 1
  simp only [Pi.sub_apply]; field_simp [h1t.ne']; ring

/-- Closed-form expression for `∫ t in (0 : ℝ)..T, rapNonErgodicWitness t` when `0 ≤ T`. -/
theorem integral_rapNonErgodicWitness_zero_right {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, rapNonErgodicWitness t =
      ((1 + T) * (Real.sin (Real.log (1 + T)) - Real.cos (Real.log (1 + T))) + 1) / 2 := by
  have hcongr : ∫ t in (0 : ℝ)..T, rapNonErgodicWitness t =
      ∫ t in (0 : ℝ)..T, Real.sin (Real.log (1 + t)) := intervalIntegral.integral_congr
    fun t ht ↦ by rw [Set.uIcc_of_le hT] at ht; rw [rapNonErgodicWitness_def, abs_of_nonneg ht.1]
  have hint : IntervalIntegrable (fun t ↦ Real.sin (Real.log (1 + t))) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT fun t ht ↦ by
      have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      exact (Real.continuous_sin.continuousAt.comp ((Real.continuousAt_log h1t).comp
        (continuous_const.add continuous_id :
          Continuous fun s : ℝ ↦ 1 + s).continuousAt)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := T)
    (fun t ht ↦ hasDerivAt_rapNonErgodicAntideriv
      (by rw [Set.uIcc_of_le hT] at ht; linarith [ht.1])) hint
  rw [hcongr, hftc]; dsimp [rapNonErgodicAntideriv]
  simp only [add_zero, Real.log_one, Real.sin_zero, Real.cos_zero]; ring

/-- Closed-form expression for the symmetric ergodic average of `rapNonErgodicWitness`. -/
theorem integral_rapNonErgodicWitness_symmetric {T : ℝ} (hT : 0 < T) :
    (2 * T)⁻¹ * ∫ t in (-T)..T, rapNonErgodicWitness t =
      ((1 + T) * (Real.sin (Real.log (1 + T)) - Real.cos (Real.log (1 + T))) + 1) / (2 * T) := by
  have heven : ∫ t in (-T)..0, rapNonErgodicWitness t =
      ∫ t in (0 : ℝ)..T, rapNonErgodicWitness t := by
    have hc := intervalIntegral.integral_comp_neg rapNonErgodicWitness (a := (-T)) (b := (0 : ℝ))
    simp only [neg_zero, neg_neg] at hc; rw [← hc]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [rapNonErgodicWitness_def, abs_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (lipschitzWith_rapNonErgodicWitness.continuous.intervalIntegrable (-T) 0)
      (lipschitzWith_rapNonErgodicWitness.continuous.intervalIntegrable 0 T),
    heven, integral_rapNonErgodicWitness_zero_right hT.le]; field_simp [hT.ne']; ring

private lemma exp_linear_sub_one_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ Real.exp (((k + 1 : ℕ) : ℝ) * a + b) - 1)
      Filter.atTop Filter.atTop :=
  Filter.Tendsto.atTop_add (Real.tendsto_exp_atTop.comp (Filter.Tendsto.atTop_add
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)).atTop_mul_const ha) tendsto_const_nhds)) tendsto_const_nhds

private lemma rapNonErgodicWitness_peak_pos (k : ℕ) :
    0 < Real.exp (((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2) - 1 := by
  have : 0 < ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2 := by positivity
  linarith [Real.one_lt_exp_iff.mpr this]

private lemma rapNonErgodicWitness_peak_eval (k : ℕ) :
    let T := Real.exp (((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2) - 1
    Real.sin (Real.log (1 + T)) = 1 ∧ Real.cos (Real.log (1 + T)) = 0 := by
  intro T
  have hlog : Real.log (1 + T) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2 := by
    dsimp [T]; rw [add_sub_cancel, Real.log_exp]
  exact ⟨by rw [hlog, Real.sin_add_pi_div_two]; exact Real.cos_nat_mul_two_pi (k + 1),
    by rw [hlog, Real.cos_add_pi_div_two]; simpa only [zero_add, Real.sin_zero, neg_zero] using
      congrArg Neg.neg (Real.sin_add_nat_mul_two_pi 0 (k + 1))⟩

/-- `rapNonErgodicWitness` is not ergodic (its symmetric ergodic mean fails to exist). -/
theorem not_isErgodic_rapNonErgodicWitness : ¬ IsErgodic rapNonErgodicWitness := by
  rintro ⟨m, hm⟩
  let Tp : ℕ → ℝ := fun k ↦ Real.exp (((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2) - 1
  let Tm : ℕ → ℝ := fun k ↦ Real.exp (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) - 1
  have hTm_pos : ∀ k : ℕ, 0 < Tm k := fun k ↦ by
    have : 0 < ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by positivity
    linarith [Real.one_lt_exp_iff.mpr this]
  have hTm_atTop : Filter.Tendsto Tm Filter.atTop Filter.atTop := by
    simpa only [add_zero] using exp_linear_sub_one_atTop (by positivity : 0 < 2 * Real.pi) 0
  have hlim_p : Filter.Tendsto (fun k : ℕ ↦ (2 * Tp k)⁻¹ *
      ∫ t in (-Tp k)..(Tp k), rapNonErgodicWitness t) Filter.atTop (nhds (1 / 2)) := by
    have heq : (fun k : ℕ ↦ (2 * Tp k)⁻¹ * ∫ t in (-Tp k)..(Tp k), rapNonErgodicWitness t) =
        fun k : ℕ ↦ 1 / 2 + (Tp k)⁻¹ := by
      ext k; rw [integral_rapNonErgodicWitness_symmetric (rapNonErgodicWitness_peak_pos k)]
      rcases rapNonErgodicWitness_peak_eval k with ⟨hsin, hcos⟩
      have hpos : Tp k ≠ 0 := (rapNonErgodicWitness_peak_pos k).ne'
      change ((1 + Tp k) * (Real.sin (Real.log (1 + Tp k)) - Real.cos (Real.log (1 + Tp k))) + 1) /
          (2 * Tp k) = 1 / 2 + (Tp k)⁻¹
      rw [hsin, hcos]; field_simp [hpos]; ring
    rw [heq]; simpa only [Function.comp_def, add_zero] using tendsto_const_nhds.add
      (tendsto_inv_atTop_zero.comp (exp_linear_sub_one_atTop (by positivity) (Real.pi / 2)))
  have hlim_m : Filter.Tendsto (fun k : ℕ ↦ (2 * Tm k)⁻¹ *
      ∫ t in (-Tm k)..(Tm k), rapNonErgodicWitness t) Filter.atTop (nhds (-1 / 2)) := by
    have heq : (fun k : ℕ ↦ (2 * Tm k)⁻¹ * ∫ t in (-Tm k)..(Tm k), rapNonErgodicWitness t) =
        fun _ : ℕ ↦ -1 / 2 := by
      ext k; rw [integral_rapNonErgodicWitness_symmetric (hTm_pos k)]
      have hlog : Real.log (1 + Tm k) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp [Tm]; rw [add_sub_cancel, Real.log_exp]
      have hsin : Real.sin (Real.log (1 + Tm k)) = 0 := by
        rw [hlog]; simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 (k + 1)
      have hcos : Real.cos (Real.log (1 + Tm k)) = 1 := by
        rw [hlog]; exact Real.cos_nat_mul_two_pi (k + 1)
      rw [hsin, hcos]; field_simp [(hTm_pos k).ne']; ring
    rw [heq]; exact tendsto_const_nhds
  linarith [tendsto_nhds_unique (hm.comp (exp_linear_sub_one_atTop (by positivity)
    (Real.pi / 2))) hlim_p, tendsto_nhds_unique (hm.comp hTm_atTop) hlim_m]

/-- There exists a remotely almost periodic function that is not ergodic. -/
theorem counterexample_rap_not_ergodic :
    ∃ f : ℝ → ℝ, IsRemotelyAlmostPeriodic f ∧ ¬ IsErgodic f :=
  ⟨rapNonErgodicWitness, isRemotelyAlmostPeriodic_rapNonErgodicWitness,
    not_isErgodic_rapNonErgodicWitness⟩

/-- Even without `(2T)⁻¹`, `∫ t in (0 : ℝ)..T, rapNonErgodicWitness t` fails to converge. -/
theorem not_tendsto_integral_zero_rapNonErgodicWitness :
    ¬ ∃ M : ℝ, Filter.Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, rapNonErgodicWitness t) Filter.atTop (nhds M) := by
  rintro ⟨M, hM⟩
  let Tp : ℕ → ℝ := fun k ↦ Real.exp (((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi / 2) - 1
  have hval : (fun k : ℕ ↦ ∫ t in (0 : ℝ)..(Tp k), rapNonErgodicWitness t) =
      fun k : ℕ ↦ (Tp k + 2) / 2 := by
    ext k; rw [integral_rapNonErgodicWitness_zero_right (rapNonErgodicWitness_peak_pos k).le]
    rcases rapNonErgodicWitness_peak_eval k with ⟨hsin, hcos⟩; rw [hsin, hcos]; ring
  exact not_tendsto_atTop_of_tendsto_nhds (hM.comp (exp_linear_sub_one_atTop (by positivity)
    (Real.pi / 2))) (hval ▸ ((exp_linear_sub_one_atTop (by positivity) (Real.pi / 2)).atTop_add
    tendsto_const_nhds).atTop_div_const (by norm_num))

end NonErgodicCounterexample

/-! ### Exponential filter, Laplace average modulus, and uniform decay -/

section ExponentialFilter

variable {Ω : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential filter `F(t, x, ν) = ∫_{-∞}^t exp (-ν * (t - s)) • f s x ds`. -/
noncomputable def expFilter (f : ℝ → Ω → E) (t : ℝ) (x : Ω) (ν : ℝ) : E :=
  ∫ s in Set.Iic t, Real.exp (-ν * (t - s)) • f s x

lemma expFilter_def (f : ℝ → Ω → E) (t : ℝ) (x : Ω) (ν : ℝ) :
    expFilter f t x ν = ∫ s in Set.Iic t, Real.exp (-ν * (t - s)) • f s x := rfl

/-- Running-average supremum modulus `h(u, x) = sup_{s ∈ ℝ} ‖u⁻¹ • ∫_{0..u} f (s - τ) x dτ‖`. -/
noncomputable def runningAvgSup (f : ℝ → Ω → E) (u : ℝ) (x : Ω) : ℝ :=
  ⨆ s : ℝ, ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, f (s - τ) x‖

lemma runningAvgSup_def (f : ℝ → Ω → E) (u : ℝ) (x : Ω) :
    runningAvgSup f u x = ⨆ s : ℝ, ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, f (s - τ) x‖ := rfl

/-- Laplace-weighted average modulus `ξ(x, r) = r ^ 2 * ∫_{0..∞} h(u, x) * u * exp (-r * u) du`. -/
noncomputable def laplaceAvgModulus (f : ℝ → Ω → E) (x : Ω) (r : ℝ) : ℝ :=
  r ^ 2 * ∫ u in Set.Ioi (0 : ℝ), runningAvgSup f u x * u * Real.exp (-r * u)

lemma laplaceAvgModulus_def (f : ℝ → Ω → E) (x : Ω) (r : ℝ) : laplaceAvgModulus f x r =
    r ^ 2 * ∫ u in Set.Ioi (0 : ℝ), runningAvgSup f u x * u * Real.exp (-r * u) := rfl

/-- Uniform running-average supremum over `(s, x) ∈ ℝ × K`. -/
noncomputable def uniformRunningAvg (K : Set Ω) (f : ℝ → Ω → E) (u : ℝ) : ℝ :=
  ⨆ (s : ℝ) (x : K), ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, f (s - τ) x.1‖

lemma uniformRunningAvg_def (K : Set Ω) (f : ℝ → Ω → E) (u : ℝ) :
    uniformRunningAvg K f u = ⨆ (s : ℝ) (x : K), ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, f (s - τ) x.1‖ := rfl

/-- Uniform Laplace-weighted average modulus over `K`. -/
noncomputable def uniformLaplaceModulus (K : Set Ω) (f : ℝ → Ω → E) (ν : ℝ) : ℝ :=
  ν ^ 2 * ∫ u in Set.Ioi (0 : ℝ), uniformRunningAvg K f u * u * Real.exp (-ν * u)

lemma uniformLaplaceModulus_def (K : Set Ω) (f : ℝ → Ω → E) (ν : ℝ) :
    uniformLaplaceModulus K f ν =
      ν ^ 2 * ∫ u in Set.Ioi (0 : ℝ), uniformRunningAvg K f u * u * Real.exp (-ν * u) := rfl

private lemma hasDerivAt_mul_exp_neg_antideriv {r : ℝ} (hr : 0 < r) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((-r⁻¹) * s - (r ^ 2)⁻¹) * Real.exp (-r * s))
      (u * Real.exp (-r * u)) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (-r⁻¹) * s - (r ^ 2)⁻¹) (-r⁻¹) u := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul (-r⁻¹)).sub_const (r ^ 2)⁻¹
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (-r * Real.exp (-r * u)) u := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp _)] using ((hasDerivAt_id u).const_mul (-r)).exp
  convert h1.mul h2 using 1; field_simp [hr.ne']; ring

private lemma tendsto_self_mul_exp_neg {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun u : ℝ ↦ u * Real.exp (-r * u)) Filter.atTop (nhds 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (Filter.Tendsto.const_mul_atTop hr Filter.tendsto_id)).const_mul r⁻¹
  rw [mul_zero] at h1; exact h1.congr fun u ↦ by
    simp only [Function.comp_def, id_eq, pow_one, neg_mul]; field_simp [hr.ne']

private lemma tendsto_mul_exp_neg_antideriv {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun u : ℝ ↦ ((-r⁻¹) * u - (r ^ 2)⁻¹) * Real.exp (-r * u))
      Filter.atTop (nhds 0) := by
  have h_exp : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-r * u)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.Tendsto.const_mul_atTop hr Filter.tendsto_id)
  have hcomb := ((tendsto_self_mul_exp_neg hr).const_mul (-r⁻¹)).sub (h_exp.const_mul (r ^ 2)⁻¹)
  rw [mul_zero, mul_zero, sub_zero] at hcomb; exact hcomb.congr fun u ↦ by ring

private lemma integrableOn_mul_exp_neg_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-r * u)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ ↦ hasDerivAt_mul_exp_neg_antideriv hr u)
    (fun _ hu ↦ mul_nonneg hu.le (Real.exp_pos _).le) (tendsto_mul_exp_neg_antideriv hr)

private lemma integral_mul_exp_neg_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-r * u) = (r ^ 2)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hasDerivAt_mul_exp_neg_antideriv hr u)
    (integrableOn_mul_exp_neg_Ioi hr) (tendsto_mul_exp_neg_antideriv hr)]; simp

private lemma norm_intervalIntegral_sub_le {f : ℝ → Ω → E} {B : ℝ} {x : Ω}
    (hB : ∀ t : ℝ, ‖f t x‖ ≤ B) (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ‖∫ τ in (0 : ℝ)..u, f (s - τ) x‖ ≤ B * u := by
  simpa only [sub_zero, abs_of_nonneg hu] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u) fun τ _ ↦ hB (s - τ)

private lemma norm_inv_smul_intervalIntegral_sub_le {f : ℝ → Ω → E} {B : ℝ} {x : Ω}
    (hB : ∀ t : ℝ, ‖f t x‖ ≤ B) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, f (s - τ) x‖ ≤ B := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le)]
  calc u⁻¹ * ‖∫ τ in (0 : ℝ)..u, f (s - τ) x‖ ≤ u⁻¹ * (B * u) :=
        mul_le_mul_of_nonneg_left (norm_intervalIntegral_sub_le hB s hu.le) (inv_nonneg.mpr hu.le)
    _ = B := by field_simp [hu.ne']

private lemma runningAvgSup_bddAbove {f : ℝ → Ω → E} {B : ℝ} {x : Ω}
    (hB : ∀ t : ℝ, ‖f t x‖ ≤ B) {u : ℝ} (hu : 0 < u) :
    BddAbove (Set.range fun s : ℝ ↦ ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, f (s - τ) x‖) :=
  ⟨B, by rintro _ ⟨s, rfl⟩; exact norm_inv_smul_intervalIntegral_sub_le hB s hu⟩

/-- Nonnegativity of `runningAvgSup` for bounded functions. -/
theorem runningAvgSup_nonneg {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {x : Ω} (hx : x ∈ K) {u : ℝ} (hu : 0 < u) :
    0 ≤ runningAvgSup f u x :=
  (norm_nonneg _).trans (le_ciSup (runningAvgSup_bddAbove (fun t ↦ hf_bdd t x hx) hu) 0)

/-- Uniform upper bound on `runningAvgSup`. -/
theorem runningAvgSup_le {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {x : Ω} (hx : x ∈ K) {u : ℝ} (hu : 0 < u) :
    runningAvgSup f u x ≤ B :=
  ciSup_le fun s ↦ norm_inv_smul_intervalIntegral_sub_le (fun t ↦ hf_bdd t x hx) s hu

private lemma continuousOn_iSup_intervalIntegral_div {ι : Type*} [Nonempty ι] {F : ι → ℝ → E}
    {B : ℝ} (hB0 : 0 ≤ B) (hF_cont : ∀ i : ι, Continuous (F i))
    (hF_bdd : ∀ i : ι, ∀ τ : ℝ, ‖F i τ‖ ≤ B) :
    ContinuousOn (fun u : ℝ ↦ ⨆ i : ι, ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, F i τ‖) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦ ⨆ i : ι, ‖∫ τ in (0 : ℝ)..u, F i τ‖
  have hbdd_int : ∀ w ≥ 0, BddAbove (Set.range fun i : ι ↦ ‖∫ τ in (0 : ℝ)..w, F i τ‖) :=
    fun w hw ↦ ⟨B * w, by
      rintro _ ⟨i, rfl⟩
      simpa only [sub_zero, abs_of_nonneg hw] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := w)
          fun τ _ ↦ hF_bdd i τ⟩
  have hg_lip : ∀ u ≥ 0, ∀ v ≥ 0, |g u - g v| ≤ B * |u - v| := fun u hu v hv ↦ by
    have hdiff : ∀ i : ι, |‖∫ τ in (0 : ℝ)..u, F i τ‖ - ‖∫ τ in (0 : ℝ)..v, F i τ‖| ≤
        B * |u - v| := fun i ↦ by
      have hsub : (∫ τ in (0 : ℝ)..u, F i τ) - (∫ τ in (0 : ℝ)..v, F i τ) = ∫ τ in v..u, F i τ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hF_cont i).intervalIntegrable 0 v) ((hF_cont i).intervalIntegrable v u)]; abel
      exact (abs_norm_sub_norm_le _ _).trans (hsub ▸
        intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hF_bdd i τ)
    have hgv : g v ≤ g u + B * |u - v| :=
      ciSup_le fun i ↦ by linarith [le_ciSup (hbdd_int u hu) i, (abs_le.mp (hdiff i)).1]
    have hgu : g u ≤ g v + B * |u - v| :=
      ciSup_le fun i ↦ by linarith [le_ciSup (hbdd_int v hv) i, (abs_le.mp (hdiff i)).2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg_cont : ContinuousOn g (Set.Ioi 0) := Metric.continuousOn_iff.mpr fun u hu ε hε ↦
    ⟨ε / (B + 1), by positivity, fun v hv huv ↦ (hg_lip v hv.le u hu.le).trans_lt (by
      rw [Real.dist_eq] at huv
      nlinarith [abs_nonneg (v - u), mul_div_cancel₀ ε (by positivity : (0 : ℝ) < B + 1).ne'])⟩
  refine (continuousOn_inv₀.mono (fun _ hu ↦ ne_of_gt hu) |>.mul hg_cont).congr
    fun u (hu : 0 < u) ↦ ?_
  have hbdd_div : BddAbove (Set.range fun i : ι ↦ ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, F i τ‖) := ⟨B, by
    rintro _ ⟨i, rfl⟩; dsimp only; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le)]
    have hb : ‖∫ τ in (0 : ℝ)..u, F i τ‖ ≤ B * u := by
      simpa only [sub_zero, abs_of_nonneg hu.le] using
        intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
          fun τ _ ↦ hF_bdd i τ
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hu.le)).trans_eq (by field_simp [hu.ne'])⟩
  dsimp [g]; refine le_antisymm
    (ciSup_le fun i ↦ by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le)]
                         exact mul_le_mul_of_nonneg_left (le_ciSup (hbdd_int u hu.le) i)
                           (inv_nonneg.mpr hu.le))
    (by rw [← mul_le_mul_iff_right₀ hu, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
        refine ciSup_le fun i ↦ ?_; have hs := le_ciSup hbdd_div i
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le)] at hs
        exact (mul_le_mul_iff_right₀ (inv_pos.mpr hu)).mp
          (by rw [← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul]; exact hs))

/-- On `(0, ∞)`, `u ↦ runningAvgSup f u x` is continuous for continuous bounded `f`. -/
theorem continuousOn_runningAvgSup {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {x : Ω} (hx : x ∈ K) :
    ContinuousOn (fun u ↦ runningAvgSup f u x) (Set.Ioi 0) :=
  continuousOn_iSup_intervalIntegral_div (F := fun s τ ↦ f (s - τ) x) hB0
    (fun _ ↦ (hf_cont x hx).comp (continuous_const.sub continuous_id))
    (fun s τ ↦ hf_bdd (s - τ) x hx)

private lemma integrableOn_runningAvgSup_mul_exp {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {x : Ω} (hx : x ∈ K) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ runningAvgSup f u x * u * Real.exp (-r * u)) (Set.Ioi 0) := by
  refine ((integrableOn_mul_exp_neg_Ioi hr).const_mul B).mono'
    ((((continuousOn_runningAvgSup hf_cont hB0 hf_bdd hx).mul continuousOn_id).mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun u (hu : 0 < u) ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg
    (mul_nonneg (runningAvgSup_nonneg hf_bdd hx hu) hu.le) (Real.exp_pos _).le), mul_assoc]
  exact mul_le_mul_of_nonneg_right (runningAvgSup_le hf_bdd hx hu)
    (mul_nonneg hu.le (Real.exp_pos _).le)

/-- Change of variables `u = t - s` in `expFilter`. -/
theorem expFilter_eq_Ioi (f : ℝ → Ω → E) (t : ℝ) (x : Ω) (ν : ℝ) :
    expFilter f t x ν = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-ν * u) • f (t - u) x := by
  dsimp [expFilter]; rw [integral_Iic_eq_integral_Iio, ← integral_Ici_eq_integral_Ioi]
  have hpre : (fun u : ℝ ↦ t - u) ⁻¹' Set.Iio t = Set.Ioi 0 := by ext u; simp
  have hset := (Measure.measurePreserving_sub_left volume t).setIntegral_preimage_emb
    (Homeomorph.subLeft t).isClosedEmbedding.measurableEmbedding
    (fun s ↦ Real.exp (-ν * (t - s)) • f s x) (Set.Iio t)
  rw [hpre] at hset; rw [← hset, integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [sub_sub_cancel]

/-- Integrability of the `Ioi 0` representation of `expFilter` for continuous bounded `f`. -/
theorem integrableOn_expFilter_Ioi {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B)
    (t : ℝ) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-ν * u) • f (t - u) x) (Set.Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).const_mul B).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((hf_cont x hx).comp (continuous_const.sub continuous_id))).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hf_bdd (t - u) x hx) (Real.exp_pos _).le

private lemma integrableOn_exp_primitive {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B)
    (t : ℝ) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-ν * u) • ∫ τ in (0 : ℝ)..u, f (t - τ) x)
      (Set.Ioi 0) := by
  have hg_cont : Continuous (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, f (t - τ) x) :=
    intervalIntegral.continuous_primitive (fun a b ↦
      ((hf_cont x hx).comp (continuous_const.sub continuous_id)).intervalIntegrable a b) 0
  refine ((integrableOn_mul_exp_neg_Ioi hν).const_mul B).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      hg_cont).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun u (hu : 0 < u) ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-ν * u) * ‖∫ τ in (0 : ℝ)..u, f (t - τ) x‖ ≤ Real.exp (-ν * u) * (B * u) :=
        mul_le_mul_of_nonneg_left (norm_intervalIntegral_sub_le (fun s ↦ hf_bdd s x hx) t hu.le)
          (Real.exp_pos _).le
    _ = B * (u * Real.exp (-ν * u)) := by ring

/-- Integration by parts representation of `expFilter`. -/
theorem expFilter_eq_mul_integral_primitive [CompleteSpace E] {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B)
    (t : ℝ) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    expFilter f t x ν =
      ν • ∫ u in Set.Ioi (0 : ℝ), Real.exp (-ν * u) • ∫ τ in (0 : ℝ)..u, f (t - τ) x := by
  let g : ℝ → E := fun u ↦ ∫ τ in (0 : ℝ)..u, f (t - τ) x
  have hsub_cont : Continuous fun u ↦ f (t - u) x :=
    (hf_cont x hx).comp (continuous_const.sub continuous_id)
  have hprod_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s : ℝ ↦ Real.exp (-ν * s) • g s)
      ((-ν * Real.exp (-ν * u)) • g u + Real.exp (-ν * u) • f (t - u) x) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-ν * s)) (-ν * Real.exp (-ν * u)) u := by
      simpa only [id_eq, mul_one, mul_comm (Real.exp _)] using
        ((hasDerivAt_id u).const_mul (-ν)).exp
    have h2 : HasDerivAt g (f (t - u) x) u := by
      simpa only [Function.comp_def, Pi.sub_apply, id_eq] using
        intervalIntegral.integral_hasDerivAt_right (hsub_cont.intervalIntegrable 0 u)
          (hsub_cont.stronglyMeasurableAtFilter _ _) hsub_cont.continuousAt
    convert h1.smul h2 using 1; abel
  have hterm1_int : IntegrableOn (fun u : ℝ ↦ (-ν * Real.exp (-ν * u)) • g u) (Set.Ioi 0) := by
    rw [show (fun u : ℝ ↦ (-ν * Real.exp (-ν * u)) • g u) =
      fun u : ℝ ↦ (-ν) • (Real.exp (-ν * u) • g u) by ext u; rw [smul_smul]]
    exact (integrableOn_exp_primitive hf_cont hf_bdd t hx hν).smul (-ν)
  have hlim : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-ν * u) • g u) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using (tendsto_self_mul_exp_neg hν).const_mul B)
    filter_upwards [Filter.Ici_mem_atTop (0 : ℝ)] with u (hu : 0 ≤ u)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (norm_intervalIntegral_sub_le (fun s ↦ hf_bdd s x hx) t hu)
      (Real.exp_pos _).le).trans_eq (by ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hprod_deriv
    (hterm1_int.add (integrableOn_expFilter_Ioi hf_cont hf_bdd t hx hν)) hlim
  have hneg : ∫ u in Set.Ioi (0 : ℝ), (-ν * Real.exp (-ν * u)) • g u =
      (-ν) • ∫ u in Set.Ioi (0 : ℝ), Real.exp (-ν * u) • g u := by
    rw [← integral_smul]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      (smul_smul (-ν) (Real.exp (-ν * u)) (g u)).symm
  rw [show Real.exp (-ν * 0) • g 0 = 0 by simp [g], sub_zero,
    integral_add hterm1_int (integrableOn_expFilter_Ioi hf_cont hf_bdd t hx hν), hneg, neg_smul,
    neg_add_eq_zero] at hftc
  rw [expFilter_eq_Ioi, hftc]
/-- Pointwise norm bound `‖expFilter f t x ν‖ ≤ ν⁻¹ * laplaceAvgModulus f x ν`. -/
theorem norm_expFilter_le [CompleteSpace E] {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) (t : ℝ) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    ‖expFilter f t x ν‖ ≤ ν⁻¹ * laplaceAvgModulus f x ν := by
  let g : ℝ → E := fun u ↦ ∫ τ in (0 : ℝ)..u, f (t - τ) x
  have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖Real.exp (-ν * u) • g u‖ ≤ runningAvgSup f u x * u * Real.exp (-ν * u) :=
    fun u (hu : 0 < u) ↦ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hsup := le_ciSup (runningAvgSup_bddAbove (fun s ↦ hf_bdd s x hx) hu) t
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu.le)] at hsup
      have hgu : ‖g u‖ ≤ runningAvgSup f u x * u := (mul_le_mul_iff_right₀ (inv_pos.mpr hu)).mp
        (by rwa [mul_comm (runningAvgSup f u x) u, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul])
      exact (mul_le_mul_of_nonneg_left hgu (Real.exp_pos _).le).trans_eq (by ring)
  rw [expFilter_eq_mul_integral_primitive hf_cont hf_bdd t hx hν, norm_smul,
    Real.norm_of_nonneg hν.le]
  calc ν * ‖∫ u in Set.Ioi (0 : ℝ), Real.exp (-ν * u) • g u‖ ≤
        ν * ∫ u in Set.Ioi (0 : ℝ), ‖Real.exp (-ν * u) • g u‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hν.le
    _ ≤ ν * ∫ u in Set.Ioi (0 : ℝ), runningAvgSup f u x * u * Real.exp (-ν * u) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on
          (integrableOn_exp_primitive hf_cont hf_bdd t hx hν).norm
          (integrableOn_runningAvgSup_mul_exp hf_cont hB0 hf_bdd hx hν) measurableSet_Ioi hpt) hν.le
    _ = ν⁻¹ * laplaceAvgModulus f x ν := by dsimp [laplaceAvgModulus]; field_simp [hν.ne']
/-- Scalar specialization of `norm_expFilter_le`. -/
theorem abs_expFilter_le {K : Set Ω} {f : ℝ → Ω → ℝ} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, |f t x| ≤ B) (t : ℝ) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    |expFilter f t x ν| ≤ ν⁻¹ * laplaceAvgModulus f x ν :=
  norm_expFilter_le hf_cont hB0 (fun s y hy ↦ by simpa [Real.norm_eq_abs] using hf_bdd s y hy) t
    hx hν
/-- Uniform bound `laplaceAvgModulus f x r ≤ B` for `x ∈ K`, `r > 0`. -/
theorem laplaceAvgModulus_le {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {x : Ω} (hx : x ∈ K) {r : ℝ} (hr : 0 < r) :
    laplaceAvgModulus f x r ≤ B := by
  have hmono := setIntegral_mono_on (integrableOn_runningAvgSup_mul_exp hf_cont hB0 hf_bdd hx hr)
    ((integrableOn_mul_exp_neg_Ioi hr).const_mul B) measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (runningAvgSup_le hf_bdd hx hu)
        (mul_nonneg hu.le (Real.exp_pos _).le)
  rw [integral_const_mul, integral_mul_exp_neg_Ioi hr] at hmono; dsimp [laplaceAvgModulus]
  exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg r)).trans_eq (by field_simp [hr.ne'])
/-- Uniform norm bound `‖expFilter f t x ν‖ ≤ ν⁻¹ * B`. -/
theorem norm_expFilter_le_bound [CompleteSpace E] {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) (t : ℝ) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    ‖expFilter f t x ν‖ ≤ ν⁻¹ * B :=
  (norm_expFilter_le hf_cont hB0 hf_bdd t hx hν).trans (mul_le_mul_of_nonneg_left
    (laplaceAvgModulus_le hf_cont hB0 hf_bdd hx hν) (inv_nonneg.mpr hν.le))
/-- Time derivative identity for `expFilter`: `(d/dt) F(t, x, ν) = f(t, x) - ν • F(t, x, ν)`. -/
theorem hasDerivAt_expFilter [CompleteSpace E] {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B)
    (t : ℝ) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (fun s ↦ expFilter f s x ν) (f t x - ν • expFilter f t x ν) t := by
  let g : ℝ → E := fun s ↦ Real.exp (ν * s) • f s x
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul (hf_cont x hx)
  have hg_int : ∀ u : ℝ, IntegrableOn g (Set.Iic u) := fun u ↦
    ((integrableOn_exp_mul_Iic hν u).const_mul B).mono' hg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hf_bdd s x hx) (Real.exp_pos _).le)
  have heq : (fun s : ℝ ↦ expFilter f s x ν) =
      fun s : ℝ ↦ Real.exp (-ν * s) • ((∫ r in Set.Iic 0, g r) + ∫ r in (0 : ℝ)..s, g r) := by
    ext s
    have hint_eq : ∫ r in Set.Iic s, g r = (∫ r in Set.Iic 0, g r) + ∫ r in (0 : ℝ)..s, g r := by
      rcases le_or_gt 0 s with hs0 | hs0
      · have hs := setIntegral_union (Set.Iic_disjoint_Ioc (a := (0 : ℝ)) le_rfl)
          measurableSet_Ioc (hg_int 0) (hg_cont.intervalIntegrable 0 s).1
        rw [Set.Iic_union_Ioc_eq_Iic hs0] at hs; rwa [intervalIntegral.integral_of_le hs0]
      · have hs := setIntegral_union (Set.Iic_disjoint_Ioc (a := s) le_rfl)
          measurableSet_Ioc (hg_int s) (hg_cont.intervalIntegrable s 0).1
        rw [Set.Iic_union_Ioc_eq_Iic hs0.le, ← intervalIntegral.integral_of_le hs0.le,
          intervalIntegral.integral_symm 0 s, ← sub_eq_add_neg] at hs
        exact eq_add_of_sub_eq hs.symm
    dsimp [expFilter]; simp_rw [fun r ↦ show Real.exp (-ν * (s - r)) • f r x =
      Real.exp (-ν * s) • g r by dsimp [g]; rw [congrArg Real.exp (by ring :
        -ν * (s - r) = -ν * s + ν * r), Real.exp_add, smul_smul], integral_smul, hint_eq]
  rw [heq]
  have hprim := (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
    (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add (∫ r in Set.Iic 0, g r)
  have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-ν * s)) (-ν * Real.exp (-ν * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp _)] using ((hasDerivAt_id t).const_mul (-ν)).exp
  convert hexp_d.smul hprim using 1
  rw [show (-ν * Real.exp (-ν * t)) • ((∫ r in Set.Iic 0, g r) + ∫ r in (0 : ℝ)..t, g r) =
      -(ν • expFilter f t x ν) by rw [congrFun heq t, neg_mul, neg_smul, ← smul_smul],
    show Real.exp (-ν * t) • g t = f t x by
      dsimp [g]; rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]]
  abel
/-- Derivative residual bound for `expFilter` in terms of `laplaceAvgModulus`. -/
theorem norm_deriv_expFilter_sub_le [CompleteSpace E] {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) (t : ℝ) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    ‖deriv (fun s ↦ expFilter f s x ν) t - f t x‖ ≤ laplaceAvgModulus f x ν := by
  rw [(hasDerivAt_expFilter hf_cont hf_bdd t hx hν).deriv, sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_of_nonneg hν.le]
  exact (mul_le_mul_of_nonneg_left (norm_expFilter_le hf_cont hB0 hf_bdd t hx hν) hν.le).trans_eq
    (by field_simp [hν.ne'])
/-- Scalar specialization of `norm_deriv_expFilter_sub_le`. -/
theorem abs_deriv_expFilter_sub_le {K : Set Ω} {f : ℝ → Ω → ℝ} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, |f t x| ≤ B) (t : ℝ) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    |deriv (fun s ↦ expFilter f s x ν) t - f t x| ≤ laplaceAvgModulus f x ν :=
  norm_deriv_expFilter_sub_le hf_cont hB0
    (fun s y hy ↦ by simpa [Real.norm_eq_abs] using hf_bdd s y hy) t hx hν
/-- `expFilter` preserves ergodic means with scaling `ν⁻¹`. -/
theorem hasErgodicMean_expFilter [CompleteSpace E] {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) {m : E}
    (hm : HasErgodicMean (fun t ↦ f t x) m) :
    HasErgodicMean (fun t ↦ expFilter f t x ν) (ν⁻¹ • m) := by
  let g : ℝ → E := fun t ↦ expFilter f t x ν
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (f t x - ν • g t) t :=
    fun t ↦ hasDerivAt_expFilter hf_cont hf_bdd t hx hν
  have herr : Filter.Tendsto (fun T : ℝ ↦ (2 * T)⁻¹ • (ν⁻¹ • (g T - g (-T))))
      Filter.atTop (nhds (0 : E)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using Filter.Tendsto.const_mul (ν⁻¹ ^ 2 * B) tendsto_inv_atTop_zero)
    filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T (hT : 0 < T)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hν.le)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (norm_expFilter_le_bound hf_cont hB0 hf_bdd T hx hν)
      (norm_expFilter_le_bound hf_cont hB0 hf_bdd (-T) hx hν))) (inv_nonneg.mpr hν.le))
      (by positivity)).trans_eq (by field_simp [hT.ne', hν.ne']; ring)
  refine (show Filter.Tendsto (fun T : ℝ ↦ ν⁻¹ • ((2 * T)⁻¹ • ∫ t in (-T)..T, f t x) -
      (2 * T)⁻¹ • (ν⁻¹ • (g T - g (-T)))) Filter.atTop (nhds (ν⁻¹ • m)) by
    simpa only [sub_zero] using Filter.Tendsto.sub (Filter.Tendsto.const_smul hm ν⁻¹) herr).congr'
    ?_
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with T _
  have hint_f : IntervalIntegrable (fun t ↦ f t x) volume (-T) T :=
    (hf_cont x hx).intervalIntegrable (-T) T
  have hint_g : IntervalIntegrable (fun t ↦ ν • g t) volume (-T) T :=
    ((continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).const_smul
      ν).intervalIntegrable (-T) T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -T) (b := T)
    (fun t _ ↦ hg_deriv t) (hint_f.sub hint_g)
  rw [intervalIntegral.integral_sub hint_f hint_g, intervalIntegral.integral_smul] at hftc
  have hsol : ∫ t in (-T)..T, g t = ν⁻¹ • ((∫ t in (-T)..T, f t x) - (g T - g (-T))) := by
    rw [← show ν • ∫ t in (-T)..T, g t = (∫ t in (-T)..T, f t x) - (g T - g (-T)) by
        rw [← hftc]; abel, smul_smul, inv_mul_cancel₀ hν.ne', one_smul]
  rw [hsol, smul_comm ν⁻¹ (2 * T)⁻¹]; simp only [smul_sub]
/-- `expFilter` preserves ergodicity for continuous bounded `f`. -/
theorem isErgodic_expFilter [CompleteSpace E] {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν)
    (hf_erg : IsErgodic (fun t ↦ f t x)) : IsErgodic (fun t ↦ expFilter f t x ν) :=
  let ⟨m, hm⟩ := hf_erg; ⟨ν⁻¹ • m, hasErgodicMean_expFilter hf_cont hB0 hf_bdd hx hν hm⟩

/-- `expFilter` preserves `IsUniformlyRAPOn`. -/
theorem isUniformlyRAPOn_expFilter [CompleteSpace E] [PseudoMetricSpace Ω]
    {K : Set Ω} {f : ℝ → Ω → E} (hf : IsUniformlyRAPOn K f) {ν : ℝ} (hν : 0 < ν) :
    IsUniformlyRAPOn K (fun t x ↦ expFilter f t x ν) := by
  rcases hf with ⟨⟨C, hC⟩, huc, hrel⟩
  let B : ℝ := max 0 C; have hB0 : 0 ≤ B := le_max_left 0 C
  have hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B := fun t x hx ↦ (hC t x hx).trans (le_max_right 0 C)
  have hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x := fun x hx ↦ huc.continuous.comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (⟨x, hx⟩ : K)))
  refine ⟨⟨ν⁻¹ * B, fun t x hx ↦ norm_expFilter_le_bound hf_cont hB0 hf_bdd t hx hν⟩, ?_, ?_⟩
  · rw [Metric.uniformContinuous_iff]; intro ε hε
    rcases Metric.uniformContinuous_iff.mp huc (ε * ν / 2) (by positivity) with ⟨δ, hδ, hδ_uc⟩
    refine ⟨δ, hδ, fun p q hpq ↦ ?_⟩
    dsimp only; rw [dist_eq_norm, expFilter_eq_Ioi, expFilter_eq_Ioi, ← integral_sub
      (integrableOn_expFilter_Ioi hf_cont hf_bdd p.1 p.2.2 hν)
      (integrableOn_expFilter_Ioi hf_cont hf_bdd q.1 q.2.2 hν)]
    calc ‖∫ u in Set.Ioi (0 : ℝ), (Real.exp (-ν * u) • f (p.1 - u) p.2.1 -
            Real.exp (-ν * u) • f (q.1 - u) q.2.1)‖ ≤
          ∫ u in Set.Ioi (0 : ℝ), ‖Real.exp (-ν * u) • f (p.1 - u) p.2.1 -
            Real.exp (-ν * u) • f (q.1 - u) q.2.1‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), (ε * ν / 2) * Real.exp (-ν * u) :=
          setIntegral_mono_on (((integrableOn_expFilter_Ioi hf_cont hf_bdd p.1 p.2.2 hν).sub
            (integrableOn_expFilter_Ioi hf_cont hf_bdd q.1 q.2.2 hν)).norm)
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).const_mul _) measurableSet_Ioi
            fun u _ ↦ by
              rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
              have hlt := hδ_uc (show dist (p.1 - u, p.2) (q.1 - u, q.2) < δ by
                simpa only [Prod.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right] using hpq)
              rw [dist_eq_norm] at hlt; exact mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
      _ = ε / 2 := by rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hν) 0]
                      simp only [mul_zero, Real.exp_zero]; field_simp [hν.ne']
      _ < ε := half_lt_self hε
  · intro ε hε
    let M : ℝ := max 1 (ν⁻¹ * Real.log (6 * (B + 1) / (ε * ν)))
    have hM_pos : 0 < M := by positivity
    have hM_tail : 2 * B * ν⁻¹ * Real.exp (-ν * M) ≤ ε / 3 := by
      have hexp_ge : 6 * (B + 1) / (ε * ν) ≤ Real.exp (ν * M) := by
        rw [← Real.log_le_iff_le_exp (by positivity), mul_comm ν M, ← div_le_iff₀ hν,
          div_eq_inv_mul]; exact le_max_right _ _
      have hinv : Real.exp (-ν * M) ≤ (ε * ν) / (6 * (B + 1)) := by
        rw [neg_mul, Real.exp_neg, ← inv_div (6 * (B + 1)) (ε * ν)]
        exact inv_anti₀ (by positivity) hexp_ge
      exact (mul_le_mul (by nlinarith [inv_nonneg.mpr hν.le]) hinv (Real.exp_pos _).le
        (by positivity) : 2 * B * ν⁻¹ * Real.exp (-ν * M) ≤
          2 * (B + 1) * ν⁻¹ * ((ε * ν) / (6 * (B + 1)))).trans_eq
        (by field_simp [hν.ne', (by positivity : (0 : ℝ) < B + 1)]; ring)
    refine (hrel (ε * ν / 3) (by positivity)).mono ?_
    rintro τ ⟨ε', hε', R, hR, hbound⟩
    refine ⟨ε' * ν⁻¹ + ε / 3, ?_, R + M, by positivity, fun t ht x hx ↦ ?_⟩
    · have h1 : ε' * ν⁻¹ < (ε * ν / 3) * ν⁻¹ := mul_lt_mul_of_pos_right hε' (inv_pos.mpr hν)
      rw [show (ε * ν / 3) * ν⁻¹ = ε / 3 by field_simp [hν.ne']] at h1; linarith
    dsimp only; rw [expFilter_eq_Ioi, expFilter_eq_Ioi, ← integral_sub
      (integrableOn_expFilter_Ioi hf_cont hf_bdd (t + τ) hx hν)
      (integrableOn_expFilter_Ioi hf_cont hf_bdd t hx hν)]
    let g : ℝ → E :=
      fun u ↦ Real.exp (-ν * u) • f (t + τ - u) x - Real.exp (-ν * u) • f (t - u) x
    have hg_int : IntegrableOn g (Set.Ioi 0) :=
      (integrableOn_expFilter_Ioi hf_cont hf_bdd (t + τ) hx hν).sub
        (integrableOn_expFilter_Ioi hf_cont hf_bdd t hx hν)
    have hg_ioc : IntegrableOn g (Set.Ioc 0 M) := hg_int.mono Set.Ioc_subset_Ioi_self le_rfl
    have hg_ioi : IntegrableOn g (Set.Ioi M) := hg_int.mono (Set.Ioi_subset_Ioi hM_pos.le) le_rfl
    have h1 : ‖∫ u in Set.Ioc 0 M, g u‖ ≤ ε' * ν⁻¹ := by
      have hint2 : IntegrableOn (fun u : ℝ ↦ ε' * Real.exp (-ν * u)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) 0).const_mul ε'
      have hpt : ∀ u ∈ Set.Ioc 0 M, ‖g u‖ ≤ ε' * Real.exp (-ν * u) := fun u hu ↦ by
        dsimp [g]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        have htu : R ≤ |t - u| := by
          have htri := abs_add_le (t - u) u; rw [sub_add_cancel, abs_of_pos hu.1] at htri
          linarith [hu.2]
        exact mul_le_mul_of_nonneg_right
          (by simpa [sub_add_eq_add_sub] using hbound (t - u) htu x hx) (Real.exp_pos _).le
      have hε'0 : 0 ≤ ε' := nonneg_of_mul_nonneg_left
        ((norm_nonneg _).trans (hpt (min 1 M) ⟨by positivity, min_le_right _ _⟩)) (Real.exp_pos _)
      calc ‖∫ u in Set.Ioc 0 M, g u‖ ≤ ∫ u in Set.Ioc 0 M, ‖g u‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u in Set.Ioc 0 M, ε' * Real.exp (-ν * u) := setIntegral_mono_on hg_ioc.norm
            (hint2.mono Set.Ioc_subset_Ioi_self le_rfl) measurableSet_Ioc hpt
        _ ≤ ∫ u in Set.Ioi (0 : ℝ), ε' * Real.exp (-ν * u) := setIntegral_mono_set hint2
            (Filter.Eventually.of_forall fun u ↦ mul_nonneg hε'0 (Real.exp_pos _).le)
            Set.Ioc_subset_Ioi_self.eventuallySubset
        _ = ε' * ν⁻¹ := by rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hν) 0]
                           simp [div_eq_mul_inv]
    have h2 : ‖∫ u in Set.Ioi M, g u‖ ≤ ε / 3 := by
      have hbd := setIntegral_mono_on hg_ioi.norm
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hν) M).const_mul (2 * B))
        measurableSet_Ioi fun u _ ↦ by
          dsimp [g]; rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
          exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
            (by linarith [hf_bdd (t + τ - u) x hx, hf_bdd (t - u) x hx])) (Real.exp_pos _).le
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hν) M,
        show 2 * B * (-Real.exp (-ν * M) / -ν) = 2 * B * ν⁻¹ * Real.exp (-ν * M) by
          field_simp [hν.ne']] at hbd
      exact ((norm_integral_le_integral_norm _).trans hbd).trans hM_tail
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM_pos.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg_ioc hg_ioi]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
/-- Single-variable specialization: `expFilter` preserves `IsRemotelyAlmostPeriodic`. -/
theorem isRemotelyAlmostPeriodic_expFilter [CompleteSpace E] {f : ℝ → E}
    (hf : IsRemotelyAlmostPeriodic f) {ν : ℝ} (hν : 0 < ν) :
    IsRemotelyAlmostPeriodic (fun t ↦ expFilter (fun s (_ : Unit) ↦ f s) t () ν) :=
  (isUniformlyRAPOn_expFilter (hf.isUniformlyRAPOn_const_snd (Set.univ : Set Unit))
    hν).isRemotelyAlmostPeriodic_eval (Set.mem_univ ())
private lemma uniformRunningAvg_x_bddAbove {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {u : ℝ} (hu : 0 < u) (s : ℝ) :
    BddAbove (Set.range fun x : K ↦ ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, f (s - τ) x.1‖) :=
  ⟨B, by rintro _ ⟨x, rfl⟩; exact norm_inv_smul_intervalIntegral_sub_le
             (fun t ↦ hf_bdd t x.1 x.2) s hu⟩
private lemma uniformRunningAvg_bddAbove {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {u : ℝ} (hu : 0 < u) :
    BddAbove (Set.range fun s : ℝ ↦ ⨆ x : K, ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, f (s - τ) x.1‖) := by
  by_cases hK : K.Nonempty
  · have : Nonempty K := hK.to_subtype
    exact ⟨B, by rintro _ ⟨s, rfl⟩; exact ciSup_le fun x ↦
      norm_inv_smul_intervalIntegral_sub_le (fun t ↦ hf_bdd t x.1 x.2) s hu⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hK; subst hK; exact ⟨0, by rintro _ ⟨s, rfl⟩; simp⟩
/-- Nonnegativity of `uniformRunningAvg` on nonempty `K`. -/
theorem uniformRunningAvg_nonneg {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E} {B : ℝ}
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {u : ℝ} (hu : 0 < u) :
    0 ≤ uniformRunningAvg K f u := let ⟨x₀, hx₀⟩ := hK
  (norm_nonneg _).trans ((le_ciSup (uniformRunningAvg_x_bddAbove hf_bdd hu 0) ⟨x₀, hx₀⟩).trans
    (le_ciSup (uniformRunningAvg_bddAbove hf_bdd hu) 0))
/-- Upper bound `uniformRunningAvg K f u ≤ B` for `u > 0`. -/
theorem uniformRunningAvg_le {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E} {B : ℝ}
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {u : ℝ} (hu : 0 < u) :
    uniformRunningAvg K f u ≤ B := by
  have : Nonempty K := hK.to_subtype
  exact ciSup_le fun s ↦ ciSup_le fun x ↦
    norm_inv_smul_intervalIntegral_sub_le (fun t ↦ hf_bdd t x.1 x.2) s hu
/-- Pointwise dominance `runningAvgSup f u x ≤ uniformRunningAvg K f u` for `x ∈ K`, `u > 0`. -/
theorem runningAvgSup_le_uniformRunningAvg {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {x : Ω} (hx : x ∈ K) {u : ℝ} (hu : 0 < u) :
    runningAvgSup f u x ≤ uniformRunningAvg K f u :=
  ciSup_le fun s ↦ (le_ciSup (uniformRunningAvg_x_bddAbove hf_bdd hu s) ⟨x, hx⟩).trans
    (le_ciSup (uniformRunningAvg_bddAbove hf_bdd hu) s)
/-- On `(0, ∞)`, `u ↦ uniformRunningAvg K f u` is continuous when `K.Nonempty`. -/
theorem continuousOn_uniformRunningAvg {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) :
    ContinuousOn (uniformRunningAvg K f) (Set.Ioi 0) := by
  have : Nonempty K := hK.to_subtype
  refine (continuousOn_iSup_intervalIntegral_div (F := fun (p : ℝ × K) τ ↦ f (p.1 - τ) p.2.1)
    hB0 (fun p ↦ (hf_cont p.2.1 p.2.2).comp (continuous_const.sub continuous_id))
    (fun p τ ↦ hf_bdd (p.1 - τ) p.2.1 p.2.2)).congr fun u (hu : 0 < u) ↦ ?_
  have hbdd_pair : BddAbove
      (Set.range fun p : ℝ × K ↦ ‖u⁻¹ • ∫ τ in (0 : ℝ)..u, f (p.1 - τ) p.2.1‖) := ⟨B, by
    rintro _ ⟨p, rfl⟩
    exact norm_inv_smul_intervalIntegral_sub_le (fun t ↦ hf_bdd t p.2.1 p.2.2) p.1 hu⟩
  exact le_antisymm (ciSup_le fun s ↦ ciSup_le fun x ↦ le_ciSup hbdd_pair (s, x))
    (ciSup_le fun p ↦ (le_ciSup (uniformRunningAvg_x_bddAbove hf_bdd hu p.1) p.2).trans
      (le_ciSup (uniformRunningAvg_bddAbove hf_bdd hu) p.1))
private lemma norm_uniformRunningAvg_mul_exp_le {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E}
    {B : ℝ} (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (c : ℝ) : ‖uniformRunningAvg K f v * u * Real.exp c‖ ≤ B * (u * Real.exp c) := by
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (uniformRunningAvg_nonneg hK hf_bdd hv) hu.le)
    (Real.exp_pos _).le), mul_assoc]
  exact mul_le_mul_of_nonneg_right (uniformRunningAvg_le hK hf_bdd hv)
    (mul_nonneg hu.le (Real.exp_pos _).le)
private lemma integrableOn_uniformRunningAvg_mul_exp {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E}
    {B : ℝ} (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun u : ℝ ↦ uniformRunningAvg K f u * u * Real.exp (-ν * u)) (Set.Ioi 0) := by
  refine ((integrableOn_mul_exp_neg_Ioi hν).const_mul B).mono'
    ((((continuousOn_uniformRunningAvg hK hf_cont hB0 hf_bdd).mul continuousOn_id).mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn).aestronglyMeasurable
        measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]; exact Filter.Eventually.of_forall fun u (hu : 0 < u) ↦
    norm_uniformRunningAvg_mul_exp_le hK hf_bdd hu hu (-ν * u)
/-- Uniform upper bound `laplaceAvgModulus f x ν ≤ uniformLaplaceModulus K f ν` for `x ∈ K`. -/
theorem laplaceAvgModulus_le_uniformLaplaceModulus {K : Set Ω} {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {x : Ω} (hx : x ∈ K) {ν : ℝ} (hν : 0 < ν) :
    laplaceAvgModulus f x ν ≤ uniformLaplaceModulus K f ν :=
  mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (integrableOn_runningAvgSup_mul_exp hf_cont hB0 hf_bdd hx hν)
    (integrableOn_uniformRunningAvg_mul_exp ⟨x, hx⟩ hf_cont hB0 hf_bdd hν)
    measurableSet_Ioi fun u (hu : 0 < u) ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (runningAvgSup_le_uniformRunningAvg hf_bdd hx hu) hu.le)
      (Real.exp_pos _).le) (sq_nonneg ν)

private lemma uniformLaplaceModulus_eq_integral_div {K : Set Ω} {f : ℝ → Ω → E} {ν : ℝ}
    (hν : 0 < ν) : uniformLaplaceModulus K f ν =
      ∫ w in Set.Ioi (0 : ℝ), uniformRunningAvg K f (w / ν) * w * Real.exp (-w) := by
  let g : ℝ → ℝ := fun w ↦ uniformRunningAvg K f (w / ν) * (w / ν) * Real.exp (-w)
  have hsub := integral_comp_mul_left_Ioi' g 0 hν; rw [mul_zero, smul_eq_mul] at hsub
  have hg_eq : (fun u : ℝ ↦ g (ν * u)) =
      fun u : ℝ ↦ uniformRunningAvg K f u * u * Real.exp (-ν * u) := by
    ext u; dsimp [g]; rw [mul_div_cancel_left₀ _ hν.ne', neg_mul]
  dsimp [uniformLaplaceModulus]; rw [sq, mul_assoc, ← hg_eq, hsub, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by dsimp [g]; field_simp [hν.ne']

private lemma integrableOn_uniform_scaled {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {ν : ℝ} (hν : 0 < ν) :
    IntegrableOn (fun w : ℝ ↦ uniformRunningAvg K f (w / ν) * w * Real.exp (-w)) (Set.Ioi 0) := by
  have hcomp : ContinuousOn (fun w : ℝ ↦ uniformRunningAvg K f (w / ν)) (Set.Ioi 0) :=
    (continuousOn_uniformRunningAvg hK hf_cont hB0 hf_bdd).comp (continuousOn_id.div_const ν)
      fun w (hw : 0 < w) ↦ div_pos hw hν
  refine ((integrableOn_mul_exp_neg_Ioi zero_lt_one).const_mul B).mono'
    (((hcomp.mul continuousOn_id).mul (Real.continuous_exp.comp
      continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Filter.Eventually.of_forall fun w (hw : 0 < w) ↦ by
    simpa only [neg_one_mul] using
      norm_uniformRunningAvg_mul_exp_le hK hf_bdd hw (div_pos hw hν) (-w)

private lemma tendsto_uniformLaplaceModulus_filter {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E}
    {B : ℝ} (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl_pos : ∀ᶠ ν in l, 0 < ν) {g : ℝ → ℝ} (hpt : ∀ w ∈ Set.Ioi (0 : ℝ), Filter.Tendsto
      (fun ν : ℝ ↦ uniformRunningAvg K f (w / ν) * w * Real.exp (-w)) l (nhds (g w))) :
    Filter.Tendsto (uniformLaplaceModulus K f) l (nhds (∫ w in Set.Ioi (0 : ℝ), g w)) := by
  have hbound_int : Integrable (fun w : ℝ ↦ B * (w * Real.exp (-w)))
      (volume.restrict (Set.Ioi 0)) := by
    simpa only [neg_one_mul] using (integrableOn_mul_exp_neg_Ioi zero_lt_one).const_mul B
  refine (tendsto_integral_filter_of_dominated_convergence (fun w : ℝ ↦ B * (w * Real.exp (-w)))
    (hl_pos.mono fun ν hν ↦
      (integrableOn_uniform_scaled hK hf_cont hB0 hf_bdd hν).aestronglyMeasurable)
    (hl_pos.mono fun ν hν ↦ by
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact Filter.Eventually.of_forall fun w (hw : 0 < w) ↦
        norm_uniformRunningAvg_mul_exp_le hK hf_bdd hw (div_pos hw hν) (-w))
    hbound_int (by
      rw [ae_restrict_iff' measurableSet_Ioi]; exact Filter.Eventually.of_forall hpt)).congr'
    (hl_pos.mono fun ν hν ↦ (uniformLaplaceModulus_eq_integral_div hν).symm)

/-- Continuity of `uniformLaplaceModulus K f` on `(0, ∞)`. -/
theorem continuousOn_uniformLaplaceModulus {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) :
    ContinuousOn (uniformLaplaceModulus K f) (Set.Ioi 0) := fun ν₀ (hν₀ : 0 < ν₀) ↦ by
  have htend := tendsto_uniformLaplaceModulus_filter hK hf_cont hB0 hf_bdd
    (l := nhdsWithin ν₀ (Set.Ioi 0)) self_mem_nhdsWithin
    (g := fun w ↦ uniformRunningAvg K f (w / ν₀) * w * Real.exp (-w)) fun w (hw : 0 < w) ↦ by
      have hdiv : Filter.Tendsto (fun ν : ℝ ↦ w / ν) (nhdsWithin ν₀ (Set.Ioi 0))
          (nhds (w / ν₀)) := continuousWithinAt_const.div continuousWithinAt_id hν₀.ne'
      have hcont_u := (continuousOn_uniformRunningAvg hK hf_cont hB0 hf_bdd) (w / ν₀)
        (div_pos hw hν₀)
      exact (((hcont_u.continuousAt (IsOpen.mem_nhds isOpen_Ioi (div_pos hw hν₀))).tendsto.comp
        hdiv).mul tendsto_const_nhds).mul tendsto_const_nhds
  rwa [← uniformLaplaceModulus_eq_integral_div hν₀] at htend

/-- If `HasUniformMeanOn K f (fun _ ↦ 0)`, then `uniformLaplaceModulus K f ν → 0` as `ν → 0⁺`. -/
theorem tendsto_uniformLaplaceModulus_zero {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E} {B : ℝ}
    (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) (hmean0 : HasUniformMeanOn K f (fun _ ↦ 0)) :
    Filter.Tendsto (uniformLaplaceModulus K f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have : Nonempty K := hK.to_subtype
  have havg_lim : Filter.Tendsto (uniformRunningAvg K f) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rcases hmean0 (ε / 2) (half_pos hε) with ⟨T₀, hT₀, hb⟩; refine ⟨T₀, fun T hT ↦ ?_⟩
    have hle : uniformRunningAvg K f T ≤ ε / 2 :=
      ciSup_le fun s ↦ ciSup_le fun x ↦ by simpa only [sub_zero] using hb T hT s x.1 x.2
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (uniformRunningAvg_nonneg hK hf_bdd (lt_of_lt_of_le hT₀ hT))]
    exact hle.trans_lt (half_lt_self hε)
  simpa only [integral_zero] using tendsto_uniformLaplaceModulus_filter hK hf_cont hB0 hf_bdd
    (l := nhdsWithin 0 (Set.Ioi 0)) self_mem_nhdsWithin (g := fun _ ↦ 0) fun w (hw : 0 < w) ↦ by
      have h0 : Filter.Tendsto (fun ν : ℝ ↦ uniformRunningAvg K f (w / ν))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        havg_lim.comp ((tendsto_inv_nhdsGT_zero).const_mul_atTop hw)
      simpa only [zero_mul] using (h0.mul tendsto_const_nhds).mul tendsto_const_nhds

/-- Uniform modulus bound, continuity, and convergence `uniformLaplaceModulus K f ν → 0`
as `ν → 0⁺`. -/
theorem tendsto_laplaceAvgModulus_zero_uniformly {K : Set Ω} (hK : K.Nonempty) {f : ℝ → Ω → E}
    {B : ℝ} (hf_cont : ∀ x ∈ K, Continuous fun t ↦ f t x) (hB0 : 0 ≤ B)
    (hf_bdd : ∀ t : ℝ, ∀ x ∈ K, ‖f t x‖ ≤ B) (hmean0 : HasUniformMeanOn K f (fun _ ↦ 0)) :
    (∀ x ∈ K, ∀ ν > 0, laplaceAvgModulus f x ν ≤ uniformLaplaceModulus K f ν) ∧
      ContinuousOn (uniformLaplaceModulus K f) (Set.Ioi 0) ∧
      Filter.Tendsto (uniformLaplaceModulus K f) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  ⟨fun _ hx _ hν ↦ laplaceAvgModulus_le_uniformLaplaceModulus hf_cont hB0 hf_bdd hx hν,
    continuousOn_uniformLaplaceModulus hK hf_cont hB0 hf_bdd,
    tendsto_uniformLaplaceModulus_zero hK hf_cont hB0 hf_bdd hmean0⟩

end ExponentialFilter

end Papers.arxiv_2509_11069
