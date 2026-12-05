module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Bardina, Salim Boukfal, "Kac-Stroock
   type approximations for the Brownian motion", arXiv:2511.17281,
   https://arxiv.org/abs/2511.17281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.HalfLineDonsker
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Kac-Stroock Renewal Processes and Pathwise Decomposition

Defines the Kac-Stroock renewal processes
$$X_n(t) = C\sqrt{n} \int_0^t (-1)^{L(nu)}\,du, \qquad t \in [0, 1],$$
where $L(t) = \sum_{k=1}^\infty \mathbb{I}_{[0,t]}(S_k)$ is the renewal counting process of
nonnegative inter-arrival times $U_k$, together with the random-sum / boundary-remainder
decomposition, overshoot majorants, random time change $\Phi_n$, even-odd paired random walk
$\tilde{W}_n$, and dyadic clock $\Psi_n$.

## Main declarations

* `Papers.«arxiv-2511.17281».kacStroockEval`, `Papers.«arxiv-2511.17281».kacStroockProcess`:
  evaluation and continuous-path realization on `unitInterval` of the Kac-Stroock renewal process.
* `Papers.«arxiv-2511.17281».randomSumPart`, `Papers.«arxiv-2511.17281».boundaryRemainder`,
  `Papers.«arxiv-2511.17281».overshootMajorant`,
  `Papers.«arxiv-2511.17281».floorOvershootMajorant`: main random-sum process $W_n$, boundary
  remainder $R_n$, and overshoot majorants $\tilde{R}_n, \tilde{\tilde{R}}_n$.
* `Papers.«arxiv-2511.17281».randomTimeChange`: normalized renewal time change $\Phi_n$.
* `Papers.«arxiv-2511.17281».pairedWalk`, `Papers.«arxiv-2511.17281».evenDiff`,
  `Papers.«arxiv-2511.17281».evenDiffWalk`, `Papers.«arxiv-2511.17281».oddTermRemainder`,
  `Papers.«arxiv-2511.17281».dyadicClock`: paired alternating walk $\tilde{W}_n$, paired
  differences $U_{2j-1} - U_{2j}$, paired random walk $\tilde{\tilde{W}}_n$, odd boundary term,
  and deterministic clock $\Psi_n(t) = \lfloor nt \rfloor / (2n)$.
* `Papers.«arxiv-2511.17281».kacStroockEval_eq_randomSumPart_add_boundaryRemainder`,
  `Papers.«arxiv-2511.17281».abs_boundaryRemainder_le_overshootMajorant`,
  `Papers.«arxiv-2511.17281».pairedWalk_eq_mul_evenDiffWalk_add_oddTermRemainder`,
  `Papers.«arxiv-2511.17281».aemeasurable_kacStroockProcess`: exact pathwise identities and
  measurability.

## Source correspondence

Corresponds to Section 2 (`arXiv:2511.17281`, `main.tex`):
* Equation `\label{processos salim}`: `kacStroockEval`, `kacStroockProcess`.
* Scaling identity (lines 134–146): `kacStroockEval_scale`.
* Equation `\label{xn random sum}`: `randomSumPart`, `boundaryRemainder`,
  `kacStroockEval_eq_randomSumPart_add_boundaryRemainder`, `overshootMajorant`,
  `abs_boundaryRemainder_le_overshootMajorant`.
* Equation `\label{canvi de temps}`: `randomTimeChange`,
  `overshootMajorant_eq_floorOvershootMajorant_comp_randomTimeChange`,
  `randomSumPart_eq_pairedWalk_comp_randomTimeChange`.
* Pairing decomposition (lines 202–225): `pairedWalk`, `evenDiff`, `evenDiffWalk`,
  `oddTermRemainder`, `dyadicClock`, `pairedWalk_eq_mul_evenDiffWalk_add_oddTermRemainder`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2511_17281

/-! ### 1. Kac-Stroock renewal process definitions and pathwise regularity -/

section ProcessDefs

variable {Ω : Type*}

/-- The alternating sign integrand `(-1) ^ L(n * u)` for `u : ℝ`, using `Real.toNNReal (n * u)`. -/
def kacStroockIntegrand (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ renewalCountNat T (Real.toNNReal ((n : ℝ) * u)) ω

theorem kacStroockIntegrand_def (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) (u : ℝ) :
    kacStroockIntegrand T n ω u =
      (-1 : ℝ) ^ renewalCountNat T (Real.toNNReal ((n : ℝ) * u)) ω := by rfl

@[simp, grind =]
theorem kacStroockIntegrand_apply (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) (u : ℝ) :
    kacStroockIntegrand T n ω u =
      (-1 : ℝ) ^ renewalCountNat T (Real.toNNReal ((n : ℝ) * u)) ω := by rfl

private lemma measurable_kacStroockIntegrand (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) :
    Measurable (kacStroockIntegrand T n ω) := by
  have hmono : Monotone fun u : ℝ ↦
      renewalCountNat T (Real.toNNReal ((n : ℝ) * u)) ω := fun u v huv ↦
    monotone_renewalCountNat T ω
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg n)))
  exact (Measurable.of_discrete (f := fun k : ℕ ↦ (-1 : ℝ) ^ k)).comp hmono.measurable

private lemma intervalIntegrable_kacStroockIntegrand (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω)
    (a b : ℝ) : IntervalIntegrable (kacStroockIntegrand T n ω) volume a b :=
  ⟨Measure.integrableOn_of_bounded (measure_Ioc_lt_top (μ := volume)).ne
      (measurable_kacStroockIntegrand T n ω).aestronglyMeasurable (M := 1)
      (Eventually.of_forall fun _ ↦ by simp),
   Measure.integrableOn_of_bounded (measure_Ioc_lt_top (μ := volume)).ne
      (measurable_kacStroockIntegrand T n ω).aestronglyMeasurable (M := 1)
      (Eventually.of_forall fun _ ↦ by simp)⟩

/-- Pointwise evaluation `C * √n * ∫_0^t (-1)^{L(nu)} du` of the `n`-th Kac-Stroock process. -/
def kacStroockEval (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  C * √(n : ℝ) * ∫ u in (0 : ℝ)..t, kacStroockIntegrand T n ω u

theorem kacStroockEval_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    kacStroockEval T C n ω t =
      C * √(n : ℝ) * ∫ u in (0 : ℝ)..t, kacStroockIntegrand T n ω u := by rfl

@[simp, grind =]
theorem kacStroockEval_apply (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    kacStroockEval T C n ω t =
      C * √(n : ℝ) * ∫ u in (0 : ℝ)..t, kacStroockIntegrand T n ω u := by rfl

theorem kacStroockEval_zero_time (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) :
    kacStroockEval T C n ω 0 = 0 := by
  simp [kacStroockEval_apply]

theorem kacStroockEval_zero_index (T : ℕ → Ω → ℝ≥0) (C : ℝ) (ω : Ω) (t : ℝ) :
    kacStroockEval T C 0 ω t = 0 := by
  simp [kacStroockEval_apply]

/-- Sample paths of `kacStroockEval` are globally Lipschitz on `ℝ`. -/
theorem lipschitzWith_kacStroockEval (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) :
    LipschitzWith (⟨|C| * √(n : ℝ), by positivity⟩ : ℝ≥0) (kacStroockEval T C n ω) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ ?_
  rw [Real.dist_eq, kacStroockEval_apply, kacStroockEval_apply, ← mul_sub, abs_mul,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  change |C| * √(n : ℝ) *
      |(∫ u in (0 : ℝ)..s, kacStroockIntegrand T n ω u) -
        ∫ u in (0 : ℝ)..t, kacStroockIntegrand T n ω u| ≤
    (|C| * √(n : ℝ)) * dist s t
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : (∫ u in (0 : ℝ)..s, kacStroockIntegrand T n ω u) -
      (∫ u in (0 : ℝ)..t, kacStroockIntegrand T n ω u) =
        ∫ u in t..s, kacStroockIntegrand T n ω u :=
    sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kacStroockIntegrand T n ω 0 t)
      (intervalIntegrable_kacStroockIntegrand T n ω t s)).symm
  rw [hsub, ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := t) (b := s) (f := kacStroockIntegrand T n ω) (C := 1)
    (fun u _ ↦ by rw [kacStroockIntegrand_apply, norm_pow, norm_neg, norm_one, one_pow])
  simpa [Real.dist_eq, one_mul] using hle

/-- Sample paths of `kacStroockEval` are continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_kacStroockEval (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) :
    Continuous (kacStroockEval T C n ω) :=
  (lipschitzWith_kacStroockEval T C n ω).continuous

/-- The `n`-th Kac-Stroock renewal process as a random element of `C(unitInterval, ℝ)`. -/
def kacStroockProcess (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) : C(unitInterval, ℝ) where
  toFun t := kacStroockEval T C n ω t
  continuous_toFun := (continuous_kacStroockEval T C n ω).comp continuous_subtype_val

theorem kacStroockProcess_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) :
    ⇑(kacStroockProcess T C n ω) = fun t : unitInterval ↦ kacStroockEval T C n ω t := by rfl

@[simp, grind =]
theorem kacStroockProcess_apply (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : unitInterval) :
    kacStroockProcess T C n ω t = kacStroockEval T C n ω t := by rfl

theorem kacStroockProcess_zero_time (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) :
    kacStroockProcess T C n ω 0 = 0 := by
  simp [kacStroockProcess_apply]

@[simp]
theorem kacStroockProcess_zero_index (T : ℕ → Ω → ℝ≥0) (C : ℝ) (ω : Ω) :
    kacStroockProcess T C 0 ω = 0 := by
  ext t; simp [kacStroockProcess_apply]

end ProcessDefs

/-! ### 2. Scaling transformation for inter-arrival times -/

section Scaling

variable {Ω : Type*}

private lemma arrival_div_const {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0} (_ha : 0 < a) (k : ℕ) (ω : Ω) :
    arrival (fun j ω' ↦ T j ω' / a) k ω = arrival T k ω / a := by
  simp [arrival_def, Finset.sum_div]

private lemma tendsto_arrival_div_const_iff {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0} (ha : 0 < a) (ω : Ω) :
    Tendsto (fun k ↦ arrival (fun j ω' ↦ T j ω' / a) k ω) atTop atTop ↔
      Tendsto (fun k ↦ arrival T k ω) atTop atTop := by
  simp_rw [arrival_div_const ha, div_eq_mul_inv]
  exact ⟨fun h ↦ by simpa [mul_assoc, inv_mul_cancel₀ ha.ne'] using h.atTop_mul_const ha,
    fun h ↦ h.atTop_mul_const (inv_pos.mpr ha)⟩

/-- Rescaling inter-arrival times by `a⁻¹` (`a > 0`) scales time in `renewalCountNat` by `a`. -/
lemma renewalCountNat_div_const {T : ℕ → Ω → ℝ≥0} {a : ℝ≥0} (ha : 0 < a) (t : ℝ≥0) (ω : Ω) :
    renewalCountNat (fun j ω' ↦ T j ω' / a) t ω = renewalCountNat T (a * t) ω := by
  by_cases hω : Tendsto (fun k ↦ arrival T k ω) atTop atTop
  · have hω' : Tendsto (fun k ↦ arrival (fun j ω' ↦ T j ω' / a) k ω) atTop atTop :=
      (tendsto_arrival_div_const_iff ha ω).mpr hω
    apply (renewalCountNat_eq_iff hω').2
    obtain ⟨h1, h2⟩ := (renewalCountNat_eq_iff hω).1 rfl
    rw [arrival_div_const ha, arrival_div_const ha, div_le_iff₀ ha, lt_div_iff₀ ha, mul_comm t a]
    exact ⟨h1, h2⟩
  · have hω' : ¬ Tendsto (fun k ↦ arrival (fun j ω' ↦ T j ω' / a) k ω) atTop atTop := by
      rwa [tendsto_arrival_div_const_iff ha ω]
    simp [renewalCountNat_eq_zero_of_not_tendsto _ hω,
      renewalCountNat_eq_zero_of_not_tendsto _ hω']

/-- Scaling identity relating `kacStroockEval` for `T` to `kacStroockEval` for `T / a`. -/
theorem kacStroockEval_scale {T : ℕ → Ω → ℝ≥0} {C a : ℝ} (ha : 0 < a) (n : ℕ) (ω : Ω)
    {t : ℝ} (ht : 0 ≤ t) :
    kacStroockEval T C n ω t =
      √a * kacStroockEval (fun j ω' ↦ T j ω' / Real.toNNReal a) (√a * C) n ω (t / a) := by
  let aNN : ℝ≥0 := Real.toNNReal a
  have haNN : 0 < aNN := Real.toNNReal_pos.mpr ha
  have ha_coe : (aNN : ℝ) = a := Real.coe_toNNReal a ha.le
  rw [kacStroockEval_apply, kacStroockEval_apply]
  have hcongr : (∫ u in (0 : ℝ)..(t / a),
        kacStroockIntegrand (fun j ω' ↦ T j ω' / aNN) n ω u) =
      ∫ u in (0 : ℝ)..(t / a), kacStroockIntegrand T n ω (a * u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (div_nonneg ht ha.le)] at hu
    simp only [kacStroockIntegrand_apply]
    rw [renewalCountNat_div_const haNN]
    congr 2
    ext
    rw [NNReal.coe_mul, ha_coe, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) hu.1),
      Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg ha.le hu.1))]
    ring
  rw [hcongr]
  have hcomp : (∫ u in (0 : ℝ)..(t / a), kacStroockIntegrand T n ω (a * u)) =
      a⁻¹ * ∫ v in (a * 0)..(a * (t / a)), kacStroockIntegrand T n ω v := by
    simpa [smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_left
        (fun v ↦ kacStroockIntegrand T n ω v) ha.ne' (a := 0) (b := t / a))
  rw [hcomp, mul_zero, mul_div_cancel₀ _ ha.ne']
  have hsq : √a * (√a * C) * a⁻¹ = C := by
    rw [← mul_assoc, Real.mul_self_sqrt ha.le, mul_comm a C, mul_assoc,
      mul_inv_cancel₀ ha.ne', mul_one]
  calc C * √(n : ℝ) * ∫ v in (0 : ℝ)..t, kacStroockIntegrand T n ω v
    _ = (√a * (√a * C) * a⁻¹) * √(n : ℝ) * ∫ v in (0 : ℝ)..t, kacStroockIntegrand T n ω v := by
        rw [hsq]
    _ = √a * (√a * C * √(n : ℝ) * (a⁻¹ * ∫ v in (0 : ℝ)..t, kacStroockIntegrand T n ω v)) := by
        ring

end Scaling

/-! ### 3. Random-sum decomposition, boundary remainder, time change, and pairing -/

section Decomposition

variable {Ω : Type*}

/-- Main random-sum component `W_n(t) = (C / √n) * ∑_{j < L(nt)} (-1)^j T_j`. -/
def randomSumPart (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (C / √(n : ℝ)) *
    ∑ j ∈ Finset.range (renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω),
      (-1 : ℝ) ^ j * (T j ω : ℝ)

theorem randomSumPart_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    randomSumPart T C n ω t =
      (C / √(n : ℝ)) *
        ∑ j ∈ Finset.range (renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω),
          (-1 : ℝ) ^ j * (T j ω : ℝ) := by rfl

/-- Boundary remainder `R_n(t) = (C / √n) * (-1)^{L(nt)} * (nt - S_{L(nt)})`. -/
def boundaryRemainder (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (C / √(n : ℝ)) *
    (-1 : ℝ) ^ (renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω) *
      ((n : ℝ) * t -
        (arrival T (renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω) ω : ℝ))

theorem boundaryRemainder_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    boundaryRemainder T C n ω t =
      (C / √(n : ℝ)) *
        (-1 : ℝ) ^ (renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω) *
          ((n : ℝ) * t -
            (arrival T (renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω) ω : ℝ)) := by rfl

/-- Overshoot majorant `\tilde{R}_n(t) = (|C| / √n) * T_{L(nt)}`. -/
def overshootMajorant (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (|C| / √(n : ℝ)) *
    (T (renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω) ω : ℝ)

theorem overshootMajorant_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    overshootMajorant T C n ω t =
      (|C| / √(n : ℝ)) *
        (T (renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω) ω : ℝ) := by rfl

/-- Floor-indexed overshoot majorant `\tilde{\tilde{R}}_n(t) = (|C| / √n) * T_{⌊nt⌋₊}`. -/
def floorOvershootMajorant (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (|C| / √(n : ℝ)) * (T ⌊(n : ℝ) * t⌋₊ ω : ℝ)

theorem floorOvershootMajorant_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    floorOvershootMajorant T C n ω t =
      (|C| / √(n : ℝ)) * (T ⌊(n : ℝ) * t⌋₊ ω : ℝ) := by rfl

/-- Normalized renewal time change `\Phi_n(t)` on `[0, M]` (`\label{canvi de temps}`),
using `L(nt)/n` when `L(nM) ≤ n` and `t / μ` otherwise. -/
def randomTimeChange (T : ℕ → Ω → ℝ≥0) (M : ℝ≥0) (μ : ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) : ℝ≥0 :=
  if (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ) then
    Real.toNNReal ((renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ))
  else
    Real.toNNReal ((t : ℝ) / μ)

theorem randomTimeChange_def (T : ℕ → Ω → ℝ≥0) (M : ℝ≥0) (μ : ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    randomTimeChange T M μ n ω t =
      if (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ) then
        Real.toNNReal ((renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ))
      else
        Real.toNNReal ((t : ℝ) / μ) := by rfl

/-- Floor-indexed alternating partial-sum walk `\tilde{W}_n(t)`. -/
def pairedWalk (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (C / √(n : ℝ)) * ∑ j ∈ Finset.range ⌊(n : ℝ) * t⌋₊, (-1 : ℝ) ^ j * (T j ω : ℝ)

theorem pairedWalk_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    pairedWalk T C n ω t =
      (C / √(n : ℝ)) * ∑ j ∈ Finset.range ⌊(n : ℝ) * t⌋₊, (-1 : ℝ) ^ j * (T j ω : ℝ) := by rfl

/-- Paired inter-arrival difference `U_{2j+1} - U_{2j+2}` (0-indexed: `T (2*j) - T (2*j + 1)`). -/
def evenDiff (T : ℕ → Ω → ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  (T (2 * j) ω : ℝ) - (T (2 * j + 1) ω : ℝ)

theorem evenDiff_def (T : ℕ → Ω → ℝ≥0) (j : ℕ) (ω : Ω) :
    evenDiff T j ω = (T (2 * j) ω : ℝ) - (T (2 * j + 1) ω : ℝ) := by rfl

/-- Paired random walk
`\tilde{\tilde{W}}_n(t) = (1 / √n) * ∑_{j < ⌊nt⌋₊ / 2} (U_{2j+1} - U_{2j+2})`. -/
def evenDiffWalk (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (1 / √(n : ℝ)) * ∑ j ∈ Finset.range (⌊(n : ℝ) * t⌋₊ / 2), evenDiff T j ω

theorem evenDiffWalk_def (T : ℕ → Ω → ℝ≥0) (n : ℕ) (ω : Ω) (t : ℝ) :
    evenDiffWalk T n ω t =
      (1 / √(n : ℝ)) * ∑ j ∈ Finset.range (⌊(n : ℝ) * t⌋₊ / 2), evenDiff T j ω := by rfl

/-- Odd-index boundary term in the pairing identity for `\tilde{W}_n(t)`. -/
def oddTermRemainder (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  if Odd ⌊(n : ℝ) * t⌋₊ then (C / √(n : ℝ)) * (T (⌊(n : ℝ) * t⌋₊ - 1) ω : ℝ) else 0

theorem oddTermRemainder_def (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    oddTermRemainder T C n ω t =
      if Odd ⌊(n : ℝ) * t⌋₊ then (C / √(n : ℝ)) * (T (⌊(n : ℝ) * t⌋₊ - 1) ω : ℝ) else 0 := by rfl

/-- Deterministic dyadic clock `\Psi_n(t) = ⌊nt⌋₊ / (2n)`. -/
def dyadicClock (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal ((⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (2 * (n : ℝ)))

theorem dyadicClock_def (n : ℕ) (t : ℝ≥0) :
    dyadicClock n t = Real.toNNReal ((⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / (2 * (n : ℝ))) := by rfl

private lemma integral_kacStroockIntegrand_on_arrival_interval
    {T : ℕ → Ω → ℝ≥0} {ω : Ω} (hω : Tendsto (fun k ↦ arrival T k ω) atTop atTop)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {b : ℝ}
    (hb1 : (arrival T k ω : ℝ) / (n : ℝ) ≤ b) (hb2 : b < (arrival T (k + 1) ω : ℝ) / (n : ℝ)) :
    (∫ u in ((arrival T k ω : ℝ) / (n : ℝ))..b, kacStroockIntegrand T n ω u) =
      (-1 : ℝ) ^ k * (b - (arrival T k ω : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcongr : (∫ u in ((arrival T k ω : ℝ) / (n : ℝ))..b, kacStroockIntegrand T n ω u) =
      ∫ u in ((arrival T k ω : ℝ) / (n : ℝ))..b, ((-1 : ℝ) ^ k) := by
    refine intervalIntegral.integral_congr_ae (ae_iff.mpr ?_)
    have hsub : {u : ℝ | ¬ (u ∈ uIoc ((arrival T k ω : ℝ) / (n : ℝ)) b →
        kacStroockIntegrand T n ω u = (-1 : ℝ) ^ k)} ⊆ {b} := by
      intro u hu
      simp only [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le hb1, Set.mem_Ioc] at hu
      by_contra hub
      have hu_lt : u < b := lt_of_le_of_ne hu.1.2 hub
      have hu_nn : 0 ≤ u := le_trans (div_nonneg (arrival T k ω).coe_nonneg hn_pos.le) hu.1.1.le
      have hcount : renewalCountNat T (Real.toNNReal ((n : ℝ) * u)) ω = k := by
        apply (renewalCountNat_eq_iff hω).2
        rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
          Real.coe_toNNReal _ (mul_nonneg hn_pos.le hu_nn), mul_comm (n : ℝ) u]
        exact ⟨(div_le_iff₀ hn_pos).mp hu.1.1.le, (lt_div_iff₀ hn_pos).mp (hu_lt.trans hb2)⟩
      exact hu.2 (by simp [kacStroockIntegrand_apply, hcount])
    exact measure_mono_null hsub Real.volume_singleton
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma integral_kacStroockIntegrand_arrival
    {T : ℕ → Ω → ℝ≥0} {ω : Ω} (hω : Tendsto (fun k ↦ arrival T k ω) atTop atTop)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, (∫ u in (0 : ℝ)..((arrival T k ω : ℝ) / (n : ℝ)), kacStroockIntegrand T n ω u) =
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * ((T j ω : ℝ) / (n : ℝ))
  | 0 => by simp
  | k + 1 => by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_kacStroockIntegrand T n ω 0 ((arrival T k ω : ℝ) / (n : ℝ)))
        (intervalIntegrable_kacStroockIntegrand T n ω
          ((arrival T k ω : ℝ) / (n : ℝ)) ((arrival T (k + 1) ω : ℝ) / (n : ℝ)))
      rw [← hadj, integral_kacStroockIntegrand_arrival hω hn k, Finset.sum_range_succ]
      congr 1
      have hle : (arrival T k ω : ℝ) / (n : ℝ) ≤ (arrival T (k + 1) ω : ℝ) / (n : ℝ) := by
        gcongr; exact NNReal.coe_le_coe.mpr (monotone_arrival T ω k.le_succ)
      have hcongr : (∫ u in ((arrival T k ω : ℝ) / (n : ℝ))..
            ((arrival T (k + 1) ω : ℝ) / (n : ℝ)), kacStroockIntegrand T n ω u) =
          ∫ _ in ((arrival T k ω : ℝ) / (n : ℝ))..((arrival T (k + 1) ω : ℝ) / (n : ℝ)),
            ((-1 : ℝ) ^ k) := by
        refine intervalIntegral.integral_congr_ae (ae_iff.mpr ?_)
        have hsub : {u : ℝ | ¬ (u ∈ uIoc ((arrival T k ω : ℝ) / (n : ℝ))
            ((arrival T (k + 1) ω : ℝ) / (n : ℝ)) →
            kacStroockIntegrand T n ω u = (-1 : ℝ) ^ k)} ⊆
            {(arrival T (k + 1) ω : ℝ) / (n : ℝ)} := by
          intro u hu
          simp only [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le hle, Set.mem_Ioc] at hu
          by_contra hub
          have hu_lt : u < (arrival T (k + 1) ω : ℝ) / (n : ℝ) := lt_of_le_of_ne hu.1.2 hub
          have hu_nn : 0 ≤ u := le_trans (div_nonneg (arrival T k ω).coe_nonneg hn_pos.le) hu.1.1.le
          have hcount : renewalCountNat T (Real.toNNReal ((n : ℝ) * u)) ω = k := by
            apply (renewalCountNat_eq_iff hω).2
            rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
              Real.coe_toNNReal _ (mul_nonneg hn_pos.le hu_nn), mul_comm (n : ℝ) u]
            exact ⟨(div_le_iff₀ hn_pos).mp hu.1.1.le, (lt_div_iff₀ hn_pos).mp hu_lt⟩
          exact hu.2 (by simp [kacStroockIntegrand_apply, hcount])
        exact measure_mono_null hsub Real.volume_singleton
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul,
        mul_comm, arrival_succ, NNReal.coe_add, add_div, add_sub_cancel_left]

/-- **Exact random-sum decomposition (`\label{xn random sum}`)**: on every nonexplosive path,
`X_n(t) = W_n(t) + R_n(t)` for all `1 ≤ n` and `t ≥ 0`. -/
theorem kacStroockEval_eq_randomSumPart_add_boundaryRemainder
    {T : ℕ → Ω → ℝ≥0} {ω : Ω} (hω : Tendsto (fun k ↦ arrival T k ω) atTop atTop)
    (C : ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    kacStroockEval T C n ω t =
      randomSumPart T C n ω t + boundaryRemainder T C n ω t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set k : ℕ := renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω
  have hbounds := (renewalCountNat_eq_iff hω).1 (rfl : renewalCountNat T _ ω = k)
  have hk1 : (arrival T k ω : ℝ) / (n : ℝ) ≤ t := by
    rw [div_le_iff₀ hn_pos, mul_comm t (n : ℝ)]
    simpa [Real.coe_toNNReal _ (mul_nonneg hn_pos.le ht)] using NNReal.coe_le_coe.mpr hbounds.1
  have hk2 : t < (arrival T (k + 1) ω : ℝ) / (n : ℝ) := by
    rw [lt_div_iff₀ hn_pos, mul_comm t (n : ℝ)]
    simpa [Real.coe_toNNReal _ (mul_nonneg hn_pos.le ht)] using NNReal.coe_lt_coe.mpr hbounds.2
  rw [kacStroockEval_apply,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kacStroockIntegrand T n ω 0 ((arrival T k ω : ℝ) / (n : ℝ)))
      (intervalIntegrable_kacStroockIntegrand T n ω ((arrival T k ω : ℝ) / (n : ℝ)) t),
    integral_kacStroockIntegrand_arrival hω hn k,
    integral_kacStroockIntegrand_on_arrival_interval hω hn k hk1 hk2,
    randomSumPart_def, boundaryRemainder_def]
  change C * √(n : ℝ) *
      ((∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * ((T j ω : ℝ) / (n : ℝ))) +
        (-1 : ℝ) ^ k * (t - (arrival T k ω : ℝ) / (n : ℝ))) =
    (C / √(n : ℝ)) * (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (T j ω : ℝ)) +
      (C / √(n : ℝ)) * (-1 : ℝ) ^ k * ((n : ℝ) * t - (arrival T k ω : ℝ))
  have hsum_eq : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * ((T j ω : ℝ) / (n : ℝ))) =
      (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (T j ω : ℝ)) / (n : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq, mul_add]
  have hsq_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  congr 1
  · calc C * √(n : ℝ) * ((∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (T j ω : ℝ)) / (n : ℝ))
      _ = (C * √(n : ℝ) / (√(n : ℝ) * √(n : ℝ))) *
            (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (T j ω : ℝ)) := by rw [hsq_sq]; ring
      _ = (C / √(n : ℝ)) * (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (T j ω : ℝ)) := by
            rw [mul_div_mul_right _ _ hsq_pos.ne']
  · calc C * √(n : ℝ) * ((-1 : ℝ) ^ k * (t - (arrival T k ω : ℝ) / (n : ℝ)))
      _ = (C * √(n : ℝ) / (√(n : ℝ) * √(n : ℝ))) *
            (-1 : ℝ) ^ k * ((n : ℝ) * t - (arrival T k ω : ℝ)) := by
            rw [hsq_sq]; field_simp [hn_pos.ne']
      _ = (C / √(n : ℝ)) * (-1 : ℝ) ^ k * ((n : ℝ) * t - (arrival T k ω : ℝ)) := by
            rw [mul_div_mul_right _ _ hsq_pos.ne']

/-- On nonexplosive paths, `|R_n(t)| ≤ \tilde{R}_n(t)` for all `1 ≤ n` and `t ≥ 0`. -/
theorem abs_boundaryRemainder_le_overshootMajorant
    {T : ℕ → Ω → ℝ≥0} {ω : Ω} (hω : Tendsto (fun k ↦ arrival T k ω) atTop atTop)
    (C : ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    |boundaryRemainder T C n ω t| ≤ overshootMajorant T C n ω t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set k : ℕ := renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω
  have hbounds := (renewalCountNat_eq_iff hω).1 (rfl : renewalCountNat T _ ω = k)
  have hlow : (arrival T k ω : ℝ) ≤ (n : ℝ) * t := by
    simpa [Real.coe_toNNReal _ (mul_nonneg hn_pos.le ht)] using NNReal.coe_le_coe.mpr hbounds.1
  have hhigh : (n : ℝ) * t < (arrival T (k + 1) ω : ℝ) := by
    simpa [Real.coe_toNNReal _ (mul_nonneg hn_pos.le ht)] using NNReal.coe_lt_coe.mpr hbounds.2
  rw [boundaryRemainder_def, overshootMajorant_def]
  change |(C / √(n : ℝ)) * (-1 : ℝ) ^ k * ((n : ℝ) * t - (arrival T k ω : ℝ))| ≤
    (|C| / √(n : ℝ)) * (T k ω : ℝ)
  rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_neg_one_pow, mul_one,
    abs_of_nonneg (sub_nonneg.mpr hlow)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have harr_succ : (arrival T (k + 1) ω : ℝ) = (arrival T k ω : ℝ) + (T k ω : ℝ) := by
    simp [arrival_succ]
  linarith

/-- On the event `L(nM) ≤ n`, for all `t ∈ [0, M]`, `L(nt) ≤ n` and
`\tilde{R}_n(t) = \tilde{\tilde{R}}_n(\Phi_n(t))`. -/
theorem overshootMajorant_eq_floorOvershootMajorant_comp_randomTimeChange
    {T : ℕ → Ω → ℝ≥0} (C : ℝ) {M : ℝ≥0} (μ : ℝ) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hgood : (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ))
    {t : ℝ≥0} (ht : t ≤ M) :
    overshootMajorant T C n ω t =
      floorOvershootMajorant T C n ω (randomTimeChange T M μ n ω t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcount_le : renewalCountNat T ((n : ℝ≥0) * t) ω ≤ n := by
    have h1 : renewalCountNat T ((n : ℝ≥0) * t) ω ≤ renewalCountNat T ((n : ℝ≥0) * M) ω :=
      monotone_renewalCountNat T ω (mul_le_mul_of_nonneg_left ht (zero_le : (0 : ℝ≥0) ≤ _))
    exact h1.trans (Nat.cast_le.mp hgood)
  have hphi : (randomTimeChange T M μ n ω t : ℝ) =
      (renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ) := by
    simp only [randomTimeChange_def, hgood, ↓reduceIte]
    exact Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
  have hnn : Real.toNNReal ((n : ℝ) * (t : ℝ)) = (n : ℝ≥0) * t := by
    ext; simp [Real.coe_toNNReal _ (mul_nonneg hn_pos.le t.coe_nonneg)]
  rw [overshootMajorant_def, floorOvershootMajorant_def, hphi, hnn,
    mul_div_cancel₀ _ hn_pos.ne', Nat.floor_natCast]

/-- On the event `L(nM) ≤ n`, for all `t ∈ [0, M]`,
`W_n(t) = \tilde{W}_n(\Phi_n(t))`. -/
theorem randomSumPart_eq_pairedWalk_comp_randomTimeChange
    {T : ℕ → Ω → ℝ≥0} (C : ℝ) {M : ℝ≥0} (μ : ℝ) {n : ℕ} (hn : 1 ≤ n) {ω : Ω}
    (hgood : (renewalCountNat T ((n : ℝ≥0) * M) ω : ℝ) ≤ (n : ℝ))
    {t : ℝ≥0} (_ht : t ≤ M) :
    randomSumPart T C n ω t =
      pairedWalk T C n ω (randomTimeChange T M μ n ω t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hphi : (randomTimeChange T M μ n ω t : ℝ) =
      (renewalCountNat T ((n : ℝ≥0) * t) ω : ℝ) / (n : ℝ) := by
    simp only [randomTimeChange_def, hgood, ↓reduceIte]
    exact Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
  have hnn : Real.toNNReal ((n : ℝ) * (t : ℝ)) = (n : ℝ≥0) * t := by
    ext; simp [Real.coe_toNNReal _ (mul_nonneg hn_pos.le t.coe_nonneg)]
  rw [randomSumPart_def, pairedWalk_def, hphi, hnn,
    mul_div_cancel₀ _ hn_pos.ne', Nat.floor_natCast]

private lemma alternating_sum_pairing (f : ℕ → ℝ) :
    ∀ K : ℕ, ∑ j ∈ Finset.range K, (-1 : ℝ) ^ j * f j =
      (∑ i ∈ Finset.range (K / 2), (f (2 * i) - f (2 * i + 1))) +
        if Odd K then f (K - 1) else 0
  | 0 => by simp
  | 1 => by simp
  | K + 2 => by
      have hdiv : (K + 2) / 2 = K / 2 + 1 := by omega
      have hodd : Odd (K + 2) ↔ Odd K := ⟨fun ⟨m, hm⟩ ↦ ⟨m - 1, by omega⟩,
        fun ⟨m, hm⟩ ↦ ⟨m + 1, by omega⟩⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ, alternating_sum_pairing f K, hdiv,
        Finset.sum_range_succ]
      by_cases hK : Odd K
      · obtain ⟨m, rfl⟩ := hK
        have hodd1 : Odd (2 * m + 1) := ⟨m, rfl⟩
        have hodd2 : Odd (2 * m + 1 + 2) := hodd.mpr hodd1
        simp only [hodd1, hodd2, ↓reduceIte]
        have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
          rw [pow_add, pow_mul]; norm_num
        have hpow2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
        have hd : (2 * m + 1) / 2 = m := by omega
        have hs1 : 2 * m + 1 - 1 = 2 * m := by omega
        have hs2 : 2 * m + 1 + 2 - 1 = 2 * m + 2 := by omega
        rw [hpow1, hpow2, hd, hs1, hs2]
        ring
      · have hodd2 : ¬ Odd (K + 2) := mt hodd.mp hK
        simp only [hK, hodd2, ↓reduceIte, add_zero]
        obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hK
        have hpow1 : (-1 : ℝ) ^ (m + m) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        have hpow2 : (-1 : ℝ) ^ (m + m + 1) = -1 := by
          rw [pow_add, hpow1]; norm_num
        have hm2 : m + m = 2 * m := by omega
        have hd : (m + m) / 2 = m := by omega
        rw [hpow1, hpow2, hd, hm2]
        ring

/-- **Pairing identity (`main.tex` line 208)**:
`\tilde{W}_n(t) = C * \tilde{\tilde{W}}_n(t) + E_n(t)`. -/
theorem pairedWalk_eq_mul_evenDiffWalk_add_oddTermRemainder
    (T : ℕ → Ω → ℝ≥0) (C : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    pairedWalk T C n ω t =
      C * evenDiffWalk T n ω t + oddTermRemainder T C n ω t := by
  rw [pairedWalk_def, evenDiffWalk_def, oddTermRemainder_def,
    alternating_sum_pairing (fun j ↦ (T j ω : ℝ)) ⌊(n : ℝ) * t⌋₊]
  simp only [evenDiff_def]
  split_ifs <;> ring

end Decomposition

/-! ### 4. Borel measurability of `kacStroockProcess` -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_kacStroockEval_of_measurable
    {T : ℕ → Ω → ℝ≥0} (hT : ∀ k, Measurable (T k)) (C : ℝ) (n : ℕ) (t : ℝ) :
    Measurable (fun ω ↦ kacStroockEval T C n ω t) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [kacStroockEval_zero_index]
    exact measurable_const
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  rcases lt_or_ge t 0 with ht | ht
  · have hconst : (fun ω ↦ kacStroockEval T C n ω t) =
        fun ω ↦ C * √(n : ℝ) * ((-1 : ℝ) ^ renewalCountNat T 0 ω * t) := by
      ext ω
      rw [kacStroockEval_apply]
      refine congrArg (fun x : ℝ ↦ C * √(n : ℝ) * x) ?_
      have hcongr : (∫ u in (0 : ℝ)..t, kacStroockIntegrand T n ω u) =
          ∫ _ in (0 : ℝ)..t, (-1 : ℝ) ^ renewalCountNat T 0 ω := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_ge ht.le] at hu
        have hnn : Real.toNNReal ((n : ℝ) * u) = 0 :=
          Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu.2)
        rw [kacStroockIntegrand_apply, hnn]
      rw [hcongr]
      simp [smul_eq_mul, mul_comm]
    rw [hconst]
    exact measurable_const.mul
      ((measurable_from_nat.comp (measurable_renewalCountNat hT 0)).mul measurable_const)
  · let E : Set Ω := {ω | Tendsto (fun k ↦ arrival T k ω) atTop atTop}
    have hE : MeasurableSet E := measurableSet_tendsto atTop (measurable_arrival hT)
    have hsum_meas : Measurable (fun ω ↦
        randomSumPart T C n ω t + boundaryRemainder T C n ω t) := by
      let term (k : ℕ) (ω : Ω) : ℝ :=
        if renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω = k then
          (C / √(n : ℝ)) * (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (T j ω : ℝ)) +
            (C / √(n : ℝ)) * (-1 : ℝ) ^ k * ((n : ℝ) * t - (arrival T k ω : ℝ))
        else 0
      have hterm (k : ℕ) : Measurable (term k) := by
        refine Measurable.ite
          (measurable_renewalCountNat hT _ (measurableSet_singleton k)) ?_
          (measurable_const (a := (0 : ℝ)))
        have hs1 : Measurable (fun ω ↦ ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * (T j ω : ℝ)) :=
          Finset.measurable_sum _ fun j _ ↦
            measurable_const.mul (measurable_coe_nnreal_real.comp (hT j))
        have hs2 : Measurable (fun ω ↦ (arrival T k ω : ℝ)) :=
          measurable_coe_nnreal_real.comp (measurable_arrival hT k)
        exact (measurable_const.mul hs1).add
          ((measurable_const (a := (C / √(n : ℝ)) * (-1 : ℝ) ^ k)).mul
            (measurable_const.sub hs2))
      have heq : (fun ω ↦ randomSumPart T C n ω t + boundaryRemainder T C n ω t) =
          fun ω ↦ ∑' k : ℕ, term k ω := by
        ext ω
        rw [tsum_eq_single (renewalCountNat T (Real.toNNReal ((n : ℝ) * t)) ω)]
        · simp [term, randomSumPart_def, boundaryRemainder_def]
        · intro k hk
          simp [term, hk.symm]
      rw [heq]
      exact Measurable.tsum hterm
    have hite : (fun ω ↦ kacStroockEval T C n ω t) =
        fun ω ↦ if ω ∈ E then randomSumPart T C n ω t + boundaryRemainder T C n ω t
          else C * √(n : ℝ) * t := by
      ext ω
      by_cases hω : ω ∈ E
      · simp only [hω, ↓reduceIte]
        exact kacStroockEval_eq_randomSumPart_add_boundaryRemainder hω C hn ht
      · simp only [hω, ↓reduceIte, kacStroockEval_apply]
        have hint1 : (∫ u in (0 : ℝ)..t, kacStroockIntegrand T n ω u) = t := by
          have hcongr : (∫ u in (0 : ℝ)..t, kacStroockIntegrand T n ω u) =
              ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
            intervalIntegral.integral_congr fun u _ ↦ by
              simp [kacStroockIntegrand_apply, renewalCountNat_eq_zero_of_not_tendsto _ hω]
          rw [hcongr]
          simp
        rw [hint1]
    rw [hite]
    exact Measurable.ite hE hsum_meas measurable_const

/-- If each inter-arrival time `T k` is measurable, then `kacStroockProcess T C n` is Borel
measurable into `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem measurable_kacStroockProcess {T : ℕ → Ω → ℝ≥0} (hT : ∀ k, Measurable (T k))
    (C : ℝ) (n : ℕ) :
    Measurable (kacStroockProcess T C n) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  exact measurable_kacStroockEval_of_measurable hT C n t

/-- If each inter-arrival time `T k` is `P`-a.e. measurable, then `kacStroockProcess T C n` is
`P`-a.e. measurable into `C(unitInterval, ℝ)`. -/
@[fun_prop]
theorem aemeasurable_kacStroockProcess {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
    (hT : ∀ k, AEMeasurable (T k) P) (C : ℝ) (n : ℕ) :
    AEMeasurable (kacStroockProcess T C n) P := by
  set T' : ℕ → Ω → ℝ≥0 := fun k ↦ (hT k).mk (T k)
  have hT' : ∀ k, Measurable (T' k) := fun k ↦ (hT k).measurable_mk
  refine (measurable_kacStroockProcess hT' C n).aemeasurable.congr ?_
  filter_upwards [arrival_congr_ae (fun k ↦ (hT k).ae_eq_mk.symm)] with ω harr
  ext t
  rw [kacStroockProcess_apply, kacStroockProcess_apply,
    kacStroockEval_apply, kacStroockEval_apply]
  refine congrArg (fun x : ℝ ↦ C * √(n : ℝ) * x) ?_
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [kacStroockIntegrand_apply, kacStroockIntegrand_apply]
  congr 1
  have harr' : ∀ n, arrival T' n ω = arrival T n ω := harr
  have htend : Tendsto (fun n ↦ arrival T' n ω) atTop atTop ↔
      Tendsto (fun n ↦ arrival T n ω) atTop atTop := by
    simp_rw [harr']
  rw [renewalCountNat_def, renewalCountNat_def, renewalCount_def, renewalCount_def, htend]
  simp only [harr']

end Measurability

end Papers.arxiv_2511_17281
