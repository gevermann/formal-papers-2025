module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, Angel Piotrowski, Ian
   Anderson, "Valuation Measure of the Stock Market using Stochastic Volatility and Stock
   Earnings", arXiv:2508.06010 (v1), https://arxiv.org/abs/2508.06010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.FunctionalDependence
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict Stationarity and Contractive Autoregressive Recursions

Strict stationarity of discrete-time stochastic processes, canonical two-sided i.i.d. path
measures, $L^1$ stationary solutions of first-order autoregressions (`lemma:AR`,
`simulator.tex:815-829`), and almost-sure convergence of contractive deterministic-slope linear
recursions under logarithmic moment bounds (`simulator.tex:692-715`, following Brandt 1986 and
Bougerol–Picard 1992).

## Main declarations

* `Papers.arxiv_2508_06010.IsStrictlyStationary`: strict stationarity of a two-sided
  process $X : \mathbb{Z} \to \Omega \to \alpha$ (shift-invariance of all finite-dimensional
  distributions).
* `Papers.arxiv_2508_06010.IsShiftEquivariant`,
  `Papers.arxiv_2508_06010.isStrictlyStationary_of_measurePreserving`: any measurable
  process equivariant under a measure-preserving transformation is strictly stationary.
* `Papers.arxiv_2508_06010.measurePreserving_path_of_iIndepFun`: the path evaluation map
  $\omega \mapsto (t \mapsto Z_t(\omega))$ pushes an i.i.d. sequence onto the canonical product
  measure `Measure.infinitePi (fun _ : ℤ ↦ μ.map (Z 0))`.
* `Papers.arxiv_2508_06010.ar1CausalSeries`: the causal infinite series
  $Y(t) = \sum_{k=0}^{\infty} c^k \delta(t - k)$.
* `Papers.arxiv_2508_06010.lemma_AR`: for $|c| < 1$ and i.i.d. innovations $\delta(t)$ with
  finite first moment, `ar1CausalSeries c δ` is strictly stationary, integrable with
  $\mathbb{E}|Y(t)| \le \mathbb{E}|\delta(0)| / (1 - |c|)$, satisfies
  $Y(t) = c Y(t - 1) + \delta(t)$ a.s., and is a.s. unique among strictly stationary solutions.
* `Papers.arxiv_2508_06010.exists_stationary_ar1_of_integrable_logPos`: for $|\rho| < 1$ and
  strictly stationary $F(t)$ with $\mathbb{E}[\max(\ln |F(0)|, 0)] < \infty$, the causal series
  $H(t) = \sum_{m=0}^{\infty} \rho^m F(t - m)$ converges a.s., is strictly stationary, solves
  $H(t) = \rho H(t - 1) + F(t)$ a.s., and is a.s. unique among strictly stationary solutions.

## Source correspondence

* Section 6.5 (`simulator.tex:692-715`): `exists_stationary_ar1_of_integrable_logPos`
* Section 6.5 (`lemma:AR`, `simulator.tex:815-829`): `ar1CausalSeries`, `lemma_AR`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_06010

/-! ### Strict stationarity and shift-equivariant processes -/

/-- A two-sided stochastic process $X : \mathbb{Z} \to \Omega \to \alpha$ is strictly stationary
under $\mu$ if every finite-dimensional marginal distribution is invariant under integer time
shifts. -/
def IsStrictlyStationary {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  ∀ (t : ℤ) (n : ℕ) (h : Fin n → ℤ),
    μ.map (fun ω (i : Fin n) ↦ X (t + h i) ω) = μ.map (fun ω (i : Fin n) ↦ X (h i) ω)

/-- Definitional unfolding of `IsStrictlyStationary`. -/
lemma isStrictlyStationary_def {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ℤ → Ω → α) (μ : Measure Ω) :
    IsStrictlyStationary X μ =
      (∀ (t : ℤ) (n : ℕ) (h : Fin n → ℤ),
        μ.map (fun ω (i : Fin n) ↦ X (t + h i) ω) = μ.map (fun ω (i : Fin n) ↦ X (h i) ω)) :=
  rfl

/-- Characterization of `IsStrictlyStationary`. -/
@[simp, grind =]
lemma isStrictlyStationary_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ℤ → Ω → α} {μ : Measure Ω} :
    IsStrictlyStationary X μ ↔
      ∀ (t : ℤ) (n : ℕ) (h : Fin n → ℤ),
        μ.map (fun ω (i : Fin n) ↦ X (t + h i) ω) = μ.map (fun ω (i : Fin n) ↦ X (h i) ω) :=
  Iff.rfl

/-- One-dimensional marginal distributions of a strictly stationary process are identical. -/
lemma IsStrictlyStationary.identDistrib {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {X : ℤ → Ω → α} {μ : Measure Ω} (hX : IsStrictlyStationary X μ)
    (hmeas : ∀ t, Measurable (X t)) (s t : ℤ) :
    IdentDistrib (X s) (X t) μ μ where
  aemeasurable_fst := (hmeas s).aemeasurable
  aemeasurable_snd := (hmeas t).aemeasurable
  map_eq := by
    have hs := congrArg (Measure.map (fun v : Fin 1 → α ↦ v 0)) (hX s 1 (fun _ ↦ 0))
    have ht := congrArg (Measure.map (fun v : Fin 1 → α ↦ v 0)) (hX t 1 (fun _ ↦ 0))
    rw [Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ ↦ hmeas _),
      Measure.map_map (measurable_pi_apply 0) (Measurable.of_eval fun _ ↦ hmeas _)] at hs ht
    simp only [add_zero] at hs ht
    exact hs.trans ht.symm

/-- Pulling back a measurable strictly stationary process along a measure-preserving map
yields a strictly stationary process. -/
lemma IsStrictlyStationary.comp_measurePreserving {Ω Ω' α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    {Y : ℤ → Ω' → α} {ν : Measure Ω'} (hY : IsStrictlyStationary Y ν)
    (hmeas : ∀ t, Measurable (Y t)) {Φ : Ω → Ω'} {μ : Measure Ω}
    (hΦ : MeasurePreserving Φ μ ν) :
    IsStrictlyStationary (fun t ω ↦ Y t (Φ ω)) μ := by
  intro t n h
  have hm1 : Measurable (fun ω' (i : Fin n) ↦ Y (t + h i) ω') :=
    Measurable.of_eval fun i ↦ hmeas (t + h i)
  have hm2 : Measurable (fun ω' (i : Fin n) ↦ Y (h i) ω') :=
    Measurable.of_eval fun i ↦ hmeas (h i)
  change μ.map ((fun ω' (i : Fin n) ↦ Y (t + h i) ω') ∘ Φ) =
    μ.map ((fun ω' (i : Fin n) ↦ Y (h i) ω') ∘ Φ)
  rw [← Measure.map_map hm1 hΦ.measurable, ← Measure.map_map hm2 hΦ.measurable, hΦ.map_eq]
  exact hY t n h

/-- A two-sided process $X : \mathbb{Z} \to \Omega \to \alpha$ is equivariant under
$T : \Omega \to \Omega$ if $X(t + 1)(\omega) = X(t)(T(\omega))$ for all $t, \omega$. -/
def IsShiftEquivariant {Ω α : Type*} (T : Ω → Ω) (X : ℤ → Ω → α) : Prop :=
  ∀ (t : ℤ) (ω : Ω), X (t + 1) ω = X t (T ω)

/-- Iterating shift equivariance forward by $n \in \mathbb{N}$ steps. -/
lemma IsShiftEquivariant.iterate {Ω α : Type*} {T : Ω → Ω} {X : ℤ → Ω → α}
    (hX : IsShiftEquivariant T X) (n : ℕ) (t : ℤ) (ω : Ω) :
    X (t + (n : ℤ)) ω = X t (T^[n] ω) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have h1 : t + ((n + 1 : ℕ) : ℤ) = (t + 1) + (n : ℤ) := by push_cast; ring
    rw [h1, ih (t + 1), hX t, Function.iterate_succ_apply']

/-- Componentwise post-composition preserves shift equivariance. -/
lemma IsShiftEquivariant.comp {Ω α β : Type*} {T : Ω → Ω} {X : ℤ → Ω → α}
    (hX : IsShiftEquivariant T X) (f : α → β) :
    IsShiftEquivariant T (fun t ω ↦ f (X t ω)) :=
  fun t ω ↦ congrArg f (hX t ω)

/-- Pairing two shift-equivariant processes preserves shift equivariance. -/
lemma IsShiftEquivariant.prod {Ω α β : Type*} {T : Ω → Ω} {X : ℤ → Ω → α} {Y : ℤ → Ω → β}
    (hX : IsShiftEquivariant T X) (hY : IsShiftEquivariant T Y) :
    IsShiftEquivariant T (fun t ω ↦ (X t ω, Y t ω)) :=
  fun t ω ↦ Prod.ext (hX t ω) (hY t ω)

/-- Time-lagging preserves shift equivariance. -/
lemma IsShiftEquivariant.lag {Ω α : Type*} {T : Ω → Ω} {X : ℤ → Ω → α}
    (hX : IsShiftEquivariant T X) (k : ℤ) :
    IsShiftEquivariant T (fun t ω ↦ X (t - k) ω) := by
  intro t ω
  dsimp only
  have h1 : t + 1 - k = (t - k) + 1 := by ring
  rw [h1, hX (t - k) ω]

/-- Every measurable shift-equivariant process under a measure-preserving map is strictly
stationary. -/
theorem isStrictlyStationary_of_measurePreserving {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {T : Ω → Ω} {μ : Measure Ω}
    (hT : MeasurePreserving T μ μ) {X : ℤ → Ω → α}
    (hmeas : ∀ t, Measurable (X t)) (hX : IsShiftEquivariant T X) :
    IsStrictlyStationary X μ := by
  intro t n h
  by_cases ht : 0 ≤ t
  · set m : ℕ := t.toNat
    have hm : (m : ℤ) = t := Int.toNat_of_nonneg ht
    have hfun : (fun ω (i : Fin n) ↦ X (t + h i) ω) =
        (fun ω (i : Fin n) ↦ X (h i) ω) ∘ T^[m] := by
      ext ω i
      simp only [Function.comp_apply]
      rw [← hm, add_comm ((m : ℤ)) (h i), hX.iterate m (h i) ω]
    have hTm : MeasurePreserving (T^[m]) μ μ := hT.iterate m
    have hm2 : Measurable (fun ω (i : Fin n) ↦ X (h i) ω) :=
      Measurable.of_eval fun i ↦ hmeas (h i)
    rw [hfun, ← Measure.map_map hm2 hTm.measurable, hTm.map_eq]
  · push Not at ht
    set m : ℕ := (-t).toNat
    have hm : (m : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    have hfun : (fun ω (i : Fin n) ↦ X (h i) ω) =
        (fun ω (i : Fin n) ↦ X (t + h i) ω) ∘ T^[m] := by
      ext ω i
      simp only [Function.comp_apply]
      have hidx : h i = (t + h i) + (m : ℤ) := by omega
      conv_lhs => rw [hidx]
      rw [hX.iterate m (t + h i) ω]
    have hTm : MeasurePreserving (T^[m]) μ μ := hT.iterate m
    have hm1 : Measurable (fun ω (i : Fin n) ↦ X (t + h i) ω) :=
      Measurable.of_eval fun i ↦ hmeas (t + h i)
    rw [hfun, ← Measure.map_map hm1 hTm.measurable, hTm.map_eq]

/-! ### Canonical two-sided i.i.d. path measure -/

/-- The path evaluation map $\omega \mapsto (t \mapsto Z_t(\omega))$ pushes an i.i.d.
two-sided sequence onto `Measure.infinitePi (fun _ : ℤ ↦ μ.map (Z 0))`. -/
theorem measurePreserving_path_of_iIndepFun {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω}
    {Z : ℤ → Ω → E} (hmeas : ∀ t, Measurable (Z t))
    (hindep : iIndepFun Z μ) (hident : ∀ t, IdentDistrib (Z t) (Z 0) μ μ) :
    MeasurePreserving (fun ω (t : ℤ) ↦ Z t ω) μ
      (Measure.infinitePi fun _ : ℤ ↦ μ.map (Z 0)) := by
  have hΦ : Measurable (fun ω (t : ℤ) ↦ Z t ω) := Measurable.of_eval hmeas
  have hfun : (fun t : ℤ ↦ μ.map (Z t)) = fun _ : ℤ ↦ μ.map (Z 0) :=
    funext fun t ↦ (hident t).map_eq
  refine ⟨hΦ, ?_⟩
  rw [hindep.map_fun_eq_infinitePi_map₀ hΦ.aemeasurable]
  simp only [hfun]

/-! ### Causal AR(1) series and Lemma 2 (`lemma:AR`) -/

/-- Causal infinite series $Y(t)(\omega) = \sum_{k=0}^{\infty} c^k \delta(t - k)(\omega)$. -/
noncomputable def ar1CausalSeries {Ω : Type*} (c : ℝ) (δ : ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, c ^ k * δ (t - (k : ℤ)) ω

/-- Definitional unfolding of `ar1CausalSeries`. -/
lemma ar1CausalSeries_def {Ω : Type*} (c : ℝ) (δ : ℤ → Ω → ℝ) :
    ar1CausalSeries c δ = fun t ω ↦ ∑' k : ℕ, c ^ k * δ (t - (k : ℤ)) ω := rfl

/-- Evaluation of `ar1CausalSeries`. -/
@[simp, grind =]
lemma ar1CausalSeries_apply {Ω : Type*} (c : ℝ) (δ : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    ar1CausalSeries c δ t ω = ∑' k : ℕ, c ^ k * δ (t - (k : ℤ)) ω := rfl

/-- Measurability of `ar1CausalSeries` when each $\delta(s)$ is measurable. -/
lemma measurable_ar1CausalSeries {Ω : Type*} [MeasurableSpace Ω] (c : ℝ)
    {δ : ℤ → Ω → ℝ} (hmeas : ∀ s, Measurable (δ s)) (t : ℤ) :
    Measurable (ar1CausalSeries c δ t) := by
  unfold ar1CausalSeries
  exact Measurable.tsum fun k ↦ measurable_const.mul (hmeas (t - (k : ℤ)))

/-- Shift equivariance of `ar1CausalSeries` whenever $\delta$ is shift equivariant. -/
lemma isShiftEquivariant_ar1CausalSeries {Ω : Type*} {T : Ω → Ω} (c : ℝ)
    {δ : ℤ → Ω → ℝ} (hδ : IsShiftEquivariant T δ) :
    IsShiftEquivariant T (ar1CausalSeries c δ) := by
  intro t ω
  simp only [ar1CausalSeries_apply]
  refine tsum_congr fun k ↦ ?_
  have h1 : t + 1 - (k : ℤ) = (t - (k : ℤ)) + 1 := by ring
  rw [h1, hδ (t - (k : ℤ)) ω]

/-- Pointwise autoregressive unfolding $Y(t) = c Y(t - 1) + \delta(t)$ whenever the shifted
series is summable. -/
lemma ar1CausalSeries_eq_rec_of_summable {Ω : Type*} (c : ℝ) (δ : ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) (hsum : Summable (fun k : ℕ ↦ c ^ k * δ (t - 1 - (k : ℤ)) ω)) :
    ar1CausalSeries c δ t ω = c * ar1CausalSeries c δ (t - 1) ω + δ t ω := by
  simp only [ar1CausalSeries_apply]
  have hsum' : Summable (fun k : ℕ ↦ c ^ k * δ (t - (k : ℤ)) ω) := by
    rw [← summable_nat_add_iff 1]
    have hmul : Summable (fun k : ℕ ↦ c * (c ^ k * δ (t - 1 - (k : ℤ)) ω)) :=
      hsum.mul_left c
    refine hmul.congr fun k ↦ ?_
    have hidx : t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) := by push_cast; ring
    rw [hidx, pow_succ', mul_assoc]
  rw [hsum'.tsum_eq_zero_add]
  simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero]
  rw [add_comm]
  congr 1
  rw [← hsum.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hidx : t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) := by push_cast; ring
  rw [hidx, pow_succ', mul_assoc]

/-- Finite-horizon telescoping identity for any process solving $Y(t) = c Y(t - 1) + \delta(t)$. -/
private lemma ar1_telescoping {c : ℝ} {y δ : ℤ → ℝ}
    (hrec : ∀ s, y s = c * y (s - 1) + δ s) (t : ℤ) (n : ℕ) :
    y t = c ^ n * y (t - (n : ℤ)) + ∑ k ∈ Finset.range n, c ^ k * δ (t - (k : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, Finset.sum_range_succ]
    have hstep := hrec (t - (n : ℤ))
    have hidx : t - (n : ℤ) - 1 = t - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx] at hstep
    rw [hstep]
    have hpow : c ^ (n + 1) = c ^ n * c := pow_succ c n
    rw [hpow]
    ring

/-- If a sequence of identically distributed processes converges almost surely to $X$ and $Y$,
then $X$ and $Y$ have the same distribution. -/
private lemma map_eq_of_ae_tendsto_identDistrib {Ω α : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {X_n Y_n : ℕ → Ω → α} {X Y : Ω → α}
    (hX_n : ∀ n, Measurable (X_n n)) (hY_n : ∀ n, Measurable (Y_n n))
    (hX : Measurable X) (hY : Measurable Y)
    (hid : ∀ n, IdentDistrib (X_n n) (Y_n n) μ μ)
    (hlimX : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X_n n ω) atTop (nhds (X ω)))
    (hlimY : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Y_n n ω) atTop (nhds (Y ω))) :
    μ.map X = μ.map Y := by
  let PX : ProbabilityMeasure α := ⟨μ.map X, inferInstance⟩
  let PY : ProbabilityMeasure α := ⟨μ.map Y, inferInstance⟩
  let Pn : ℕ → ProbabilityMeasure α := fun n ↦ ⟨μ.map (X_n n), inferInstance⟩
  have htX : Tendsto Pn atTop (nhds PX) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simp only [Pn, PX, ProbabilityMeasure.coe_mk]
    have h1 : ∀ n, ∫ x, f x ∂(μ.map (X_n n)) = ∫ ω, f (X_n n ω) ∂μ := fun n ↦
      integral_map (hX_n n).aemeasurable f.continuous.aestronglyMeasurable
    have h2 : ∫ x, f x ∂(μ.map X) = ∫ ω, f (X ω) ∂μ :=
      integral_map hX.aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [h1, h2]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ f.continuous.aestronglyMeasurable.comp_aemeasurable (hX_n n).aemeasurable)
      (integrable_const _) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _) ?_
    filter_upwards [hlimX] with ω hω
    exact (f.continuous.tendsto _).comp hω
  have htY : Tendsto Pn atTop (nhds PY) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simp only [Pn, PY, ProbabilityMeasure.coe_mk]
    have h1 : ∀ n, ∫ x, f x ∂(μ.map (X_n n)) = ∫ ω, f (Y_n n ω) ∂μ := fun n ↦ by
      rw [(hid n).map_eq]
      exact integral_map (hY_n n).aemeasurable f.continuous.aestronglyMeasurable
    have h2 : ∫ x, f x ∂(μ.map Y) = ∫ ω, f (Y ω) ∂μ :=
      integral_map hY.aemeasurable f.continuous.aestronglyMeasurable
    simp_rw [h1, h2]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun n ↦ f.continuous.aestronglyMeasurable.comp_aemeasurable (hY_n n).aemeasurable)
      (integrable_const _) (fun n ↦ Filter.Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _) ?_
    filter_upwards [hlimY] with ω hω
    exact (f.continuous.tendsto _).comp hω
  exact congrArg Subtype.val (tendsto_nhds_unique (X := ProbabilityMeasure α) htX htY)

/-- Strict stationarity of `ar1CausalSeries c δ` whenever $\delta$ is strictly stationary and
the series converges almost surely. -/
theorem isStrictlyStationary_ar1CausalSeries_of_ae_summable {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (c : ℝ) {δ : ℤ → Ω → ℝ} (hmeas : ∀ t, Measurable (δ t))
    (hstat : IsStrictlyStationary δ μ)
    (hsum : ∀ t, ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ c ^ k * δ (t - (k : ℤ)) ω)) :
    IsStrictlyStationary (ar1CausalSeries c δ) μ := by
  intro t n h
  let S : ℤ → ℕ → Ω → (Fin n → ℝ) := fun s N ω i ↦
    ∑ k ∈ Finset.range N, c ^ k * δ (s + h i - (k : ℤ)) ω
  have hS_meas : ∀ s N, Measurable (S s N) := fun s N ↦
    Measurable.of_eval fun i ↦
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (hmeas _)
  have hid : ∀ N, IdentDistrib (S t N) (S 0 N) μ μ := by
    intro N
    refine ⟨(hS_meas t N).aemeasurable, (hS_meas 0 N).aemeasurable, ?_⟩
    let e : Fin (n * N) ≃ Fin n × Fin N := finProdFinEquiv.symm
    let idx : Fin (n * N) → ℤ := fun m ↦ h (e m).1 - ((e m).2 : ℤ)
    let g : (Fin (n * N) → ℝ) → (Fin n → ℝ) := fun v i ↦
      ∑ k : Fin N, c ^ (k : ℕ) * v (e.symm (i, k))
    have hg : Measurable g :=
      Measurable.of_eval fun i ↦
        Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply _)
    have hshift := congrArg (Measure.map g) (hstat t (n * N) idx)
    rw [Measure.map_map hg (Measurable.of_eval fun _ ↦ hmeas _),
      Measure.map_map hg (Measurable.of_eval fun _ ↦ hmeas _)] at hshift
    convert hshift using 2 <;> ext ω i
    · simp only [S, g, idx, Function.comp_apply, Finset.sum_fin_eq_sum_range, add_sub_assoc]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    · simp only [S, g, idx, Function.comp_apply, Finset.sum_fin_eq_sum_range, zero_add]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
  have hlim1 : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ S t N ω) atTop
      (nhds (fun i : Fin n ↦ ar1CausalSeries c δ (t + h i) ω)) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, Summable (fun k : ℕ ↦ c ^ k * δ (t + h i - (k : ℤ)) ω) :=
      ae_all_iff.mpr fun i ↦ hsum (t + h i)
    filter_upwards [hall] with ω hω
    rw [tendsto_pi_nhds]
    intro i
    exact (hω i).hasSum.tendsto_sum_nat
  have hlim2 : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ S 0 N ω) atTop
      (nhds (fun i : Fin n ↦ ar1CausalSeries c δ (h i) ω)) := by
    have hall : ∀ᵐ ω ∂μ, ∀ i : Fin n, Summable (fun k : ℕ ↦ c ^ k * δ (h i - (k : ℤ)) ω) :=
      ae_all_iff.mpr fun i ↦ hsum (h i)
    filter_upwards [hall] with ω hω
    rw [tendsto_pi_nhds]
    intro i
    simpa [S] using (hω i).hasSum.tendsto_sum_nat
  exact map_eq_of_ae_tendsto_identDistrib (hS_meas t) (hS_meas 0)
    (Measurable.of_eval fun i ↦ measurable_ar1CausalSeries c hmeas _)
    (Measurable.of_eval fun i ↦ measurable_ar1CausalSeries c hmeas _)
    hid hlim1 hlim2

/-- Almost-sure uniqueness of stationary solutions to $Y'(t) = c Y'(t - 1) + \delta(t)$ when
$|c| < 1$ and the causal series converges almost surely. -/
theorem ar1CausalSeries_ae_unique_of_isStrictlyStationary {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : |c| < 1) {δ : ℤ → Ω → ℝ}
    (hsum : ∀ t, ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ c ^ k * δ (t - (k : ℤ)) ω))
    {Y' : ℤ → Ω → ℝ} (hmeasY : ∀ t, Measurable (Y' t))
    (hstatY : IsStrictlyStationary Y' μ)
    (hrec : ∀ t, Y' t =ᵐ[μ] fun ω ↦ c * Y' (t - 1) ω + δ t ω) (t : ℤ) :
    Y' t =ᵐ[μ] ar1CausalSeries c δ t := by
  have hall_rec : ∀ᵐ ω ∂μ, ∀ s : ℤ, Y' s ω = c * Y' (s - 1) ω + δ s ω :=
    ae_all_iff.mpr hrec
  have htend_in_meas : TendstoInMeasure μ (fun n : ℕ ↦ fun ω ↦ c ^ n * Y' (t - (n : ℤ)) ω) atTop
      (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ' hδ'
    by_cases hc0 : c = 0
    · refine ⟨1, fun n hn ↦ ?_⟩
      have hcn : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
      have hemp : {x : Ω | ε ≤ ‖(0 : ℝ) * Y' (t - (n : ℤ)) x - 0‖} = ∅ := by
        ext x
        simp [not_le.mpr hε]
      rw [hc0, hcn, hemp]
      simp
    · have hcpos : 0 < |c| := abs_pos.mpr hc0
      have hlim_radius : Tendsto (fun n : ℕ ↦ ε / |c| ^ n) atTop atTop := by
        have hinv : Tendsto (fun n : ℕ ↦ (|c|⁻¹) ^ n) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hcpos).mpr hc)
        have hmul := Tendsto.const_mul_atTop hε hinv
        refine hmul.congr fun n ↦ ?_
        rw [inv_pow, div_eq_mul_inv]
      have htail : Tendsto (fun M : ℝ ↦ μ {ω | M ≤ |Y' 0 ω|}) atTop (nhds 0) := by
        have hunion : (⋂ n : ℕ, {ω | (n : ℝ) ≤ |Y' 0 ω|}) = ∅ := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_forall, not_le]
          exact exists_nat_gt |Y' 0 ω|
        have hmeas_nat : Tendsto (fun n : ℕ ↦ μ {ω | (n : ℝ) ≤ |Y' 0 ω|}) atTop (nhds 0) := by
          have h0 : μ (⋂ n : ℕ, {ω | (n : ℝ) ≤ |Y' 0 ω|}) = 0 := by simp [hunion]
          rw [← h0]
          exact tendsto_measure_iInter_atTop (s := fun n : ℕ ↦ {ω | (n : ℝ) ≤ |Y' 0 ω|})
            (fun n ↦ (measurableSet_le measurable_const (hmeasY 0).norm).nullMeasurableSet)
            (fun m n hmn ω hω ↦ (Nat.cast_le (α := ℝ).mpr hmn).trans hω) ⟨0, measure_ne_top μ _⟩
        rw [ENNReal.tendsto_atTop_zero] at hmeas_nat ⊢
        intro r hr
        obtain ⟨N, hN⟩ := hmeas_nat r hr
        refine ⟨(N : ℝ), fun M hM ↦ ?_⟩
        have hsub : {ω | M ≤ |Y' 0 ω|} ⊆ {ω | (N : ℝ) ≤ |Y' 0 ω|} := fun ω hω ↦ hM.trans hω
        exact le_trans (measure_mono hsub) (hN N le_rfl)
      have hcomp := htail.comp hlim_radius
      rw [ENNReal.tendsto_atTop_zero] at hcomp
      obtain ⟨N, hN⟩ := hcomp δ' hδ'
      refine ⟨N, fun n hn ↦ ?_⟩
      have hset : {ω | ε ≤ ‖c ^ n * Y' (t - (n : ℤ)) ω - 0‖} =
          {ω | ε / |c| ^ n ≤ |Y' (t - (n : ℤ)) ω|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul, abs_pow]
        rw [div_le_iff₀ (pow_pos hcpos n), mul_comm]
      rw [hset]
      have hid := hstatY.identDistrib hmeasY (t - (n : ℤ)) 0
      have hmset : MeasurableSet {x : ℝ | ε / |c| ^ n ≤ |x|} :=
        measurableSet_le measurable_const measurable_norm
      have hmeas_eq : μ {ω | ε / |c| ^ n ≤ |Y' (t - (n : ℤ)) ω|} =
          μ {ω | ε / |c| ^ n ≤ |Y' 0 ω|} := by
        change μ (Y' (t - (n : ℤ)) ⁻¹' {x : ℝ | ε / |c| ^ n ≤ |x|}) =
          μ (Y' 0 ⁻¹' {x : ℝ | ε / |c| ^ n ≤ |x|})
        rw [← Measure.map_apply (hmeasY (t - (n : ℤ))) hmset, hid.map_eq,
          Measure.map_apply (hmeasY 0) hmset]
      rw [hmeas_eq]
      exact hN n hn
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ c ^ n * Y' (t - (n : ℤ)) ω) atTop
      (nhds (Y' t ω - ar1CausalSeries c δ t ω)) := by
    filter_upwards [hall_rec, hsum t] with ω hω_rec hω_sum
    have hpart : Tendsto (fun n : ℕ ↦ Y' t ω - ∑ k ∈ Finset.range n, c ^ k * δ (t - (k : ℤ)) ω)
        atTop (nhds (Y' t ω - ar1CausalSeries c δ t ω)) :=
      tendsto_const_nhds.sub hω_sum.hasSum.tendsto_sum_nat
    refine hpart.congr fun n ↦ ?_
    have htel := ar1_telescoping hω_rec t n
    linarith
  have hae_eq : (fun _ : Ω ↦ (0 : ℝ)) =ᵐ[μ] fun ω ↦ Y' t ω - ar1CausalSeries c δ t ω := by
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := htend_in_meas.exists_seq_tendsto_ae
    filter_upwards [hae_lim, hφ_ae] with ω hω1 hω2
    exact tendsto_nhds_unique hω2 (hω1.comp hφ_mono.tendsto_atTop)
  filter_upwards [hae_eq] with ω hω
  linarith

/-- **Lemma 2 (`lemma:AR`, `simulator.tex:815-829`)**: For $|c| < 1$ and strictly stationary
innovations $\delta(t)$ with $\mathbb{E}|\delta(0)| < \infty$ (in particular, i.i.d. innovations
with finite mean), the causal series $Y(t) = \sum_{k=0}^{\infty} c^k \delta(t - k)$ converges
a.s. and in $L^1$, satisfies $\mathbb{E}|Y(t)| \le \mathbb{E}|\delta(0)| / (1 - |c|)$, solves
$Y(t) = c Y(t - 1) + \delta(t)$ a.s., is strictly stationary, and is a.s. unique among all
strictly stationary solutions. -/
theorem lemma_AR {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : |c| < 1) {δ : ℤ → Ω → ℝ}
    (hmeas : ∀ t, Measurable (δ t)) (hstat : IsStrictlyStationary δ μ)
    (hint : Integrable (δ 0) μ) :
    (∀ t, ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ c ^ k * δ (t - (k : ℤ)) ω)) ∧
    (∀ t, Integrable (ar1CausalSeries c δ t) μ) ∧
    (∀ t, ∫ ω, |ar1CausalSeries c δ t ω| ∂μ ≤ (∫ ω, |δ 0 ω| ∂μ) / (1 - |c|)) ∧
    (∀ t, ar1CausalSeries c δ t =ᵐ[μ] fun ω ↦ c * ar1CausalSeries c δ (t - 1) ω + δ t ω) ∧
    IsStrictlyStationary (ar1CausalSeries c δ) μ ∧
    (∀ Y' : ℤ → Ω → ℝ, (∀ t, Measurable (Y' t)) → IsStrictlyStationary Y' μ →
      (∀ t, Y' t =ᵐ[μ] fun ω ↦ c * Y' (t - 1) ω + δ t ω) →
      ∀ t, Y' t =ᵐ[μ] ar1CausalSeries c δ t) := by
  have hint_all : ∀ s : ℤ, Integrable (δ s) μ ∧ ∫ ω, |δ s ω| ∂μ = ∫ ω, |δ 0 ω| ∂μ := by
    intro s
    have hid := hstat.identDistrib hmeas s 0
    refine ⟨hid.integrable_iff.mpr hint, ?_⟩
    simpa [Real.norm_eq_abs] using hid.norm.integral_eq
  have hgeom_sum : Summable (fun k : ℕ ↦ |c| ^ k * ∫ ω, |δ 0 ω| ∂μ) :=
    (summable_geometric_of_lt_one (abs_nonneg c) hc).mul_right _
  have hlint_lt : ∀ t : ℤ,
      ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal |c ^ k * δ (t - (k : ℤ)) ω|) ∂μ ≤
        ENNReal.ofReal ((∫ ω, |δ 0 ω| ∂μ) / (1 - |c|)) := by
    intro t
    have hu_meas : ∀ k : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal |c ^ k * δ (t - (k : ℤ)) ω|) μ :=
      fun k ↦ (measurable_const.mul (hmeas (t - (k : ℤ)))).norm.aemeasurable.ennreal_ofReal
    rw [lintegral_tsum hu_meas]
    have hterm : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal |c ^ k * δ (t - (k : ℤ)) ω| ∂μ =
        ENNReal.ofReal (|c| ^ k * ∫ ω, |δ 0 ω| ∂μ) := by
      intro k
      have hk_int : Integrable (fun ω ↦ |c ^ k * δ (t - (k : ℤ)) ω|) μ :=
        ((hint_all (t - (k : ℤ))).1.const_mul (c ^ k)).abs
      rw [← ofReal_integral_eq_lintegral_ofReal hk_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
      congr 1
      simp only [abs_mul, abs_pow, integral_const_mul, (hint_all (t - (k : ℤ))).2]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tsum_mul_right, tsum_geometric_of_lt_one (abs_nonneg c) hc, div_eq_inv_mul, mul_comm]
  have hae_abs_sum : ∀ t : ℤ, ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ |c ^ k * δ (t - (k : ℤ)) ω|) := by
    intro t
    have hu_meas : ∀ k : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal |c ^ k * δ (t - (k : ℤ)) ω|) μ :=
      fun k ↦ (measurable_const.mul (hmeas (t - (k : ℤ)))).norm.aemeasurable.ennreal_ofReal
    have hlt : ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal |c ^ k * δ (t - (k : ℤ)) ω|) ∂μ < ⊤ :=
      lt_of_le_of_lt (hlint_lt t) ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hu_meas) hlt.ne] with ω hω
    exact (ENNReal.summable_toReal hω.ne).congr fun k ↦ ENNReal.toReal_ofReal (abs_nonneg _)
  have hae_sum : ∀ t : ℤ, ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ c ^ k * δ (t - (k : ℤ)) ω) := fun t ↦ by
    filter_upwards [hae_abs_sum t] with ω hω
    exact hω.of_abs
  have hint_Y : ∀ t : ℤ, Integrable (ar1CausalSeries c δ t) μ := by
    intro t
    refine ⟨(measurable_ar1CausalSeries c hmeas t).aestronglyMeasurable, ?_⟩
    have hle : ∫⁻ ω, ‖ar1CausalSeries c δ t ω‖ₑ ∂μ ≤
        ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal |c ^ k * δ (t - (k : ℤ)) ω|) ∂μ := by
      refine lintegral_mono fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ar1CausalSeries_apply]
      by_cases hs : Summable (fun k : ℕ ↦ |c ^ k * δ (t - (k : ℤ)) ω|)
      · have hnorm : |∑' k : ℕ, c ^ k * δ (t - (k : ℤ)) ω| ≤
            ∑' k : ℕ, |c ^ k * δ (t - (k : ℤ)) ω| :=
          norm_tsum_le_tsum_norm (hs.congr fun k ↦ (Real.norm_eq_abs _).symm)
        exact (ENNReal.ofReal_le_ofReal hnorm).trans_eq
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs)
      · have h0 : ∑' k : ℕ, c ^ k * δ (t - (k : ℤ)) ω = 0 := by
          by_cases hs' : Summable (fun k : ℕ ↦ c ^ k * δ (t - (k : ℤ)) ω)
          · exfalso
            exact hs (by simpa [Real.norm_eq_abs] using hs'.norm)
          · exact tsum_eq_zero_of_not_summable hs'
        simp [h0]
    exact lt_of_le_of_lt (hle.trans (hlint_lt t)) ENNReal.ofReal_lt_top
  have hnorm_bound : ∀ t : ℤ,
      ∫ ω, |ar1CausalSeries c δ t ω| ∂μ ≤ (∫ ω, |δ 0 ω| ∂μ) / (1 - |c|) := by
    intro t
    have hfin : ∫⁻ ω, ENNReal.ofReal |ar1CausalSeries c δ t ω| ∂μ ≤
        ENNReal.ofReal ((∫ ω, |δ 0 ω| ∂μ) / (1 - |c|)) := by
      have hle : ∫⁻ ω, ENNReal.ofReal |ar1CausalSeries c δ t ω| ∂μ ≤
          ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal |c ^ k * δ (t - (k : ℤ)) ω|) ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rw [ar1CausalSeries_apply]
        by_cases hs : Summable (fun k : ℕ ↦ |c ^ k * δ (t - (k : ℤ)) ω|)
        · have hnorm : |∑' k : ℕ, c ^ k * δ (t - (k : ℤ)) ω| ≤
              ∑' k : ℕ, |c ^ k * δ (t - (k : ℤ)) ω| :=
            norm_tsum_le_tsum_norm (hs.congr fun k ↦ (Real.norm_eq_abs _).symm)
          exact (ENNReal.ofReal_le_ofReal hnorm).trans_eq
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs)
        · have h0 : ∑' k : ℕ, c ^ k * δ (t - (k : ℤ)) ω = 0 := by
            by_cases hs' : Summable (fun k : ℕ ↦ c ^ k * δ (t - (k : ℤ)) ω)
            · exfalso
              exact hs (by simpa [Real.norm_eq_abs] using hs'.norm)
            · exact tsum_eq_zero_of_not_summable hs'
          simp [h0]
      exact hle.trans (hlint_lt t)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_Y t).abs
      (ae_of_all _ fun _ ↦ abs_nonneg _)] at hfin
    exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (by linarith))).mp hfin
  have hae_rec : ∀ t : ℤ,
      ar1CausalSeries c δ t =ᵐ[μ] fun ω ↦ c * ar1CausalSeries c δ (t - 1) ω + δ t ω := by
    intro t
    filter_upwards [hae_sum (t - 1)] with ω hω
    exact ar1CausalSeries_eq_rec_of_summable c δ t ω hω
  have hstat_Y : IsStrictlyStationary (ar1CausalSeries c δ) μ :=
    isStrictlyStationary_ar1CausalSeries_of_ae_summable c hmeas hstat hae_sum
  have huniq : ∀ Y' : ℤ → Ω → ℝ, (∀ t, Measurable (Y' t)) → IsStrictlyStationary Y' μ →
      (∀ t, Y' t =ᵐ[μ] fun ω ↦ c * Y' (t - 1) ω + δ t ω) →
      ∀ t, Y' t =ᵐ[μ] ar1CausalSeries c δ t :=
    fun Y' hmeasY hstatY hrec t ↦
      ar1CausalSeries_ae_unique_of_isStrictlyStationary hc hae_sum hmeasY hstatY hrec t
  exact ⟨hae_sum, hint_Y, hnorm_bound, hae_rec, hstat_Y, huniq⟩

/-! ### Contractive deterministic-slope linear recursion under logarithmic moment bound -/

/-- Layer-cake tail tsum finiteness:
$\sum_{m=0}^{\infty} \mu\{\varepsilon (m + 1) \le X\} < \infty$. -/
private lemma tsum_measure_le_lt_top_of_integrable_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX_nonneg : ∀ ω, 0 ≤ X ω) (hX_meas : Measurable X)
    (hX_int : Integrable X μ) {ε : ℝ} (hε : 0 < ε) :
    (∑' m : ℕ, μ {ω | ε * ((m + 1 : ℕ) : ℝ) ≤ X ω}) < ⊤ := by
  have hmset : ∀ m : ℕ, MeasurableSet {ω | ε * ((m + 1 : ℕ) : ℝ) ≤ X ω} := fun m ↦
    measurableSet_le measurable_const hX_meas
  have hpoint : ∀ ω : Ω,
      (∑' m : ℕ, ({ω' | ε * ((m + 1 : ℕ) : ℝ) ≤ X ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)) ≤
        ENNReal.ofReal (X ω / ε) := by
    intro ω
    set K : ℕ := ⌊X ω / ε⌋₊
    have hvanish : ∀ m : ℕ, m ∉ Finset.range K →
        ({ω' | ε * ((m + 1 : ℕ) : ℝ) ≤ X ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) = 0 := by
      intro m hm
      rw [Finset.mem_range, not_lt] at hm
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_ofPred_eq, not_le]
      have hlt : X ω / ε < ((m + 1 : ℕ) : ℝ) := by
        have h1 : X ω / ε < (K : ℝ) + 1 := Nat.lt_floor_add_one (X ω / ε)
        have h2 : (K : ℝ) + 1 ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm
        linarith
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hlt
    rw [tsum_eq_sum hvanish]
    calc
      ∑ m ∈ Finset.range K,
          ({ω' | ε * ((m + 1 : ℕ) : ℝ) ≤ X ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)
        ≤ ∑ _m ∈ Finset.range K, (1 : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun m _ ↦ Set.indicator_le (fun _ _ ↦ le_rfl) ω
      _ = (K : ℝ≥0∞) := by simp
      _ = ENNReal.ofReal (K : ℝ) := (ENNReal.ofReal_natCast K).symm
      _ ≤ ENNReal.ofReal (X ω / ε) :=
          ENNReal.ofReal_le_ofReal (Nat.floor_le (div_nonneg (hX_nonneg ω) (le_of_lt hε)))
  have hlint_fin : (∫⁻ ω, ENNReal.ofReal (X ω / ε) ∂μ) < ⊤ := by
    have hdiv := hX_int.div_const ε
    rw [← ofReal_integral_eq_lintegral_ofReal hdiv
      (ae_of_all _ fun ω ↦ div_nonneg (hX_nonneg ω) (le_of_lt hε))]
    exact ENNReal.ofReal_lt_top
  have hmeas_ind : ∀ m : ℕ,
      AEMeasurable ({ω' | ε * ((m + 1 : ℕ) : ℝ) ≤ X ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞))) μ :=
    fun m ↦ (measurable_const.indicator (hmset m)).aemeasurable
  have heq : (∑' m : ℕ, μ {ω | ε * ((m + 1 : ℕ) : ℝ) ≤ X ω}) =
      ∫⁻ ω, ∑' m : ℕ,
        ({ω' | ε * ((m + 1 : ℕ) : ℝ) ≤ X ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂μ := by
    rw [lintegral_tsum hmeas_ind]
    refine tsum_congr fun m ↦ ?_
    rw [lintegral_indicator_const (hmset m)]
    simp
  rw [heq]
  exact lt_of_le_of_lt (lintegral_mono hpoint) hlint_fin

/-- **Contractive deterministic-slope linear recursion under logarithmic moment bound**
(`simulator.tex:692-715`, following Brandt 1986 and Bougerol–Picard 1992): if $|\rho| < 1$ and
$F(t)$ is strictly stationary with $\mathbb{E}[\max(\ln |F(0)|, 0)] < \infty$, then the causal
series $H(t) = \sum_{m=0}^{\infty} \rho^m F(t - m)$ converges almost surely, is strictly
stationary, satisfies $H(t) = \rho H(t - 1) + F(t)$ a.s., and is a.s. unique among strictly
stationary solutions. -/
theorem exists_stationary_ar1_of_integrable_logPos {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : ℝ} (hρ : |ρ| < 1) {F : ℤ → Ω → ℝ}
    (hmeas : ∀ t, Measurable (F t)) (hstat : IsStrictlyStationary F μ)
    (hlog : Integrable (fun ω ↦ max (Real.log |F 0 ω|) 0) μ) :
    (∀ t, ∀ᵐ ω ∂μ, Summable (fun m : ℕ ↦ ρ ^ m * F (t - (m : ℤ)) ω)) ∧
    (∀ t, ar1CausalSeries ρ F t =ᵐ[μ] fun ω ↦ ρ * ar1CausalSeries ρ F (t - 1) ω + F t ω) ∧
    IsStrictlyStationary (ar1CausalSeries ρ F) μ ∧
    (∀ H' : ℤ → Ω → ℝ, (∀ t, Measurable (H' t)) → IsStrictlyStationary H' μ →
      (∀ t, H' t =ᵐ[μ] fun ω ↦ ρ * H' (t - 1) ω + F t ω) →
      ∀ t, H' t =ᵐ[μ] ar1CausalSeries ρ F t) := by
  have hae_sum : ∀ t : ℤ, ∀ᵐ ω ∂μ, Summable (fun m : ℕ ↦ ρ ^ m * F (t - (m : ℤ)) ω) := by
    intro t
    by_cases hρ0 : ρ = 0
    · refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [← summable_nat_add_iff 1]
      refine (summable_zero (α := ℝ)).congr fun m ↦ ?_
      simp [hρ0]
    · have hr_pos : 0 < |ρ| := abs_pos.mpr hρ0
      set ε : ℝ := -Real.log |ρ| / 2
      have hlog_neg : Real.log |ρ| < 0 := Real.log_neg hr_pos hρ
      have hε : 0 < ε := by dsimp [ε]; linarith
      let A : ℕ → Set Ω := fun m ↦
        {ω | Real.exp (ε * ((m + 1 : ℕ) : ℝ)) < |F (t - ((m + 1 : ℕ) : ℤ)) ω|}
      have hA_le : ∀ m : ℕ,
          μ (A m) ≤ μ {ω | ε * ((m + 1 : ℕ) : ℝ) ≤ max (Real.log |F 0 ω|) 0} := by
        intro m
        have hsub : A m ⊆
            {ω | ε * ((m + 1 : ℕ) : ℝ) ≤ max (Real.log |F (t - ((m + 1 : ℕ) : ℤ)) ω|) 0} := by
          intro ω hω
          simp only [A, Set.mem_ofPred_eq] at hω ⊢
          have hpos : 0 < |F (t - ((m + 1 : ℕ) : ℤ)) ω| := lt_trans (Real.exp_pos _) hω
          have hlog_gt : ε * ((m + 1 : ℕ) : ℝ) < Real.log |F (t - ((m + 1 : ℕ) : ℤ)) ω| :=
            (Real.lt_log_iff_exp_lt hpos).mpr hω
          exact le_trans (le_of_lt hlog_gt) (le_max_left _ _)
        have hid := hstat.identDistrib hmeas (t - ((m + 1 : ℕ) : ℤ)) 0
        have hmap := congrArg
          (fun ν : Measure ℝ ↦ ν {x | ε * ((m + 1 : ℕ) : ℝ) ≤ max (Real.log |x|) 0}) hid.map_eq
        have hmset : MeasurableSet {x : ℝ | ε * ((m + 1 : ℕ) : ℝ) ≤ max (Real.log |x|) 0} :=
          measurableSet_le measurable_const
            ((Real.measurable_log.comp measurable_norm).max measurable_const)
        rw [Measure.map_apply (hmeas _) hmset, Measure.map_apply (hmeas 0) hmset] at hmap
        exact (measure_mono hsub).trans_eq hmap
      have htsum_ne : (∑' m : ℕ, μ (A m)) ≠ ⊤ := by
        have hle := tsum_le_tsum hA_le
        have hmeas_log : Measurable (fun ω ↦ max (Real.log |F 0 ω|) 0) :=
          ((Real.measurable_log.comp (hmeas 0).norm).max measurable_const)
        have hlt := tsum_measure_le_lt_top_of_integrable_nonneg
          (fun _ ↦ le_max_right _ _) hmeas_log hlog hε
        exact (lt_of_le_of_lt hle hlt).ne
      have hbc := measure_limsup_atTop_eq_zero htsum_ne
      rw [Filter.limsup_eq_iInf_iSup_of_nat] at hbc
      have hev : ∀ᵐ ω ∂μ, ω ∈ (⋂ n : ℕ, ⋃ m ≥ n, A m)ᶜ := compl_mem_ae_iff.mpr hbc
      filter_upwards [hev] with ω hω
      simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion, exists_prop, not_forall,
        not_exists, not_and] at hω
      obtain ⟨M, hM⟩ := hω
      have hdom : Summable (fun m : ℕ ↦ (|ρ| * Real.exp ε) ^ m) := by
        refine summable_geometric_of_lt_one (by positivity) ?_
        have hprod : |ρ| * Real.exp ε = Real.exp (Real.log |ρ| / 2) := by
          conv_lhs => rw [← Real.exp_log hr_pos]
          rw [← Real.exp_add]
          dsimp [ε]
          ring_nf
        rw [hprod, Real.exp_lt_one_iff]
        linarith
      rw [← summable_nat_add_iff (M + 1)] at hdom ⊢
      refine Summable.of_norm_bounded hdom fun m ↦ ?_
      have hnotA := hM (m + M) (Nat.le_add_left M m)
      simp only [A, Set.mem_ofPred_eq, not_lt] at hnotA
      have hidx : ((m + M + 1 : ℕ) : ℤ) = ((m + (M + 1) : ℕ) : ℤ) := by
        congr 1
      rw [hidx] at hnotA
      simp only [Real.norm_eq_abs, abs_mul, abs_pow]
      rw [mul_pow, ← Real.exp_nat_mul, mul_comm ((m + (M + 1) : ℕ) : ℝ) ε]
      exact mul_le_mul_of_nonneg_left hnotA (pow_nonneg (abs_nonneg ρ) _)
  have hae_rec : ∀ t : ℤ,
      ar1CausalSeries ρ F t =ᵐ[μ] fun ω ↦ ρ * ar1CausalSeries ρ F (t - 1) ω + F t ω := by
    intro t
    filter_upwards [hae_sum (t - 1)] with ω hω
    exact ar1CausalSeries_eq_rec_of_summable ρ F t ω hω
  have hstat_H : IsStrictlyStationary (ar1CausalSeries ρ F) μ :=
    isStrictlyStationary_ar1CausalSeries_of_ae_summable ρ hmeas hstat hae_sum
  have huniq : ∀ H' : ℤ → Ω → ℝ, (∀ t, Measurable (H' t)) → IsStrictlyStationary H' μ →
      (∀ t, H' t =ᵐ[μ] fun ω ↦ ρ * H' (t - 1) ω + F t ω) →
      ∀ t, H' t =ᵐ[μ] ar1CausalSeries ρ F t :=
    fun H' hmeasH hstatH hrec t ↦
      ar1CausalSeries_ae_unique_of_isStrictlyStationary hρ hae_sum hmeasH hstatH hrec t
  exact ⟨hae_sum, hae_rec, hstat_H, huniq⟩

end Papers.arxiv_2508_06010
