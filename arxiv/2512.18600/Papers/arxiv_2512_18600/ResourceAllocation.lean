module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Seokho Kim, Wonjae Shin, H.
   Vincent Poor, "Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D
   Rainbow Beamforming Approach", arXiv:2512.18600 (v1), https://arxiv.org/abs/2512.18600.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_18600/README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.MFCQ
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section IV: Ergodic Rate Approximation, KKT Conditions, and Proposition 2

Formalization of Section IV-A–C of Juha Park, Seokho Kim, Wonjae Shin, and H. Vincent Poor,
*Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D Rainbow Beamforming
Approach* (`arXiv:2512.18600v1`):

1. **Ergodic rate upper bound (Section IV-A)**: `avgChannelSNR`, `ergodicRateUpperBound`,
   Jensen's inequality (`ergodicRate_le_upperBound`) via `ConcaveOn.le_map_integral` on
   $[0, \infty)$, and exactness in the deterministic limit (`ergodicRate_eq_of_ae_const`).
2. **Binary vs. continuous relaxation equivalence (Section IV-B)**: `DiscreteJSPAFeasible`,
   `RelaxedJSPAFeasible`, `jspaThroughput`, `DiscreteJSPAFeasible.toRelaxed`, subcarrier rounding
   (`exists_discreteJSPAFeasible_ge_of_relaxed`), and `sSup_discreteJSPA_eq_sSup_relaxedJSPA`.
3. **Repaired Lagrangian and KKT necessity via MFCQ (Section IV-C)**: `jspaLagrangian`, partial
   derivatives (`hasDerivAt_jspaLagrangian_B`, `hasDerivAt_jspaLagrangian_p`), `IsJSPAKKTPoint`,
   Euclidean embedding (`jspaVarB`, `jspaVarP`, `jspaVec`, `jspaNonlinearProgram`),
   `jspaNonlinearProgram_isFeasible_iff`, `jspaNonlinearProgram_hasMFCQ`,
   `exists_isJSPAKKTPoint_of_isLocalMaxOn`, and combined KKT conditions
   (`isJSPAKKTPoint_combined_B_eq`, `isJSPAKKTPoint_combined_B_le`,
   `isJSPAKKTPoint_combined_p_eq`, `isJSPAKKTPoint_combined_p_le`).
4. **Proposition 2 and water-filling KKT formulas (Section IV-C)**: `optimalUserSet`,
   `proposition2_exclusiveSubcarrierAllocation`, `isJSPAKKTPoint_waterFilling`, and
   `isJSPAKKTPoint_binary_waterFilling`.

## Main declarations

- `avgChannelSNR`, `ergodicRateUpperBound`, `ergodicRate_le_upperBound`,
  `ergodicRate_eq_of_ae_const` (with `_def` / `@[simp, grind =] _apply` APIs).
- `DiscreteJSPAFeasible`, `RelaxedJSPAFeasible`, `jspaThroughput`,
  `DiscreteJSPAFeasible.toRelaxed`, `exists_discreteJSPAFeasible_ge_of_relaxed`,
  `sSup_discreteJSPA_eq_sSup_relaxedJSPA` (with `_def` / `@[simp, grind =] _iff`/`_apply` APIs).
- `jspaLagrangian`, `hasDerivAt_jspaLagrangian_B`, `hasDerivAt_jspaLagrangian_p`,
  `IsJSPAKKTPoint`, `jspaVarB`, `jspaVarP`, `jspaVec`, `jspaNonlinearProgram`,
  `jspaNonlinearProgram_isFeasible_iff`, `jspaNonlinearProgram_hasMFCQ`,
  `exists_isJSPAKKTPoint_of_isLocalMaxOn`.
- `isJSPAKKTPoint_combined_B_eq`, `isJSPAKKTPoint_combined_B_le`,
  `isJSPAKKTPoint_combined_p_eq`, `isJSPAKKTPoint_combined_p_le`, `optimalUserSet`,
  `proposition2_exclusiveSubcarrierAllocation`, `isJSPAKKTPoint_waterFilling`,
  `isJSPAKKTPoint_binary_waterFilling`.

## Source correspondence

- **Section IV-A (`Arxiv.tex` lines 329–344)**: `avgChannelSNR`, `ergodicRateUpperBound`,
  `ergodicRate_le_upperBound`, `ergodicRate_eq_of_ae_const`.
- **Section IV-B**: `DiscreteJSPAFeasible`, `RelaxedJSPAFeasible`,
  `jspaThroughput`, `DiscreteJSPAFeasible.toRelaxed`, `exists_discreteJSPAFeasible_ge_of_relaxed`,
  `sSup_discreteJSPA_eq_sSup_relaxedJSPA`.
- **Section IV-C (`\label{stationary1}`–`\label{dual4}`)**: `jspaLagrangian`,
  `hasDerivAt_jspaLagrangian_B`, `hasDerivAt_jspaLagrangian_p`, `IsJSPAKKTPoint`,
  `jspaNonlinearProgram`, `jspaNonlinearProgram_isFeasible_iff`, `jspaNonlinearProgram_hasMFCQ`,
  `exists_isJSPAKKTPoint_of_isLocalMaxOn`.
- **Section IV-C (`\label{combined1}`–`\label{combined4}`,
  Proposition 2)**: `isJSPAKKTPoint_combined_B_eq`,
  `isJSPAKKTPoint_combined_B_le`, `isJSPAKKTPoint_combined_p_eq`,
  `isJSPAKKTPoint_combined_p_le`, `optimalUserSet`, `proposition2_exclusiveSubcarrierAllocation`,
  `isJSPAKKTPoint_waterFilling`, `isJSPAKKTPoint_binary_waterFilling`.

## Formalization Notes

- In Section IV-C (`Arxiv.tex` line 373) of `arXiv:2512.18600v1`, the per-user power multiplier
  sum in $L(\mathbf{B}, \mathbf{P})$ is printed as
  $\sum_{m=1}^M \mu_k (\sum_{k=1}^K p_k^{(m)} - P_k)$; `jspaLagrangian` uses the repaired sum
  $\sum_{k=1}^K \mu_k (\sum_{m=1}^M p_k^{(m)} - P_k)$ matching `\label{power budget
  constraint}`, and `\label{complementary2}`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Papers.arxiv_2512_18600

noncomputable section

/-! ### 1. Ergodic Rate Jensen Upper Bound (Section IV-A) -/

/-- Average channel signal-to-noise ratio $\gamma_k^{(m)}$ determined by average channel power
`η`, beamforming gain `gainVal`, receive antenna count `Nrx`, and noise variance `σsq`. -/
def avgChannelSNR (η gainVal : ℝ) (Nrx : ℕ) (σsq : ℝ) : ℝ := η * gainVal / ((Nrx : ℝ) * σsq)
/-- Definitional unfolding of `avgChannelSNR`. -/
theorem avgChannelSNR_def (η gainVal : ℝ) (Nrx : ℕ) (σsq : ℝ) :
    avgChannelSNR η gainVal Nrx σsq = η * gainVal / ((Nrx : ℝ) * σsq) := rfl
@[simp, grind =] theorem avgChannelSNR_apply (η gainVal : ℝ) (Nrx : ℕ) (σsq : ℝ) :
    avgChannelSNR η gainVal Nrx σsq = η * gainVal / ((Nrx : ℝ) * σsq) := rfl

/-- Ergodic achievable rate upper bound $\log_2(1 + p \gamma)$ in bits/s/Hz. -/
def ergodicRateUpperBound (p avgSNR : ℝ) : ℝ := Real.logb 2 (1 + p * avgSNR)
/-- Definitional unfolding of `ergodicRateUpperBound`. -/
theorem ergodicRateUpperBound_def (p avgSNR : ℝ) :
    ergodicRateUpperBound p avgSNR = Real.logb 2 (1 + p * avgSNR) := rfl
@[simp, grind =] theorem ergodicRateUpperBound_apply (p avgSNR : ℝ) :
    ergodicRateUpperBound p avgSNR = Real.logb 2 (1 + p * avgSNR) := rfl

private lemma concaveOn_logb_one_add_mul {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ Real.logb 2 (1 + c * x)) := by
  refine ⟨convex_Ici (0 : ℝ), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hux : 1 + c * x ∈ Set.Ioi (0 : ℝ) := by
    change (0 : ℝ) < 1 + c * x; have : 0 ≤ x := hx; positivity
  have huy : 1 + c * y ∈ Set.Ioi (0 : ℝ) := by
    change (0 : ℝ) < 1 + c * y; have : 0 ≤ y := hy; positivity
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hux huy ha hb hab
  simp only [smul_eq_mul] at hlog ⊢
  rw [show a * (1 + c * x) + b * (1 + c * y) = 1 + c * (a * x + b * y) from by
    calc a * (1 + c * x) + b * (1 + c * y) = (a + b) + c * (a * x + b * y) := by ring
      _ = 1 + c * (a * x + b * y) := by rw [hab]] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; simp only [Real.logb]
  calc a * (Real.log (1 + c * x) / Real.log 2) + b * (Real.log (1 + c * y) / Real.log 2)
      = (a * Real.log (1 + c * x) + b * Real.log (1 + c * y)) / Real.log 2 := by ring
    _ ≤ Real.log (1 + c * (a * x + b * y)) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog hlog2.le

private lemma continuousOn_logb_one_add_mul {c : ℝ} (hc : 0 ≤ c) :
    ContinuousOn (fun x ↦ Real.logb 2 (1 + c * x)) (Set.Ici (0 : ℝ)) := fun x hx ↦ by
  have hx0 : (0 : ℝ) ≤ x := hx; have hpos : 1 + c * x ≠ 0 := by positivity
  simpa [Real.logb] using ((((hasDerivAt_id x).const_mul c).const_add 1 |>.log hpos).div_const
    (Real.log 2)).continuousAt.continuousWithinAt

private lemma integrable_logb_one_add_mul {Ω : Type*} [MeasureSpace Ω]
    {c : ℝ} (hc : 0 ≤ c) {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf : MeasureTheory.Integrable f) :
    MeasureTheory.Integrable (fun ω ↦ Real.logb 2 (1 + c * f ω)) := by
  let ψ : ℝ → ℝ := fun x ↦ Real.logb 2 (1 + c * max 0 x)
  have hψ_cont : Continuous ψ := (Real.continuousOn_log.comp_continuous
    (continuous_const.add (continuous_const.mul (continuous_const.max continuous_id)))
    fun x ↦ Set.mem_compl_singleton_iff.2 (by
      simp only [Pi.add_apply, Pi.mul_apply, id_eq]
      linarith [mul_nonneg hc (le_max_left 0 x)])).div_const (Real.log 2)
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun ω ↦ Real.logb 2 (1 + c * f ω))
      MeasureTheory.volume := by
    rw [show (fun ω ↦ Real.logb 2 (1 + c * f ω)) = fun ω ↦ ψ (f ω) from
      funext fun ω ↦ by simp [ψ, max_eq_right (hf_nn ω)]]
    exact hψ_cont.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine (hf.const_mul (c / Real.log 2)).mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  have h0 : 0 ≤ f ω := hf_nn ω
  have hlog_nn : 0 ≤ Real.logb 2 (1 + c * f ω) :=
    div_nonneg (Real.log_nonneg (by linarith [mul_nonneg hc h0])) hlog2.le
  have hlog_ub : Real.log (1 + c * f ω) ≤ c * f ω := by
    linarith [Real.log_le_sub_one_of_pos (by linarith [mul_nonneg hc h0] : 0 < 1 + c * f ω)]
  rw [Real.norm_of_nonneg hlog_nn, Real.logb]
  calc Real.log (1 + c * f ω) / Real.log 2
      ≤ (c * f ω) / Real.log 2 := div_le_div_of_nonneg_right hlog_ub hlog2.le
    _ = (c / Real.log 2) * f ω := by ring

/-- **Ergodic rate Jensen upper bound**: for any probability space and square-integrable complex
channel gain `g`, the expected logarithmic rate is bounded above by `ergodicRateUpperBound`
evaluated at `avgChannelSNR (∫ ω, ‖g ω‖ ^ 2) gainVal Nrx σsq`. -/
theorem ergodicRate_le_upperBound (Ω : Type*) [MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    {p gainVal σsq : ℝ} (hp : 0 ≤ p) (hgain : 0 ≤ gainVal) (hσ : 0 ≤ σsq)
    (Nrx : ℕ) {g : Ω → ℂ} (hg : MeasureTheory.Integrable (fun ω ↦ ‖g ω‖ ^ 2)) :
    (∫ ω, Real.logb 2 (1 + p * ‖g ω‖ ^ 2 * gainVal / ((Nrx : ℝ) * σsq))) ≤
      ergodicRateUpperBound p (avgChannelSNR (∫ ω, ‖g ω‖ ^ 2) gainVal Nrx σsq) := by
  let c : ℝ := p * gainVal / ((Nrx : ℝ) * σsq); have hc : 0 ≤ c := by positivity
  have hjensen := (concaveOn_logb_one_add_mul hc).le_map_integral
    (continuousOn_logb_one_add_mul hc) isClosed_Ici
    (ae_of_all _ fun ω ↦ (sq_nonneg ‖g ω‖ : ‖g ω‖ ^ 2 ∈ Set.Ici (0 : ℝ)))
    hg (integrable_logb_one_add_mul hc (fun ω ↦ sq_nonneg ‖g ω‖) hg)
  rw [show (∫ ω, Real.logb 2 (1 + p * ‖g ω‖ ^ 2 * gainVal / ((Nrx : ℝ) * σsq))) =
      ∫ ω, Real.logb 2 (1 + c * ‖g ω‖ ^ 2) from
      integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only [c]; ring_nf),
    show ergodicRateUpperBound p (avgChannelSNR (∫ ω, ‖g ω‖ ^ 2) gainVal Nrx σsq) =
      Real.logb 2 (1 + c * ∫ ω, ‖g ω‖ ^ 2) from by
      dsimp only [c, ergodicRateUpperBound, avgChannelSNR]; ring_nf]
  exact hjensen

/-- **Deterministic limit exactness**: when `‖g ω‖ ^ 2` is almost everywhere equal to `η`, the
ergodic rate equals `ergodicRateUpperBound p (avgChannelSNR η gainVal Nrx σsq)`. -/
theorem ergodicRate_eq_of_ae_const (Ω : Type*) [MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)]
    (p η gainVal σsq : ℝ) (Nrx : ℕ) {g : Ω → ℂ}
    (hg : (fun ω ↦ ‖g ω‖ ^ 2) =ᵐ[MeasureTheory.volume] fun _ ↦ η) :
    (∫ ω, Real.logb 2 (1 + p * ‖g ω‖ ^ 2 * gainVal / ((Nrx : ℝ) * σsq))) =
      ergodicRateUpperBound p (avgChannelSNR η gainVal Nrx σsq) := by
  have hae : (fun ω ↦ Real.logb 2 (1 + p * ‖g ω‖ ^ 2 * gainVal / ((Nrx : ℝ) * σsq))) =ᵐ[
      MeasureTheory.volume] fun _ ↦ Real.logb 2 (1 + p * η * gainVal / ((Nrx : ℝ) * σsq)) :=
    hg.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul,
    ergodicRateUpperBound_apply, avgChannelSNR_apply]
  ring_nf

/-! ### 2. Binary vs. Continuous Relaxation Equivalence (Section IV-B) -/

/-- Feasibility predicate for the discrete joint subcarrier and power allocation problem: binary
subcarrier indicators `B k m ∈ {0, 1}` summing to `1` per subcarrier, nonnegativity `0 ≤ p k m`,
and per-user power budgets `∑ m, p k m ≤ P k`. -/
def DiscreteJSPAFeasible {K M : ℕ} (P : Fin K → ℝ) (B p : Fin K → Fin M → ℝ) : Prop :=
  (∀ k m, B k m = 0 ∨ B k m = 1) ∧ (∀ m, ∑ k : Fin K, B k m = 1) ∧
    (∀ k, ∑ m : Fin M, p k m ≤ P k) ∧ (∀ k m, 0 ≤ p k m)
/-- Definitional unfolding of `DiscreteJSPAFeasible`. -/
theorem discreteJSPAFeasible_def {K M : ℕ} (P : Fin K → ℝ) (B p : Fin K → Fin M → ℝ) :
    DiscreteJSPAFeasible P B p = ((∀ k m, B k m = 0 ∨ B k m = 1) ∧
      (∀ m, ∑ k : Fin K, B k m = 1) ∧ (∀ k, ∑ m : Fin M, p k m ≤ P k) ∧ (∀ k m, 0 ≤ p k m)) := rfl
@[simp, grind =] theorem discreteJSPAFeasible_iff {K M : ℕ} (P : Fin K → ℝ)
    (B p : Fin K → Fin M → ℝ) : DiscreteJSPAFeasible P B p ↔ (∀ k m, B k m = 0 ∨ B k m = 1) ∧
    (∀ m, ∑ k : Fin K, B k m = 1) ∧ (∀ k, ∑ m : Fin M, p k m ≤ P k) ∧ (∀ k m, 0 ≤ p k m) := Iff.rfl

/-- Feasibility predicate for the continuous relaxation of the joint subcarrier and power
allocation problem: `0 ≤ B k m`, `∑ k, B k m ≤ 1`, `0 ≤ p k m`, and `∑ m, p k m ≤ P k`. -/
def RelaxedJSPAFeasible {K M : ℕ} (P : Fin K → ℝ) (B p : Fin K → Fin M → ℝ) : Prop :=
  (∀ m, ∑ k : Fin K, B k m ≤ 1) ∧ (∀ k, ∑ m : Fin M, p k m ≤ P k) ∧
    (∀ k m, 0 ≤ B k m) ∧ (∀ k m, 0 ≤ p k m)
/-- Definitional unfolding of `RelaxedJSPAFeasible`. -/
theorem relaxedJSPAFeasible_def {K M : ℕ} (P : Fin K → ℝ) (B p : Fin K → Fin M → ℝ) :
    RelaxedJSPAFeasible P B p = ((∀ m, ∑ k : Fin K, B k m ≤ 1) ∧
      (∀ k, ∑ m : Fin M, p k m ≤ P k) ∧ (∀ k m, 0 ≤ B k m) ∧ (∀ k m, 0 ≤ p k m)) := rfl
@[simp, grind =] theorem relaxedJSPAFeasible_iff {K M : ℕ} (P : Fin K → ℝ)
    (B p : Fin K → Fin M → ℝ) : RelaxedJSPAFeasible P B p ↔ (∀ m, ∑ k : Fin K, B k m ≤ 1) ∧
    (∀ k, ∑ m : Fin M, p k m ≤ P k) ∧ (∀ k m, 0 ≤ B k m) ∧ (∀ k m, 0 ≤ p k m) := Iff.rfl

/-- Sum throughput objective $\sum_{m=1}^M \sum_{k=1}^K b_k^{(m)} \Delta f \log_2(1 + p_k^{(m)}
\gamma_k^{(m)})$ for subcarrier bandwidth `df`, channel SNRs `γ`, and allocation `(B, p)`. -/
def jspaThroughput {K M : ℕ} (df : ℝ) (γ B p : Fin K → Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, ∑ k : Fin K, B k m * (df * Real.logb 2 (1 + p k m * γ k m))
/-- Definitional unfolding of `jspaThroughput`. -/
theorem jspaThroughput_def {K M : ℕ} (df : ℝ) (γ B p : Fin K → Fin M → ℝ) :
    jspaThroughput df γ B p =
      ∑ m : Fin M, ∑ k : Fin K, B k m * (df * Real.logb 2 (1 + p k m * γ k m)) := rfl
@[simp, grind =] theorem jspaThroughput_apply {K M : ℕ} (df : ℝ) (γ B p : Fin K → Fin M → ℝ) :
    jspaThroughput df γ B p =
      ∑ m : Fin M, ∑ k : Fin K, B k m * (df * Real.logb 2 (1 + p k m * γ k m)) := rfl

/-- Every discrete feasible allocation `(B, p)` satisfies the continuous relaxation constraints. -/
theorem DiscreteJSPAFeasible.toRelaxed {K M : ℕ} {P : Fin K → ℝ} {B p : Fin K → Fin M → ℝ}
    (h : DiscreteJSPAFeasible P B p) : RelaxedJSPAFeasible P B p := by
  refine ⟨fun m ↦ (h.2.1 m).le, h.2.2.1, fun k m ↦ ?_, h.2.2.2⟩
  rcases h.1 k m with h0 | h1 <;> linarith

private lemma rate_nonneg_of_nonneg {df p γ : ℝ} (hdf : 0 ≤ df) (hp : 0 ≤ p) (hγ : 0 ≤ γ) :
    0 ≤ df * Real.logb 2 (1 + p * γ) :=
  mul_nonneg hdf (div_nonneg (Real.log_nonneg (by linarith [mul_nonneg hp hγ]))
    (Real.log_pos one_lt_two).le)

private lemma rate_le_rate_of_mul_le {df x y : ℝ} (hdf : 0 ≤ df) (hx : 0 ≤ x) (hxy : x ≤ y) :
    df * Real.logb 2 (1 + x) ≤ df * Real.logb 2 (1 + y) :=
  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.log_le_log (by linarith) (by linarith)) (Real.log_pos one_lt_two).le) hdf

/-- **Subcarrier rounding theorem**: for any continuously relaxed feasible allocation `(B, p)`,
assigning each subcarrier `m` exclusively to a user `kStar m` maximizing `p k m * γ k m` produces
a discrete feasible allocation `(B', p)` with at least as large throughput. -/
theorem exists_discreteJSPAFeasible_ge_of_relaxed {K M : ℕ} (hK : 0 < K) {df : ℝ}
    (hdf : 0 ≤ df) {γ : Fin K → Fin M → ℝ} (hγ : ∀ k m, 0 ≤ γ k m) {P : Fin K → ℝ}
    {B p : Fin K → Fin M → ℝ} (hfeas : RelaxedJSPAFeasible P B p) :
    ∃ B' : Fin K → Fin M → ℝ,
      DiscreteJSPAFeasible P B' p ∧ jspaThroughput df γ B p ≤ jspaThroughput df γ B' p := by
  have huniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hkEx : ∀ m : Fin M, ∃ kStar : Fin K, ∀ k : Fin K, p k m * γ k m ≤ p kStar m * γ kStar m :=
    fun m ↦ by
      obtain ⟨kStar, -, hkMax⟩ := Finset.exists_max_image Finset.univ (fun k ↦ p k m * γ k m) huniv
      exact ⟨kStar, fun k ↦ hkMax k (Finset.mem_univ k)⟩
  choose kStar hkStar using hkEx
  let B' : Fin K → Fin M → ℝ := fun k m ↦ if k = kStar m then 1 else 0
  refine ⟨B', ⟨fun k m ↦ by dsimp only [B']; split_ifs <;> simp,
    fun m ↦ by simp [B'], hfeas.2.1, hfeas.2.2.2⟩, ?_⟩
  simp only [jspaThroughput_apply]; refine Finset.sum_le_sum fun m _ ↦ ?_
  have hr_max : ∀ k : Fin K, df * Real.logb 2 (1 + p k m * γ k m) ≤
      df * Real.logb 2 (1 + p (kStar m) m * γ (kStar m) m) := fun k ↦
    rate_le_rate_of_mul_le hdf (mul_nonneg (hfeas.2.2.2 k m) (hγ k m)) (hkStar m k)
  have hr_nn := rate_nonneg_of_nonneg hdf (hfeas.2.2.2 (kStar m) m) (hγ (kStar m) m)
  calc ∑ k : Fin K, B k m * (df * Real.logb 2 (1 + p k m * γ k m))
      ≤ ∑ k : Fin K, B k m * (df * Real.logb 2 (1 + p (kStar m) m * γ (kStar m) m)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hr_max k) (hfeas.2.2.1 k m)
    _ = (∑ k : Fin K, B k m) * (df * Real.logb 2 (1 + p (kStar m) m * γ (kStar m) m)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (df * Real.logb 2 (1 + p (kStar m) m * γ (kStar m) m)) :=
        mul_le_mul_of_nonneg_right (hfeas.1 m) hr_nn
    _ = ∑ k : Fin K, B' k m * (df * Real.logb 2 (1 + p k m * γ k m)) := by simp [B']

/-- **Exactness of continuous subcarrier relaxation**: the supremum throughput over discrete
allocations equals the supremum throughput over continuously relaxed allocations. -/
theorem sSup_discreteJSPA_eq_sSup_relaxedJSPA {K M : ℕ} (hK : 0 < K) {df : ℝ}
    (hdf : 0 ≤ df) {γ : Fin K → Fin M → ℝ} (hγ : ∀ k m, 0 ≤ γ k m) {P : Fin K → ℝ}
    (hP : ∀ k, 0 ≤ P k) :
    sSup {v : ℝ | ∃ B p, DiscreteJSPAFeasible P B p ∧ v = jspaThroughput df γ B p} =
      sSup {v : ℝ | ∃ B p, RelaxedJSPAFeasible P B p ∧ v = jspaThroughput df γ B p} := by
  let Sdisc : Set ℝ := {v : ℝ | ∃ B p, DiscreteJSPAFeasible P B p ∧ v = jspaThroughput df γ B p}
  let Srel : Set ℝ := {v : ℝ | ∃ B p, RelaxedJSPAFeasible P B p ∧ v = jspaThroughput df γ B p}
  have hsub : Sdisc ⊆ Srel := by rintro v ⟨B, p, hfeas, rfl⟩; exact ⟨B, p, hfeas.toRelaxed, rfl⟩
  have hdiscNe : Sdisc.Nonempty := ⟨_, ⟨fun k _ ↦ if k = ⟨0, hK⟩ then 1 else 0, fun _ _ ↦ 0,
    ⟨fun k _ ↦ by dsimp only; split_ifs <;> simp, fun _ ↦ by simp,
      fun k ↦ by simpa using hP k, fun _ _ ↦ le_rfl⟩, rfl⟩⟩
  have hrelBdd : BddAbove Srel := ⟨∑ m : Fin M, ∑ k : Fin K, df * Real.logb 2 (1 + P k * γ k m),
    fun v ⟨B, p, hfeas, hv⟩ ↦ hv ▸ Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun k _ ↦ by
      have hB1 := (Finset.single_le_sum (fun k' _ ↦ hfeas.2.2.1 k' m)
        (Finset.mem_univ k)).trans (hfeas.1 m)
      have hpP := (Finset.single_le_sum (fun m' _ ↦ hfeas.2.2.2 k m')
        (Finset.mem_univ m)).trans (hfeas.2.1 k)
      have hr_le := rate_le_rate_of_mul_le hdf (mul_nonneg (hfeas.2.2.2 k m) (hγ k m))
        (mul_le_mul_of_nonneg_right hpP (hγ k m))
      exact (mul_le_mul_of_nonneg_left hr_le (hfeas.2.2.1 k m)).trans
        ((mul_le_mul_of_nonneg_right hB1
          (rate_nonneg_of_nonneg hdf (hP k) (hγ k m))).trans (one_mul _).le)⟩
  refine le_antisymm (csSup_le_csSup hrelBdd hdiscNe hsub) (csSup_le (hdiscNe.mono hsub) ?_)
  rintro v ⟨B, p, hfeas, rfl⟩
  obtain ⟨B', hdisc', hle⟩ := exists_discreteJSPAFeasible_ge_of_relaxed hK hdf hγ hfeas
  exact hle.trans (le_csSup (hrelBdd.mono hsub) ⟨B', p, hdisc', rfl⟩)

/-! ### 3. Repaired Lagrangian, KKT Points, and MFCQ Necessity (Section IV-C) -/

/-- Repaired Lagrangian function for the relaxed joint subcarrier and power allocation problem,
correcting the summation indices in the per-user power budget multiplier sum
$\sum_{k=1}^K \mu_k (\sum_{m=1}^M p_k^{(m)} - P_k)$. -/
def jspaLagrangian {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (B p : Fin K → Fin M → ℝ) (lam : Fin M → ℝ) (μ : Fin K → ℝ) (ρ ν : Fin K → Fin M → ℝ) : ℝ :=
  -jspaThroughput df γ B p + (∑ m : Fin M, lam m * (∑ k : Fin K, B k m - 1)) +
    (∑ k : Fin K, μ k * (∑ m : Fin M, p k m - P k)) -
    (∑ m : Fin M, ∑ k : Fin K, ρ k m * B k m) - (∑ m : Fin M, ∑ k : Fin K, ν k m * p k m)
/-- Definitional unfolding of `jspaLagrangian`. -/
theorem jspaLagrangian_def {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (B p : Fin K → Fin M → ℝ) (lam : Fin M → ℝ) (μ : Fin K → ℝ) (ρ ν : Fin K → Fin M → ℝ) :
    jspaLagrangian df γ P B p lam μ ρ ν = -jspaThroughput df γ B p +
      (∑ m : Fin M, lam m * (∑ k : Fin K, B k m - 1)) +
      (∑ k : Fin K, μ k * (∑ m : Fin M, p k m - P k)) -
      (∑ m : Fin M, ∑ k : Fin K, ρ k m * B k m) - (∑ m : Fin M, ∑ k : Fin K, ν k m * p k m) := rfl
@[simp, grind =] theorem jspaLagrangian_apply {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (B p : Fin K → Fin M → ℝ) (lam : Fin M → ℝ) (μ : Fin K → ℝ)
    (ρ ν : Fin K → Fin M → ℝ) : jspaLagrangian df γ P B p lam μ ρ ν = -jspaThroughput df γ B p +
      (∑ m : Fin M, lam m * (∑ k : Fin K, B k m - 1)) +
      (∑ k : Fin K, μ k * (∑ m : Fin M, p k m - P k)) -
      (∑ m : Fin M, ∑ k : Fin K, ρ k m * B k m) - (∑ m : Fin M, ∑ k : Fin K, ν k m * p k m) := rfl

private lemma double_sum_ite_eq {K M : ℕ} (k₀ : Fin K) (m₀ : Fin M)
    (f : ℝ → ℝ) (g : Fin K → Fin M → ℝ) (x : ℝ) :
    (∑ m : Fin M, ∑ k : Fin K, if k = k₀ ∧ m = m₀ then f x else g k m) =
      f x + ∑ m : Fin M, ∑ k : Fin K, if k = k₀ ∧ m = m₀ then 0 else g k m := by
  have h1 : ∀ m k, (if k = k₀ ∧ m = m₀ then f x else g k m) =
      (if m = m₀ then if k = k₀ then f x else 0 else 0) +
        (if k = k₀ ∧ m = m₀ then 0 else g k m) := fun m k ↦ by
    by_cases hk : k = k₀ <;> by_cases hm : m = m₀ <;> simp [hk, hm]
  simp_rw [h1, Finset.sum_add_distrib]; simp

private lemma double_sum_mul_ite_eq {K M : ℕ} (k₀ : Fin K) (m₀ : Fin M)
    (w A : Fin K → Fin M → ℝ) (x : ℝ) :
    (∑ m : Fin M, ∑ k : Fin K, w k m * (if k = k₀ ∧ m = m₀ then x else A k m)) =
      w k₀ m₀ * x + ∑ m : Fin M, ∑ k : Fin K, w k m * (if k = k₀ ∧ m = m₀ then 0 else A k m) := by
  have hs : ∀ y m k, w k m * (if k = k₀ ∧ m = m₀ then y else A k m) =
      if k = k₀ ∧ m = m₀ then w k₀ m₀ * y else w k m * A k m := fun y m k ↦ by
    split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> rfl
  simp_rw [hs x, hs 0, mul_zero]; exact double_sum_ite_eq k₀ m₀ _ _ x

private lemma sum_outer_ite_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (u c : α → ℝ) (A : α → β → ℝ) (x : ℝ)
    (a₀ : α) (b₀ : β) :
    (∑ a : α, u a * ((∑ b : β, if a = a₀ ∧ b = b₀ then x else A a b) - c a)) =
      u a₀ * x + ∑ a : α, u a * ((∑ b : β, if a = a₀ ∧ b = b₀ then 0 else A a b) - c a) := by
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  have hsub : ∀ a : α, u a * ((∑ b : β, if a = a₀ ∧ b = b₀ then x else A a b) - c a) -
      u a * ((∑ b : β, if a = a₀ ∧ b = b₀ then 0 else A a b) - c a) =
      if a = a₀ then u a₀ * x else 0 := fun a ↦ by
    by_cases ha : a = a₀
    · subst ha
      have hsum : (∑ b : β, if a = a ∧ b = b₀ then x else A a b) -
          (∑ b : β, if a = a ∧ b = b₀ then 0 else A a b) = x := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_eq_single b₀ (fun b _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ b₀) h)).trans (by simp)
      rw [show u a * ((∑ b : β, if a = a ∧ b = b₀ then x else A a b) - c a) -
          u a * ((∑ b : β, if a = a ∧ b = b₀ then 0 else A a b) - c a) =
          u a * ((∑ b : β, if a = a ∧ b = b₀ then x else A a b) -
          ∑ b : β, if a = a ∧ b = b₀ then 0 else A a b) by ring, hsum]; simp
    · simp [ha]
  simp [hsub]

/-- Partial derivative of the repaired Lagrangian with respect to subcarrier allocation weight
`B k₀ m₀`. -/
theorem hasDerivAt_jspaLagrangian_B {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (B p : Fin K → Fin M → ℝ) (lam : Fin M → ℝ) (μ : Fin K → ℝ)
    (ρ ν : Fin K → Fin M → ℝ) (k₀ : Fin K) (m₀ : Fin M) :
    HasDerivAt (fun b : ℝ ↦ jspaLagrangian df γ P
        (fun k m ↦ if k = k₀ ∧ m = m₀ then b else B k m) p lam μ ρ ν)
      (-df * Real.logb 2 (1 + p k₀ m₀ * γ k₀ m₀) + lam m₀ - ρ k₀ m₀) (B k₀ m₀) := by
  let B0 : Fin K → Fin M → ℝ := fun k m ↦ if k = k₀ ∧ m = m₀ then 0 else B k m
  rw [show (fun b : ℝ ↦ jspaLagrangian df γ P
      (fun k m ↦ if k = k₀ ∧ m = m₀ then b else B k m) p lam μ ρ ν) =
      fun b : ℝ ↦ (-df * Real.logb 2 (1 + p k₀ m₀ * γ k₀ m₀) + lam m₀ - ρ k₀ m₀) * b +
        jspaLagrangian df γ P B0 p lam μ ρ ν from funext fun b ↦ by
    have htp : jspaThroughput df γ (fun k m ↦ if k = k₀ ∧ m = m₀ then b else B k m) p =
        (df * Real.logb 2 (1 + p k₀ m₀ * γ k₀ m₀)) * b + jspaThroughput df γ B0 p := by
      simpa only [jspaThroughput_apply, B0, mul_comm] using double_sum_mul_ite_eq k₀ m₀
        (fun k m ↦ df * Real.logb 2 (1 + p k m * γ k m)) B b
    have hlam := by simpa [B0, and_comm] using
      sum_outer_ite_eq lam (fun _ ↦ 1) (fun m k ↦ B k m) b m₀ k₀
    have hrho := double_sum_mul_ite_eq k₀ m₀ ρ B b
    simp only [jspaLagrangian_apply, htp, hlam, hrho, B0]; ring]
  simpa using ((hasDerivAt_id (B k₀ m₀)).const_mul
    (-df * Real.logb 2 (1 + p k₀ m₀ * γ k₀ m₀) + lam m₀ - ρ k₀ m₀)).add_const
    (jspaLagrangian df γ P B0 p lam μ ρ ν)

/-- Partial derivative of the repaired Lagrangian with respect to transmit power `p k₀ m₀`
whenever `1 + p k₀ m₀ * γ k₀ m₀ ≠ 0`. -/
theorem hasDerivAt_jspaLagrangian_p {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (B p : Fin K → Fin M → ℝ) (lam : Fin M → ℝ) (μ : Fin K → ℝ)
    (ρ ν : Fin K → Fin M → ℝ) (k₀ : Fin K) (m₀ : Fin M)
    (hpos : 1 + p k₀ m₀ * γ k₀ m₀ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ jspaLagrangian df γ P B
        (fun k m ↦ if k = k₀ ∧ m = m₀ then x else p k m) lam μ ρ ν)
      (-(df * γ k₀ m₀ * B k₀ m₀) / (Real.log 2 * (1 + p k₀ m₀ * γ k₀ m₀)) +
        μ k₀ - ν k₀ m₀) (p k₀ m₀) := by
  let p0 : Fin K → Fin M → ℝ := fun k m ↦ if k = k₀ ∧ m = m₀ then 0 else p k m
  let C : ℝ := (∑ m : Fin M, lam m * (∑ k : Fin K, B k m - 1)) +
    (∑ k : Fin K, μ k * (∑ m : Fin M, p0 k m - P k)) -
    (∑ m : Fin M, ∑ k : Fin K, ρ k m * B k m) - (∑ m : Fin M, ∑ k : Fin K, ν k m * p0 k m) -
    (∑ m : Fin M, ∑ k : Fin K, if k = k₀ ∧ m = m₀ then 0
      else B k m * (df * Real.logb 2 (1 + p k m * γ k m)))
  have hfun : (fun x : ℝ ↦ jspaLagrangian df γ P B
      (fun k m ↦ if k = k₀ ∧ m = m₀ then x else p k m) lam μ ρ ν) =
      fun x : ℝ ↦ -(B k₀ m₀ * (df * Real.logb 2 (1 + x * γ k₀ m₀))) +
        (μ k₀ - ν k₀ m₀) * x + C := by
    ext x
    have hsplit : ∀ m k,
        B k m * (df * Real.logb 2 (1 + (if k = k₀ ∧ m = m₀ then x else p k m) * γ k m)) =
          if k = k₀ ∧ m = m₀ then B k₀ m₀ * (df * Real.logb 2 (1 + x * γ k₀ m₀))
          else B k m * (df * Real.logb 2 (1 + p k m * γ k m)) := fun m k ↦ by
      split_ifs with h <;> [rcases h with ⟨rfl, rfl⟩; skip] <;> rfl
    have htp : jspaThroughput df γ B (fun k m ↦ if k = k₀ ∧ m = m₀ then x else p k m) =
        B k₀ m₀ * (df * Real.logb 2 (1 + x * γ k₀ m₀)) +
          ∑ m : Fin M, ∑ k : Fin K, if k = k₀ ∧ m = m₀ then 0
            else B k m * (df * Real.logb 2 (1 + p k m * γ k m)) := by
      simp_rw [jspaThroughput_apply, hsplit]
      exact double_sum_ite_eq k₀ m₀ (fun t ↦ B k₀ m₀ * (df * Real.logb 2 (1 + t * γ k₀ m₀)))
        (fun k m ↦ B k m * (df * Real.logb 2 (1 + p k m * γ k m))) x
    have hmu := sum_outer_ite_eq μ P p x k₀ m₀; have hnu := double_sum_mul_ite_eq k₀ m₀ ν p x
    simp only [jspaLagrangian_apply, htp, hmu, hnu, C, p0]; ring
  rw [hfun]
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x * γ k₀ m₀))
      (γ k₀ m₀ / (1 + p k₀ m₀ * γ k₀ m₀)) (p k₀ m₀) := by
    simpa using (((hasDerivAt_id (p k₀ m₀)).mul_const (γ k₀ m₀)).const_add 1).log hpos
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hrate : HasDerivAt (fun x : ℝ ↦ -(B k₀ m₀ * (df * Real.logb 2 (1 + x * γ k₀ m₀))))
      (-(df * γ k₀ m₀ * B k₀ m₀) / (Real.log 2 * (1 + p k₀ m₀ * γ k₀ m₀))) (p k₀ m₀) := by
    simp only [Real.logb]
    convert ((((hlog.div_const (Real.log 2)).const_mul df).const_mul (B k₀ m₀)).neg) using 1
    field_simp
  have hlin : HasDerivAt (fun x : ℝ ↦ (μ k₀ - ν k₀ m₀) * x) (μ k₀ - ν k₀ m₀) (p k₀ m₀) := by
    simpa using (hasDerivAt_id (p k₀ m₀)).const_mul (μ k₀ - ν k₀ m₀)
  convert (hrate.add hlin).add_const C using 1; ring

/-- Karush–Kuhn–Tucker optimality conditions for the relaxed joint subcarrier and power
allocation problem, encoding stationarity, complementary slackness, primal feasibility, and dual
nonnegativity. -/
def IsJSPAKKTPoint {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (B p : Fin K → Fin M → ℝ) (lam : Fin M → ℝ) (μ : Fin K → ℝ)
    (ρ ν : Fin K → Fin M → ℝ) : Prop :=
  (∀ k m, -df * Real.logb 2 (1 + p k m * γ k m) + lam m = ρ k m) ∧
    (∀ k m, -(df * γ k m * B k m) / (Real.log 2 * (1 + p k m * γ k m)) + μ k = ν k m) ∧
    (∀ m, lam m * (∑ k : Fin K, B k m - 1) = 0) ∧
    (∀ k, μ k * (∑ m : Fin M, p k m - P k) = 0) ∧
    (∀ k m, ρ k m * B k m = 0) ∧ (∀ k m, ν k m * p k m = 0) ∧ RelaxedJSPAFeasible P B p ∧
    (∀ m, 0 ≤ lam m) ∧ (∀ k, 0 ≤ μ k) ∧ (∀ k m, 0 ≤ ρ k m) ∧ (∀ k m, 0 ≤ ν k m)
/-- Definitional unfolding of `IsJSPAKKTPoint`. -/
theorem isJSPAKKTPoint_def {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (B p : Fin K → Fin M → ℝ) (lam : Fin M → ℝ) (μ : Fin K → ℝ) (ρ ν : Fin K → Fin M → ℝ) :
    IsJSPAKKTPoint df γ P B p lam μ ρ ν =
      ((∀ k m, -df * Real.logb 2 (1 + p k m * γ k m) + lam m = ρ k m) ∧
        (∀ k m, -(df * γ k m * B k m) / (Real.log 2 * (1 + p k m * γ k m)) + μ k = ν k m) ∧
        (∀ m, lam m * (∑ k : Fin K, B k m - 1) = 0) ∧ (∀ k, μ k * (∑ m : Fin M, p k m - P k) = 0) ∧
        (∀ k m, ρ k m * B k m = 0) ∧ (∀ k m, ν k m * p k m = 0) ∧ RelaxedJSPAFeasible P B p ∧
        (∀ m, 0 ≤ lam m) ∧ (∀ k, 0 ≤ μ k) ∧ (∀ k m, 0 ≤ ρ k m) ∧ (∀ k m, 0 ≤ ν k m)) := rfl
@[simp, grind =] theorem isJSPAKKTPoint_iff {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (B p : Fin K → Fin M → ℝ) (lam : Fin M → ℝ) (μ : Fin K → ℝ)
    (ρ ν : Fin K → Fin M → ℝ) : IsJSPAKKTPoint df γ P B p lam μ ρ ν ↔
      (∀ k m, -df * Real.logb 2 (1 + p k m * γ k m) + lam m = ρ k m) ∧
        (∀ k m, -(df * γ k m * B k m) / (Real.log 2 * (1 + p k m * γ k m)) + μ k = ν k m) ∧
        (∀ m, lam m * (∑ k : Fin K, B k m - 1) = 0) ∧ (∀ k, μ k * (∑ m : Fin M, p k m - P k) = 0) ∧
        (∀ k m, ρ k m * B k m = 0) ∧ (∀ k m, ν k m * p k m = 0) ∧ RelaxedJSPAFeasible P B p ∧
        (∀ m, 0 ≤ lam m) ∧ (∀ k, 0 ≤ μ k) ∧ (∀ k m, 0 ≤ ρ k m) ∧ (∀ k m, 0 ≤ ν k m) := Iff.rfl

/-- Extract the subcarrier allocation coordinate `B k m` from a point in
`EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))`. -/
def jspaVarB {K M : ℕ} (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M)))
    (k : Fin K) (m : Fin M) : ℝ := x (Sum.inl (k, m))
/-- Definitional unfolding of `jspaVarB`. -/
theorem jspaVarB_def {K M : ℕ} (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M)))
    (k : Fin K) (m : Fin M) : jspaVarB x k m = x (Sum.inl (k, m)) := rfl
@[simp, grind =] theorem jspaVarB_apply {K M : ℕ}
    (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) (k : Fin K) (m : Fin M) :
    jspaVarB x k m = x (Sum.inl (k, m)) := rfl

/-- Extract the power allocation coordinate `p k m` from a point in
`EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))`. -/
def jspaVarP {K M : ℕ} (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M)))
    (k : Fin K) (m : Fin M) : ℝ := x (Sum.inr (k, m))
/-- Definitional unfolding of `jspaVarP`. -/
theorem jspaVarP_def {K M : ℕ} (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M)))
    (k : Fin K) (m : Fin M) : jspaVarP x k m = x (Sum.inr (k, m)) := rfl
@[simp, grind =] theorem jspaVarP_apply {K M : ℕ}
    (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) (k : Fin K) (m : Fin M) :
    jspaVarP x k m = x (Sum.inr (k, m)) := rfl

/-- Pack `(B, p)` into a point of `EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))`. -/
def jspaVec {K M : ℕ} (B p : Fin K → Fin M → ℝ) :
    EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M)) :=
  WithLp.toLp 2 (Sum.elim (fun km ↦ B km.1 km.2) (fun km ↦ p km.1 km.2))
/-- Definitional unfolding of `jspaVec`. -/
theorem jspaVec_def {K M : ℕ} (B p : Fin K → Fin M → ℝ) :
    jspaVec B p = WithLp.toLp 2 (Sum.elim (fun km ↦ B km.1 km.2) (fun km ↦ p km.1 km.2)) := rfl
@[simp, grind =] theorem jspaVec_apply_inl {K M : ℕ} (B p : Fin K → Fin M → ℝ)
    (k : Fin K) (m : Fin M) : jspaVec B p (Sum.inl (k, m)) = B k m := rfl
@[simp, grind =] theorem jspaVec_apply_inr {K M : ℕ} (B p : Fin K → Fin M → ℝ)
    (k : Fin K) (m : Fin M) : jspaVec B p (Sum.inr (k, m)) = p k m := rfl
@[simp] theorem jspaVarB_jspaVec {K M : ℕ} (B p : Fin K → Fin M → ℝ) :
    jspaVarB (jspaVec B p) = B := rfl
@[simp] theorem jspaVarP_jspaVec {K M : ℕ} (B p : Fin K → Fin M → ℝ) :
    jspaVarP (jspaVec B p) = p := rfl

/-- Nonlinear programming formulation of the relaxed joint subcarrier and power allocation problem
over `EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))`, minimizing negative throughput
subject to subcarrier simplex, user power budget, and coordinate nonnegativity constraints. -/
def jspaNonlinearProgram {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ) :
    Optimization.NonlinearProgram
      (EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) Empty
      ((Fin M ⊕ Fin K) ⊕ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) where
  obj x := -jspaThroughput df γ (jspaVarB x) (jspaVarP x)
  eqCon := Empty.elim
  ineqCon
    | Sum.inl (Sum.inl m) => fun x ↦ 1 - ∑ k : Fin K, jspaVarB x k m
    | Sum.inl (Sum.inr k) => fun x ↦ P k - ∑ m : Fin M, jspaVarP x k m
    | Sum.inr (Sum.inl (k, m)) => fun x ↦ jspaVarB x k m
    | Sum.inr (Sum.inr (k, m)) => fun x ↦ jspaVarP x k m
/-- Definitional unfolding of `jspaNonlinearProgram`. -/
theorem jspaNonlinearProgram_def {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ) :
    jspaNonlinearProgram df γ P =
      { obj := fun x ↦ -jspaThroughput df γ (jspaVarB x) (jspaVarP x), eqCon := Empty.elim
        ineqCon := fun
          | Sum.inl (Sum.inl m) => fun x ↦ 1 - ∑ k : Fin K, jspaVarB x k m
          | Sum.inl (Sum.inr k) => fun x ↦ P k - ∑ m : Fin M, jspaVarP x k m
          | Sum.inr (Sum.inl (k, m)) => fun x ↦ jspaVarB x k m
          | Sum.inr (Sum.inr (k, m)) => fun x ↦ jspaVarP x k m } := rfl
@[simp, grind =] theorem jspaNonlinearProgram_obj {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) :
    (jspaNonlinearProgram df γ P).obj x = -jspaThroughput df γ (jspaVarB x) (jspaVarP x) := rfl
@[simp, grind =] theorem jspaNonlinearProgram_ineqCon_subcarrier {K M : ℕ} (df : ℝ)
    (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ) (m : Fin M)
    (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) :
    (jspaNonlinearProgram df γ P).ineqCon (Sum.inl (Sum.inl m)) x =
      1 - ∑ k : Fin K, jspaVarB x k m := rfl
@[simp, grind =] theorem jspaNonlinearProgram_ineqCon_power {K M : ℕ} (df : ℝ)
    (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ) (k : Fin K)
    (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) :
    (jspaNonlinearProgram df γ P).ineqCon (Sum.inl (Sum.inr k)) x =
      P k - ∑ m : Fin M, jspaVarP x k m := rfl
@[simp, grind =] theorem jspaNonlinearProgram_ineqCon_nonnegB {K M : ℕ} (df : ℝ)
    (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ) (k : Fin K) (m : Fin M)
    (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) :
    (jspaNonlinearProgram df γ P).ineqCon (Sum.inr (Sum.inl (k, m))) x = jspaVarB x k m := rfl
@[simp, grind =] theorem jspaNonlinearProgram_ineqCon_nonnegP {K M : ℕ} (df : ℝ)
    (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ) (k : Fin K) (m : Fin M)
    (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) :
    (jspaNonlinearProgram df γ P).ineqCon (Sum.inr (Sum.inr (k, m))) x = jspaVarP x k m := rfl

/-- Equivalence between nonlinear program feasibility of `jspaNonlinearProgram` and
`RelaxedJSPAFeasible`. -/
theorem jspaNonlinearProgram_isFeasible_iff {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) :
    (jspaNonlinearProgram df γ P).IsFeasible x ↔
      RelaxedJSPAFeasible P (jspaVarB x) (jspaVarP x) := by
  simp only [Optimization.NonlinearProgram.isFeasible_iff, relaxedJSPAFeasible_iff]
  refine ⟨fun h ↦ ⟨fun m ↦ sub_nonneg.1 (h.2 (Sum.inl (Sum.inl m))),
    fun k ↦ sub_nonneg.1 (h.2 (Sum.inl (Sum.inr k))),
    fun k m ↦ h.2 (Sum.inr (Sum.inl (k, m))), fun k m ↦ h.2 (Sum.inr (Sum.inr (k, m)))⟩,
    fun ⟨hB1, hpP, hB0, hp0⟩ ↦ ⟨fun i ↦ Empty.elim i, fun j ↦ ?_⟩⟩
  rcases j with (m | k) | (⟨k, m⟩ | ⟨k, m⟩) <;>
    [exact sub_nonneg.2 (hB1 m); exact sub_nonneg.2 (hpP k); exact hB0 k m; exact hp0 k m]

private lemma hasFDerivAt_jspaNonlinearProgram_ineqCon {K M : ℕ} (df : ℝ)
    (γ : Fin K → Fin M → ℝ) (P : Fin K → ℝ)
    (j : (Fin M ⊕ Fin K) ⊕ ((Fin K × Fin M) ⊕ (Fin K × Fin M)))
    (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) :
    ∃ g' : StrongDual ℝ (EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))),
      HasFDerivAt ((jspaNonlinearProgram df γ P).ineqCon j) g' x ∧
        ContDiffAt ℝ 1 ((jspaNonlinearProgram df γ P).ineqCon j) x ∧
        ∀ d, g' d = match j with
          | Sum.inl (Sum.inl m) => -∑ k : Fin K, jspaVarB d k m
          | Sum.inl (Sum.inr k) => -∑ m : Fin M, jspaVarP d k m
          | Sum.inr (Sum.inl (k, m)) => jspaVarB d k m
          | Sum.inr (Sum.inr (k, m)) => jspaVarP d k m := by
  let projB := fun k m ↦ (EuclideanSpace.proj (Sum.inl (k, m)) :
    StrongDual ℝ (EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))))
  let projP := fun k m ↦ (EuclideanSpace.proj (Sum.inr (k, m)) :
    StrongDual ℝ (EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))))
  rcases j with (m | k) | (⟨k, m⟩ | ⟨k, m⟩)
  · exact ⟨-(∑ k : Fin K, projB k m),
      (HasFDerivAt.fun_sum fun k _ ↦ (projB k m).hasFDerivAt).const_sub 1,
      contDiffAt_const.sub (ContDiffAt.sum fun k _ ↦ (projB k m).contDiff.contDiffAt),
      fun d ↦ by simp [projB]⟩
  · exact ⟨-(∑ m : Fin M, projP k m),
      (HasFDerivAt.fun_sum fun m _ ↦ (projP k m).hasFDerivAt).const_sub (P k),
      contDiffAt_const.sub (ContDiffAt.sum fun m _ ↦ (projP k m).contDiff.contDiffAt),
      fun d ↦ by simp [projP]⟩
  · exact ⟨projB k m, (projB k m).hasFDerivAt, (projB k m).contDiff.contDiffAt,
      fun d ↦ by simp [projB]⟩
  · exact ⟨projP k m, (projP k m).hasFDerivAt, (projP k m).contDiff.contDiffAt,
      fun d ↦ by simp [projP]⟩

/-- **Mangasarian–Fromovitz Constraint Qualification (MFCQ)** for `jspaNonlinearProgram` whenever
`0 < K`, `0 < M`, and every user has strictly positive power budget `0 < P k`, verified via the
strictly interior Slater direction `dB k m = 1 / (2 * K) - B k m`,
`dP k m = P k / (2 * M) - p k m`. -/
theorem jspaNonlinearProgram_hasMFCQ {K M : ℕ} (hK : 0 < K) (hM : 0 < M) (df : ℝ)
    (γ : Fin K → Fin M → ℝ) {P : Fin K → ℝ} (hP : ∀ k, 0 < P k)
    (x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))) :
    (jspaNonlinearProgram df γ P).HasMFCQ x := by
  refine ⟨linearIndependent_empty_type, ?_⟩
  let d : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M)) :=
    jspaVec (fun k m ↦ 1 / (2 * (K : ℝ)) - jspaVarB x k m)
      (fun k m ↦ P k / (2 * (M : ℝ)) - jspaVarP x k m)
  refine ⟨d, fun i ↦ Empty.elim i, fun j hj ↦ ?_⟩
  rw [Optimization.NonlinearProgram.mem_activeSet_iff] at hj
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK; have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨g', hg', -, hgd⟩ := hasFDerivAt_jspaNonlinearProgram_ineqCon df γ P j x
  rw [hg'.fderiv, hgd d]
  have hsum_sub : ∀ {N : ℕ} (c : ℝ) (f : Fin N → ℝ),
      (∑ i, (c - f i)) = (N : ℝ) * c - ∑ i, f i := fun c f ↦ by
    simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rcases j with (m | k) | (⟨k, m⟩ | ⟨k, m⟩) <;> dsimp only
  · simp only [jspaNonlinearProgram_ineqCon_subcarrier] at hj
    have hdB : (∑ k : Fin K, (1 / (2 * (K : ℝ)) - jspaVarB x k m)) = -(1 / 2) := by
      rw [hsum_sub, show ∑ k : Fin K, jspaVarB x k m = 1 from by linarith]; field_simp; ring
    change -(∑ k : Fin K, (1 / (2 * (K : ℝ)) - jspaVarB x k m)) > 0; linarith
  · simp only [jspaNonlinearProgram_ineqCon_power] at hj
    have hdP : (∑ m : Fin M, (P k / (2 * (M : ℝ)) - jspaVarP x k m)) = -(P k / 2) := by
      rw [hsum_sub, show ∑ m : Fin M, jspaVarP x k m = P k from by linarith]; field_simp; ring
    change -(∑ m : Fin M, (P k / (2 * (M : ℝ)) - jspaVarP x k m)) > 0; linarith [hP k]
  · simp only [jspaNonlinearProgram_ineqCon_nonnegB] at hj
    change 0 < 1 / (2 * (K : ℝ)) - jspaVarB x k m; rw [hj, sub_zero]; positivity
  · simp only [jspaNonlinearProgram_ineqCon_nonnegP] at hj
    change 0 < P k / (2 * (M : ℝ)) - jspaVarP x k m
    rw [hj, sub_zero]; exact div_pos (hP k) (by positivity)

private lemma differentiableAt_jspaNonlinearProgram_obj {K M : ℕ} (df : ℝ)
    {γ : Fin K → Fin M → ℝ} (hγ : ∀ k m, 0 ≤ γ k m) (P : Fin K → ℝ)
    {x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))}
    (hp : ∀ k m, 0 ≤ jspaVarP x k m) :
    DifferentiableAt ℝ (jspaNonlinearProgram df γ P).obj x := by
  let projB := fun k m ↦ (EuclideanSpace.proj (Sum.inl (k, m)) :
    StrongDual ℝ (EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))))
  let projP := fun k m ↦ (EuclideanSpace.proj (Sum.inr (k, m)) :
    StrongDual ℝ (EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M))))
  rw [show (jspaNonlinearProgram df γ P).obj = fun y ↦ -∑ m : Fin M, ∑ k : Fin K,
      (projB k m y) * (df * (Real.log (1 + (projP k m y) * γ k m) * (Real.log 2)⁻¹)) from
    funext fun y ↦ by simp [jspaNonlinearProgram_obj, jspaThroughput_apply, Real.logb,
      div_eq_mul_inv, projB, projP]]
  refine DifferentiableAt.neg
    (DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun k _ ↦ ?_)
  have hpos : 1 + (projP k m x) * γ k m ≠ 0 := by
    have hpkm : 0 ≤ projP k m x := hp k m; have hγkm : 0 ≤ γ k m := hγ k m; positivity
  exact (projB k m).differentiableAt.mul
    ((((((projP k m).differentiableAt.mul_const (γ k m)).const_add 1).log hpos).mul_const
      (Real.log 2)⁻¹).const_mul df)

private lemma stationarity_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {x : E} (hL : HasFDerivAt L (0 : StrongDual ℝ E) x)
    (v : E) (f : ℝ → E) (hf : ∀ t, f t = x + t • v)
    {g : ℝ → ℝ} (hg_eq : ∀ t, L (f t) = g t) {g' : ℝ} (hg : HasDerivAt g g' 0) :
    g' = 0 := by
  have hγ : HasDerivAt f v 0 := by
    rw [funext hf]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hL' : HasFDerivAt L (0 : StrongDual ℝ E) (f 0) := by simpa [hf 0] using hL
  have h0 := hL'.comp_hasDerivAt 0 hγ
  change HasDerivAt (fun t ↦ L (f t)) 0 0 at h0; rw [funext hg_eq] at h0
  exact (h0.unique hg).symm

/-- **First-order KKT necessity via MFCQ**: any local maximizer `(B, p)` of the relaxed JSPA
throughput problem with `0 < K`, `0 < M`, `0 ≤ γ k m`, and `0 < P k` possesses Lagrange multipliers
`(lam, μ, ρ, ν)` forming an `IsJSPAKKTPoint`. -/
theorem exists_isJSPAKKTPoint_of_isLocalMaxOn {K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (df : ℝ) {γ : Fin K → Fin M → ℝ} (hγ : ∀ k m, 0 ≤ γ k m) {P : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) {B p : Fin K → Fin M → ℝ} (hfeas : RelaxedJSPAFeasible P B p)
    (hmax : IsLocalMaxOn
      (fun x ↦ jspaThroughput df γ (jspaVarB x) (jspaVarP x))
      (jspaNonlinearProgram df γ P).feasibleSet (jspaVec B p)) :
    ∃ (lam : Fin M → ℝ) (μ : Fin K → ℝ) (ρ ν : Fin K → Fin M → ℝ),
      IsJSPAKKTPoint df γ P B p lam μ ρ ν := by
  let prog := jspaNonlinearProgram df γ P
  let x : EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M)) := jspaVec B p
  have hx : prog.IsFeasible x :=
    (jspaNonlinearProgram_isFeasible_iff df γ P x).2 (by simpa [x] using hfeas)
  have hObj : DifferentiableAt ℝ prog.obj x :=
    differentiableAt_jspaNonlinearProgram_obj df hγ P (fun k m ↦ by simpa [x] using hfeas.2.2.2 k m)
  have hIneq : ∀ j, ContDiffAt ℝ 1 (prog.ineqCon j) x := fun j ↦
    (hasFDerivAt_jspaNonlinearProgram_ineqCon df γ P j x).choose_spec.2.1
  obtain ⟨μ_eq, lam_ineq, hkkt⟩ := prog.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ
    hx hmax.neg hObj (fun i ↦ Empty.elim i) hIneq (jspaNonlinearProgram_hasMFCQ hK hM df γ hP x)
  let lam : Fin M → ℝ := fun m ↦ lam_ineq (Sum.inl (Sum.inl m))
  let μ : Fin K → ℝ := fun k ↦ lam_ineq (Sum.inl (Sum.inr k))
  let ρ : Fin K → Fin M → ℝ := fun k m ↦ lam_ineq (Sum.inr (Sum.inl (k, m)))
  let ν : Fin K → Fin M → ℝ := fun k m ↦ lam_ineq (Sum.inr (Sum.inr (k, m)))
  have hL_fderiv : HasFDerivAt (fun y ↦ prog.lagrangian y μ_eq lam_ineq)
      (0 : StrongDual ℝ (EuclideanSpace ℝ ((Fin K × Fin M) ⊕ (Fin K × Fin M)))) x := by
    have hL := prog.hasFDerivAt_lagrangian (μ := μ_eq) (lam := lam_ineq)
      (h' := fun i ↦ Empty.elim i) hObj.hasFDerivAt (fun i ↦ Empty.elim i)
      (fun j ↦ ((hIneq j).differentiableAt one_ne_zero).hasFDerivAt)
    have hstat := hkkt.stationarity; simp only [Fintype.sum_empty, sub_zero] at hstat hL
    rwa [hstat] at hL
  have hL_eq : ∀ (B' p' : Fin K → Fin M → ℝ),
      prog.lagrangian (jspaVec B' p') μ_eq lam_ineq =
        jspaLagrangian df γ P B' p' lam μ ρ ν := fun B' p' ↦ by
    simp only [Optimization.NonlinearProgram.lagrangian_apply, prog, jspaNonlinearProgram_obj,
      jspaVarB_jspaVec, jspaVarP_jspaVec, Fintype.sum_empty, sub_zero, Fintype.sum_sum_type,
      Fintype.sum_prod_type, jspaNonlinearProgram_ineqCon_subcarrier,
      jspaNonlinearProgram_ineqCon_power, jspaNonlinearProgram_ineqCon_nonnegB,
      jspaNonlinearProgram_ineqCon_nonnegP, jspaLagrangian_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k m ↦ lam_ineq (Sum.inr (Sum.inl (k, m))) * B' k m),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k m ↦ lam_ineq (Sum.inr (Sum.inr (k, m))) * p' k m),
      show (∑ m : Fin M, lam m * (∑ k : Fin K, B' k m - 1)) =
        -(∑ m : Fin M, lam_ineq (Sum.inl (Sum.inl m)) * (1 - ∑ k : Fin K, B' k m)) from by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp [lam]; ring,
      show (∑ k : Fin K, μ k * (∑ m : Fin M, p' k m - P k)) =
        -(∑ k : Fin K, lam_ineq (Sum.inl (Sum.inr k)) * (P k - ∑ m : Fin M, p' k m)) from by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [μ]; ring]
    ring
  refine ⟨lam, μ, ρ, ν, fun k₀ m₀ ↦ ?_, fun k₀ m₀ ↦ ?_, fun m ↦ ?_, fun k ↦ ?_,
    fun k m ↦ hkkt.compl_slackness (Sum.inr (Sum.inl (k, m))),
    fun k m ↦ hkkt.compl_slackness (Sum.inr (Sum.inr (k, m))), hfeas,
    fun m ↦ hkkt.2.1 (Sum.inl (Sum.inl m)), fun k ↦ hkkt.2.1 (Sum.inl (Sum.inr k)),
    fun k m ↦ hkkt.2.1 (Sum.inr (Sum.inl (k, m))),
    fun k m ↦ hkkt.2.1 (Sum.inr (Sum.inr (k, m)))⟩
  · linarith [stationarity_of_line hL_fderiv (EuclideanSpace.single (Sum.inl (k₀, m₀)) (1 : ℝ)) _
      (fun t ↦ PiLp.ext fun idx ↦ by
        rcases idx with ⟨k, m⟩ | ⟨k, m⟩
        · by_cases hk : k = k₀ <;> by_cases hm : m = m₀ <;> simp [x, hk, hm]
        · simp [x]) (fun t ↦ hL_eq _ _)
      (((hasDerivAt_jspaLagrangian_B df γ P B p lam μ ρ ν k₀ m₀).comp_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).const_add (B k₀ m₀)) (add_zero _).symm).congr_deriv (mul_one _))]
  · have hpos : 1 + p k₀ m₀ * γ k₀ m₀ ≠ 0 := by
      have hp0 := hfeas.2.2.2 k₀ m₀; have hγ0 := hγ k₀ m₀; positivity
    linarith [stationarity_of_line hL_fderiv (EuclideanSpace.single (Sum.inr (k₀, m₀)) (1 : ℝ)) _
      (fun t ↦ PiLp.ext fun idx ↦ by
        rcases idx with ⟨k, m⟩ | ⟨k, m⟩
        · simp [x]
        · by_cases hk : k = k₀ <;> by_cases hm : m = m₀ <;> simp [x, hk, hm])
      (fun t ↦ hL_eq _ _)
      (((hasDerivAt_jspaLagrangian_p df γ P B p lam μ ρ ν k₀ m₀ hpos).comp_of_eq 0
        ((hasDerivAt_id (0 : ℝ)).const_add (p k₀ m₀)) (add_zero _).symm).congr_deriv (mul_one _))]
  · have hcs := hkkt.compl_slackness (Sum.inl (Sum.inl m))
    simp only [prog, jspaNonlinearProgram_ineqCon_subcarrier, x, jspaVarB_jspaVec] at hcs; linarith
  · have hcs := hkkt.compl_slackness (Sum.inl (Sum.inr k))
    simp only [prog, jspaNonlinearProgram_ineqCon_power, x, jspaVarP_jspaVec] at hcs; linarith

/-! ### 4. Combined KKT Conditions, Proposition 2, and Water-Filling (Section IV-C) -/

/-- Combined subcarrier KKT complementarity equation
$b_k^{(m)} \{ \Delta f \log_2(1 + p_k^{(m)} \gamma_k^{(m)}) - \lambda^{(m)} \} = 0$. -/
theorem isJSPAKKTPoint_combined_B_eq {K M : ℕ} {df : ℝ} {γ : Fin K → Fin M → ℝ}
    {P : Fin K → ℝ} {B p : Fin K → Fin M → ℝ} {lam : Fin M → ℝ} {μ : Fin K → ℝ}
    {ρ ν : Fin K → Fin M → ℝ} (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν)
    (k : Fin K) (m : Fin M) : B k m * (df * Real.logb 2 (1 + p k m * γ k m) - lam m) = 0 := by
  rcases hkkt with ⟨hstatB, -, -, -, hcompB, -⟩
  rw [show B k m * (df * Real.logb 2 (1 + p k m * γ k m) - lam m) =
      -((-df * Real.logb 2 (1 + p k m * γ k m) + lam m) * B k m) by ring, hstatB, hcompB, neg_zero]

/-- Combined subcarrier KKT dual inequality
$\Delta f \log_2(1 + p_k^{(m)} \gamma_k^{(m)}) - \lambda^{(m)} \le 0$. -/
theorem isJSPAKKTPoint_combined_B_le {K M : ℕ} {df : ℝ} {γ : Fin K → Fin M → ℝ}
    {P : Fin K → ℝ} {B p : Fin K → Fin M → ℝ} {lam : Fin M → ℝ} {μ : Fin K → ℝ}
    {ρ ν : Fin K → Fin M → ℝ} (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν)
    (k : Fin K) (m : Fin M) : df * Real.logb 2 (1 + p k m * γ k m) - lam m ≤ 0 := by
  rcases hkkt with ⟨hstatB, -, -, -, -, -, -, -, -, hρ, -⟩; linarith [hstatB k m, hρ k m]

/-- Combined power KKT complementarity equation
$p_k^{(m)} \{ \frac{\Delta f \gamma_k^{(m)} b_k^{(m)}}{\ln 2 (1 + p_k^{(m)} \gamma_k^{(m)})} -
\mu_k \} = 0$. -/
theorem isJSPAKKTPoint_combined_p_eq {K M : ℕ} {df : ℝ} {γ : Fin K → Fin M → ℝ}
    {P : Fin K → ℝ} {B p : Fin K → Fin M → ℝ} {lam : Fin M → ℝ} {μ : Fin K → ℝ}
    {ρ ν : Fin K → Fin M → ℝ} (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν)
    (k : Fin K) (m : Fin M) :
    p k m * (df * γ k m * B k m / (Real.log 2 * (1 + p k m * γ k m)) - μ k) = 0 := by
  rcases hkkt with ⟨-, hstatP, -, -, -, hcompP, -⟩
  rw [show p k m * (df * γ k m * B k m / (Real.log 2 * (1 + p k m * γ k m)) - μ k) =
      -((-(df * γ k m * B k m) / (Real.log 2 * (1 + p k m * γ k m)) + μ k) * p k m) by ring,
    hstatP, hcompP, neg_zero]

/-- Combined power KKT dual inequality
$\frac{\Delta f \gamma_k^{(m)} b_k^{(m)}}{\ln 2 (1 + p_k^{(m)} \gamma_k^{(m)})} - \mu_k \le 0$. -/
theorem isJSPAKKTPoint_combined_p_le {K M : ℕ} {df : ℝ} {γ : Fin K → Fin M → ℝ}
    {P : Fin K → ℝ} {B p : Fin K → Fin M → ℝ} {lam : Fin M → ℝ} {μ : Fin K → ℝ}
    {ρ ν : Fin K → Fin M → ℝ} (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν)
    (k : Fin K) (m : Fin M) :
    df * γ k m * B k m / (Real.log 2 * (1 + p k m * γ k m)) - μ k ≤ 0 := by
  rcases hkkt with ⟨-, hstatP, -, -, -, -, -, -, -, -, hν⟩
  have h := hstatP k m; rw [neg_div] at h; linarith [hν k m]

/-- Set $\mathcal{K}_m$ of users achieving the maximum received SNR product
$p_k^{(m)} \gamma_k^{(m)}$ on subcarrier `m`. -/
def optimalUserSet {K M : ℕ} (p γ : Fin K → Fin M → ℝ) (m : Fin M) : Set (Fin K) :=
  {k : Fin K | ∀ k' : Fin K, p k' m * γ k' m ≤ p k m * γ k m}
/-- Definitional unfolding of `optimalUserSet`. -/
theorem optimalUserSet_def {K M : ℕ} (p γ : Fin K → Fin M → ℝ) (m : Fin M) :
    optimalUserSet p γ m = {k : Fin K | ∀ k' : Fin K, p k' m * γ k' m ≤ p k m * γ k m} := rfl
@[simp, grind =] theorem mem_optimalUserSet_iff {K M : ℕ} (p γ : Fin K → Fin M → ℝ)
    (m : Fin M) (k : Fin K) :
    k ∈ optimalUserSet p γ m ↔ ∀ k' : Fin K, p k' m * γ k' m ≤ p k m * γ k m := Iff.rfl

/-- **Exclusive subcarrier allocation optimality**: at any KKT point with `0 < K`, `0 < df`, and
`0 ≤ γ k m`, for every subcarrier `m`:
1. `optimalUserSet p γ m` is nonempty;
2. every user `k ∈ optimalUserSet p γ m` achieves `df * Real.logb 2 (1 + p k m * γ k m) = lam m`;
3. every user `k ∉ optimalUserSet p γ m` receives zero allocation `B k m = 0`;
4. any exclusive binary selection `B_excl k m := if k = kStar m then 1 else 0` with
   `kStar m ∈ optimalUserSet p γ m` is discrete feasible and achieves exact per-subcarrier rate
   `lam m` and total throughput equal to `jspaThroughput df γ B p = ∑ m, lam m`. -/
theorem proposition2_exclusiveSubcarrierAllocation {K M : ℕ} (hK : 0 < K) {df : ℝ}
    (hdf : 0 < df) {γ : Fin K → Fin M → ℝ} (hγ : ∀ k m, 0 ≤ γ k m) {P : Fin K → ℝ}
    {B p : Fin K → Fin M → ℝ} {lam : Fin M → ℝ} {μ : Fin K → ℝ}
    {ρ ν : Fin K → Fin M → ℝ} (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν) :
    (∀ m, (optimalUserSet p γ m).Nonempty) ∧
      (∀ m, ∀ k ∈ optimalUserSet p γ m, df * Real.logb 2 (1 + p k m * γ k m) = lam m) ∧
      (∀ m, ∀ k ∉ optimalUserSet p γ m, B k m = 0) ∧
      (∀ kStar : Fin M → Fin K, (∀ m, kStar m ∈ optimalUserSet p γ m) →
        let B_excl : Fin K → Fin M → ℝ := fun k m ↦ if k = kStar m then 1 else 0
        DiscreteJSPAFeasible P B_excl p ∧
          (∀ m, ∑ k : Fin K, B_excl k m * (df * Real.logb 2 (1 + p k m * γ k m)) = lam m) ∧
          jspaThroughput df γ B_excl p = jspaThroughput df γ B p ∧
          jspaThroughput df γ B p = ∑ m : Fin M, lam m) := by
  have huniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rcases hkkt with ⟨hstatB, hstatP, hcompBsum, hcompPsum, hcompB, hcompP, hfeas, hlam, hμ, hρ, hν⟩
  have hkkt' : IsJSPAKKTPoint df γ P B p lam μ ρ ν :=
    ⟨hstatB, hstatP, hcompBsum, hcompPsum, hcompB, hcompP, hfeas, hlam, hμ, hρ, hν⟩
  have hopt_ne : ∀ m, (optimalUserSet p γ m).Nonempty := fun m ↦ by
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k ↦ p k m * γ k m) huniv
    exact ⟨k₀, fun k' ↦ hk₀ k' (Finset.mem_univ k')⟩
  have hopt_rate : ∀ m, ∀ k ∈ optimalUserSet p γ m,
      df * Real.logb 2 (1 + p k m * γ k m) = lam m := fun m k hk ↦ by
    rcases eq_or_lt_of_le (hlam m) with hlam0 | hlam_pos
    · have hle := isJSPAKKTPoint_combined_B_le hkkt' k m
      have hge := rate_nonneg_of_nonneg hdf.le (hfeas.2.2.2 k m) (hγ k m); linarith
    · have hsum1 : ∑ k' : Fin K, B k' m = 1 := by
        rcases mul_eq_zero.1 (hcompBsum m) with h0 | h0 <;> [exact absurd h0 hlam_pos.ne'; linarith]
      obtain ⟨k₀, hk₀_pos⟩ : ∃ k₀ : Fin K, 0 < B k₀ m := by
        by_contra hno; push Not at hno
        have hz := Finset.sum_eq_zero (fun k' (_ : k' ∈ Finset.univ) ↦
          le_antisymm (hno k') (hfeas.2.2.1 k' m)); linarith
      have hrate0 : df * Real.logb 2 (1 + p k₀ m * γ k₀ m) = lam m := by
        rcases mul_eq_zero.1 (isJSPAKKTPoint_combined_B_eq hkkt' k₀ m) with h0 | h0 <;>
          [exact absurd h0 hk₀_pos.ne'; linarith]
      have hle_opt := rate_le_rate_of_mul_le hdf.le
        (mul_nonneg (hfeas.2.2.2 k₀ m) (hγ k₀ m)) (hk k₀)
      linarith [isJSPAKKTPoint_combined_B_le hkkt' k m]
  have hnonopt_zero : ∀ m, ∀ k ∉ optimalUserSet p γ m, B k m = 0 := fun m k hk ↦ by
    rw [mem_optimalUserSet_iff] at hk; push Not at hk; obtain ⟨k', hk'⟩ := hk
    have hp0 : 0 ≤ p k m * γ k m := mul_nonneg (hfeas.2.2.2 k m) (hγ k m)
    have hlt_rate : df * Real.logb 2 (1 + p k m * γ k m) <
        df * Real.logb 2 (1 + p k' m * γ k' m) :=
      mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
        (Real.log_lt_log (by linarith) (by linarith)) (Real.log_pos one_lt_two)) hdf
    have hne : df * Real.logb 2 (1 + p k m * γ k m) - lam m ≠ 0 := by
      linarith [isJSPAKKTPoint_combined_B_le hkkt' k' m]
    exact (mul_eq_zero.1 (isJSPAKKTPoint_combined_B_eq hkkt' k m)).resolve_right hne
  refine ⟨hopt_ne, hopt_rate, hnonopt_zero, fun kStar hkStar ↦ ?_⟩
  let B_excl : Fin K → Fin M → ℝ := fun k m ↦ if k = kStar m then 1 else 0
  have hexcl_sub : ∀ m, ∑ k : Fin K, B_excl k m * (df * Real.logb 2 (1 + p k m * γ k m)) =
      lam m := fun m ↦ by simp [B_excl, hopt_rate m (kStar m) (hkStar m)]
  have hB_sub : ∀ m, ∑ k : Fin K, B k m * (df * Real.logb 2 (1 + p k m * γ k m)) =
      lam m := fun m ↦ by
    have ht : ∀ k : Fin K, B k m * (df * Real.logb 2 (1 + p k m * γ k m)) = B k m * lam m :=
      fun k ↦ by linarith [isJSPAKKTPoint_combined_B_eq hkkt' k m]
    simp_rw [ht, ← Finset.sum_mul]; linarith [hcompBsum m]
  exact ⟨⟨fun k m ↦ by dsimp only [B_excl]; split_ifs <;> simp,
      fun m ↦ by simp, hfeas.2.1, hfeas.2.2.2⟩, hexcl_sub,
    by simp only [jspaThroughput_apply]
       rw [Finset.sum_congr rfl fun m _ ↦ hexcl_sub m, Finset.sum_congr rfl fun m _ ↦ hB_sub m],
    by simp only [jspaThroughput_apply, hB_sub]⟩

/-- **Water-filling KKT power formula**: at any KKT point with `0 < γ k m` and `0 < μ k`, the
optimal power satisfies
$p_k^{(m)} = \max(0, \Delta f b_k^{(m)} / (\mu_k \ln 2) - 1 / \gamma_k^{(m)})$. -/
theorem isJSPAKKTPoint_waterFilling {K M : ℕ} {df : ℝ}
    {γ : Fin K → Fin M → ℝ} {P : Fin K → ℝ} {B p : Fin K → Fin M → ℝ}
    {lam : Fin M → ℝ} {μ : Fin K → ℝ} {ρ ν : Fin K → Fin M → ℝ}
    (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν) (k : Fin K) (m : Fin M)
    (hγ : 0 < γ k m) (hμ : 0 < μ k) :
    p k m = max 0 (df * B k m / (μ k * Real.log 2) - 1 / γ k m) := by
  rcases hkkt with ⟨-, hstatP, -, -, -, hcompP, hfeas, -, -, -, hν⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_lt_of_le (hfeas.2.2.2 k m) with hp0 | hp_pos
  · have hstat := hstatP k m; rw [← hp0, zero_mul, add_zero, mul_one, neg_div] at hstat
    have hmul : df * γ k m * B k m ≤ μ k * Real.log 2 :=
      (div_le_iff₀ hlog2).1 (by linarith [hν k m])
    rw [← hp0, max_eq_left (sub_nonpos.2 ((div_le_div_iff₀ (by positivity) hγ).2 (by linarith)))]
  · have hnu0 : ν k m = 0 := (mul_eq_zero.1 (hcompP k m)).resolve_right hp_pos.ne'
    have hstat := hstatP k m; rw [hnu0, neg_div] at hstat
    have hpos1 : 0 < 1 + p k m * γ k m := by positivity
    have hmul : df * γ k m * B k m = μ k * Real.log 2 * (1 + p k m * γ k m) := by
      have hdiv : df * γ k m * B k m / (Real.log 2 * (1 + p k m * γ k m)) = μ k := by linarith
      rw [div_eq_iff (by positivity)] at hdiv; linarith
    have hp_eq : p k m = df * B k m / (μ k * Real.log 2) - 1 / γ k m := by field_simp; linarith
    rw [hp_eq, max_eq_right (by linarith : 0 ≤ df * B k m / (μ k * Real.log 2) - 1 / γ k m)]

/-- **Binary water-filling optimality relation**: at any KKT point with binary subcarrier
indicator `B k m ∈ {0, 1}` and strictly positive transmit power `0 < p k m` (under `0 < df`,
`0 < γ k m`, `0 < μ k`), the subcarrier must be allocated (`B k m = 1`) and the marginal SNR
ratio equals $b_k^{(m)} / (\Delta f / (\mu_k \ln 2))$. -/
theorem isJSPAKKTPoint_binary_waterFilling {K M : ℕ} {df : ℝ} (hdf : 0 < df)
    {γ : Fin K → Fin M → ℝ} {P : Fin K → ℝ} {B p : Fin K → Fin M → ℝ}
    {lam : Fin M → ℝ} {μ : Fin K → ℝ} {ρ ν : Fin K → Fin M → ℝ}
    (hkkt : IsJSPAKKTPoint df γ P B p lam μ ρ ν) (k : Fin K) (m : Fin M)
    (hγ : 0 < γ k m) (hμ : 0 < μ k) (hbin : B k m = 0 ∨ B k m = 1) (hp : 0 < p k m) :
    B k m = 1 ∧
      γ k m * B k m / (1 + p k m * γ k m) = B k m / (df / (μ k * Real.log 2)) := by
  have hwf := isJSPAKKTPoint_waterFilling hkkt k m hγ hμ
  have hB1 : B k m = 1 := hbin.elim (fun h0 ↦ by
    rw [h0, mul_zero, zero_div, zero_sub, max_eq_left (neg_nonpos.2 (one_div_nonneg.2 hγ.le))]
      at hwf; linarith) id
  refine ⟨hB1, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 ≤ df * B k m / (μ k * Real.log 2) - 1 / γ k m := by
    by_contra hlt; push Not at hlt; rw [max_eq_left hlt.le] at hwf; linarith
  have hp_val : p k m = df / (μ k * Real.log 2) - 1 / γ k m := by
    rw [max_eq_right hpos, hB1, mul_one] at hwf; exact hwf
  rw [hB1, hp_val]; field_simp [hdf.ne']; ring

end

end Papers.arxiv_2512_18600
