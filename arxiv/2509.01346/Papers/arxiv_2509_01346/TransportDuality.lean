module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ozan Hur, "Robust Stochastic Outperformance
   under Kullback-Leibler Ambiguity", arXiv:2509.01346 (v1, 2025-09-01),
   https://arxiv.org/abs/2509.01346. Original paper copyright (c) 2025 Ozan Hur, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Robust Stochastic Outperformance and One-Dimensional Optimal Transport Duality

This module formalizes the problem formulation of robust stochastic outperformance under
Kullback-Leibler ambiguity and the one-dimensional optimal-transport duality representation of the
worst-case outperformance probability, proved under standard Lean axioms.

Given a benchmark probability law `P` on `ℝ` with cumulative distribution function `F = cdf P` and
a competing probability law `Q` on `ℝ` with cumulative distribution function `G = cdf Q`, the
adversarial (minimal) probability `T(P, Q)` that `Y > X` across all couplings `γ ∈ Π(P, Q)` is an
optimal-transport cost for the lower-semicontinuous indicator cost `c(x, y) = I_{y > x}`. We prove
primal attainment of an optimal coupling, the exact one-dimensional dual representation
`T(P, Q) = ⨆ a : ℝ, (cdf P a - cdf Q a)`, attainment of the supremum over `a ∈ ℝ` when `cdf Q` is
continuous and `0 < T(P, Q)`, and the interchange of suprema for the Kullback-Leibler robust
outperformance value `V_ε(P)`.

## Main declarations

* `Papers.arxiv_2509_01346.IsOutperformingRV`: strict stochastic outperformance
  `1 / 2 < P.real {ω | X ω < Y ω}` for real random variables `X, Y`.
* `Papers.arxiv_2509_01346.outperfEvent`, `Papers.arxiv_2509_01346.outperfCost`,
  `Papers.arxiv_2509_01346.couplingOutperfProb`,
  `Papers.arxiv_2509_01346.IsOutperformingCoupling`: the strict outperformance region
  `{(x, y) | x < y}`, its `ℝ≥0∞` indicator transport cost, the joint outperformance probability,
  and the `1 / 2` coupling dominance criterion.
* `Papers.arxiv_2509_01346.klBall`: the Kullback-Leibler ambiguity ball `𝒬_ε(P)` of probability
  measures `Q ≪ P` satisfying `klDiv Q P ≤ ENNReal.ofReal ε`, together with
  `klBall_zero_eq_singleton`.
* `Papers.arxiv_2509_01346.transportOutperf`: the worst-case coupling outperformance probability
  `T(P, Q) = (transportCost outperfCost P Q).toReal`.
* `Papers.arxiv_2509_01346.robustOutperfVal`,
  `Papers.arxiv_2509_01346.IsRobustlyOutperforming`: the max-min robust outperformance value
  `V_ε(P) = sSup (transportOutperf P '' klBall P ε)` and the criterion `1 / 2 < V_ε(P)`.
* `Papers.arxiv_2509_01346.exists_isCoupling_couplingOutperfProb_eq_transportOutperf`: primal
  attainment of a worst-case coupling `γ ∈ Π(P, Q)` achieving `T(P, Q)`.
* `Papers.arxiv_2509_01346.transportOutperf_eq_iSup_cdf_sub`,
  `Papers.arxiv_2509_01346.transportOutperf_eq_sSup_cdf_sub`: the one-dimensional dual formula
  `T(P, Q) = ⨆ a : ℝ, (cdf P a - cdf Q a)`.
* `Papers.arxiv_2509_01346.exists_cdf_sub_eq_transportOutperf_of_continuous`: attainment of the
  dual threshold `a ∈ ℝ` when `cdf Q` is continuous and `0 < transportOutperf P Q`.
* `Papers.arxiv_2509_01346.robustOutperfVal_eq_iSup_klBall_iSup_cdf_sub`,
  `Papers.arxiv_2509_01346.robustOutperfVal_eq_iSup_sSup_klBall_cdf_sub`,
  `Papers.arxiv_2509_01346.robustOutperfVal_eq_iSup_cdf_sub_sInf_klBall`: the dual supremum
  interchange reducing `V_ε(P)` to the inner CDF minimization problem at each threshold `a ∈ ℝ`.

## Source correspondence

* Section 1:
  - Display `(1)` (stochastic outperformance): `IsOutperformingRV`, `IsOutperformingCoupling`,
    `isOutperformingRV_iff_couplingOutperfProb`.
  - Equation `(2)`: `klBall`, `mem_klBall_iff_klDiv_le`,
    `toReal_klDiv_eq_integral_llr_of_mem_klBall`, `klBall_zero_eq_singleton`.
  - Equation `(3)` of Section 1: `transportOutperf`,
    `transportOutperf_eq_sInf`, `transportOutperf_eq_sInf_integral`, `robustOutperfVal`,
    `IsRobustlyOutperforming`, `isRobustlyOutperforming_iff_exists`.
* Section 2:
  - Proposition 2.1:
    `exists_isCoupling_couplingOutperfProb_eq_transportOutperf`,
    `iInf_indicator_Iic_add_outperfCost`, `transportOutperf_eq_iSup_cdf_sub`,
    `transportOutperf_eq_sSup_cdf_sub`, `exists_cdf_sub_eq_transportOutperf_of_continuous`.
  - Equation `\label{eq:dual}` (interchange of maximization):
    `robustOutperfVal_eq_iSup_klBall_iSup_cdf_sub`,
    `robustOutperfVal_eq_iSup_iSup_klBall_cdf_sub`,
    `robustOutperfVal_eq_iSup_sSup_klBall_cdf_sub`,
    `robustOutperfVal_eq_iSup_cdf_sub_sInf_klBall`.

## Formalization Notes

* In `arXiv:2509.01346v1`, Proposition 2.1 writes the one-dimensional dual
  representation of `T(P, Q)` for arbitrary `P, Q ∈ 𝒫(ℝ)` as `\max_{a \in \mathbb{R}} [F(a) - G(a)]`
  and similarly writes `\max_{a \in \mathbb{R}}` in `\label{eq:dual}`. While Kantorovich duality
  attains its dual value over general measurable potentials, restricting to right-continuous closed
  half-line indicators `I_{(-∞, a]}` yields the supremum `⨆ a : ℝ, (cdf P a - cdf Q a)` in full
  generality: when `Q` has an atom, `-cdf Q` is lower semicontinuous rather than upper
  semicontinuous, so `cdf P a - cdf Q a` may approach `T(P, Q)` only from the left without
  attaining it (see `not_exists_cdf_sub_eq_transportOutperf_uniform_dirac` for `P = Uniform(0, 1)`
  and `Q = δ_1`), and when `T(P, Q) = 0` the difference `cdf P a - cdf Q a` can be strictly
  negative on `ℝ` and approach `0` at `±∞`. We prove the unconditional supremum identity in
  `transportOutperf_eq_iSup_cdf_sub` and prove attainment of a maximizing threshold `a ∈ ℝ`
  whenever `cdf Q` is continuous and `0 < transportOutperf P Q` in
  `exists_cdf_sub_eq_transportOutperf_of_continuous` (and in particular whenever `P` is atomless
  and `Q ∈ klBall P ε` in `exists_cdf_sub_eq_transportOutperf_of_mem_klBall_of_noAtoms`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_01346

/-! ### Outperformance events, indicator transport cost, and couplings -/

/-- For real-valued random variables `X` and `Y` on a measurable space `Ω` equipped with a measure
`P`, `Y` stochastically outperforms `X` when the real measure of `{ω | X ω < Y ω}` strictly exceeds
`1 / 2`. -/
def IsOutperformingRV {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) : Prop :=
  1 / 2 < P.real {ω | X ω < Y ω}

/-- Unfolding lemma for `IsOutperformingRV`. -/
theorem isOutperformingRV_def {Ω : Type*} [MeasurableSpace Ω] (X Y : Ω → ℝ) (P : Measure Ω) :
    IsOutperformingRV X Y P = (1 / 2 < P.real {ω | X ω < Y ω}) := by
  rfl

/-- Characterization of `IsOutperformingRV` as `1 / 2 < P.real {ω | X ω < Y ω}`. -/
@[simp, grind =]
theorem isOutperformingRV_iff {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ} {P : Measure Ω} :
    IsOutperformingRV X Y P ↔ 1 / 2 < P.real {ω | X ω < Y ω} := by
  rfl

/-- The strict outperformance region `{(x, y) ∈ ℝ × ℝ | x < y}` in the joint outcome plane. -/
def outperfEvent : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | z.1 < z.2}

/-- Unfolding lemma for `outperfEvent`. -/
theorem outperfEvent_def : outperfEvent = {z : ℝ × ℝ | z.1 < z.2} := by
  rfl

/-- A pair `z ∈ ℝ × ℝ` belongs to `outperfEvent` if and only if `z.1 < z.2`. -/
@[simp, grind =]
theorem mem_outperfEvent {z : ℝ × ℝ} : z ∈ outperfEvent ↔ z.1 < z.2 := by
  rfl

/-- The strict outperformance region `{(x, y) | x < y}` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_outperfEvent : IsOpen outperfEvent :=
  isOpen_lt continuous_fst continuous_snd

/-- The strict outperformance region `{(x, y) | x < y}` is Borel measurable in `ℝ × ℝ`. -/
theorem measurableSet_outperfEvent : MeasurableSet outperfEvent :=
  isOpen_outperfEvent.measurableSet

/-- The `{0, 1}`-valued optimal-transport cost `c(x, y) = I_{y > x}` on `ℝ × ℝ` valued in `ℝ≥0∞`. -/
def outperfCost : ℝ × ℝ → ℝ≥0∞ :=
  outperfEvent.indicator 1

/-- Unfolding lemma for `outperfCost`. -/
theorem outperfCost_def : outperfCost = outperfEvent.indicator 1 := by
  rfl

/-- Pointwise evaluation of `outperfCost` as an `if`-expression on `z.1 < z.2`. -/
@[simp, grind =]
theorem outperfCost_apply (z : ℝ × ℝ) : outperfCost z = if z.1 < z.2 then 1 else 0 := by
  classical
  rw [outperfCost_def, indicator_apply, mem_outperfEvent, Pi.one_apply]

/-- When `x < y`, the indicator transport cost `outperfCost (x, y)` equals `1`. -/
theorem outperfCost_of_lt {x y : ℝ} (h : x < y) : outperfCost (x, y) = 1 := by
  classical
  rw [outperfCost_apply, ite_eq_left h]

/-- When `y ≤ x`, the indicator transport cost `outperfCost (x, y)` vanishes. -/
theorem outperfCost_of_le {x y : ℝ} (h : y ≤ x) : outperfCost (x, y) = 0 := by
  classical
  rw [outperfCost_apply, ite_eq_right (not_lt.mpr h)]

/-- The indicator transport cost `outperfCost` is bounded above by `1`. -/
theorem outperfCost_le_one (z : ℝ × ℝ) : outperfCost z ≤ 1 := by
  classical
  rw [outperfCost_apply]
  split_ifs <;> simp

/-- Because `outperfEvent` is open in `ℝ × ℝ`, `outperfCost` is lower semicontinuous. -/
theorem lowerSemicontinuous_outperfCost : LowerSemicontinuous outperfCost := by
  rw [outperfCost_def, Pi.one_def]
  exact isOpen_outperfEvent.lowerSemicontinuous_indicator zero_le_one

/-- The indicator transport cost `outperfCost` is measurable. -/
@[fun_prop]
theorem measurable_outperfCost : Measurable outperfCost :=
  lowerSemicontinuous_outperfCost.measurable

/-- The Lebesgue integral of `outperfCost` against any measure `γ` on `ℝ × ℝ` equals the measure
`γ outperfEvent`. -/
theorem lintegral_outperfCost_eq (γ : Measure (ℝ × ℝ)) :
    ∫⁻ z, outperfCost z ∂γ = γ outperfEvent := by
  rw [outperfCost_def, lintegral_indicator measurableSet_outperfEvent, Pi.one_def,
    setLIntegral_one]

/-- The real probability `γ.real {(x, y) | x < y}` of strict outperformance under a joint measure
`γ` on `ℝ × ℝ`. -/
def couplingOutperfProb (γ : Measure (ℝ × ℝ)) : ℝ :=
  γ.real outperfEvent

/-- Unfolding lemma for `couplingOutperfProb`. -/
theorem couplingOutperfProb_def (γ : Measure (ℝ × ℝ)) :
    couplingOutperfProb γ = γ.real outperfEvent := by
  rfl

/-- The outperformance probability under any joint measure `γ` is nonnegative. -/
theorem couplingOutperfProb_nonneg (γ : Measure (ℝ × ℝ)) : 0 ≤ couplingOutperfProb γ :=
  measureReal_nonneg

/-- Under a joint probability measure `γ`, `couplingOutperfProb γ` is at most `1`. -/
theorem couplingOutperfProb_le_one (γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure γ] :
    couplingOutperfProb γ ≤ 1 :=
  measureReal_le_one

/-- Under a joint probability measure `γ`, `couplingOutperfProb γ` lies in `[0, 1]`. -/
theorem couplingOutperfProb_mem_Icc (γ : Measure (ℝ × ℝ)) [IsProbabilityMeasure γ] :
    couplingOutperfProb γ ∈ Icc 0 1 :=
  ⟨couplingOutperfProb_nonneg γ, couplingOutperfProb_le_one γ⟩

/-- For a finite joint measure `γ`, casting `couplingOutperfProb γ` to `ℝ≥0∞` recovers
`γ outperfEvent`. -/
theorem ofReal_couplingOutperfProb (γ : Measure (ℝ × ℝ)) [IsFiniteMeasure γ] :
    ENNReal.ofReal (couplingOutperfProb γ) = γ outperfEvent := by
  rw [couplingOutperfProb_def, ofReal_measureReal]

/-- Expresses `couplingOutperfProb γ` as the `toReal` projection of the Lebesgue cost integral
`∫⁻ z, outperfCost z ∂γ`. -/
theorem couplingOutperfProb_eq_toReal_lintegral (γ : Measure (ℝ × ℝ)) :
    couplingOutperfProb γ = (∫⁻ z, outperfCost z ∂γ).toReal := by
  rw [lintegral_outperfCost_eq, couplingOutperfProb_def, measureReal_def]

/-- For a finite joint measure `γ`, the Lebesgue integral of `outperfCost` is
`ENNReal.ofReal (couplingOutperfProb γ)`. -/
theorem lintegral_outperfCost_eq_ofReal_couplingOutperfProb (γ : Measure (ℝ × ℝ))
    [IsFiniteMeasure γ] :
    ∫⁻ z, outperfCost z ∂γ = ENNReal.ofReal (couplingOutperfProb γ) := by
  rw [lintegral_outperfCost_eq, ofReal_couplingOutperfProb]

/-- For any joint measure `γ`, `couplingOutperfProb γ` equals the Bochner integral of the real
indicator `I_{y > x}` against `γ`. -/
theorem couplingOutperfProb_eq_integral (γ : Measure (ℝ × ℝ)) :
    couplingOutperfProb γ = ∫ z, (outperfEvent.indicator (1 : ℝ × ℝ → ℝ)) z ∂γ := by
  rw [integral_indicator_one measurableSet_outperfEvent, couplingOutperfProb_def]

/-- Along the diagonal coupling `P.diagonalCoupling` of a measure `P` with itself, the strict
outperformance probability vanishes because `x = y` almost everywhere. -/
@[simp, grind =]
theorem couplingOutperfProb_diagonalCoupling (P : Measure ℝ) :
    couplingOutperfProb P.diagonalCoupling = 0 := by
  have hnull : P.diagonalCoupling outperfEvent = 0 := by
    rw [Measure.diagonalCoupling_apply P measurableSet_outperfEvent]
    simp
  rw [couplingOutperfProb_def, measureReal_def, hnull, ENNReal.toReal_zero]

/-- A joint measure `γ` on `ℝ × ℝ` exhibits stochastic outperformance when
`1 / 2 < couplingOutperfProb γ`. -/
def IsOutperformingCoupling (γ : Measure (ℝ × ℝ)) : Prop :=
  1 / 2 < couplingOutperfProb γ

/-- Unfolding lemma for `IsOutperformingCoupling`. -/
theorem isOutperformingCoupling_def (γ : Measure (ℝ × ℝ)) :
    IsOutperformingCoupling γ = (1 / 2 < couplingOutperfProb γ) := by
  rfl

/-- Characterization of `IsOutperformingCoupling γ` as `1 / 2 < couplingOutperfProb γ`. -/
@[simp, grind =]
theorem isOutperformingCoupling_iff {γ : Measure (ℝ × ℝ)} :
    IsOutperformingCoupling γ ↔ 1 / 2 < couplingOutperfProb γ := by
  rfl

/-- For `P`-almost everywhere measurable random variables `X, Y : Ω → ℝ`, the outperformance
probability of their joint law `P.map (fun ω ↦ (X ω, Y ω))` equals `P.real {ω | X ω < Y ω}`. -/
theorem couplingOutperfProb_map_prodMk {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    couplingOutperfProb (P.map fun ω ↦ (X ω, Y ω)) = P.real {ω | X ω < Y ω} := by
  rw [couplingOutperfProb_def,
    map_measureReal_apply_of_aemeasurable (hX.prodMk hY) measurableSet_outperfEvent]
  rfl

/-- Random-variable outperformance `IsOutperformingRV X Y P` is equivalent to
`1 / 2 < couplingOutperfProb (P.map (fun ω ↦ (X ω, Y ω)))` for `P`-a.e. measurable `X, Y`. -/
theorem isOutperformingRV_iff_couplingOutperfProb {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IsOutperformingRV X Y P ↔ 1 / 2 < couplingOutperfProb (P.map fun ω ↦ (X ω, Y ω)) := by
  rw [isOutperformingRV_iff, couplingOutperfProb_map_prodMk hX hY]

/-- Random-variable outperformance `IsOutperformingRV X Y P` is equivalent to
`IsOutperformingCoupling` of the joint pushforward `P.map (fun ω ↦ (X ω, Y ω))`. -/
theorem isOutperformingRV_iff_isOutperformingCoupling {Ω : Type*} [MeasurableSpace Ω] {X Y : Ω → ℝ}
    {P : Measure Ω} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IsOutperformingRV X Y P ↔ IsOutperformingCoupling (P.map fun ω ↦ (X ω, Y ω)) := by
  rw [isOutperformingCoupling_iff, isOutperformingRV_iff_couplingOutperfProb hX hY]

/-! ### Kullback-Leibler ambiguity ball -/

/-- The Kullback-Leibler ambiguity ball `𝒬_ε(P)` around a benchmark measure `P` on `ℝ`, consisting
of all probability measures `Q` on `ℝ` absolutely continuous with respect to `P` with
`D_{\mathrm{KL}}(Q ‖ P) ≤ ENNReal.ofReal ε` (for negative `ε`, `ENNReal.ofReal ε = 0`). -/
def klBall (P : Measure ℝ) (ε : ℝ) : Set (Measure ℝ) :=
  {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q ≪ P ∧
    InformationTheory.klDiv Q P ≤ ENNReal.ofReal ε}

/-- Unfolding lemma for `klBall`. -/
theorem klBall_def (P : Measure ℝ) (ε : ℝ) :
    klBall P ε = {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q ≪ P ∧
      InformationTheory.klDiv Q P ≤ ENNReal.ofReal ε} := by
  rfl

/-- Membership characterization for `klBall P ε`. -/
@[simp, grind =]
theorem mem_klBall_iff {P Q : Measure ℝ} {ε : ℝ} :
    Q ∈ klBall P ε ↔ IsProbabilityMeasure Q ∧ Q ≪ P ∧
      InformationTheory.klDiv Q P ≤ ENNReal.ofReal ε := by
  rfl

/-- Every element of `klBall P ε` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_of_mem_klBall {P Q : Measure ℝ} {ε : ℝ} (hQ : Q ∈ klBall P ε) :
    IsProbabilityMeasure Q :=
  hQ.1

/-- Every element of `klBall P ε` is absolutely continuous with respect to `P`. -/
theorem absolutelyContinuous_of_mem_klBall {P Q : Measure ℝ} {ε : ℝ} (hQ : Q ∈ klBall P ε) :
    Q ≪ P :=
  hQ.2.1

/-- Every element of `klBall P ε` satisfies `klDiv Q P ≤ ENNReal.ofReal ε`. -/
theorem klDiv_le_of_mem_klBall {P Q : Measure ℝ} {ε : ℝ} (hQ : Q ∈ klBall P ε) :
    InformationTheory.klDiv Q P ≤ ENNReal.ofReal ε :=
  hQ.2.2

/-- Every element of `klBall P ε` has finite Kullback-Leibler divergence relative to `P`. -/
theorem klDiv_ne_top_of_mem_klBall {P Q : Measure ℝ} {ε : ℝ} (hQ : Q ∈ klBall P ε) :
    InformationTheory.klDiv Q P ≠ ∞ :=
  (hQ.2.2.trans_lt ENNReal.ofReal_lt_top).ne

/-- Every element `Q ∈ klBall P ε` has a `Q`-integrable log-likelihood ratio `llr Q P`. -/
theorem integrable_llr_of_mem_klBall {P Q : Measure ℝ} {ε : ℝ} (hQ : Q ∈ klBall P ε) :
    Integrable (llr Q P) Q :=
  (InformationTheory.klDiv_ne_top_iff.mp (klDiv_ne_top_of_mem_klBall hQ)).2

/-- Because `ENNReal.ofReal ε < ∞` forces `Q ≪ P` whenever `klDiv Q P ≤ ENNReal.ofReal ε`,
membership in `klBall P ε` is equivalent to `IsProbabilityMeasure Q` together with the KL bound. -/
theorem mem_klBall_iff_klDiv_le {P Q : Measure ℝ} {ε : ℝ} :
    Q ∈ klBall P ε ↔
      IsProbabilityMeasure Q ∧ InformationTheory.klDiv Q P ≤ ENNReal.ofReal ε := by
  refine ⟨fun hQ ↦ ⟨hQ.1, hQ.2.2⟩, fun ⟨hQprob, hkl⟩ ↦ ⟨hQprob, ?_, hkl⟩⟩
  have hne : InformationTheory.klDiv Q P ≠ ∞ := (hkl.trans_lt ENNReal.ofReal_lt_top).ne
  exact (InformationTheory.klDiv_ne_top_iff.mp hne).1

/-- For `0 ≤ ε` and `Q ∈ klBall P ε`, the real Kullback-Leibler divergence `(klDiv Q P).toReal` is
at most `ε`. -/
theorem toReal_klDiv_le_of_mem_klBall {P Q : Measure ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hQ : Q ∈ klBall P ε) :
    (InformationTheory.klDiv Q P).toReal ≤ ε :=
  calc (InformationTheory.klDiv Q P).toReal
      ≤ (ENNReal.ofReal ε).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ.2.2
    _ = ε := ENNReal.toReal_ofReal hε

/-- When `P` is a probability measure and `Q ∈ klBall P ε`, the real Kullback-Leibler divergence
`(klDiv Q P).toReal` equals `∫ x, llr Q P x ∂Q`. -/
theorem toReal_klDiv_eq_integral_llr_of_mem_klBall {P Q : Measure ℝ} [IsProbabilityMeasure P]
    {ε : ℝ} (hQ : Q ∈ klBall P ε) :
    (InformationTheory.klDiv Q P).toReal = ∫ x, llr Q P x ∂Q := by
  have : IsProbabilityMeasure Q := hQ.1
  exact InformationTheory.toReal_klDiv_of_measure_eq hQ.2.1 (by simp)

/-- When `P` is a probability measure, `0 ≤ ε`, and `Q ∈ klBall P ε`, the log-likelihood ratio
integral `∫ x, llr Q P x ∂Q` is at most `ε`. -/
theorem integral_llr_le_of_mem_klBall {P Q : Measure ℝ} [IsProbabilityMeasure P] {ε : ℝ}
    (hε : 0 ≤ ε) (hQ : Q ∈ klBall P ε) :
    ∫ x, llr Q P x ∂Q ≤ ε := by
  rw [← toReal_klDiv_eq_integral_llr_of_mem_klBall hQ]
  exact toReal_klDiv_le_of_mem_klBall hε hQ

/-- Every benchmark probability measure `P` belongs to its own Kullback-Leibler ball
`klBall P ε`. -/
theorem self_mem_klBall (P : Measure ℝ) [IsProbabilityMeasure P] {ε : ℝ} :
    P ∈ klBall P ε :=
  ⟨‹_›, Measure.AbsolutelyContinuous.rfl, by simp⟩

/-- For any probability measure `P`, the Kullback-Leibler ball `klBall P ε` is nonempty. -/
theorem klBall_nonempty (P : Measure ℝ) [IsProbabilityMeasure P] (ε : ℝ) :
    (klBall P ε).Nonempty :=
  ⟨P, self_mem_klBall P⟩

/-- Larger Kullback-Leibler budgets yield nested ambiguity balls: `ε₁ ≤ ε₂` implies
`klBall P ε₁ ⊆ klBall P ε₂`. -/
theorem klBall_mono {P : Measure ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    klBall P ε₁ ⊆ klBall P ε₂ := by
  rintro Q ⟨hQprob, hQac, hQkl⟩
  exact ⟨hQprob, hQac, hQkl.trans (ENNReal.ofReal_le_ofReal hε)⟩

/-- At radius `ε = 0`, the Kullback-Leibler ball around a probability measure `P` collapses to the
singleton `{P}`. -/
@[simp, grind =]
theorem klBall_zero_eq_singleton (P : Measure ℝ) [IsProbabilityMeasure P] :
    klBall P 0 = {P} := by
  ext Q
  simp only [mem_klBall_iff, ENNReal.ofReal_zero, nonpos_iff_eq_zero, mem_singleton_iff]
  refine ⟨fun ⟨hQprob, _, hkl0⟩ ↦ ?_, ?_⟩
  · have : IsProbabilityMeasure Q := hQprob
    exact InformationTheory.klDiv_eq_zero_iff.mp hkl0
  · rintro rfl
    exact ⟨‹_›, Measure.AbsolutelyContinuous.rfl, InformationTheory.klDiv_self Q⟩

/-! ### Worst-case coupling cost `T(P, Q)` and robust outperformance value `V_ε` -/

/-- The worst-case coupling outperformance probability
`T(P, Q) = (transportCost outperfCost P Q).toReal` over all couplings `γ ∈ Π(P, Q)`. -/
def transportOutperf (P Q : Measure ℝ) : ℝ :=
  (TauCeti.transportCost outperfCost P Q).toReal

/-- Unfolding lemma for `transportOutperf`. -/
theorem transportOutperf_def (P Q : Measure ℝ) :
    transportOutperf P Q = (TauCeti.transportCost outperfCost P Q).toReal := by
  rfl

/-- For probability measures `P` and `Q` on `ℝ`, the `ℝ≥0∞`-valued transport cost of `outperfCost`
is at most `1`, witnessed by the independent product coupling `P.prod Q`. -/
theorem transportCost_outperfCost_le_one (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    TauCeti.transportCost outperfCost P Q ≤ 1 :=
  calc TauCeti.transportCost outperfCost P Q
      ≤ ∫⁻ z, outperfCost z ∂(P.prod Q) :=
        TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod P Q) outperfCost
    _ = (P.prod Q) outperfEvent := lintegral_outperfCost_eq _
    _ ≤ 1 := prob_le_one

/-- For probability measures `P` and `Q` on `ℝ`, `transportCost outperfCost P Q` is finite. -/
theorem transportCost_outperfCost_ne_top (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    TauCeti.transportCost outperfCost P Q ≠ ∞ :=
  ((transportCost_outperfCost_le_one P Q).trans_lt ENNReal.one_lt_top).ne

/-- Casting `transportOutperf P Q` back to `ℝ≥0∞` recovers `transportCost outperfCost P Q` for
probability measures `P` and `Q`. -/
theorem ofReal_transportOutperf (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ENNReal.ofReal (transportOutperf P Q) = TauCeti.transportCost outperfCost P Q :=
  ENNReal.ofReal_toReal (transportCost_outperfCost_ne_top P Q)

/-- `transportOutperf P Q` is always nonnegative. -/
theorem transportOutperf_nonneg (P Q : Measure ℝ) : 0 ≤ transportOutperf P Q :=
  ENNReal.toReal_nonneg

/-- For probability measures `P` and `Q`, `transportOutperf P Q ≤ 1`. -/
theorem transportOutperf_le_one (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    transportOutperf P Q ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using transportCost_outperfCost_le_one P Q)

/-- For probability measures `P` and `Q`, `transportOutperf P Q ∈ [0, 1]`. -/
theorem transportOutperf_mem_Icc (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    transportOutperf P Q ∈ Icc 0 1 :=
  ⟨transportOutperf_nonneg P Q, transportOutperf_le_one P Q⟩

/-- Every coupling `γ` of `P` and `Q` (with `P` a probability measure) has outperformance
probability at least `transportOutperf P Q`. -/
theorem transportOutperf_le_couplingOutperfProb {P Q : Measure ℝ} {γ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure P] (hγ : TauCeti.IsCoupling γ P Q) :
    transportOutperf P Q ≤ couplingOutperfProb γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  rw [transportOutperf_def, couplingOutperfProb_eq_toReal_lintegral]
  exact ENNReal.toReal_mono
    (by rw [lintegral_outperfCost_eq]; exact measure_ne_top γ outperfEvent)
    (TauCeti.transportCost_le_lintegral hγ outperfCost)

/-- A real number `r` bounds `transportOutperf P Q` from below if and only if `r` bounds
`couplingOutperfProb γ` from below for every coupling `γ` of `P` and `Q`. -/
theorem le_transportOutperf_iff {P Q : Measure ℝ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {r : ℝ} :
    r ≤ transportOutperf P Q ↔
      ∀ γ : Measure (ℝ × ℝ), TauCeti.IsCoupling γ P Q → r ≤ couplingOutperfProb γ := by
  refine ⟨fun hr γ hγ ↦ hr.trans (transportOutperf_le_couplingOutperfProb hγ), fun hr ↦ ?_⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · exact hr0.trans (transportOutperf_nonneg P Q)
  · rw [← ENNReal.ofReal_le_ofReal_iff (transportOutperf_nonneg P Q), ofReal_transportOutperf]
    refine TauCeti.le_transportCost fun γ hγ ↦ ?_
    have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    rw [lintegral_outperfCost_eq_ofReal_couplingOutperfProb]
    exact ENNReal.ofReal_le_ofReal (hr γ hγ)

/-- The set of coupling outperformance probabilities across all couplings of probability measures
`P` and `Q` is nonempty. -/
theorem nonempty_couplingOutperfProb_set (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    {couplingOutperfProb γ | (γ : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling γ P Q)}.Nonempty :=
  ⟨couplingOutperfProb (P.prod Q), P.prod Q, TauCeti.isCoupling_prod P Q, rfl⟩

/-- The set of coupling outperformance probabilities across all couplings of `P` and `Q` is bounded
below by `0`. -/
theorem bddBelow_couplingOutperfProb_set (P Q : Measure ℝ) :
    BddBelow {couplingOutperfProb γ | (γ : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling γ P Q)} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ, _, rfl⟩
  exact couplingOutperfProb_nonneg γ

/-- For probability measures `P` and `Q`, `transportOutperf P Q` is the real infimum `sInf` of
`couplingOutperfProb γ` over all couplings `γ ∈ Π(P, Q)`. -/
theorem transportOutperf_eq_sInf (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    transportOutperf P Q =
      sInf {couplingOutperfProb γ | (γ : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling γ P Q)} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (nonempty_couplingOutperfProb_set P Q) ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact transportOutperf_le_couplingOutperfProb hγ
  · exact le_transportOutperf_iff.mpr fun γ hγ ↦
      csInf_le (bddBelow_couplingOutperfProb_set P Q) ⟨γ, hγ, rfl⟩

/-- Bochner-integral formulation of `transportOutperf_eq_sInf`: for probability measures `P` and
`Q`, `transportOutperf P Q` is the infimum of `∫ z, I_{y > x}(z) ∂γ` over all couplings `γ` of
`P` and `Q`. -/
theorem transportOutperf_eq_sInf_integral (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    transportOutperf P Q =
      sInf {∫ z, (outperfEvent.indicator (1 : ℝ × ℝ → ℝ)) z ∂γ |
        (γ : Measure (ℝ × ℝ)) (_ : TauCeti.IsCoupling γ P Q)} := by
  rw [transportOutperf_eq_sInf]
  congr 1
  ext p
  simp only [mem_ofPred_eq]
  refine ⟨fun ⟨γ, hγ, hp⟩ ↦ ⟨γ, hγ, ?_⟩, fun ⟨γ, hγ, hp⟩ ↦ ⟨γ, hγ, ?_⟩⟩
  · have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    rw [← couplingOutperfProb_eq_integral, hp]
  · have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    rw [couplingOutperfProb_eq_integral, hp]

/-- For any probability measure `P` on `ℝ`, the worst-case coupling outperformance probability of
`P` against itself vanishes (`T(P, P) = 0`), witnessed by `P.diagonalCoupling`. -/
@[simp, grind =]
theorem transportOutperf_self (P : Measure ℝ) [IsProbabilityMeasure P] :
    transportOutperf P P = 0 := by
  refine le_antisymm ?_ (transportOutperf_nonneg P P)
  calc transportOutperf P P
      ≤ couplingOutperfProb P.diagonalCoupling :=
        transportOutperf_le_couplingOutperfProb P.isCoupling_diagonalCoupling
    _ = 0 := couplingOutperfProb_diagonalCoupling P

/-- The max-min robust outperformance value `V_ε(P) = sup_{Q ∈ 𝒬_ε(P)} T(P, Q)` around a benchmark
measure `P` at Kullback-Leibler radius `ε`. -/
def robustOutperfVal (P : Measure ℝ) (ε : ℝ) : ℝ :=
  sSup (transportOutperf P '' klBall P ε)

/-- Unfolding lemma for `robustOutperfVal`. -/
theorem robustOutperfVal_def (P : Measure ℝ) (ε : ℝ) :
    robustOutperfVal P ε = sSup (transportOutperf P '' klBall P ε) := by
  rfl

/-- Robust stochastic outperformance criterion `1 / 2 < V_ε(P)` at Kullback-Leibler radius `ε`. -/
def IsRobustlyOutperforming (P : Measure ℝ) (ε : ℝ) : Prop :=
  1 / 2 < robustOutperfVal P ε

/-- Unfolding lemma for `IsRobustlyOutperforming`. -/
theorem isRobustlyOutperforming_def (P : Measure ℝ) (ε : ℝ) :
    IsRobustlyOutperforming P ε = (1 / 2 < robustOutperfVal P ε) := by
  rfl

/-- Characterization of `IsRobustlyOutperforming P ε` as `1 / 2 < robustOutperfVal P ε`. -/
@[simp, grind =]
theorem isRobustlyOutperforming_iff {P : Measure ℝ} {ε : ℝ} :
    IsRobustlyOutperforming P ε ↔ 1 / 2 < robustOutperfVal P ε := by
  rfl

/-- For a probability measure `P`, the image `transportOutperf P '' klBall P ε` is nonempty. -/
theorem nonempty_image_transportOutperf_klBall (P : Measure ℝ) [IsProbabilityMeasure P] (ε : ℝ) :
    (transportOutperf P '' klBall P ε).Nonempty :=
  (klBall_nonempty P ε).image (transportOutperf P)

/-- For a probability measure `P`, the image `transportOutperf P '' klBall P ε` is bounded above
by `1`. -/
theorem bddAbove_image_transportOutperf_klBall (P : Measure ℝ) [IsProbabilityMeasure P] (ε : ℝ) :
    BddAbove (transportOutperf P '' klBall P ε) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ.1
  exact transportOutperf_le_one P Q

/-- Every `Q ∈ klBall P ε` gives a lower bound `transportOutperf P Q ≤ robustOutperfVal P ε`. -/
theorem transportOutperf_le_robustOutperfVal {P Q : Measure ℝ} [IsProbabilityMeasure P] {ε : ℝ}
    (hQ : Q ∈ klBall P ε) :
    transportOutperf P Q ≤ robustOutperfVal P ε :=
  le_csSup (bddAbove_image_transportOutperf_klBall P ε) ⟨Q, hQ, rfl⟩

/-- For a probability measure `P`, `robustOutperfVal P ε` is nonnegative. -/
theorem robustOutperfVal_nonneg (P : Measure ℝ) [IsProbabilityMeasure P] (ε : ℝ) :
    0 ≤ robustOutperfVal P ε := by
  calc (0 : ℝ) = transportOutperf P P := (transportOutperf_self P).symm
    _ ≤ robustOutperfVal P ε := transportOutperf_le_robustOutperfVal (self_mem_klBall P)

/-- For a probability measure `P`, `robustOutperfVal P ε ≤ 1`. -/
theorem robustOutperfVal_le_one (P : Measure ℝ) [IsProbabilityMeasure P] (ε : ℝ) :
    robustOutperfVal P ε ≤ 1 := by
  refine csSup_le (nonempty_image_transportOutperf_klBall P ε) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ.1
  exact transportOutperf_le_one P Q

/-- For a probability measure `P`, `robustOutperfVal P ε ∈ [0, 1]`. -/
theorem robustOutperfVal_mem_Icc (P : Measure ℝ) [IsProbabilityMeasure P] (ε : ℝ) :
    robustOutperfVal P ε ∈ Icc 0 1 :=
  ⟨robustOutperfVal_nonneg P ε, robustOutperfVal_le_one P ε⟩

/-- The robust outperformance value `V_ε(P)` is monotone in the Kullback-Leibler radius `ε`. -/
theorem robustOutperfVal_mono (P : Measure ℝ) [IsProbabilityMeasure P] {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) :
    robustOutperfVal P ε₁ ≤ robustOutperfVal P ε₂ :=
  csSup_le_csSup (bddAbove_image_transportOutperf_klBall P ε₂)
    (nonempty_image_transportOutperf_klBall P ε₁)
    (image_mono (klBall_mono hε))

/-- At zero Kullback-Leibler radius, `robustOutperfVal P 0 = 0` because `klBall P 0 = {P}` and
`transportOutperf P P = 0`. -/
@[simp, grind =]
theorem robustOutperfVal_zero (P : Measure ℝ) [IsProbabilityMeasure P] :
    robustOutperfVal P 0 = 0 := by
  rw [robustOutperfVal_def, klBall_zero_eq_singleton, image_singleton, csSup_singleton,
    transportOutperf_self]

/-- For a probability measure `P`, `IsRobustlyOutperforming P ε` holds if and only if some law
`Q ∈ klBall P ε` satisfies `1 / 2 < transportOutperf P Q`. -/
theorem isRobustlyOutperforming_iff_exists {P : Measure ℝ} [IsProbabilityMeasure P] {ε : ℝ} :
    IsRobustlyOutperforming P ε ↔ ∃ Q ∈ klBall P ε, 1 / 2 < transportOutperf P Q := by
  rw [isRobustlyOutperforming_iff, robustOutperfVal_def,
    lt_csSup_iff (bddAbove_image_transportOutperf_klBall P ε)
      (nonempty_image_transportOutperf_klBall P ε)]
  simp only [mem_image, exists_exists_and_eq_and]

/-- If `1 / 2 < transportOutperf P Q` (with `P` a probability measure), then *every* coupling `γ`
of `P` and `Q` satisfies `IsOutperformingCoupling γ`. -/
theorem isOutperformingCoupling_of_lt_transportOutperf {P Q : Measure ℝ} {γ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure P] (hPQ : 1 / 2 < transportOutperf P Q)
    (hγ : TauCeti.IsCoupling γ P Q) :
    IsOutperformingCoupling γ :=
  isOutperformingCoupling_iff.mpr (hPQ.trans_le (transportOutperf_le_couplingOutperfProb hγ))

/-- Distribution- and dependence-robust guarantee: when `IsRobustlyOutperforming P ε` holds for a
probability measure `P`, there exists `Q ∈ klBall P ε` under which every coupling `γ ∈ Π(P, Q)`
exhibits strict stochastic outperformance `1 / 2 < couplingOutperfProb γ`. -/
theorem exists_klBall_forall_isOutperformingCoupling_of_isRobustlyOutperforming {P : Measure ℝ}
    [IsProbabilityMeasure P] {ε : ℝ} (h : IsRobustlyOutperforming P ε) :
    ∃ Q ∈ klBall P ε, ∀ γ : Measure (ℝ × ℝ), TauCeti.IsCoupling γ P Q →
      IsOutperformingCoupling γ := by
  obtain ⟨Q, hQ, hPQ⟩ := isRobustlyOutperforming_iff_exists.mp h
  exact ⟨Q, hQ, fun γ hγ ↦ isOutperformingCoupling_of_lt_transportOutperf hPQ hγ⟩

/-! ### Primal attainment and one-dimensional dual representation -/

/-- Primal attainment for the outperformance transport problem: for any two probability measures
`P` and `Q` on `ℝ`, there exists an optimal coupling `γ` solving the primal Kantorovich problem for
`outperfCost`. -/
theorem exists_isOptimalCoupling_outperfCost (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    ∃ γ : Measure (ℝ × ℝ), TauCeti.IsOptimalCoupling outperfCost γ P Q :=
  TauCeti.exists_isOptimalCoupling P Q lowerSemicontinuous_outperfCost

/-- Primal attainment in real probability terms: for any two probability measures `P` and `Q` on
`ℝ`, there exists a coupling `γ` of `P` and `Q` attaining
`couplingOutperfProb γ = transportOutperf P Q`. -/
theorem exists_isCoupling_couplingOutperfProb_eq_transportOutperf (P Q : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ γ : Measure (ℝ × ℝ), TauCeti.IsCoupling γ P Q ∧
      couplingOutperfProb γ = transportOutperf P Q := by
  obtain ⟨γ, hγ⟩ := exists_isOptimalCoupling_outperfCost P Q
  refine ⟨γ, hγ.toIsCoupling, ?_⟩
  rw [couplingOutperfProb_eq_toReal_lintegral, hγ.lintegral_eq, transportOutperf_def]

/-- Because an adversarial coupling `γ` attaining `transportOutperf P Q` exists, `1 / 2 < T(P, Q)`
is equivalent to every coupling `γ ∈ Π(P, Q)` satisfying `IsOutperformingCoupling γ`. -/
theorem lt_transportOutperf_iff_forall_isOutperformingCoupling {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    1 / 2 < transportOutperf P Q ↔
      ∀ γ : Measure (ℝ × ℝ), TauCeti.IsCoupling γ P Q → IsOutperformingCoupling γ := by
  refine ⟨fun h γ hγ ↦ isOutperformingCoupling_of_lt_transportOutperf h hγ, fun h ↦ ?_⟩
  obtain ⟨γ, hγ, hγeq⟩ := exists_isCoupling_couplingOutperfProb_eq_transportOutperf P Q
  rw [← hγeq, ← isOutperformingCoupling_iff]
  exact h γ hγ

/-- Exact equivalence between `IsRobustlyOutperforming P ε` and the existence of a marginal
`Q ∈ klBall P ε` that outperforms `P` under *every* coupling `γ ∈ Π(P, Q)`. -/
theorem isRobustlyOutperforming_iff_exists_forall_isOutperformingCoupling {P : Measure ℝ}
    [IsProbabilityMeasure P] {ε : ℝ} :
    IsRobustlyOutperforming P ε ↔
      ∃ Q ∈ klBall P ε, ∀ γ : Measure (ℝ × ℝ), TauCeti.IsCoupling γ P Q →
        IsOutperformingCoupling γ := by
  rw [isRobustlyOutperforming_iff_exists]
  refine ⟨fun ⟨Q, hQ, hPQ⟩ ↦ ?_, fun ⟨Q, hQ, hPQ⟩ ↦ ?_⟩
  · have : IsProbabilityMeasure Q := hQ.1
    exact ⟨Q, hQ, lt_transportOutperf_iff_forall_isOutperformingCoupling.mp hPQ⟩
  · have : IsProbabilityMeasure Q := hQ.1
    exact ⟨Q, hQ, lt_transportOutperf_iff_forall_isOutperformingCoupling.mpr hPQ⟩

/-- The `c`-transform identity for closed half-line indicators under `outperfCost`:
`⨅ y : ℝ, (I_{y ≤ a} + c(x, y)) = I_{x ≤ a}` in `ℝ≥0∞`. -/
theorem iInf_indicator_Iic_add_outperfCost (a x : ℝ) :
    (⨅ y : ℝ, ((Iic a).indicator (1 : ℝ → ℝ≥0∞) y + outperfCost (x, y))) =
      (Iic a).indicator (1 : ℝ → ℝ≥0∞) x := by
  refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
  · calc (⨅ y : ℝ, ((Iic a).indicator (1 : ℝ → ℝ≥0∞) y + outperfCost (x, y)))
        ≤ (Iic a).indicator (1 : ℝ → ℝ≥0∞) x + outperfCost (x, x) :=
          iInf_le (fun y : ℝ ↦ (Iic a).indicator (1 : ℝ → ℝ≥0∞) y + outperfCost (x, y)) x
      _ = (Iic a).indicator (1 : ℝ → ℝ≥0∞) x := by rw [outperfCost_of_le le_rfl, add_zero]
  · by_cases hxa : x ≤ a
    · rw [indicator_of_mem (mem_Iic.mpr hxa), Pi.one_apply]
      by_cases hya : y ≤ a
      · rw [indicator_of_mem (mem_Iic.mpr hya), Pi.one_apply]
        exact le_self_add
      · rw [outperfCost_of_lt (hxa.trans_lt (not_le.mp hya))]
        exact le_add_self
    · rw [indicator_of_notMem hxa]
      exact bot_le

/-- The range of `a ↦ cdf P a - cdf Q a` is bounded above by `1`. -/
private theorem bddAbove_range_cdf_sub (P Q : Measure ℝ) :
    BddAbove (Set.range fun a : ℝ ↦ cdf P a - cdf Q a) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  linarith [cdf_le_one P a, cdf_nonneg Q a]

/-- The difference `cdf P a - cdf Q a` tends to `0` as `a → -∞`. -/
private theorem tendsto_cdf_sub_atBot (P Q : Measure ℝ) :
    Tendsto (fun a : ℝ ↦ cdf P a - cdf Q a) atBot (𝓝 0) := by
  simpa using (tendsto_cdf_atBot P).sub (tendsto_cdf_atBot Q)

/-- The difference `cdf P a - cdf Q a` tends to `0` as `a → +∞`. -/
private theorem tendsto_cdf_sub_atTop (P Q : Measure ℝ) :
    Tendsto (fun a : ℝ ↦ cdf P a - cdf Q a) atTop (𝓝 0) := by
  simpa using (tendsto_cdf_atTop P).sub (tendsto_cdf_atTop Q)

/-- The supremum `⨆ a : ℝ, (cdf P a - cdf Q a)` is nonnegative because `cdf P a - cdf Q a → 0` as
`a → -∞`. -/
private theorem iSup_cdf_sub_nonneg (P Q : Measure ℝ) :
    0 ≤ ⨆ a : ℝ, (cdf P a - cdf Q a) :=
  le_of_tendsto (tendsto_cdf_sub_atBot P Q)
    (Eventually.of_forall fun a ↦ le_ciSup (bddAbove_range_cdf_sub P Q) a)

/-- The supremum `⨆ a : ℝ, (cdf P a - cdf Q a)` is at most `1`. -/
private theorem iSup_cdf_sub_le_one (P Q : Measure ℝ) :
    (⨆ a : ℝ, (cdf P a - cdf Q a)) ≤ 1 :=
  ciSup_le fun a ↦ by linarith [cdf_le_one P a, cdf_nonneg Q a]

/-- Weak duality for the outperformance transport problem: for every coupling `γ` of probability
measures `P` and `Q` and every threshold `a : ℝ`, `cdf P a - cdf Q a ≤ couplingOutperfProb γ`. -/
theorem cdf_sub_le_couplingOutperfProb {P Q : Measure ℝ} {γ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hγ : TauCeti.IsCoupling γ P Q) (a : ℝ) :
    cdf P a - cdf Q a ≤ couplingOutperfProb γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsub : Iic a ×ˢ (univ : Set ℝ) ⊆ (univ : Set ℝ) ×ˢ Iic a ∪ outperfEvent := by
    rintro ⟨x, y⟩ ⟨hx, -⟩
    rw [mem_Iic] at hx
    by_cases hy : y ≤ a
    · exact Or.inl ⟨ trivial, hy ⟩
    · exact Or.inr (hx.trans_lt (not_le.mp hy))
  have hmeas : ENNReal.ofReal (cdf P a) ≤
      ENNReal.ofReal (cdf Q a) + ENNReal.ofReal (couplingOutperfProb γ) :=
    calc ENNReal.ofReal (cdf P a)
        = P (Iic a) := ofReal_cdf P a
      _ = γ (Iic a ×ˢ univ) := (hγ.measure_prod_univ measurableSet_Iic).symm
      _ ≤ γ ((univ ×ˢ Iic a) ∪ outperfEvent) := measure_mono hsub
      _ ≤ γ (univ ×ˢ Iic a) + γ outperfEvent := measure_union_le _ _
      _ = Q (Iic a) + γ outperfEvent := by rw [hγ.measure_univ_prod measurableSet_Iic]
      _ = ENNReal.ofReal (cdf Q a) + ENNReal.ofReal (couplingOutperfProb γ) := by
            rw [ofReal_cdf Q a, ofReal_couplingOutperfProb γ]
  rw [← ENNReal.ofReal_add (cdf_nonneg Q a) (couplingOutperfProb_nonneg γ),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (cdf_nonneg Q a) (couplingOutperfProb_nonneg γ))]
    at hmeas
  linarith

/-- Weak duality bound: for probability measures `P` and `Q` and any `a : ℝ`,
`cdf P a - cdf Q a ≤ transportOutperf P Q`. -/
theorem cdf_sub_le_transportOutperf (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (a : ℝ) :
    cdf P a - cdf Q a ≤ transportOutperf P Q :=
  le_transportOutperf_iff.mpr fun _ hγ ↦ cdf_sub_le_couplingOutperfProb hγ a

/-- Weak duality supremum bound: `⨆ a : ℝ, (cdf P a - cdf Q a) ≤ transportOutperf P Q`. -/
theorem iSup_cdf_sub_le_transportOutperf (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    (⨆ a : ℝ, (cdf P a - cdf Q a)) ≤ transportOutperf P Q :=
  ciSup_le (cdf_sub_le_transportOutperf P Q)

/-- File-local cyclic shift on `Ioo 0 1` by offset `δ ∈ (0, 1)`, used to construct the optimal
shifted-quantile coupling attaining `transportOutperf P Q ≤ δ`. -/
private def cyclicShift (δ u : ℝ) : ℝ :=
  if δ < u then u - δ else u + (1 - δ)

private theorem measurable_cyclicShift (δ : ℝ) : Measurable (cyclicShift δ) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.sub_const δ) (measurable_id.add_const (1 - δ))

private theorem volume_inter_Ioo_split {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {s : Set ℝ}
    (hs : MeasurableSet s) :
    volume (s ∩ Ioo (0 : ℝ) 1) = volume (s ∩ Ioo 0 c) + volume (s ∩ Ioo c 1) := by
  have hdecomp : s ∩ Ioo (0 : ℝ) 1 = s ∩ {c} ∪ (s ∩ Ioo 0 c ∪ s ∩ Ioo c 1) := by
    ext u
    simp only [mem_inter_iff, mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hu, hu0, hu1⟩
      rcases lt_trichotomy u c with huc | rfl | hcu
      · exact Or.inr (Or.inl ⟨hu, hu0, huc⟩)
      · exact Or.inl ⟨hu, rfl⟩
      · exact Or.inr (Or.inr ⟨hu, hcu, hu1⟩)
    · rintro (⟨hu, rfl⟩ | ⟨hu, hu0, huc⟩ | ⟨hu, hcu, hu1⟩)
      · exact ⟨hu, hc0, hc1⟩
      · exact ⟨hu, hu0, huc.trans hc1⟩
      · exact ⟨hu, hc0.trans hcu, hu1⟩
  have hnull : volume (s ∩ {c}) = 0 :=
    measure_mono_null inter_subset_right (measure_singleton c)
  have hdisj : Disjoint (s ∩ Ioo 0 c) (s ∩ Ioo c 1) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (h₁.2.2.trans h₂.2.1).false
  have hnull_union : volume (s ∩ {c} ∪ (s ∩ Ioo 0 c ∪ s ∩ Ioo c 1)) =
      volume (s ∩ Ioo 0 c ∪ s ∩ Ioo c 1) :=
    le_antisymm ((measure_union_le _ _).trans (by simp [hnull])) (measure_mono subset_union_right)
  rw [hdecomp, hnull_union, measure_union hdisj (hs.inter measurableSet_Ioo)]

private theorem map_cyclicShift_volume_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (cyclicShift δ) = volume.restrict (Ioo (0 : ℝ) 1) := by
  ext s hs
  rw [Measure.map_apply (measurable_cyclicShift δ) hs,
    Measure.restrict_apply (measurable_cyclicShift δ hs), Measure.restrict_apply hs,
    volume_inter_Ioo_split hδ0 hδ1 (measurable_cyclicShift δ hs),
    volume_inter_Ioo_split (sub_pos.mpr hδ1) (sub_lt_self 1 hδ0) hs]
  have hleft : cyclicShift δ ⁻¹' s ∩ Ioo 0 δ =
      (fun u ↦ u + (1 - δ)) ⁻¹' (s ∩ Ioo (1 - δ) 1) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, cyclicShift]
    constructor
    · rintro ⟨hus, hu0, huδ⟩
      rw [ite_eq_right (not_lt.mpr huδ.le)] at hus
      exact ⟨hus, by linarith, by linarith⟩
    · rintro ⟨hus, hu1, hu2⟩
      have huδ : u < δ := by linarith
      rw [ite_eq_right (not_lt.mpr huδ.le)]
      exact ⟨hus, by linarith, huδ⟩
  have hright : cyclicShift δ ⁻¹' s ∩ Ioo δ 1 =
      (fun u ↦ u + (-δ)) ⁻¹' (s ∩ Ioo 0 (1 - δ)) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, cyclicShift, ← sub_eq_add_neg]
    constructor
    · rintro ⟨hus, hδu, hu1⟩
      rw [ite_eq_left hδu] at hus
      exact ⟨hus, by linarith, by linarith⟩
    · rintro ⟨hus, hu0, hu1⟩
      have hδu : δ < u := by linarith
      rw [ite_eq_left hδu]
      exact ⟨hus, hδu, by linarith⟩
  rw [hleft, hright, measure_preimage_add_right, measure_preimage_add_right, add_comm]

/-- Strong duality upper bound via quantile rearrangement: for probability measures `P` and `Q` on
`ℝ`, `transportOutperf P Q ≤ ⨆ a : ℝ, (cdf P a - cdf Q a)`. -/
theorem transportOutperf_le_iSup_cdf_sub (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    transportOutperf P Q ≤ ⨆ a : ℝ, (cdf P a - cdf Q a) := by
  let δ : ℝ := ⨆ a : ℝ, (cdf P a - cdf Q a)
  change transportOutperf P Q ≤ δ
  have hδ0 : 0 ≤ δ := iSup_cdf_sub_nonneg P Q
  have hδ1 : δ ≤ 1 := iSup_cdf_sub_le_one P Q
  let U : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  rcases hδ0.eq_or_lt with h0 | hpos
  · -- Case `δ = 0`: `cdf P ≤ cdf Q` everywhere, so the comonotone quantile coupling gives `0`.
    rw [← h0]
    let γ : Measure (ℝ × ℝ) := U.map fun u ↦ (P.quantile u, Q.quantile u)
    have hγ : TauCeti.IsCoupling γ P Q :=
      TauCeti.isCoupling_map_prodMk_of_measurePreserving
        (Measure.measurePreserving_quantile P) (Measure.measurePreserving_quantile Q)
    have hmeas : Measurable fun u : ℝ ↦ (P.quantile u, Q.quantile u) :=
      (Measure.measurable_quantile P).prodMk (Measure.measurable_quantile Q)
    have hempty : (fun u : ℝ ↦ (P.quantile u, Q.quantile u)) ⁻¹' outperfEvent ∩ Ioo 0 1 = ∅ := by
      refine eq_empty_of_forall_notMem fun u ⟨hquant, hu0, hu1⟩ ↦ ?_
      rw [mem_preimage, mem_outperfEvent] at hquant
      have hleP : u ≤ cdf P (P.quantile u) := Measure.le_cdf_quantile P hu1
      have hPQ : cdf P (P.quantile u) - cdf Q (P.quantile u) ≤ 0 :=
        h0 ▸ le_ciSup (bddAbove_range_cdf_sub P Q) (P.quantile u)
      have hleQ : u ≤ cdf Q (P.quantile u) := by linarith
      exact hquant.not_ge ((Measure.quantile_le_iff Q hu0 hu1).mpr hleQ)
    have hprob0 : couplingOutperfProb γ = 0 := by
      rw [couplingOutperfProb_def, measureReal_def,
        Measure.map_apply hmeas measurableSet_outperfEvent,
        Measure.restrict_apply (hmeas measurableSet_outperfEvent), hempty, measure_empty,
        ENNReal.toReal_zero]
    exact (transportOutperf_le_couplingOutperfProb hγ).trans_eq hprob0
  · rcases hδ1.eq_or_lt with h1 | hlt1
    · -- Case `δ = 1`: immediate from `transportOutperf P Q ≤ 1`.
      rw [h1]
      exact transportOutperf_le_one P Q
    · -- Case `0 < δ < 1`: cyclic quantile shift on `Ioo 0 1` limits `y > x` to `(0, δ]`.
      have hshift_mp : MeasurePreserving (cyclicShift δ) U U :=
        ⟨measurable_cyclicShift δ, map_cyclicShift_volume_Ioo hpos hlt1⟩
      let γ : Measure (ℝ × ℝ) := U.map fun u ↦ (P.quantile u, Q.quantile (cyclicShift δ u))
      have hγ : TauCeti.IsCoupling γ P Q :=
        TauCeti.isCoupling_map_prodMk_of_measurePreserving
          (Measure.measurePreserving_quantile P)
          ((Measure.measurePreserving_quantile Q).comp hshift_mp)
      have hmeas : Measurable fun u : ℝ ↦ (P.quantile u, Q.quantile (cyclicShift δ u)) :=
        (Measure.measurable_quantile P).prodMk
          ((Measure.measurable_quantile Q).comp (measurable_cyclicShift δ))
      have hsub :
          (fun u : ℝ ↦ (P.quantile u, Q.quantile (cyclicShift δ u))) ⁻¹' outperfEvent ∩
            Ioo 0 1 ⊆ Ioc 0 δ := by
        rintro u ⟨hquant, hu0, hu1⟩
        rw [mem_preimage, mem_outperfEvent] at hquant
        refine ⟨hu0, le_of_not_gt fun hδu ↦ ?_⟩
        rw [cyclicShift, ite_eq_left hδu] at hquant
        have hleP : u ≤ cdf P (P.quantile u) := Measure.le_cdf_quantile P hu1
        have hPQ : cdf P (P.quantile u) - cdf Q (P.quantile u) ≤ δ :=
          le_ciSup (bddAbove_range_cdf_sub P Q) (P.quantile u)
        have hleQ : u - δ ≤ cdf Q (P.quantile u) := by linarith
        have hQleP : Q.quantile (u - δ) ≤ P.quantile u :=
          (Measure.quantile_le_iff Q (by linarith) (by linarith)).mpr hleQ
        exact hquant.not_ge hQleP
      have hγle : γ outperfEvent ≤ ENNReal.ofReal δ := by
        rw [Measure.map_apply hmeas measurableSet_outperfEvent,
          Measure.restrict_apply (hmeas measurableSet_outperfEvent)]
        calc volume ((fun u : ℝ ↦ (P.quantile u, Q.quantile (cyclicShift δ u))) ⁻¹'
              outperfEvent ∩ Ioo 0 1)
            ≤ volume (Ioc 0 δ) := measure_mono hsub
          _ = ENNReal.ofReal δ := by rw [Real.volume_Ioc, sub_zero]
      have hproble : couplingOutperfProb γ ≤ δ := by
        rw [couplingOutperfProb_def, measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal hpos.le hγle
      exact (transportOutperf_le_couplingOutperfProb hγ).trans hproble

/-- One-dimensional dual formula (`iSup` form): for any two probability measures `P` and `Q` on
`ℝ`, the worst-case coupling outperformance probability equals `⨆ a : ℝ, (cdf P a - cdf Q a)`. -/
theorem transportOutperf_eq_iSup_cdf_sub (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    transportOutperf P Q = ⨆ a : ℝ, (cdf P a - cdf Q a) :=
  le_antisymm (transportOutperf_le_iSup_cdf_sub P Q) (iSup_cdf_sub_le_transportOutperf P Q)

/-- One-dimensional dual formula (`sSup` form): for any two probability measures `P` and `Q` on
`ℝ`, `transportOutperf P Q = sSup (Set.range fun a : ℝ ↦ cdf P a - cdf Q a)`. -/
theorem transportOutperf_eq_sSup_cdf_sub (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    transportOutperf P Q = sSup (Set.range fun a : ℝ ↦ cdf P a - cdf Q a) :=
  transportOutperf_eq_iSup_cdf_sub P Q

/-- First-order stochastic dominance characterization of zero worst-case outperformance:
`transportOutperf P Q = 0` if and only if `cdf P a ≤ cdf Q a` for all `a ∈ ℝ`. -/
theorem transportOutperf_eq_zero_iff_cdf_le (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    transportOutperf P Q = 0 ↔ ∀ a : ℝ, cdf P a ≤ cdf Q a := by
  refine ⟨fun h0 a ↦ ?_, fun hle ↦ ?_⟩
  · have h := cdf_sub_le_transportOutperf P Q a
    linarith
  · refine le_antisymm ?_ (transportOutperf_nonneg P Q)
    rw [transportOutperf_eq_iSup_cdf_sub]
    exact ciSup_le fun a ↦ sub_nonpos.mpr (hle a)

/-- Strict positivity of `transportOutperf P Q` is equivalent to `cdf Q a < cdf P a` at some
threshold `a ∈ ℝ`. -/
theorem transportOutperf_pos_iff_exists_cdf_lt (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    0 < transportOutperf P Q ↔ ∃ a : ℝ, cdf Q a < cdf P a := by
  refine ⟨fun hpos ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · by_contra! hle
    exact hpos.ne' ((transportOutperf_eq_zero_iff_cdf_le P Q).mpr hle)
  · exact (sub_pos.mpr ha).trans_le (cdf_sub_le_transportOutperf P Q a)

/-! ### Semicontinuity, attainment of the dual threshold, and sharpness -/

/-- Every cumulative distribution function `cdf P` on `ℝ` is upper semicontinuous (being monotone
and right continuous). -/
private theorem upperSemicontinuous_cdf (P : Measure ℝ) : UpperSemicontinuous (cdf P) := by
  intro x y hy
  obtain ⟨U, hUOpen, hxU, hUSub⟩ :=
    mem_nhdsWithin.mp (((cdf P).right_continuous x) (Iio_mem_nhds hy))
  refine Filter.mem_of_superset (hUOpen.mem_nhds hxU) fun x' hx' ↦ ?_
  rcases le_or_gt x x' with hxx' | hxx'
  · exact hUSub ⟨hx', hxx'⟩
  · exact ((cdf P).mono hxx'.le).trans_lt hy

/-- When `cdf Q` is continuous, `a ↦ cdf P a - cdf Q a` is upper semicontinuous on `ℝ`. -/
private theorem upperSemicontinuous_cdf_sub_of_continuous (P Q : Measure ℝ)
    (hQ : Continuous (cdf Q)) :
    UpperSemicontinuous fun a : ℝ ↦ cdf P a - cdf Q a := by
  intro x y hy
  change cdf P x - cdf Q x < y at hy
  have hP := upperSemicontinuous_cdf P x (cdf P x + (y - (cdf P x - cdf Q x)) / 2) (by linarith)
  have hQ' : ∀ᶠ x' in 𝓝 x, cdf Q x - (y - (cdf P x - cdf Q x)) / 2 < cdf Q x' :=
    (hQ.tendsto x) (Ioi_mem_nhds (by linarith))
  filter_upwards [hP, hQ'] with x' hx'P hx'Q
  change cdf P x' - cdf Q x' < y
  change cdf P x' < _ at hx'P
  linarith

/-- Attainment of a dual maximizing threshold: if `P` and `Q` are probability measures on `ℝ`,
`cdf Q` is continuous, and `0 < transportOutperf P Q`, then there exists `a ∈ ℝ` such that
`cdf P a - cdf Q a = transportOutperf P Q`. -/
theorem exists_cdf_sub_eq_transportOutperf_of_continuous (P Q : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hQ : Continuous (cdf Q)) (hpos : 0 < transportOutperf P Q) :
    ∃ a : ℝ, cdf P a - cdf Q a = transportOutperf P Q := by
  let f : ℝ → ℝ := fun a ↦ cdf P a - cdf Q a
  let δ : ℝ := transportOutperf P Q
  have hf_usc : UpperSemicontinuous f := upperSemicontinuous_cdf_sub_of_continuous P Q hQ
  have hhalf : 0 < δ / 2 := half_pos hpos
  obtain ⟨A, hA⟩ :=
    eventually_atBot.mp ((tendsto_cdf_sub_atBot P Q).eventually (eventually_lt_nhds hhalf))
  obtain ⟨B, hB⟩ :=
    eventually_atTop.mp ((tendsto_cdf_sub_atTop P Q).eventually (eventually_lt_nhds hhalf))
  have hlt_sup : δ / 2 < sSup (Set.range f) := by
    rw [← transportOutperf_eq_sSup_cdf_sub P Q]
    exact half_lt_self hpos
  obtain ⟨_, ⟨a₀, rfl⟩, ha₀⟩ := exists_lt_of_lt_csSup (range_nonempty f) hlt_sup
  have hAa₀ : A < a₀ := lt_of_not_ge fun h ↦ (hA a₀ h).not_gt ha₀
  have ha₀B : a₀ < B := lt_of_not_ge fun h ↦ (hB a₀ h).not_gt ha₀
  have hne : (Icc A B).Nonempty := ⟨a₀, hAa₀.le, ha₀B.le⟩
  obtain ⟨aMax, _, hmax⟩ :=
    (hf_usc.upperSemicontinuousOn (Icc A B)).exists_isMaxOn hne isCompact_Icc
  have hfaMax : δ / 2 < f aMax := ha₀.trans_le (isMaxOn_iff.mp hmax a₀ ⟨hAa₀.le, ha₀B.le⟩)
  refine ⟨aMax, le_antisymm (cdf_sub_le_transportOutperf P Q aMax) ?_⟩
  rw [transportOutperf_eq_sSup_cdf_sub P Q]
  refine csSup_le (range_nonempty f) ?_
  rintro _ ⟨a, rfl⟩
  by_cases haA : a ≤ A
  · exact ((hA a haA).trans hfaMax).le
  · by_cases hBa : B ≤ a
    · exact ((hB a hBa).trans hfaMax).le
    · exact isMaxOn_iff.mp hmax a ⟨(not_le.mp haA).le, (not_le.mp hBa).le⟩

/-- If `P` is an atomless probability measure on `ℝ` (`NullSingletonClass P`), `Q ∈ klBall P ε`,
and `0 < transportOutperf P Q`, then `Q ≪ P` forces `Q` to be atomless as well, so `cdf Q` is
continuous and the dual threshold `a ∈ ℝ` is attained. -/
theorem exists_cdf_sub_eq_transportOutperf_of_mem_klBall_of_noAtoms {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [NullSingletonClass P] {ε : ℝ} (hQ : Q ∈ klBall P ε)
    (hpos : 0 < transportOutperf P Q) :
    ∃ a : ℝ, cdf P a - cdf Q a = transportOutperf P Q := by
  have : IsProbabilityMeasure Q := hQ.1
  have : NullSingletonClass Q := ⟨fun x ↦ hQ.2.1 (measure_singleton x)⟩
  exact exists_cdf_sub_eq_transportOutperf_of_continuous P Q
    (Measure.continuous_cdf_of_noAtoms Q) hpos

/-- Sharpness of the continuity hypothesis in `exists_cdf_sub_eq_transportOutperf_of_continuous`:
for the uniform probability measure `P = volume.restrict (Ioo 0 1)` and the atomic probability
measure `Q = Measure.dirac 1`, `transportOutperf P Q = 1` whereas `cdf P a - cdf Q a < 1` for
every `a ∈ ℝ`, so the dual supremum is not attained at any real threshold `a`. -/
theorem not_exists_cdf_sub_eq_transportOutperf_uniform_dirac :
    let P : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let Q : Measure ℝ := Measure.dirac (1 : ℝ)
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      transportOutperf P Q = 1 ∧
      (∀ a : ℝ, cdf P a - cdf Q a < 1) ∧
      ¬ ∃ a : ℝ, cdf P a - cdf Q a = transportOutperf P Q := by
  classical
  intro P Q
  have hPprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hQprob : IsProbabilityMeasure Q := inferInstance
  have hT : transportOutperf P Q = 1 := by
    have hcost : TauCeti.transportCost outperfCost P Q = 1 := by
      rw [TauCeti.transportCost_dirac_right measurable_outperfCost (1 : ℝ)]
      have hfun : (fun x : ℝ ↦ outperfCost (x, 1)) = (Iio (1 : ℝ)).indicator 1 := by
        ext x
        simp [indicator_apply]
      rw [hfun, lintegral_indicator measurableSet_Iio, Pi.one_def, setLIntegral_one,
        Measure.restrict_apply measurableSet_Iio]
      have hinter : Iio (1 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 :=
        inter_eq_self_of_subset_right Ioo_subset_Iio_self
      rw [hinter, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    rw [transportOutperf_def, hcost, ENNReal.toReal_one]
  have hlt : ∀ a : ℝ, cdf P a - cdf Q a < 1 := by
    intro a
    rcases le_or_gt 1 a with ha1 | ha1
    · have hQa : cdf Q a = 1 := by
        rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic,
          indicator_of_mem (mem_Iic.mpr ha1), Pi.one_apply, ENNReal.toReal_one]
      linarith [cdf_le_one P a]
    · rcases le_or_gt a 0 with ha0 | ha0
      · have hPa : cdf P a = 0 := by
          have hempty : Iic a ∩ Ioo (0 : ℝ) 1 = ∅ :=
            eq_empty_of_forall_notMem fun x ⟨hxa, hx0, _⟩ ↦ (hx0.trans_le hxa).not_ge ha0
          rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic, hempty,
            measure_empty, ENNReal.toReal_zero]
        linarith [cdf_nonneg Q a]
      · have hPa : cdf P a = a := by
          have hinter : Iic a ∩ Ioo (0 : ℝ) 1 = Ioc 0 a := by
            ext x
            simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
            exact ⟨fun ⟨hxa, hx0, _⟩ ↦ ⟨hx0, hxa⟩, fun ⟨hx0, hxa⟩ ↦ ⟨hxa, hx0, hxa.trans_lt ha1⟩⟩
          rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic, hinter,
            Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha0.le]
        linarith [cdf_nonneg Q a]
  refine ⟨hPprob, hQprob, hT, hlt, ?_⟩
  rintro ⟨a, ha⟩
  exact (hlt a).ne (ha.trans hT)

/-! ### Interchange of suprema for `V_ε(P)` -/

/-- For any threshold `a : ℝ`, the set of competing CDF values `{cdf Q a | Q ∈ klBall P ε}` is
bounded below by `0`. -/
theorem bddBelow_image_cdf_klBall (P : Measure ℝ) (ε a : ℝ) :
    BddBelow ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  exact cdf_nonneg Q a

/-- For a probability measure `P` and any threshold `a : ℝ`, `{cdf Q a | Q ∈ klBall P ε}` is
nonempty. -/
theorem nonempty_image_cdf_klBall (P : Measure ℝ) [IsProbabilityMeasure P] (ε a : ℝ) :
    ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε).Nonempty :=
  (klBall_nonempty P ε).image (fun Q ↦ cdf Q a)

/-- For any threshold `a : ℝ`, `{cdf P a - cdf Q a | Q ∈ klBall P ε}` is bounded above by `1`. -/
theorem bddAbove_image_cdf_sub_klBall (P : Measure ℝ) (ε a : ℝ) :
    BddAbove ((fun Q : Measure ℝ ↦ cdf P a - cdf Q a) '' klBall P ε) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  linarith [cdf_le_one P a, cdf_nonneg Q a]

/-- For a probability measure `P` and any threshold `a : ℝ`,
`{cdf P a - cdf Q a | Q ∈ klBall P ε}` is nonempty. -/
theorem nonempty_image_cdf_sub_klBall (P : Measure ℝ) [IsProbabilityMeasure P] (ε a : ℝ) :
    ((fun Q : Measure ℝ ↦ cdf P a - cdf Q a) '' klBall P ε).Nonempty :=
  (klBall_nonempty P ε).image (fun Q ↦ cdf P a - cdf Q a)

/-- The family `Q ↦ ⨆ a : ℝ, (cdf P a - cdf Q.1 a)` indexed by the subtype `klBall P ε` is bounded
above by `1`. -/
theorem bddAbove_range_klBall_iSup_cdf_sub (P : Measure ℝ) (ε : ℝ) :
    BddAbove (Set.range fun Q : klBall P ε ↦ ⨆ a : ℝ, (cdf P a - cdf Q.1 a)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨Q, rfl⟩
  exact iSup_cdf_sub_le_one P Q.1

/-- For fixed `a : ℝ`, the family `Q ↦ cdf P a - cdf Q.1 a` indexed by the subtype `klBall P ε` is
bounded above by `1`. -/
theorem bddAbove_range_klBall_cdf_sub (P : Measure ℝ) (ε a : ℝ) :
    BddAbove (Set.range fun Q : klBall P ε ↦ cdf P a - cdf Q.1 a) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨Q, rfl⟩
  linarith [cdf_le_one P a, cdf_nonneg Q.1 a]

/-- For a probability measure `P`, the range of `a ↦ ⨆ Q : klBall P ε, (cdf P a - cdf Q.1 a)` is
bounded above by `1`. -/
theorem bddAbove_range_iSup_klBall_cdf_sub (P : Measure ℝ) [IsProbabilityMeasure P] (ε : ℝ) :
    BddAbove (Set.range fun a : ℝ ↦ ⨆ Q : klBall P ε, (cdf P a - cdf Q.1 a)) := by
  have : Nonempty (klBall P ε) := (klBall_nonempty P ε).to_subtype
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ciSup_le fun Q ↦ by linarith [cdf_le_one P a, cdf_nonneg Q.1 a]

/-- Dual representation of the robust outperformance value `V_ε(P)` as an iterated supremum over
`Q : klBall P ε` and `a : ℝ`. -/
theorem robustOutperfVal_eq_iSup_klBall_iSup_cdf_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    (ε : ℝ) :
    robustOutperfVal P ε = ⨆ Q : klBall P ε, ⨆ a : ℝ, (cdf P a - cdf Q.1 a) := by
  have hcongr : transportOutperf P '' klBall P ε =
      (fun Q : Measure ℝ ↦ ⨆ a : ℝ, (cdf P a - cdf Q a)) '' klBall P ε := by
    refine image_congr fun Q hQ ↦ ?_
    have : IsProbabilityMeasure Q := hQ.1
    exact transportOutperf_eq_iSup_cdf_sub P Q
  rw [robustOutperfVal_def, hcongr, image_eq_range, iSup]

/-- Interchange of suprema for `V_ε(P)` (subtype `iSup` form): the outer maximization over
`Q ∈ klBall P ε` and inner maximization over `a ∈ ℝ` commute. -/
theorem robustOutperfVal_eq_iSup_iSup_klBall_cdf_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    (ε : ℝ) :
    robustOutperfVal P ε = ⨆ a : ℝ, ⨆ Q : klBall P ε, (cdf P a - cdf Q.1 a) := by
  have : Nonempty (klBall P ε) := (klBall_nonempty P ε).to_subtype
  rw [robustOutperfVal_eq_iSup_klBall_iSup_cdf_sub]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun Q ↦ ciSup_le fun a ↦ ?_
    exact (le_ciSup (bddAbove_range_klBall_cdf_sub P ε a) Q).trans
      (le_ciSup (bddAbove_range_iSup_klBall_cdf_sub P ε) a)
  · refine ciSup_le fun a ↦ ciSup_le fun Q ↦ ?_
    exact (le_ciSup (bddAbove_range_cdf_sub P Q.1) a).trans
      (le_ciSup (bddAbove_range_klBall_iSup_cdf_sub P ε) Q)

/-- Interchange of suprema for `V_ε(P)` (`sSup`-over-`klBall` form):
`robustOutperfVal P ε = ⨆ a : ℝ, sSup ((fun Q ↦ cdf P a - cdf Q a) '' klBall P ε)`. -/
theorem robustOutperfVal_eq_iSup_sSup_klBall_cdf_sub (P : Measure ℝ) [IsProbabilityMeasure P]
    (ε : ℝ) :
    robustOutperfVal P ε =
      ⨆ a : ℝ, sSup ((fun Q : Measure ℝ ↦ cdf P a - cdf Q a) '' klBall P ε) := by
  rw [robustOutperfVal_eq_iSup_iSup_klBall_cdf_sub]
  congr 1 with a
  rw [image_eq_range, iSup]

/-- For fixed `a ∈ ℝ` and a probability measure `P`, maximizing `cdf P a - cdf Q a` over
`Q ∈ klBall P ε` equals `cdf P a - sInf {cdf Q a | Q ∈ klBall P ε}`. -/
theorem sSup_cdf_sub_klBall_eq_sub_sInf (P : Measure ℝ) [IsProbabilityMeasure P] (ε a : ℝ) :
    sSup ((fun Q : Measure ℝ ↦ cdf P a - cdf Q a) '' klBall P ε) =
      cdf P a - sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε) := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_image_cdf_sub_klBall P ε a) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact sub_le_sub_left (csInf_le (bddBelow_image_cdf_klBall P ε a) ⟨Q, hQ, rfl⟩) (cdf P a)
  · rw [sub_le_comm]
    refine le_csInf (nonempty_image_cdf_klBall P ε a) ?_
    rintro _ ⟨Q, hQ, rfl⟩
    rw [sub_le_comm]
    exact le_csSup (bddAbove_image_cdf_sub_klBall P ε a) ⟨Q, hQ, rfl⟩

/-- Reduction of the robust outperformance value `V_ε(P)` to the inner CDF minimization programme
at each threshold `a ∈ ℝ`:
`robustOutperfVal P ε = ⨆ a : ℝ, (cdf P a - sInf {cdf Q a | Q ∈ klBall P ε})`. -/
theorem robustOutperfVal_eq_iSup_cdf_sub_sInf_klBall (P : Measure ℝ) [IsProbabilityMeasure P]
    (ε : ℝ) :
    robustOutperfVal P ε =
      ⨆ a : ℝ, (cdf P a - sInf ((fun Q : Measure ℝ ↦ cdf Q a) '' klBall P ε)) := by
  rw [robustOutperfVal_eq_iSup_sSup_klBall_cdf_sub]
  congr 1 with a
  exact sSup_cdf_sub_klBall_eq_sub_sInf P ε a

end Papers.arxiv_2509_01346
