module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rivka Gitik, Alejandro Cohen, "Variable
   Min-Cut Max-Flow Bounds and Algorithms in Finite Regime", arXiv:2507.14852 (v1),
   https://arxiv.org/abs/2507.14852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.Network.MinimumCut.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PairCutCapacity
public import TauCeti.Probability.Distributions.Binomial.Basic
import Mathlib.Data.Fintype.Powerset
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Network System Model for Variable Link Rates in Finite Regime

This module formalizes the foundational network model, link-rate uncertainty bounds, $s$–$d$
cuts, rate realizations, minimum cuts, and performance metrics from Section III of Gitik and
Cohen, *Variable Min-Cut Max-Flow Bounds and Algorithms in Finite Regime* (`arXiv:2507.14852v1`).

## Main declarations

* `Papers.arxiv_2507_14852.linkMeanBase`, `linkVar`: Bernoulli mean `1 - p` and binomial
  variance `RTT * p * (1 - p)` over `RTT` trials.
* `Papers.arxiv_2507_14852.bernoulli_link_mean_and_variance`: Probabilistic derivation of
  the single-link mean rate and normalized variance from independent Bernoulli trials.
* `Papers.arxiv_2507_14852.rawMaxRate`, `rawMinRate`, `rawMeanRate`: Unnormalized link-rate
  bounds with tunable deviation parameter `σ`.
* `Papers.arxiv_2507_14852.rttFactor`, `normMeanRate`, `normMaxRate`, `normMinRate`: RTT
  normalization relative to the maximum-RTT edge and normalized single-link rate bounds.
* `Papers.arxiv_2507_14852.IsAdmissibleCut`, `cutEdges`, `card_admissibleCuts`: $s$–$d$ cuts,
  cut edge sets, and exact cut count `2 ^ (|V| - 2)`.
* `Papers.arxiv_2507_14852.IsValidRealization`, `IsMinCut`: Interval-constrained edge rate
  realizations and minimum $s$–$d$ cuts via `TauCeti.TerminalCut`.
* `Papers.arxiv_2507_14852.throughput`, `inOrderDeliveryDelay`: Throughput and in-order
  delivery delay metrics.

## Source correspondence

* `main.tex`, Section III:
  Network definition (L126–128), Proposition `\ref{lem:link}` (L132–150), cut definition
  `\ref{def:cut}` and cut count (L158–162), realizations `\ref{def:realization}` (L164–166),
  minimum cut (L168–171), throughput & in-order delay (L175–181), RTT normalization (L185–186,
  L205).

## Formalization Notes

None in this module; RTT normalization (`L185–186`, `L205`) is represented explicitly as
`normMeanRate`, `normMaxRate`, and `normMinRate` alongside unnormalized `rawMaxRate`, `rawMinRate`.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2507_14852

section LinkRates

variable {V : Type*}

/-- Mean forward-link delivery probability `1 - p` at time `t⁻` for erasure probability `p`. -/
def linkMeanBase (p : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  1 - p e

theorem linkMeanBase_def (p : Sym2 V → ℝ) (e : Sym2 V) :
    linkMeanBase p e = 1 - p e := by
  rfl

/-- Binomial variance `RTT * p * (1 - p)` over `RTT` independent Bernoulli trials. -/
def linkVar (p : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (e : Sym2 V) : ℝ :=
  (rtt e : ℝ) * p e * (1 - p e)

theorem linkVar_def (p : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (e : Sym2 V) :
    linkVar p rtt e = (rtt e : ℝ) * p e * (1 - p e) := by
  rfl

lemma linkVar_nonneg {p : Sym2 V → ℝ} (rtt : Sym2 V → ℕ) {e : Sym2 V}
    (hp0 : 0 ≤ p e) (hp1 : p e ≤ 1) :
    0 ≤ linkVar p rtt e := by
  rw [linkVar_def]
  have h1 : 0 ≤ 1 - p e := sub_nonneg.mpr hp1
  positivity

lemma linkVar_le_quarter_mul_rtt (p : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (e : Sym2 V) :
    linkVar p rtt e ≤ (rtt e : ℝ) / 4 := by
  rw [linkVar_def]
  have hsq : 0 ≤ (p e - 1 / 2) ^ 2 := sq_nonneg _
  have hprob : p e * (1 - p e) ≤ 1 / 4 := by linarith
  have hrtt : (0 : ℝ) ≤ rtt e := Nat.cast_nonneg _
  calc
    (rtt e : ℝ) * p e * (1 - p e) = (rtt e : ℝ) * (p e * (1 - p e)) := by ring
    _ ≤ (rtt e : ℝ) * (1 / 4) := mul_le_mul_of_nonneg_left hprob hrtt
    _ = (rtt e : ℝ) / 4 := by ring

/-- Unnormalized upper link-rate bound `r(t⁻) + σ * √var / RTT`. -/
noncomputable def rawMaxRate (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : ℝ)
    (e : Sym2 V) : ℝ :=
  rPrev e + σ * Real.sqrt (var e) / (rtt e : ℝ)

theorem rawMaxRate_def (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : ℝ) (e : Sym2 V) :
    rawMaxRate rPrev var rtt σ e = rPrev e + σ * Real.sqrt (var e) / (rtt e : ℝ) := by
  rfl

/-- Unnormalized lower link-rate bound `r(t⁻) - σ * √var / RTT`. -/
noncomputable def rawMinRate (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : ℝ)
    (e : Sym2 V) : ℝ :=
  rPrev e - σ * Real.sqrt (var e) / (rtt e : ℝ)

theorem rawMinRate_def (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : ℝ) (e : Sym2 V) :
    rawMinRate rPrev var rtt σ e = rPrev e - σ * Real.sqrt (var e) / (rtt e : ℝ) := by
  rfl

/-- Unnormalized mean link rate `r(t⁻)`. -/
def rawMeanRate (rPrev : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  rPrev e

theorem rawMeanRate_def (rPrev : Sym2 V → ℝ) (e : Sym2 V) :
    rawMeanRate rPrev e = rPrev e := by
  rfl

lemma rawMinRate_le_rawMaxRate {rPrev var : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {σ : ℝ}
    (hσ : 0 ≤ σ) (e : Sym2 V) :
    rawMinRate rPrev var rtt σ e ≤ rawMaxRate rPrev var rtt σ e := by
  rw [rawMinRate_def, rawMaxRate_def]
  have hterm : 0 ≤ σ * Real.sqrt (var e) / (rtt e : ℝ) := by positivity
  linarith

end LinkRates

section BernoulliDerivation

/-- **Single-link Bernoulli/Binomial rate statistics (Proposition `lem:link`)**:
if `T ≥ 1` slot transmission successes `Y : Fin T → Ω → ℕ` are independent `Bernoulli(1 - p)`
random variables with erasure probability `p : unitInterval`, then their total success count `S`
has law `Binomial(T, 1 - p)`, expected empirical rate `(1 - p)`, binomial variance
`T * p * (1 - p)`, and empirical-rate standard deviation `√(T * p * (1 - p)) / T`. -/
theorem bernoulli_link_mean_and_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (hT : 0 < T) (p : unitInterval) {Y : Fin T → Ω → ℕ}
    (hindep : iIndepFun Y P)
    (hY : ∀ k, HasLaw (Y k) (bernoulliMeasure (1 : ℕ) 0 (unitInterval.symm p)) P) :
    HasLaw (fun ω ↦ ∑ k, Y k ω) (binomial T (unitInterval.symm p)) P ∧
      (∫ ω, ((∑ k, Y k ω : ℕ) : ℝ) / (T : ℝ) ∂P) = 1 - (p : ℝ) ∧
      Var[fun ω ↦ ((∑ k, Y k ω : ℕ) : ℝ); P] = (T : ℝ) * (p : ℝ) * (1 - p) ∧
      Var[fun ω ↦ ((∑ k, Y k ω : ℕ) : ℝ) / (T : ℝ); P] =
        (p : ℝ) * (1 - p) / (T : ℝ) ∧
      Real.sqrt Var[fun ω ↦ ((∑ k, Y k ω : ℕ) : ℝ) / (T : ℝ); P] =
        Real.sqrt ((T : ℝ) * (p : ℝ) * (1 - p)) / (T : ℝ) := by
  have hlaw : HasLaw (fun ω ↦ ∑ k, Y k ω) (binomial T (unitInterval.symm p)) P := by
    simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hY
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      ((binomial T (unitInterval.symm p)).map (Nat.cast : ℕ → ℝ))
      (binomial T (unitInterval.symm p)) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hreal : HasLaw (fun ω ↦ ((∑ k, Y k ω : ℕ) : ℝ))
      ((binomial T (unitInterval.symm p)).map (Nat.cast : ℕ → ℝ)) P := by
    simpa [Function.comp_def] using hcast.comp hlaw
  have hint_real :
      (∫ ω, ((∑ k, Y k ω : ℕ) : ℝ) ∂P) = ((unitInterval.symm p : unitInterval) : ℝ) * T :=
    ProbabilityTheory.integral_of_hasLaw_binomial hreal
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hq : ((unitInterval.symm p : unitInterval) : ℝ) = 1 - (p : ℝ) :=
    unitInterval.coe_symm_eq p
  have hmean : (∫ ω, ((∑ k, Y k ω : ℕ) : ℝ) / (T : ℝ) ∂P) = 1 - (p : ℝ) := by
    simp_rw [div_eq_mul_inv, MeasureTheory.integral_mul_const, hint_real, hq]
    field_simp [hTpos.ne']
  have hvarS : Var[fun ω ↦ ((∑ k, Y k ω : ℕ) : ℝ); P] = (T : ℝ) * (p : ℝ) * (1 - p) := by
    rw [TauCeti.Probability.variance_of_hasLaw_binomial hreal, hq]
    ring
  have hvarRate : Var[fun ω ↦ ((∑ k, Y k ω : ℕ) : ℝ) / (T : ℝ); P] =
      (p : ℝ) * (1 - p) / (T : ℝ) := by
    have hmul : (fun ω ↦ ((∑ k, Y k ω : ℕ) : ℝ) / (T : ℝ)) =
        fun ω ↦ (T : ℝ)⁻¹ * ((∑ k, Y k ω : ℕ) : ℝ) := by
      ext ω
      ring
    rw [hmul, ProbabilityTheory.variance_const_mul, hvarS]
    field_simp [hTpos.ne']
  have hstd : Real.sqrt Var[fun ω ↦ ((∑ k, Y k ω : ℕ) : ℝ) / (T : ℝ); P] =
      Real.sqrt ((T : ℝ) * (p : ℝ) * (1 - p)) / (T : ℝ) := by
    rw [hvarRate]
    have hp0 : 0 ≤ (p : ℝ) := p.2.1
    have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have hquot : (p : ℝ) * (1 - p) / (T : ℝ) =
        ((T : ℝ) * (p : ℝ) * (1 - p)) / (T : ℝ) ^ 2 := by
      field_simp [hTpos.ne']
    rw [hquot, Real.sqrt_div (by positivity), Real.sqrt_sq hTpos.le]
  exact ⟨hlaw, hmean, hvarS, hvarRate, hstd⟩

end BernoulliDerivation

section NormalizedRates

variable {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]

/-- Maximum round-trip time over all edges of `G` (defaulting to `1` on an edgeless graph). -/
noncomputable def maxRtt (rtt : Sym2 V → ℕ) : ℕ :=
  if h : G.edgeFinset.Nonempty then G.edgeFinset.sup' h rtt else 1

theorem le_maxRtt_of_mem {rtt : Sym2 V → ℕ} {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    rtt e ≤ maxRtt G rtt := by
  have hne : G.edgeFinset.Nonempty := ⟨e, he⟩
  rw [maxRtt]
  split_ifs
  exact Finset.le_sup' rtt he

theorem maxRtt_pos {rtt : Sym2 V → ℕ} (hrtt : ∀ e ∈ G.edgeFinset, 0 < rtt e) :
    0 < maxRtt G rtt := by
  rw [maxRtt]
  split_ifs with hne
  · obtain ⟨e, he⟩ := hne
    exact lt_of_lt_of_le (hrtt e he) (Finset.le_sup' rtt he)
  · exact Nat.one_pos

theorem exists_mem_maxRtt_eq (hne : G.edgeFinset.Nonempty) (rtt : Sym2 V → ℕ) :
    ∃ e ∈ G.edgeFinset, rtt e = maxRtt G rtt := by
  rw [maxRtt]
  split_ifs
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup' hne rtt
  exact ⟨e, he, heq.symm⟩

/-- RTT normalization factor `α_e = RTT_e / RTT_long` relative to the longest-RTT link. -/
noncomputable def rttFactor (rtt : Sym2 V → ℕ) (e : Sym2 V) : ℝ :=
  (rtt e : ℝ) / (maxRtt G rtt : ℝ)

theorem rttFactor_def (rtt : Sym2 V → ℕ) (e : Sym2 V) :
    rttFactor G rtt e = (rtt e : ℝ) / (maxRtt G rtt : ℝ) := by
  rfl

lemma rttFactor_pos {rtt : Sym2 V → ℕ} (hrtt : ∀ e ∈ G.edgeFinset, 0 < rtt e)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    0 < rttFactor G rtt e := by
  rw [rttFactor_def]
  exact div_pos (Nat.cast_pos.mpr (hrtt e he)) (Nat.cast_pos.mpr (maxRtt_pos G hrtt))

lemma rttFactor_le_one {rtt : Sym2 V → ℕ} (hrtt : ∀ e ∈ G.edgeFinset, 0 < rtt e)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    rttFactor G rtt e ≤ 1 := by
  rw [rttFactor_def, div_le_one (Nat.cast_pos.mpr (maxRtt_pos G hrtt))]
  exact Nat.cast_le.mpr (le_maxRtt_of_mem G he)

lemma rttFactor_eq_one_of_eq_max {rtt : Sym2 V → ℕ} (hrtt : ∀ e ∈ G.edgeFinset, 0 < rtt e)
    {e : Sym2 V} (he : rtt e = maxRtt G rtt) :
    rttFactor G rtt e = 1 := by
  rw [rttFactor_def, he, div_self (Nat.cast_ne_zero.mpr (maxRtt_pos G hrtt).ne')]

lemma rttFactor_lt_one_of_lt_max {rtt : Sym2 V → ℕ} (hrtt : ∀ e ∈ G.edgeFinset, 0 < rtt e)
    {e : Sym2 V} (hlt : rtt e < maxRtt G rtt) :
    rttFactor G rtt e < 1 := by
  rw [rttFactor_def, div_lt_one (Nat.cast_pos.mpr (maxRtt_pos G hrtt))]
  exact Nat.cast_lt.mpr hlt

/-- RTT-normalized mean link rate `r(t⁻) / α_e`. -/
noncomputable def normMeanRate (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (e : Sym2 V) : ℝ :=
  rPrev e / rttFactor G rtt e

theorem normMeanRate_def (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (e : Sym2 V) :
    normMeanRate G rPrev rtt e = rPrev e / rttFactor G rtt e := by
  rfl

/-- RTT-normalized upper link-rate bound `r(t⁻) / α_e + σ * √var / RTT`. -/
noncomputable def normMaxRate (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : ℝ)
    (e : Sym2 V) : ℝ :=
  normMeanRate G rPrev rtt e + σ * Real.sqrt (var e) / (rtt e : ℝ)

theorem normMaxRate_def (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : ℝ) (e : Sym2 V) :
    normMaxRate G rPrev var rtt σ e =
      normMeanRate G rPrev rtt e + σ * Real.sqrt (var e) / (rtt e : ℝ) := by
  rfl

/-- RTT-normalized lower link-rate bound `r(t⁻) / α_e - σ * √var / RTT`. -/
noncomputable def normMinRate (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : ℝ)
    (e : Sym2 V) : ℝ :=
  normMeanRate G rPrev rtt e - σ * Real.sqrt (var e) / (rtt e : ℝ)

theorem normMinRate_def (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : ℝ) (e : Sym2 V) :
    normMinRate G rPrev var rtt σ e =
      normMeanRate G rPrev rtt e - σ * Real.sqrt (var e) / (rtt e : ℝ) := by
  rfl

lemma normMinRate_le_normMeanRate {rPrev var : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {σ : ℝ}
    (hσ : 0 ≤ σ) (e : Sym2 V) :
    normMinRate G rPrev var rtt σ e ≤ normMeanRate G rPrev rtt e := by
  rw [normMinRate_def]
  have hterm : 0 ≤ σ * Real.sqrt (var e) / (rtt e : ℝ) := by positivity
  linarith

lemma normMeanRate_le_normMaxRate {rPrev var : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {σ : ℝ}
    (hσ : 0 ≤ σ) (e : Sym2 V) :
    normMeanRate G rPrev rtt e ≤ normMaxRate G rPrev var rtt σ e := by
  rw [normMaxRate_def]
  have hterm : 0 ≤ σ * Real.sqrt (var e) / (rtt e : ℝ) := by positivity
  linarith

lemma normMinRate_le_normMaxRate {rPrev var : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {σ : ℝ}
    (hσ : 0 ≤ σ) (e : Sym2 V) :
    normMinRate G rPrev var rtt σ e ≤ normMaxRate G rPrev var rtt σ e :=
  (normMinRate_le_normMeanRate G hσ e).trans (normMeanRate_le_normMaxRate G hσ e)

end NormalizedRates

section CutsAndRealizations

variable {V : Type*}

/-- An admissible $s$–$d$ cut side `S : Finset V` containing source `s` and excluding sink `d`. -/
def IsAdmissibleCut (s d : V) (S : Finset V) : Prop :=
  TauCeti.TerminalCut.IsAdmissible {s} {d} S

@[simp]
theorem isAdmissibleCut_iff (s d : V) (S : Finset V) :
    IsAdmissibleCut s d S ↔ s ∈ S ∧ d ∉ S := by
  rw [IsAdmissibleCut]
  exact TauCeti.TerminalCut.isAdmissible_singleton

/-- The finite set of edges of `G` crossing an $s$–$d$ cut `(S, Sᶜ)`. -/
noncomputable def cutEdges (G : SimpleGraph V) [Fintype G.edgeSet] (S : Finset V) :
    Finset (Sym2 V) :=
  let := Classical.decPred (fun e : Sym2 V ↦ e.Crosses (S : Set V))
  G.edgeFinset.filter (fun e ↦ e.Crosses (S : Set V))

@[simp]
theorem mem_cutEdges_iff {G : SimpleGraph V} [Fintype G.edgeSet] {S : Finset V} {e : Sym2 V} :
    e ∈ cutEdges G S ↔ e ∈ G.edgeFinset ∧ e.Crosses (S : Set V) := by
  classical
  simp [cutEdges]

lemma cutEdges_subset_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet] (S : Finset V) :
    cutEdges G S ⊆ G.edgeFinset := by
  intro e he
  exact (mem_cutEdges_iff.mp he).1

@[simp]
theorem cutEdges_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Finset V) :
    cutEdges G Sᶜ = cutEdges G S := by
  ext e
  simp only [mem_cutEdges_iff, Finset.coe_compl, Sym2.crosses_compl]

/-- Exact count of distinct $s$–$d$ cuts (`2 ^ (|V| - 2)`) for distinct terminals `s ≠ d`. -/
theorem card_admissibleCuts [Fintype V] {s d : V} (hsd : s ≠ d) :
    Nat.card {S : Finset V // IsAdmissibleCut s d S} = 2 ^ (Fintype.card V - 2) := by
  classical
  let U : Finset V := (Finset.univ.erase d).erase s
  have hU_card : U.card = Fintype.card V - 2 := by
    have hsU : s ∈ (Finset.univ : Finset V).erase d :=
      Finset.mem_erase.mpr ⟨hsd, Finset.mem_univ s⟩
    have hdU : d ∈ (Finset.univ : Finset V) := Finset.mem_univ d
    have h1 : ((Finset.univ : Finset V).erase d).card = Fintype.card V - 1 := by
      simp [Finset.card_erase_of_mem hdU]
    have h2 : U.card = ((Finset.univ : Finset V).erase d).card - 1 :=
      Finset.card_erase_of_mem hsU
    omega
  let e : {S : Finset V // IsAdmissibleCut s d S} ≃ {T : Finset V // T ⊆ U} :=
    { toFun := fun S ↦ ⟨S.1.erase s, fun x hx ↦ by
        obtain ⟨hxne, hxS⟩ := Finset.mem_erase.mp hx
        have hadm := (isAdmissibleCut_iff s d S.1).mp S.2
        have hxd : x ≠ d := fun h ↦ hadm.2 (h ▸ hxS)
        exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_erase.mpr ⟨hxd, Finset.mem_univ x⟩⟩⟩
      invFun := fun T ↦ ⟨insert s T.1, (isAdmissibleCut_iff s d _).mpr ⟨Finset.mem_insert_self _ _,
        fun h ↦ by
          rcases Finset.mem_insert.mp h with hds | hdT
          · exact hsd hds.symm
          · have hmem := T.2 hdT
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1 rfl⟩⟩
      left_inv := fun S ↦ by
        ext x
        have hsS : s ∈ S.1 := ((isAdmissibleCut_iff s d S.1).mp S.2).1
        simp [Finset.insert_erase hsS]
      right_inv := fun T ↦ by
        ext x
        have hsT : s ∉ T.1 := fun hs ↦ by
          have hmem := T.2 hs
          exact (Finset.mem_erase.mp hmem).1 rfl
        simp [Finset.erase_insert hsT] }
  rw [Nat.card_congr e]
  have ePow : {T : Finset V // T ⊆ U} ≃ U.powerset :=
    { toFun := fun T ↦ ⟨T.1, Finset.mem_powerset.mpr T.2⟩
      invFun := fun T ↦ ⟨T.1, Finset.mem_powerset.mp T.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr ePow, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset,
    hU_card]

/-- Restrict an edge capacity function to `G.edgeSet`, setting non-edges to zero. -/
noncomputable def edgeSupported (G : SimpleGraph V) (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  let := Classical.dec (e ∈ G.edgeSet)
  if e ∈ G.edgeSet then w e else 0

@[simp]
theorem edgeSupported_apply_of_mem {G : SimpleGraph V} (w : Sym2 V → ℝ) {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    edgeSupported G w e = w e := by
  classical
  simp [edgeSupported, he]

@[simp]
theorem edgeSupported_apply_of_not_mem {G : SimpleGraph V} (w : Sym2 V → ℝ) {e : Sym2 V}
    (he : e ∉ G.edgeSet) :
    edgeSupported G w e = 0 := by
  classical
  simp [edgeSupported, he]

lemma edgeSupported_eq_self {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e, e ∉ G.edgeSet → w e = 0) :
    edgeSupported G w = w := by
  ext e
  by_cases he : e ∈ G.edgeSet
  · exact edgeSupported_apply_of_mem w he
  · rw [edgeSupported_apply_of_not_mem w he, hw e he]

/-- Bridge between `TauCeti.pairCutCapacity` and summing weights over `cutEdges G S` when
capacities vanish off the edge set of `G`. -/
theorem pairCutCapacity_eq_sum_cutEdges [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {r : Sym2 V → ℝ} (hr_supp : ∀ e, e ∉ G.edgeSet → r e = 0) (S : Finset V) :
    TauCeti.pairCutCapacity r S = ∑ e ∈ cutEdges G S, r e := by
  classical
  rw [TauCeti.pairCutCapacity_def]
  have h1 : (∑ p : Sym2 V, if p.Crosses (S : Set V) then r p else 0) =
      ∑ p ∈ (Finset.univ : Finset (Sym2 V)).filter (fun p ↦ p.Crosses (S : Set V)), r p := by
    rw [Finset.sum_filter]
  rw [h1]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (mem_cutEdges_iff.mp he).2⟩
  · intro e he_filt he_cut
    have hcr : e.Crosses (S : Set V) := (Finset.mem_filter.mp he_filt).2
    have hnot : e ∉ G.edgeFinset := fun hmem ↦ he_cut (mem_cutEdges_iff.mpr ⟨hmem, hcr⟩)
    exact hr_supp e (by simpa [SimpleGraph.mem_edgeFinset] using hnot)

@[simp]
theorem pairCutCapacity_edgeSupported_eq_sum [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : Sym2 V → ℝ) (S : Finset V) :
    TauCeti.pairCutCapacity (edgeSupported G w) S = ∑ e ∈ cutEdges G S, w e := by
  rw [pairCutCapacity_eq_sum_cutEdges G (fun e he ↦ edgeSupported_apply_of_not_mem w he) S]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heG : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp (cutEdges_subset_edgeFinset S he)
  exact edgeSupported_apply_of_mem w heG

/-- A valid edge-rate realization `r` supported on `G` with `r e ∈ [lo e, hi e]` on edges. -/
def IsValidRealization (G : SimpleGraph V) (lo hi r : Sym2 V → ℝ) : Prop :=
  (∀ e, e ∉ G.edgeSet → r e = 0) ∧ (∀ e ∈ G.edgeSet, lo e ≤ r e ∧ r e ≤ hi e)

theorem isValidRealization_iff (G : SimpleGraph V) (lo hi r : Sym2 V → ℝ) :
    IsValidRealization G lo hi r ↔
      (∀ e, e ∉ G.edgeSet → r e = 0) ∧ (∀ e ∈ G.edgeSet, lo e ≤ r e ∧ r e ≤ hi e) := by
  rfl

lemma isValidRealization_edgeSupported {G : SimpleGraph V} {lo hi w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, lo e ≤ w e ∧ w e ≤ hi e) :
    IsValidRealization G lo hi (edgeSupported G w) := by
  refine ⟨fun e he ↦ edgeSupported_apply_of_not_mem w he, fun e he ↦ ?_⟩
  rw [edgeSupported_apply_of_mem w he]
  exact hw e he

/-- `S` is a minimum $s$–$d$ cut of `G` under edge-rate assignment `r` restricted to `G.edgeSet`. -/
def IsMinCut [Fintype V] (G : SimpleGraph V) (s d : V) (r : Sym2 V → ℝ) (S : Finset V) : Prop :=
  TauCeti.TerminalCut.IsMinimum (TauCeti.pairCutCapacity (edgeSupported G r)) {s} {d} S

theorem isMinCut_iff [Fintype V] (G : SimpleGraph V) (s d : V) (r : Sym2 V → ℝ) (S : Finset V) :
    IsMinCut G s d r S ↔
      IsAdmissibleCut s d S ∧
        ∀ T, IsAdmissibleCut s d T →
          TauCeti.pairCutCapacity (edgeSupported G r) S ≤
            TauCeti.pairCutCapacity (edgeSupported G r) T := by
  rw [IsMinCut, TauCeti.TerminalCut.isMinimum_singleton_iff]
  simp only [isAdmissibleCut_iff, and_imp, and_assoc]

theorem isMinCut_iff_sum [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (s d : V)
    (r : Sym2 V → ℝ) (S : Finset V) :
    IsMinCut G s d r S ↔
      IsAdmissibleCut s d S ∧
        ∀ T, IsAdmissibleCut s d T →
          ∑ e ∈ cutEdges G S, r e ≤ ∑ e ∈ cutEdges G T, r e := by
  rw [isMinCut_iff]
  simp only [pairCutCapacity_edgeSupported_eq_sum]

theorem exists_isMinCut [Fintype V] (G : SimpleGraph V) {s d : V} (hsd : s ≠ d)
    (r : Sym2 V → ℝ) :
    ∃ S, IsMinCut G s d r S :=
  TauCeti.TerminalCut.exists_minimum (TauCeti.pairCutCapacity (edgeSupported G r))
    (Finset.disjoint_singleton.mpr hsd)

theorem isMinCut_iff_pairMinimumValue [Fintype V] (G : SimpleGraph V) (s d : V)
    (r : Sym2 V → ℝ) (S : Finset V) :
    IsMinCut G s d r S ↔
      IsAdmissibleCut s d S ∧
        TauCeti.pairCutCapacity (edgeSupported G r) S =
          TauCeti.TerminalCut.pairMinimumValue
            (TauCeti.pairCutCapacity (edgeSupported G r)) s d := by
  rw [IsMinCut, TauCeti.TerminalCut.isMinimum_singleton_iff_pairMinimumValue_eq,
    isAdmissibleCut_iff, and_assoc]

/-- Network throughput (`deliveredBits / transmissions`) for `0 < transmissions`. -/
noncomputable def throughput (deliveredBits transmissions : ℝ) : ℝ :=
  deliveredBits / transmissions

theorem throughput_def (deliveredBits transmissions : ℝ) :
    throughput deliveredBits transmissions = deliveredBits / transmissions := by
  rfl

lemma throughput_nonneg {deliveredBits transmissions : ℝ}
    (hb : 0 ≤ deliveredBits) (ht : 0 < transmissions) :
    0 ≤ throughput deliveredBits transmissions :=
  div_nonneg hb ht.le

/-- In-order delivery delay (`decodeTime - sendTime`). -/
def inOrderDeliveryDelay (sendTime decodeTime : ℝ) : ℝ :=
  decodeTime - sendTime

theorem inOrderDeliveryDelay_def (sendTime decodeTime : ℝ) :
    inOrderDeliveryDelay sendTime decodeTime = decodeTime - sendTime := by
  rfl

lemma inOrderDeliveryDelay_nonneg {sendTime decodeTime : ℝ} (hle : sendTime ≤ decodeTime) :
    0 ≤ inOrderDeliveryDelay sendTime decodeTime :=
  sub_nonneg.mpr hle

end CutsAndRealizations

end Papers.arxiv_2507_14852
