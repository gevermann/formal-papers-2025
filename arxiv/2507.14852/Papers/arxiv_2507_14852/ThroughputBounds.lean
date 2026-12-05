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

public import Papers.arxiv_2507_14852.NetworkModel
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flow
import TauCeti.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Moments.Variance

/-!
# Network Throughput Bounds across Cuts and Graphs

This module formalizes Section IV and Appendix A of Gitik and Cohen, *Variable Min-Cut Max-Flow
Bounds and Algorithms in Finite Regime* (`arXiv:2507.14852v1`), establishing aggregate cut-rate
bounds, multi-link variance reduction, asymptotic convergence, and general network min-cut /
max-flow throughput bounds.

## Main declarations

* `Papers.arxiv_2507_14852.cutMeanRate`, `cutMaxRate`, `cutMinRate`: RTT-normalized aggregate
  mean, upper, and lower rates across a cut `C`.
* `Papers.arxiv_2507_14852.indep_cut_rate_variance`: Variance additivity for independent
  square-integrable link variables across a cut.
* `Papers.arxiv_2507_14852.cutMaxRate_le_sum_normMaxRate`, `sum_normMinRate_le_cutMinRate`:
  Subadditivity of aggregate cut-rate bounds relative to normalized single-link bounds.
* `Papers.arxiv_2507_14852.not_cutMaxRate_le_sum_rawMaxRate`: Counterexample showing the upper
  cut bound can exceed the sum of unnormalized `rawMaxRate` bounds when `α_e < 1`.
* `Papers.arxiv_2507_14852.cutUncertaintyWidth`, `cutUncertaintyWidth_eq_of_const_prob`,
  `cutUncertaintyWidth_strictAnti_of_const_prob`, `maxLink_optimal_strategy`: Uncertainty interval
  width `2 √(p₀ (1 - p₀)) / √(∑ RTT_e)` and optimality of maximizing link count under a rate
  budget.
* `Papers.arxiv_2507_14852.cutMaxRate_sub_cutMeanRate_isBigO`,
  `tendsto_cutMaxRate_sub_cutMeanRate`: `O(1 / √(∑ RTT_e))` convergence of upper cut throughput
  to mean cut throughput.
* `Papers.arxiv_2507_14852.etaMax`, `etaMin`, `etaMean`, `flow_val_le_etaMean`,
  `exists_flow_val_eq_etaMean`: Network-wide minimum-cut throughput bounds and max-flow / min-cut
  duality for `η^{mean}`.
* `Papers.arxiv_2507_14852.three_link_example_variability`,
  `appendix_three_vs_fortyEight_links`: Exact numerical variability comparisons for 1 vs 2 links
  and 3 vs 48 links.

## Source correspondence

* `main.tex`, Section IV:
  Theorem `\ref{the:cut}`, 3-link example, Lemma `\ref{Lemma:maxLink}`, convergence corollary, and
  Theorem `\ref{theorem:generalNetworkBound}`.
* `main.tex`, Appendix A:
  Cases A and B (`3` vs `48` links at `RTT = 4`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2507_14852

section CutRateBounds

variable {V : Type*}

/-- RTT-normalized mean aggregate rate `w^{mean}(C) = ∑_{e ∈ C} r(t⁻) / α_e` across cut `C`. -/
noncomputable def cutMeanRate (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev : Sym2 V → ℝ)
    (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ C, normMeanRate G rPrev rtt e

theorem cutMeanRate_def (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev : Sym2 V → ℝ)
    (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) :
    cutMeanRate G rPrev rtt C = ∑ e ∈ C, normMeanRate G rPrev rtt e := by
  rfl

/-- RTT-normalized upper aggregate rate `w^{max}(C)` across cut `C`. -/
noncomputable def cutMaxRate (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev var : Sym2 V → ℝ)
    (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) : ℝ :=
  cutMeanRate G rPrev rtt C + Real.sqrt (∑ e ∈ C, var e) / (∑ e ∈ C, (rtt e : ℝ))

theorem cutMaxRate_def (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev var : Sym2 V → ℝ)
    (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) :
    cutMaxRate G rPrev var rtt C =
      cutMeanRate G rPrev rtt C + Real.sqrt (∑ e ∈ C, var e) / (∑ e ∈ C, (rtt e : ℝ)) := by
  rfl

/-- RTT-normalized lower aggregate rate `w^{min}(C)` across cut `C`. -/
noncomputable def cutMinRate (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev var : Sym2 V → ℝ)
    (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) : ℝ :=
  cutMeanRate G rPrev rtt C - Real.sqrt (∑ e ∈ C, var e) / (∑ e ∈ C, (rtt e : ℝ))

theorem cutMinRate_def (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev var : Sym2 V → ℝ)
    (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) :
    cutMinRate G rPrev var rtt C =
      cutMeanRate G rPrev rtt C - Real.sqrt (∑ e ∈ C, var e) / (∑ e ∈ C, (rtt e : ℝ)) := by
  rfl

lemma cutMinRate_le_cutMeanRate (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev var : Sym2 V → ℝ)
    (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) :
    cutMinRate G rPrev var rtt C ≤ cutMeanRate G rPrev rtt C := by
  rw [cutMinRate_def]
  have hterm : 0 ≤ Real.sqrt (∑ e ∈ C, var e) / (∑ e ∈ C, (rtt e : ℝ)) := by positivity
  linarith

lemma cutMeanRate_le_cutMaxRate (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev var : Sym2 V → ℝ)
    (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) :
    cutMeanRate G rPrev rtt C ≤ cutMaxRate G rPrev var rtt C := by
  rw [cutMaxRate_def]
  have hterm : 0 ≤ Real.sqrt (∑ e ∈ C, var e) / (∑ e ∈ C, (rtt e : ℝ)) := by positivity
  linarith

lemma cutMinRate_le_cutMaxRate (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev var : Sym2 V → ℝ)
    (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) :
    cutMinRate G rPrev var rtt C ≤ cutMaxRate G rPrev var rtt C :=
  (cutMinRate_le_cutMeanRate G rPrev var rtt C).trans
    (cutMeanRate_le_cutMaxRate G rPrev var rtt C)

/-- **Variance of aggregate cut transmissions**: the variance of the sum of independent
square-integrable link variables across a cut `C` equals the sum of their variances. -/
theorem indep_cut_rate_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (C : Finset (Sym2 V)) {X : Sym2 V → Ω → ℝ} {var : Sym2 V → ℝ}
    (hX : ∀ e ∈ C, MemLp (X e) 2 P)
    (hindep : Pairwise fun e₁ e₂ ↦ IndepFun (X e₁) (X e₂) P)
    (hvar : ∀ e ∈ C, Var[X e; P] = var e) :
    Var[fun ω ↦ ∑ e ∈ C, X e ω; P] = ∑ e ∈ C, var e := by
  have hsum : (fun ω ↦ ∑ e ∈ C, X e ω) = fun ω ↦ ∑ i : C, (1 : ℝ) * X i.1 ω := by
    ext ω
    simp only [one_mul]
    exact (Finset.sum_coe_sort C (fun e ↦ X e ω)).symm
  rw [hsum, TauCeti.Probability.variance_weighted_coordinate_sum (fun _ : C ↦ (1 : ℝ))
    (fun i ↦ hX i.1 i.2) (fun i j hij ↦ hindep (Subtype.coe_ne_coe.mpr hij))]
  simp only [one_pow, one_mul]
  rw [Finset.sum_coe_sort C (fun e ↦ Var[X e; P])]
  exact Finset.sum_congr rfl hvar

private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.sqrt_add_le_add_sqrt _ _).trans (add_le_add_right ih _)

private lemma sqrt_sum_div_sum_rtt_le (var : Sym2 V → ℝ) {rtt : Sym2 V → ℕ}
    {C : Finset (Sym2 V)} (hrtt : ∀ e ∈ C, 0 < rtt e) :
    Real.sqrt (∑ e ∈ C, var e) / (∑ e ∈ C, (rtt e : ℝ)) ≤
      ∑ e ∈ C, Real.sqrt (var e) / (rtt e : ℝ) := by
  have hsum_nonneg : 0 ≤ ∑ e ∈ C, (rtt e : ℝ) :=
    Finset.sum_nonneg fun e _ ↦ Nat.cast_nonneg _
  calc
    Real.sqrt (∑ e ∈ C, var e) / (∑ e ∈ C, (rtt e : ℝ))
      ≤ (∑ e ∈ C, Real.sqrt (var e)) / (∑ e ∈ C, (rtt e : ℝ)) :=
        div_le_div_of_nonneg_right (sqrt_sum_le_sum_sqrt C var) hsum_nonneg
    _ = ∑ e ∈ C, Real.sqrt (var e) / (∑ e' ∈ C, (rtt e' : ℝ)) :=
        Finset.sum_div C (fun e ↦ Real.sqrt (var e)) (∑ e' ∈ C, (rtt e' : ℝ))
    _ ≤ ∑ e ∈ C, Real.sqrt (var e) / (rtt e : ℝ) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have hrtt_pos : (0 : ℝ) < rtt e := Nat.cast_pos.mpr (hrtt e he)
        have hle : (rtt e : ℝ) ≤ ∑ e' ∈ C, (rtt e' : ℝ) :=
          Finset.single_le_sum (fun e' _ ↦ Nat.cast_nonneg _) he
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hrtt_pos hle

/-- **Aggregate cut upper-rate bound**: across any cut `C` of positive-RTT links,
`w^{max}(C) ≤ ∑_{e ∈ C} r^{max}_e` (where `r^{max}_e` is RTT-normalized with `σ = 1`). -/
theorem cutMaxRate_le_sum_normMaxRate (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) {rtt : Sym2 V → ℕ} {C : Finset (Sym2 V)}
    (hrtt : ∀ e ∈ C, 0 < rtt e) :
    cutMaxRate G rPrev var rtt C ≤ ∑ e ∈ C, normMaxRate G rPrev var rtt 1 e := by
  rw [cutMaxRate_def, cutMeanRate_def]
  simp only [normMaxRate_def, one_mul, Finset.sum_add_distrib]
  exact add_le_add_right (sqrt_sum_div_sum_rtt_le var hrtt) _

/-- **Aggregate cut lower-rate bound**: across any cut `C` of positive-RTT links,
`∑_{e ∈ C} r^{min}_e ≤ w^{min}(C)` (where `r^{min}_e` is RTT-normalized with `σ = 1`). -/
theorem sum_normMinRate_le_cutMinRate (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) {rtt : Sym2 V → ℕ} {C : Finset (Sym2 V)}
    (hrtt : ∀ e ∈ C, 0 < rtt e) :
    ∑ e ∈ C, normMinRate G rPrev var rtt 1 e ≤ cutMinRate G rPrev var rtt C := by
  rw [cutMinRate_def, cutMeanRate_def]
  simp only [normMinRate_def, one_mul, Finset.sum_sub_distrib]
  exact sub_le_sub_left (sqrt_sum_div_sum_rtt_le var hrtt) _

private def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> cases h1⟩

/-- **Normalization counterexample**: when using unnormalized `rawMaxRate` (`α_e < 1` on a link),
`w^{max}(C)` can exceed `∑_{e ∈ C} rawMaxRate_e`. On a 2-edge path on `Fin 3` with `RTT = 1` and
`RTT = 2` and `p = 1/2`, `cutMaxRate` on the `RTT = 1` edge is `3 / 2` while `rawMaxRate` is `1`. -/
theorem not_cutMaxRate_le_sum_rawMaxRate :
    ∃ (G : SimpleGraph (Fin 3)) (_ : Fintype G.edgeSet) (p : Sym2 (Fin 3) → ℝ)
      (rtt : Sym2 (Fin 3) → ℕ) (C : Finset (Sym2 (Fin 3))),
      C ⊆ G.edgeFinset ∧ C.Nonempty ∧
      (∀ e ∈ G.edgeFinset, 0 < rtt e) ∧
      (∀ e ∈ G.edgeFinset, p e ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ e ∈ C, rawMaxRate (linkMeanBase p) (linkVar p rtt) rtt 1 e <
        cutMaxRate G (linkMeanBase p) (linkVar p rtt) rtt C := by
  classical
  let G := pathThreeGraph
  let p : Sym2 (Fin 3) → ℝ := fun _ ↦ 1 / 2
  let rtt : Sym2 (Fin 3) → ℕ := fun e ↦ if e = s(0, 1) then 1 else 2
  let C : Finset (Sym2 (Fin 3)) := {s(0, 1)}
  have he01 : s((0 : Fin 3), 1) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    change G.Adj 0 1
    simp [G, pathThreeGraph]
  have he12 : s((1 : Fin 3), 2) ∈ G.edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset]
    change G.Adj 1 2
    simp [G, pathThreeGraph]
  refine ⟨G, inferInstance, p, rtt, C, Finset.singleton_subset_iff.mpr he01,
    Finset.singleton_nonempty _, ?_, ?_, ?_⟩
  · intro e _
    dsimp [rtt]
    split_ifs <;> omega
  · intro e _
    norm_num [p]
  · have hmax : maxRtt G rtt = 2 := by
      apply le_antisymm
      · obtain ⟨e, _, heq⟩ := exists_mem_maxRtt_eq G ⟨s((0 : Fin 3), 1), he01⟩ rtt
        rw [← heq]
        dsimp [rtt]
        split_ifs <;> omega
      · have hrtt12 : rtt s((1 : Fin 3), 2) = 2 := by dsimp [rtt]
        rw [← hrtt12]
        exact le_maxRtt_of_mem G he12
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hraw : ∑ e ∈ C, rawMaxRate (linkMeanBase p) (linkVar p rtt) rtt 1 e = 1 := by
      simp only [C, Finset.sum_singleton, rawMaxRate_def, linkMeanBase_def, linkVar_def, p, rtt,
        ↓reduceIte, Nat.cast_one]
      norm_num [hsqrt]
    have hcut : cutMaxRate G (linkMeanBase p) (linkVar p rtt) rtt C = 3 / 2 := by
      simp only [C, cutMaxRate_def, cutMeanRate_def, Finset.sum_singleton, normMeanRate_def,
        rttFactor_def, linkMeanBase_def, linkVar_def, hmax, p, rtt, ↓reduceIte, Nat.cast_one,
        Nat.cast_ofNat]
      norm_num [hsqrt]
    linarith

/-- **Three-link traffic-splitting variability example**: splitting rate `0.8` across two links
of mean `0.4`, `RTT = 1`, and variance `0.24` achieves strictly smaller variability
`√(0.24 + 0.24) / (1 + 1) ∈ (0.346, 0.347)` than a single link of mean `0.8`, `RTT = 1`, and
variance `0.16` (variability `√0.16 / 1 = 0.4`). -/
theorem three_link_example_variability :
    (1 : ℝ) * (1 - 0.2) = (1 : ℝ) * (1 - 0.6) + (1 : ℝ) * (1 - 0.6) ∧
      Real.sqrt 0.16 / 1 = 0.4 ∧
      0.346 < Real.sqrt (0.24 + 0.24) / (1 + 1) ∧
      Real.sqrt (0.24 + 0.24) / (1 + 1) < 0.347 ∧
      Real.sqrt (0.24 + 0.24) / (1 + 1) < Real.sqrt 0.16 / 1 := by
  have hsingle : Real.sqrt 0.16 / 1 = 0.4 := by
    have hsq : (0.16 : ℝ) = (0.4 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  have hlo : (0.346 : ℝ) < Real.sqrt (0.24 + 0.24) / (1 + 1) := by
    rw [lt_div_iff₀ (by norm_num)]
    have hsq : (0.346 : ℝ) * (1 + 1) = Real.sqrt (((0.346 : ℝ) * (1 + 1)) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt (0.24 + 0.24) / (1 + 1) < 0.347 := by
    rw [div_lt_iff₀ (by norm_num)]
    have hsq : (0.347 : ℝ) * (1 + 1) = Real.sqrt (((0.347 : ℝ) * (1 + 1)) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by norm_num, hsingle, hlo, hhi, by linarith⟩

end CutRateBounds

section UncertaintyWidthAndAsymptotics

variable {V : Type*}

/-- Width `w^{max}(C) - w^{min}(C)` of the aggregate rate uncertainty interval across cut `C`. -/
noncomputable def cutUncertaintyWidth (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) : ℝ :=
  cutMaxRate G rPrev var rtt C - cutMinRate G rPrev var rtt C

theorem cutUncertaintyWidth_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) :
    cutUncertaintyWidth G rPrev var rtt C =
      cutMaxRate G rPrev var rtt C - cutMinRate G rPrev var rtt C := by
  rfl

theorem cutUncertaintyWidth_eq_two_mul (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C : Finset (Sym2 V)) :
    cutUncertaintyWidth G rPrev var rtt C =
      2 * Real.sqrt (∑ e ∈ C, var e) / (∑ e ∈ C, (rtt e : ℝ)) := by
  rw [cutUncertaintyWidth_def, cutMaxRate_def, cutMinRate_def]
  ring

/-- **Constant-erasure uncertainty width**: when every link in cut `C` has erasure probability
`p₀`, the uncertainty interval width equals `2 √(p₀ (1 - p₀)) / √(∑_{e ∈ C} RTT_e)`. -/
theorem cutUncertaintyWidth_eq_of_const_prob (G : SimpleGraph V) [Fintype G.edgeSet]
    {p : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {C : Finset (Sym2 V)} {p₀ : ℝ}
    (hp : ∀ e ∈ C, p e = p₀) :
    cutUncertaintyWidth G (linkMeanBase p) (linkVar p rtt) rtt C =
      2 * Real.sqrt (p₀ * (1 - p₀)) / Real.sqrt (∑ e ∈ C, (rtt e : ℝ)) := by
  rw [cutUncertaintyWidth_eq_two_mul]
  set x : ℝ := ∑ e ∈ C, (rtt e : ℝ)
  have hx_nonneg : 0 ≤ x := Finset.sum_nonneg fun e _ ↦ Nat.cast_nonneg _
  have hvar_sum : ∑ e ∈ C, linkVar p rtt e = x * (p₀ * (1 - p₀)) := by
    calc
      ∑ e ∈ C, linkVar p rtt e = ∑ e ∈ C, (rtt e : ℝ) * (p₀ * (1 - p₀)) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [linkVar_def, hp e he]
        ring
      _ = x * (p₀ * (1 - p₀)) := (Finset.sum_mul C _ _).symm
  rw [hvar_sum, Real.sqrt_mul hx_nonneg]
  by_cases hx : x = 0
  · simp [hx]
  · have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (lt_of_le_of_ne hx_nonneg (Ne.symm hx))
    have hsqrt_x : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_nonneg
    calc
      2 * (Real.sqrt x * Real.sqrt (p₀ * (1 - p₀))) / x
        = 2 * Real.sqrt (p₀ * (1 - p₀)) * Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by
          rw [hsqrt_x]; ring
      _ = 2 * Real.sqrt (p₀ * (1 - p₀)) / Real.sqrt x := by
          field_simp [hsq_pos.ne']

/-- **Strict monotonicity of uncertainty width in total cut RTT**: for identical non-trivial
erasure probability `0 < p₀ < 1`, increasing `∑_{e ∈ C} RTT_e` strictly decreases the
uncertainty interval width. -/
theorem cutUncertaintyWidth_strictAnti_of_const_prob (G : SimpleGraph V) [Fintype G.edgeSet]
    {p : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    {C₁ C₂ : Finset (Sym2 V)}
    (hpC₁ : ∀ e ∈ C₁, p e = p₀) (hpC₂ : ∀ e ∈ C₂, p e = p₀)
    (hpos₁ : 0 < ∑ e ∈ C₁, (rtt e : ℝ))
    (hlt : ∑ e ∈ C₁, (rtt e : ℝ) < ∑ e ∈ C₂, (rtt e : ℝ)) :
    cutUncertaintyWidth G (linkMeanBase p) (linkVar p rtt) rtt C₂ <
      cutUncertaintyWidth G (linkMeanBase p) (linkVar p rtt) rtt C₁ := by
  rw [cutUncertaintyWidth_eq_of_const_prob G hpC₁, cutUncertaintyWidth_eq_of_const_prob G hpC₂]
  have hnum : 0 < 2 * Real.sqrt (p₀ * (1 - p₀)) := by
    have : 0 < p₀ * (1 - p₀) := mul_pos hp0 (sub_pos.mpr hp1)
    positivity
  have hden1 : 0 < Real.sqrt (∑ e ∈ C₁, (rtt e : ℝ)) := Real.sqrt_pos.mpr hpos₁
  have hden_lt :
      Real.sqrt (∑ e ∈ C₁, (rtt e : ℝ)) < Real.sqrt (∑ e ∈ C₂, (rtt e : ℝ)) :=
    Real.sqrt_lt_sqrt hpos₁.le hlt
  exact div_lt_div_of_pos_left hnum hden1 hden_lt

/-- **Optimal multi-link strategy under a rate budget**: among nonempty cuts of uniform-RTT
(`R > 0`), identical-erasure-probability (`0 < p₀ < 1`) links satisfying a rate budget
`C.card * rLink ≤ B`, a cut `C_opt` of maximum feasible cardinality minimizes the uncertainty
interval width, and strictly improves on any feasible cut with fewer links. -/
theorem maxLink_optimal_strategy (G : SimpleGraph V) [Fintype G.edgeSet]
    {p : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {p₀ rLink B : ℝ} {R : ℕ}
    (hp0 : 0 < p₀) (hp1 : p₀ < 1) (hR : 0 < R)
    {C_opt : Finset (Sym2 V)}
    (hopt_max : ∀ C : Finset (Sym2 V),
      (∀ e ∈ C, p e = p₀) → (∀ e ∈ C, rtt e = R) → (C.card : ℝ) * rLink ≤ B →
      C.card ≤ C_opt.card)
    {C : Finset (Sym2 V)} (hC_ne : C.Nonempty)
    (hCp : ∀ e ∈ C, p e = p₀) (hCrtt : ∀ e ∈ C, rtt e = R)
    (hC_bud : (C.card : ℝ) * rLink ≤ B)
    (hopt_p : ∀ e ∈ C_opt, p e = p₀) (hopt_rtt : ∀ e ∈ C_opt, rtt e = R) :
    cutUncertaintyWidth G (linkMeanBase p) (linkVar p rtt) rtt C_opt ≤
      cutUncertaintyWidth G (linkMeanBase p) (linkVar p rtt) rtt C ∧
    (C.card < C_opt.card →
      cutUncertaintyWidth G (linkMeanBase p) (linkVar p rtt) rtt C_opt <
        cutUncertaintyWidth G (linkMeanBase p) (linkVar p rtt) rtt C) := by
  have hcard_le : C.card ≤ C_opt.card := hopt_max C hCp hCrtt hC_bud
  have hsumC : ∑ e ∈ C, (rtt e : ℝ) = (C.card : ℝ) * (R : ℝ) := by
    calc
      ∑ e ∈ C, (rtt e : ℝ) = ∑ _ ∈ C, (R : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by rw [hCrtt e he]
      _ = (C.card : ℝ) * (R : ℝ) := by simp
  have hsumOpt : ∑ e ∈ C_opt, (rtt e : ℝ) = (C_opt.card : ℝ) * (R : ℝ) := by
    calc
      ∑ e ∈ C_opt, (rtt e : ℝ) = ∑ _ ∈ C_opt, (R : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by rw [hopt_rtt e he]
      _ = (C_opt.card : ℝ) * (R : ℝ) := by simp
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hposC : 0 < ∑ e ∈ C, (rtt e : ℝ) := by
    rw [hsumC]
    exact mul_pos (Nat.cast_pos.mpr hC_ne.card_pos) hR_pos
  have hstrict : C.card < C_opt.card →
      cutUncertaintyWidth G (linkMeanBase p) (linkVar p rtt) rtt C_opt <
        cutUncertaintyWidth G (linkMeanBase p) (linkVar p rtt) rtt C := by
    intro hlt
    apply cutUncertaintyWidth_strictAnti_of_const_prob G hp0 hp1 hCp hopt_p hposC
    rw [hsumC, hsumOpt]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) hR_pos
  refine ⟨?_, hstrict⟩
  rcases lt_or_eq_of_le hcard_le with hlt | heq
  · exact (hstrict hlt).le
  · rw [cutUncertaintyWidth_eq_of_const_prob G hopt_p, cutUncertaintyWidth_eq_of_const_prob G hCp,
      hsumOpt, hsumC, heq]

private lemma cutMaxRate_sub_cutMeanRate_le_half_inv_sqrt (G : SimpleGraph V) [Fintype G.edgeSet]
    {p : Sym2 V → ℝ} {rtt : Sym2 V → ℕ} {C : Finset (Sym2 V)}
    (hpos : 0 < ∑ e ∈ C, (rtt e : ℝ)) :
    cutMaxRate G (linkMeanBase p) (linkVar p rtt) rtt C -
        cutMeanRate G (linkMeanBase p) rtt C ≤
      (1 / 2 : ℝ) * (1 / Real.sqrt (∑ e ∈ C, (rtt e : ℝ))) := by
  rw [cutMaxRate_def, add_sub_cancel_left]
  set S : ℝ := ∑ e ∈ C, (rtt e : ℝ)
  have hvar_le : ∑ e ∈ C, linkVar p rtt e ≤ S * (1 / 4 : ℝ) := by
    calc
      ∑ e ∈ C, linkVar p rtt e ≤ ∑ e ∈ C, (rtt e : ℝ) / 4 :=
        Finset.sum_le_sum fun e _ ↦ linkVar_le_quarter_mul_rtt p rtt e
      _ = S * (1 / 4 : ℝ) := by
        simp only [S, div_eq_mul_inv, ← Finset.sum_mul]
        norm_num
  have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hnum_le : Real.sqrt (∑ e ∈ C, linkVar p rtt e) ≤ Real.sqrt S * (1 / 2) := by
    calc
      Real.sqrt (∑ e ∈ C, linkVar p rtt e) ≤ Real.sqrt (S * (1 / 4 : ℝ)) :=
        Real.sqrt_le_sqrt hvar_le
      _ = Real.sqrt S * Real.sqrt (1 / 4 : ℝ) := Real.sqrt_mul hpos.le _
      _ = Real.sqrt S * (1 / 2) := by rw [hsqrt_quarter]
  have hsq_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hpos
  have hsqrt_S : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hpos.le
  calc
    Real.sqrt (∑ e ∈ C, linkVar p rtt e) / S
      ≤ (Real.sqrt S * (1 / 2)) / S := div_le_div_of_nonneg_right hnum_le hpos.le
    _ = (Real.sqrt S * (1 / 2)) / (Real.sqrt S * Real.sqrt S) := by rw [hsqrt_S]
    _ = (1 / 2 : ℝ) * (1 / Real.sqrt S) := by
      field_simp [hsq_pos.ne']

/-- **Asymptotic convergence rate of upper cut throughput**: for any sequence of cuts `C n` with
positive total RTT, `w^{max}(C n) - w^{mean}(C n) = O(1 / √(∑_{e ∈ C n} RTT_e))`. -/
theorem cutMaxRate_sub_cutMeanRate_isBigO (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C : ℕ → Finset (Sym2 V))
    (hpos : ∀ n, 0 < ∑ e ∈ C n, (rtt e : ℝ)) :
    (fun n ↦ cutMaxRate G (linkMeanBase p) (linkVar p rtt) rtt (C n) -
        cutMeanRate G (linkMeanBase p) rtt (C n)) =O[atTop]
      (fun n ↦ 1 / Real.sqrt (∑ e ∈ C n, (rtt e : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / 2, Eventually.of_forall fun n ↦ ?_⟩
  have hdiff_nonneg :
      0 ≤ cutMaxRate G (linkMeanBase p) (linkVar p rtt) rtt (C n) -
        cutMeanRate G (linkMeanBase p) rtt (C n) :=
    sub_nonneg.mpr (cutMeanRate_le_cutMaxRate G _ _ _ _)
  have hrhs_nonneg : 0 ≤ 1 / Real.sqrt (∑ e ∈ C n, (rtt e : ℝ)) := by positivity
  rw [Real.norm_of_nonneg hdiff_nonneg, Real.norm_of_nonneg hrhs_nonneg]
  exact cutMaxRate_sub_cutMeanRate_le_half_inv_sqrt G (hpos n)

/-- **Convergence of upper cut throughput to mean cut throughput**: whenever the total RTT
`∑_{e ∈ C n} RTT_e` tends to `∞`, `w^{max}(C n) - w^{mean}(C n) → 0`. -/
theorem tendsto_cutMaxRate_sub_cutMeanRate (G : SimpleGraph V) [Fintype G.edgeSet]
    (p : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (C : ℕ → Finset (Sym2 V))
    (hpos : ∀ n, 0 < ∑ e ∈ C n, (rtt e : ℝ))
    (htend : Tendsto (fun n ↦ ∑ e ∈ C n, (rtt e : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ cutMaxRate G (linkMeanBase p) (linkVar p rtt) rtt (C n) -
        cutMeanRate G (linkMeanBase p) rtt (C n)) atTop (nhds 0) := by
  have hsqrt_tend : Tendsto (fun n ↦ Real.sqrt (∑ e ∈ C n, (rtt e : ℝ))) atTop atTop := by
    rw [tendsto_atTop] at htend ⊢
    intro b
    filter_upwards [htend (max b 0 ^ 2)] with n hn
    calc
      b ≤ max b 0 := le_max_left b 0
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (∑ e ∈ C n, (rtt e : ℝ)) := Real.sqrt_le_sqrt hn
  have hinv_tend : Tendsto (fun n ↦ (1 / 2 : ℝ) * (1 / Real.sqrt (∑ e ∈ C n, (rtt e : ℝ))))
      atTop (nhds 0) := by
    have hmul := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_tend)
    simpa [mul_zero] using hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_tend
    (fun n ↦ sub_nonneg.mpr (cutMeanRate_le_cutMaxRate G _ _ _ _))
    (fun n ↦ cutMaxRate_sub_cutMeanRate_le_half_inv_sqrt G (hpos n))

end UncertaintyWidthAndAsymptotics

section GeneralNetworkBounds

variable {V : Type*}

/-- Minimum upper throughput bound `η^{max} = min_{S} w^{max}(cutEdges G S)` over $s$–$d$ cuts. -/
noncomputable def etaMax [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (s d : V) : ℝ :=
  TauCeti.TerminalCut.pairMinimumValue
    (fun S ↦ cutMaxRate G rPrev var rtt (cutEdges G S)) s d

theorem etaMax_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (s d : V) :
    etaMax G rPrev var rtt s d =
      TauCeti.TerminalCut.pairMinimumValue
        (fun S ↦ cutMaxRate G rPrev var rtt (cutEdges G S)) s d := by
  rfl

/-- Minimum lower throughput bound `η^{min} = min_{S} w^{min}(cutEdges G S)` over $s$–$d$ cuts. -/
noncomputable def etaMin [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (s d : V) : ℝ :=
  TauCeti.TerminalCut.pairMinimumValue
    (fun S ↦ cutMinRate G rPrev var rtt (cutEdges G S)) s d

theorem etaMin_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (s d : V) :
    etaMin G rPrev var rtt s d =
      TauCeti.TerminalCut.pairMinimumValue
        (fun S ↦ cutMinRate G rPrev var rtt (cutEdges G S)) s d := by
  rfl

/-- Minimum mean throughput bound `η^{mean} = min_{S} w^{mean}(cutEdges G S)` over $s$–$d$ cuts. -/
noncomputable def etaMean [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (s d : V) : ℝ :=
  TauCeti.TerminalCut.pairMinimumValue
    (fun S ↦ cutMeanRate G rPrev rtt (cutEdges G S)) s d

theorem etaMean_def [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (s d : V) :
    etaMean G rPrev rtt s d =
      TauCeti.TerminalCut.pairMinimumValue
        (fun S ↦ cutMeanRate G rPrev rtt (cutEdges G S)) s d := by
  rfl

theorem etaMax_le_cutMaxRate [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} {S : Finset V}
    (hS : IsAdmissibleCut s d S) :
    etaMax G rPrev var rtt s d ≤ cutMaxRate G rPrev var rtt (cutEdges G S) := by
  obtain ⟨hs, hd⟩ := (isAdmissibleCut_iff s d S).mp hS
  exact TauCeti.TerminalCut.pairMinimumValue_le
    (fun S ↦ cutMaxRate G rPrev var rtt (cutEdges G S)) hs hd

theorem etaMin_le_cutMinRate [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} {S : Finset V}
    (hS : IsAdmissibleCut s d S) :
    etaMin G rPrev var rtt s d ≤ cutMinRate G rPrev var rtt (cutEdges G S) := by
  obtain ⟨hs, hd⟩ := (isAdmissibleCut_iff s d S).mp hS
  exact TauCeti.TerminalCut.pairMinimumValue_le
    (fun S ↦ cutMinRate G rPrev var rtt (cutEdges G S)) hs hd

theorem etaMean_le_cutMeanRate [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} {S : Finset V}
    (hS : IsAdmissibleCut s d S) :
    etaMean G rPrev rtt s d ≤ cutMeanRate G rPrev rtt (cutEdges G S) := by
  obtain ⟨hs, hd⟩ := (isAdmissibleCut_iff s d S).mp hS
  exact TauCeti.TerminalCut.pairMinimumValue_le
    (fun S ↦ cutMeanRate G rPrev rtt (cutEdges G S)) hs hd

theorem exists_admissibleCut_eq_etaMax [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} (hsd : s ≠ d) :
    ∃ S, IsAdmissibleCut s d S ∧
      cutMaxRate G rPrev var rtt (cutEdges G S) = etaMax G rPrev var rtt s d := by
  obtain ⟨S, hmin⟩ := TauCeti.TerminalCut.exists_minimum
    (fun S ↦ cutMaxRate G rPrev var rtt (cutEdges G S)) (Finset.disjoint_singleton.mpr hsd)
  have hadm : IsAdmissibleCut s d S :=
    (isAdmissibleCut_iff s d S).mpr (TauCeti.TerminalCut.isAdmissible_singleton.mp hmin.admissible)
  exact ⟨S, hadm, hmin.pairMinimumValue_eq.symm⟩

theorem exists_admissibleCut_eq_etaMin [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} (hsd : s ≠ d) :
    ∃ S, IsAdmissibleCut s d S ∧
      cutMinRate G rPrev var rtt (cutEdges G S) = etaMin G rPrev var rtt s d := by
  obtain ⟨S, hmin⟩ := TauCeti.TerminalCut.exists_minimum
    (fun S ↦ cutMinRate G rPrev var rtt (cutEdges G S)) (Finset.disjoint_singleton.mpr hsd)
  have hadm : IsAdmissibleCut s d S :=
    (isAdmissibleCut_iff s d S).mpr (TauCeti.TerminalCut.isAdmissible_singleton.mp hmin.admissible)
  exact ⟨S, hadm, hmin.pairMinimumValue_eq.symm⟩

theorem exists_admissibleCut_eq_etaMean [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} (hsd : s ≠ d) :
    ∃ S, IsAdmissibleCut s d S ∧
      cutMeanRate G rPrev rtt (cutEdges G S) = etaMean G rPrev rtt s d := by
  obtain ⟨S, hmin⟩ := TauCeti.TerminalCut.exists_minimum
    (fun S ↦ cutMeanRate G rPrev rtt (cutEdges G S)) (Finset.disjoint_singleton.mpr hsd)
  have hadm : IsAdmissibleCut s d S :=
    (isAdmissibleCut_iff s d S).mpr (TauCeti.TerminalCut.isAdmissible_singleton.mp hmin.admissible)
  exact ⟨S, hadm, hmin.pairMinimumValue_eq.symm⟩

theorem etaMin_le_etaMean [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} (hsd : s ≠ d) :
    etaMin G rPrev var rtt s d ≤ etaMean G rPrev rtt s d := by
  obtain ⟨S, hS, hSeq⟩ := exists_admissibleCut_eq_etaMean G rPrev rtt hsd
  calc
    etaMin G rPrev var rtt s d ≤ cutMinRate G rPrev var rtt (cutEdges G S) :=
      etaMin_le_cutMinRate G rPrev var rtt hS
    _ ≤ cutMeanRate G rPrev rtt (cutEdges G S) := cutMinRate_le_cutMeanRate G rPrev var rtt _
    _ = etaMean G rPrev rtt s d := hSeq

theorem etaMean_le_etaMax [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} (hsd : s ≠ d) :
    etaMean G rPrev rtt s d ≤ etaMax G rPrev var rtt s d := by
  obtain ⟨S, hS, hSeq⟩ := exists_admissibleCut_eq_etaMax G rPrev var rtt hsd
  calc
    etaMean G rPrev rtt s d ≤ cutMeanRate G rPrev rtt (cutEdges G S) :=
      etaMean_le_cutMeanRate G rPrev rtt hS
    _ ≤ cutMaxRate G rPrev var rtt (cutEdges G S) := cutMeanRate_le_cutMaxRate G rPrev var rtt _
    _ = etaMax G rPrev var rtt s d := hSeq

theorem etaMin_le_etaMax [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} (hsd : s ≠ d) :
    etaMin G rPrev var rtt s d ≤ etaMax G rPrev var rtt s d :=
  (etaMin_le_etaMean G rPrev var rtt hsd).trans (etaMean_le_etaMax G rPrev var rtt hsd)

/-- **Weak max-flow / min-cut duality for mean network throughput**: every valid `s`–`d` flow on
the bidirected realization of `G` with RTT-normalized mean edge capacities has value at most
`η^{mean}`. -/
theorem flow_val_le_etaMean [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} (hsd : s ≠ d)
    (f : Flow ((Graph.ofSimpleGraph G).bidirectedCapacity
        (G.ofSimpleGraphCapacity (edgeSupported G (normMeanRate G rPrev rtt))))
      (G.toOfSimpleGraphVertex s) (G.toOfSimpleGraphVertex d)) :
    f.val ≤ etaMean G rPrev rtt s d := by
  obtain ⟨S, hS, hSeq⟩ := exists_admissibleCut_eq_etaMean G rPrev rtt hsd
  obtain ⟨hs, hd⟩ := (isAdmissibleCut_iff s d S).mp hS
  have hle := TauCeti.Flow.val_le_pairCutCapacity f
    (fun p _ hp ↦ edgeSupported_apply_of_not_mem _ hp) hs hd
  rw [pairCutCapacity_edgeSupported_eq_sum, ← cutMeanRate_def, hSeq] at hle
  exact hle

/-- **Strong max-flow / min-cut theorem for mean network throughput**: when RTT-normalized mean
edge rates are nonnegative on `G.edgeSet` and `s ≠ d`, there exists an acyclic `s`–`d` flow on
the bidirected realization of `G` whose value equals `η^{mean}`. -/
theorem exists_flow_val_eq_etaMean [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} (hsd : s ≠ d)
    (hnonneg : ∀ e ∈ G.edgeSet, 0 ≤ normMeanRate G rPrev rtt e) :
    ∃ f : Flow ((Graph.ofSimpleGraph G).bidirectedCapacity
          (G.ofSimpleGraphCapacity (edgeSupported G (normMeanRate G rPrev rtt))))
        (G.toOfSimpleGraphVertex s) (G.toOfSimpleGraphVertex d),
      f.toFun.IsAcyclic ∧ f.val = etaMean G rPrev rtt s d := by
  let c := edgeSupported G (normMeanRate G rPrev rtt)
  obtain ⟨f, hfacyc, S, hs, hd, hval⟩ := G.exists_flow_val_eq_pairCutCapacity c hsd
    (fun p hp ↦ by
      dsimp [c]
      rw [edgeSupported_apply_of_mem _ hp]
      exact hnonneg p hp)
    (fun p _ hp ↦ edgeSupported_apply_of_not_mem _ hp)
  have hS : IsAdmissibleCut s d S := (isAdmissibleCut_iff s d S).mpr ⟨hs, hd⟩
  have hf_eq : f.val = cutMeanRate G rPrev rtt (cutEdges G S) := by
    simpa [c, cutMeanRate_def] using hval
  have hle1 : f.val ≤ etaMean G rPrev rtt s d := flow_val_le_etaMean G rPrev rtt hsd f
  have hle2 : etaMean G rPrev rtt s d ≤ f.val := by
    rw [hf_eq]
    exact etaMean_le_cutMeanRate G rPrev rtt hS
  exact ⟨f, hfacyc, le_antisymm hle1 hle2⟩

end GeneralNetworkBounds

section AppendixNumericalComparison

variable {V₃ V₄₈ : Type*}

private lemma sqrt_one_point_nine_two_div_twelve_bounds :
    0.115 < Real.sqrt 1.92 / 12 ∧ Real.sqrt 1.92 / 12 < 0.116 := by
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    have hsq : (0.115 : ℝ) * 12 = Real.sqrt (((0.115 : ℝ) * 12) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [div_lt_iff₀ (by norm_num)]
    have hsq : (0.116 : ℝ) * 12 = Real.sqrt (((0.116 : ℝ) * 12) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_nine_point_one_two_div_192_bounds :
    0.015 < Real.sqrt 9.12 / 192 ∧ Real.sqrt 9.12 / 192 < 0.016 := by
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    have hsq : (0.015 : ℝ) * 192 = Real.sqrt (((0.015 : ℝ) * 192) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [div_lt_iff₀ (by norm_num)]
    have hsq : (0.016 : ℝ) * 192 = Real.sqrt (((0.016 : ℝ) * 192) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    rw [hsq]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Appendix A comparison (`3` vs `48` links at `RTT = 4`)**: for uniform `RTT = 4` and target
mean throughput `2.4`, Case A (`3` links with `p = 0.2`) gives `cutMaxRate ∈ (2.515, 2.516)` and
`cutMinRate ∈ (2.284, 2.285)`, Case B (`48` links with `p = 0.95`) gives
`cutMaxRate ∈ (2.415, 2.416)` and `cutMinRate ∈ (2.384, 2.385)`, and the uncertainty width ratio
is `< 0.14` (over `86%` reduction in variability). -/
theorem appendix_three_vs_fortyEight_links
    (G₃ : SimpleGraph V₃) [Fintype G₃.edgeSet] {p₃ : Sym2 V₃ → ℝ} {rtt₃ : Sym2 V₃ → ℕ}
    {C₃ : Finset (Sym2 V₃)} (hC₃_sub : C₃ ⊆ G₃.edgeFinset) (hC₃_card : C₃.card = 3)
    (hp₃ : ∀ e ∈ C₃, p₃ e = 0.2) (hrtt₃ : ∀ e ∈ G₃.edgeFinset, rtt₃ e = 4)
    (G₄₈ : SimpleGraph V₄₈) [Fintype G₄₈.edgeSet] {p₄₈ : Sym2 V₄₈ → ℝ} {rtt₄₈ : Sym2 V₄₈ → ℕ}
    {C₄₈ : Finset (Sym2 V₄₈)} (hC₄₈_sub : C₄₈ ⊆ G₄₈.edgeFinset) (hC₄₈_card : C₄₈.card = 48)
    (hp₄₈ : ∀ e ∈ C₄₈, p₄₈ e = 0.95) (hrtt₄₈ : ∀ e ∈ G₄₈.edgeFinset, rtt₄₈ e = 4) :
    cutMeanRate G₃ (linkMeanBase p₃) rtt₃ C₃ = 2.4 ∧
      cutMeanRate G₄₈ (linkMeanBase p₄₈) rtt₄₈ C₄₈ = 2.4 ∧
      2.515 < cutMaxRate G₃ (linkMeanBase p₃) (linkVar p₃ rtt₃) rtt₃ C₃ ∧
      cutMaxRate G₃ (linkMeanBase p₃) (linkVar p₃ rtt₃) rtt₃ C₃ < 2.516 ∧
      2.284 < cutMinRate G₃ (linkMeanBase p₃) (linkVar p₃ rtt₃) rtt₃ C₃ ∧
      cutMinRate G₃ (linkMeanBase p₃) (linkVar p₃ rtt₃) rtt₃ C₃ < 2.285 ∧
      2.415 < cutMaxRate G₄₈ (linkMeanBase p₄₈) (linkVar p₄₈ rtt₄₈) rtt₄₈ C₄₈ ∧
      cutMaxRate G₄₈ (linkMeanBase p₄₈) (linkVar p₄₈ rtt₄₈) rtt₄₈ C₄₈ < 2.416 ∧
      2.384 < cutMinRate G₄₈ (linkMeanBase p₄₈) (linkVar p₄₈ rtt₄₈) rtt₄₈ C₄₈ ∧
      cutMinRate G₄₈ (linkMeanBase p₄₈) (linkVar p₄₈ rtt₄₈) rtt₄₈ C₄₈ < 2.385 ∧
      cutUncertaintyWidth G₄₈ (linkMeanBase p₄₈) (linkVar p₄₈ rtt₄₈) rtt₄₈ C₄₈ /
        cutUncertaintyWidth G₃ (linkMeanBase p₃) (linkVar p₃ rtt₃) rtt₃ C₃ < 0.14 := by
  have hmax₃ : maxRtt G₃ rtt₃ = 4 := by
    have hC₃_ne : C₃.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he, heq⟩ := exists_mem_maxRtt_eq G₃ (hC₃_ne.mono hC₃_sub) rtt₃
    rw [← heq, hrtt₃ e he]
  have hmax₄₈ : maxRtt G₄₈ rtt₄₈ = 4 := by
    have hC₄₈_ne : C₄₈.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he, heq⟩ := exists_mem_maxRtt_eq G₄₈ (hC₄₈_ne.mono hC₄₈_sub) rtt₄₈
    rw [← heq, hrtt₄₈ e he]
  have hmean₃ : cutMeanRate G₃ (linkMeanBase p₃) rtt₃ C₃ = 2.4 := by
    rw [cutMeanRate_def]
    calc
      ∑ e ∈ C₃, normMeanRate G₃ (linkMeanBase p₃) rtt₃ e = ∑ _ ∈ C₃, (0.8 : ℝ) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [normMeanRate_def, rttFactor_def, linkMeanBase_def, hp₃ e he,
          hrtt₃ e (hC₃_sub he), hmax₃]
        norm_num
      _ = (C₃.card : ℝ) * 0.8 := by simp
      _ = 2.4 := by rw [hC₃_card]; norm_num
  have hmean₄₈ : cutMeanRate G₄₈ (linkMeanBase p₄₈) rtt₄₈ C₄₈ = 2.4 := by
    rw [cutMeanRate_def]
    calc
      ∑ e ∈ C₄₈, normMeanRate G₄₈ (linkMeanBase p₄₈) rtt₄₈ e = ∑ _ ∈ C₄₈, (0.05 : ℝ) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [normMeanRate_def, rttFactor_def, linkMeanBase_def, hp₄₈ e he,
          hrtt₄₈ e (hC₄₈_sub he), hmax₄₈]
        norm_num
      _ = (C₄₈.card : ℝ) * 0.05 := by simp
      _ = 2.4 := by rw [hC₄₈_card]; norm_num
  have hvar₃ : ∑ e ∈ C₃, linkVar p₃ rtt₃ e = 1.92 := by
    calc
      ∑ e ∈ C₃, linkVar p₃ rtt₃ e = ∑ _ ∈ C₃, (0.64 : ℝ) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [linkVar_def, hp₃ e he, hrtt₃ e (hC₃_sub he)]
        norm_num
      _ = (C₃.card : ℝ) * 0.64 := by simp
      _ = 1.92 := by rw [hC₃_card]; norm_num
  have hvar₄₈ : ∑ e ∈ C₄₈, linkVar p₄₈ rtt₄₈ e = 9.12 := by
    calc
      ∑ e ∈ C₄₈, linkVar p₄₈ rtt₄₈ e = ∑ _ ∈ C₄₈, (0.19 : ℝ) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [linkVar_def, hp₄₈ e he, hrtt₄₈ e (hC₄₈_sub he)]
        norm_num
      _ = (C₄₈.card : ℝ) * 0.19 := by simp
      _ = 9.12 := by rw [hC₄₈_card]; norm_num
  have hrtt_sum₃ : ∑ e ∈ C₃, (rtt₃ e : ℝ) = 12 := by
    calc
      ∑ e ∈ C₃, (rtt₃ e : ℝ) = ∑ _ ∈ C₃, (4 : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by rw [hrtt₃ e (hC₃_sub he)]; norm_num
      _ = (C₃.card : ℝ) * 4 := by simp
      _ = 12 := by rw [hC₃_card]; norm_num
  have hrtt_sum₄₈ : ∑ e ∈ C₄₈, (rtt₄₈ e : ℝ) = 192 := by
    calc
      ∑ e ∈ C₄₈, (rtt₄₈ e : ℝ) = ∑ _ ∈ C₄₈, (4 : ℝ) :=
        Finset.sum_congr rfl fun e he ↦ by rw [hrtt₄₈ e (hC₄₈_sub he)]; norm_num
      _ = (C₄₈.card : ℝ) * 4 := by simp
      _ = 192 := by rw [hC₄₈_card]; norm_num
  obtain ⟨hb3_lo, hb3_hi⟩ := sqrt_one_point_nine_two_div_twelve_bounds
  obtain ⟨hb48_lo, hb48_hi⟩ := sqrt_nine_point_one_two_div_192_bounds
  have hmax_eq₃ : cutMaxRate G₃ (linkMeanBase p₃) (linkVar p₃ rtt₃) rtt₃ C₃ =
      2.4 + Real.sqrt 1.92 / 12 := by
    rw [cutMaxRate_def, hmean₃, hvar₃, hrtt_sum₃]
  have hmin_eq₃ : cutMinRate G₃ (linkMeanBase p₃) (linkVar p₃ rtt₃) rtt₃ C₃ =
      2.4 - Real.sqrt 1.92 / 12 := by
    rw [cutMinRate_def, hmean₃, hvar₃, hrtt_sum₃]
  have hmax_eq₄₈ : cutMaxRate G₄₈ (linkMeanBase p₄₈) (linkVar p₄₈ rtt₄₈) rtt₄₈ C₄₈ =
      2.4 + Real.sqrt 9.12 / 192 := by
    rw [cutMaxRate_def, hmean₄₈, hvar₄₈, hrtt_sum₄₈]
  have hmin_eq₄₈ : cutMinRate G₄₈ (linkMeanBase p₄₈) (linkVar p₄₈ rtt₄₈) rtt₄₈ C₄₈ =
      2.4 - Real.sqrt 9.12 / 192 := by
    rw [cutMinRate_def, hmean₄₈, hvar₄₈, hrtt_sum₄₈]
  have hw₃ : cutUncertaintyWidth G₃ (linkMeanBase p₃) (linkVar p₃ rtt₃) rtt₃ C₃ =
      2 * (Real.sqrt 1.92 / 12) := by
    rw [cutUncertaintyWidth_def, hmax_eq₃, hmin_eq₃]
    ring
  have hw₄₈ : cutUncertaintyWidth G₄₈ (linkMeanBase p₄₈) (linkVar p₄₈ rtt₄₈) rtt₄₈ C₄₈ =
      2 * (Real.sqrt 9.12 / 192) := by
    rw [cutUncertaintyWidth_def, hmax_eq₄₈, hmin_eq₄₈]
    ring
  have hratio :
      cutUncertaintyWidth G₄₈ (linkMeanBase p₄₈) (linkVar p₄₈ rtt₄₈) rtt₄₈ C₄₈ /
        cutUncertaintyWidth G₃ (linkMeanBase p₃) (linkVar p₃ rtt₃) rtt₃ C₃ < 0.14 := by
    rw [hw₄₈, hw₃]
    calc
      2 * (Real.sqrt 9.12 / 192) / (2 * (Real.sqrt 1.92 / 12))
        < 2 * 0.016 / (2 * 0.115) :=
          div_lt_div₀ (by linarith) (by linarith) (by norm_num) (by linarith)
      _ < 0.14 := by norm_num
  refine ⟨hmean₃, hmean₄₈, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hratio⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end AppendixNumericalComparison

end Papers.arxiv_2507_14852
