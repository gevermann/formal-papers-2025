module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Songyu Liu, Ioannis
   Panageas, "Exact Learning of Weighted Graphs Using Composite Queries", arXiv:2511.14882,
   https://arxiv.org/abs/2511.14882, DOI: https://doi.org/10.1007/978-3-031-98740-3_8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14882.Correctness
public import Papers.arxiv_2511_14882.EstimatedCenters
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected Query Complexity of `RECONSTRUCT`, `LBL-R` Inner Loop, and `NT-R`

Query-complexity proofs from Sections 3.1, 3.3, and Appendix A of Michael T. Goodrich, Songyu Liu,
and Ioannis Panageas, *"Exact Learning of Weighted Graphs Using Composite Queries"*
(`arXiv:2511.14882`).

## Main definitions

* `reconstructBudget`: explicit query truncation threshold `Q` for Algorithm 6 (`RECONSTRUCT`).
* `ntrBudget`: explicit query truncation threshold `Q` for `NT-R`.

## Main results

* `card_twoHopNeighborhood_le`, `card_weightedClosedBall_le`, `ntBallBound_le_two_mul_rpow`:
  bounded-degree metric ball bounds (`main.tex:1038`) via `SimpleGraph.card_edist_eq_add_one_le`.
* `reconstruct_expected_queries`: Lemma (`main.tex:677-679`, extension of §2.2.2 in KMZ 2018) —
  expected query complexity `O(D^3 |c|^{3/2} log^2 |c| log log |c|)` for `RECONSTRUCT`.
* `sum_rpow_le_rpow_sum`: Fact (`main.tex:743-745`) — `∑ n_i^p ≤ (∑ n_i)^p` for `n_i ≥ 0, p ≥ 1`.
* `lblrInnerLoop_expected_queries`, `lblrIteration_expected_queries`: Lemma `lem:inner`
  (`main.tex:746-763`) — expected query complexity `O(D^3 n^{3/2} log^2 n log log n)` for one
  inner loop and one outer iteration of `LBL-R` on all graphs of max degree `≤ D`.
* `ntr_query_complexity`: Theorem `thm:complexity:without` (`main.tex:995-997, 1030-1050`) —
  exact reconstruction using only `NoThresholdQuery` (distance and edge-weight queries) with
  expected query complexity `O(n^{3/2} D^{3 W_max} log^2 n log log n)`.
-/

public section

open scoped ENNReal
open Finset SimpleGraph

namespace Papers.arxiv_2511_14882

/-! ### Bounded-Degree Metric Ball Bounds (`main.tex:1038`) -/

/-- Any graph of maximum degree `≤ D` has at most `∑_{i=0}^r D^i` vertices within hop distance `r`
of any center `u`. -/
public theorem card_edist_le_sum_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (u : V) (r : ℕ) :
    (Finset.univ.filter (fun v => G.edist u v ≤ (r : ℕ∞))).card ≤
      ∑ i ∈ Finset.range (r + 1), D ^ i := by
  classical
  have hsub : Finset.univ.filter (fun v => G.edist u v ≤ (r : ℕ∞)) ⊆
      (Finset.range (r + 1)).biUnion
        (fun i => Finset.univ.filter (fun v => G.edist u v = (i : ℕ∞))) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hv.2
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hk.symm⟩⟩
    have hkle : k ≤ r := by
      rw [← hk] at hv
      exact_mod_cast hv.2
    omega
  calc (Finset.univ.filter (fun v => G.edist u v ≤ (r : ℕ∞))).card
      ≤ ((Finset.range (r + 1)).biUnion
          (fun i => Finset.univ.filter (fun v => G.edist u v = (i : ℕ∞)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (r + 1),
          (Finset.univ.filter (fun v => G.edist u v = (i : ℕ∞))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (r + 1), D ^ i := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases i with
        | zero =>
          simp only [Nat.cast_zero, pow_zero]
          have h0 : Finset.univ.filter (fun v => G.edist u v = (0 : ℕ∞)) = {u} := by
            ext v
            rw [Finset.mem_filter, Finset.mem_singleton, SimpleGraph.edist_eq_zero_iff]
            exact ⟨fun h => h.2.symm, fun h => ⟨Finset.mem_univ _, h.symm⟩⟩
          rw [h0, Finset.card_singleton]
        | succ d =>
          have h1 := SimpleGraph.card_edist_eq_add_one_le hD u d
          have h2 : D * (D - 1) ^ d ≤ D ^ (d + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.sub_le D 1) d)
          simpa using h1.trans h2

/-- Closed 2-hop neighborhood bound: `|N_2(a)| ≤ 1 + D^2` whenever `1 ≤ D` and every vertex has
degree `≤ D`. -/
public theorem card_twoHopNeighborhood_le {V : Type} [Fintype V] (G : WeightedSimpleGraph V)
    [DecidableRel G.graph.Adj] {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D)
    (thr : ℝ) (a : V) :
    (twoHopNeighborhood (G.layer thr) a).card ≤ 1 + D ^ 2 := by
  classical
  have hDlayer : ∀ v, (G.layer thr).degree v ≤ D :=
    fun v => (G.layer_degree_le thr v).trans (hD v)
  have hsub : twoHopNeighborhood (G.layer thr) a ⊆
      ({a} ∪ Finset.univ.filter (fun v => (G.layer thr).edist a v = 1)) ∪
        Finset.univ.filter (fun v => (G.layer thr).edist a v = 2) := by
    intro v hv
    rw [mem_twoHopNeighborhood_iff] at hv
    have hne : (G.layer thr).edist a v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hv
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
    have hkle : k ≤ 2 := by
      rw [← hk] at hv
      exact_mod_cast hv
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    simp only [Finset.mem_union]
    rcases hcases with rfl | rfl | rfl
    · left; left
      rw [Finset.mem_singleton]
      exact (SimpleGraph.edist_eq_zero_iff.mp hk.symm).symm
    · left; right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simpa using hk.symm⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simpa using hk.symm⟩
  have h1 := SimpleGraph.card_edist_eq_add_one_le hDlayer a 0
  have h2 := SimpleGraph.card_edist_eq_add_one_le hDlayer a 1
  simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at h1
  simp only [Nat.cast_one, show (1 : ℕ∞) + 1 = 2 from rfl, pow_one] at h2
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  rw [Finset.card_singleton] at hcard
  have hDmul : D + D * (D - 1) = D ^ 2 := by
    have : D * (D - 1) + D = D * D := by
      calc D * (D - 1) + D = D * (D - 1 + 1) := by ring
        _ = D * D := by rw [Nat.sub_add_cancel hD1]
    rw [sq]; omega
  omega

/-- Closed weighted ball bound (`main.tex:1038`): `|B̄(a, 2 Wmax)| ≤ ntBallBound D Wmax` whenever
every vertex has degree `≤ D`. -/
public theorem card_weightedClosedBall_le {V : Type} [Fintype V] (G : WeightedSimpleGraph V)
    [DecidableRel G.graph.Adj] {D : ℕ} (hD : ∀ v, G.graph.degree v ≤ D)
    (a : V) (Wmax : ℝ) :
    (weightedClosedBall G 1 a (2 * Wmax)).card ≤ ntBallBound D Wmax := by
  classical
  rw [ntBallBound_eq_sum]
  have hsub : weightedClosedBall G 1 a (2 * Wmax) ⊆
      Finset.univ.filter (fun v => G.graph.edist a v ≤ (⌊2 * Wmax⌋₊ : ℕ∞)) := by
    intro v hv
    rw [mem_weightedClosedBall_iff] at hv
    have hne : G.layerDist 1 a v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hv
    have hreach : (G.layer 1).Reachable a v := G.layerDist_ne_top_iff.mp hne
    rw [G.layerDist_of_reachable hreach, WithTop.coe_le_coe] at hv
    have hw : ∀ ⦃x y : V⦄, (G.layer 1).Adj x y → 0 ≤ G.weight s(x, y) :=
      fun _ _ hxy => (G.layer_weight_pos hxy).le
    obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hreach
    have hlen_real : (p.length : ℝ) ≤ 2 * Wmax :=
      (G.walkLength_ge_length p).trans (hp.trans_le hv)
    have hlen_nat : p.length ≤ ⌊2 * Wmax⌋₊ := Nat.le_floor hlen_real
    have hed : G.graph.edist a v ≤ (p.length : ℕ∞) := by
      simpa [Walk.length_mapLe] using SimpleGraph.edist_le (p.mapLe (G.layer_le 1))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hed.trans (by exact_mod_cast hlen_nat)⟩
  exact (Finset.card_le_card hsub).trans (card_edist_le_sum_pow G.graph hD a ⌊2 * Wmax⌋₊)

/-- Geometric-sum upper bound `ntBallBound D Wmax ≤ 2 * D ^ (2 * Wmax)` for `2 ≤ D` and
`0 ≤ Wmax` (`main.tex:1038, 1047`). -/
public theorem ntBallBound_le_two_mul_rpow {D : ℕ} (hD : 2 ≤ D) {Wmax : ℝ} (hW : 0 ≤ Wmax) :
    (ntBallBound D Wmax : ℝ) ≤ 2 * (D : ℝ) ^ (2 * Wmax) := by
  rw [ntBallBound_eq_sum, Nat.cast_sum]
  simp_rw [Nat.cast_pow]
  have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by linarith
  have hgeom : (∑ i ∈ Finset.range (⌊2 * Wmax⌋₊ + 1), (D : ℝ) ^ i) * ((D : ℝ) - 1) =
      (D : ℝ) ^ (⌊2 * Wmax⌋₊ + 1) - 1 := geom_sum_mul (D : ℝ) (⌊2 * Wmax⌋₊ + 1)
  have hsum_le : ∑ i ∈ Finset.range (⌊2 * Wmax⌋₊ + 1), (D : ℝ) ^ i ≤
      2 * (D : ℝ) ^ ⌊2 * Wmax⌋₊ := by
    have h1 : (D : ℝ) * (∑ i ∈ Finset.range (⌊2 * Wmax⌋₊ + 1), (D : ℝ) ^ i) ≤
        2 * ((D : ℝ) - 1) * (∑ i ∈ Finset.range (⌊2 * Wmax⌋₊ + 1), (D : ℝ) ^ i) := by
      have hnn : 0 ≤ ∑ i ∈ Finset.range (⌊2 * Wmax⌋₊ + 1), (D : ℝ) ^ i :=
        Finset.sum_nonneg fun i _ => by positivity
      nlinarith
    have h2 : 2 * ((D : ℝ) - 1) * (∑ i ∈ Finset.range (⌊2 * Wmax⌋₊ + 1), (D : ℝ) ^ i) =
        2 * ((D : ℝ) ^ (⌊2 * Wmax⌋₊ + 1) - 1) := by
      linarith
    have h3 : (D : ℝ) * (∑ i ∈ Finset.range (⌊2 * Wmax⌋₊ + 1), (D : ℝ) ^ i) ≤
        (D : ℝ) * (2 * (D : ℝ) ^ ⌊2 * Wmax⌋₊) := by
      rw [pow_succ'] at h2
      linarith
    exact le_of_mul_le_mul_left h3 hDpos
  have hfloor : ((⌊2 * Wmax⌋₊ : ℕ) : ℝ) ≤ 2 * Wmax := Nat.floor_le (by linarith)
  have hrpow : (D : ℝ) ^ ⌊2 * Wmax⌋₊ ≤ (D : ℝ) ^ (2 * Wmax) := by
    rw [← Real.rpow_natCast (D : ℝ) ⌊2 * Wmax⌋₊]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hfloor
  linarith

/-! ### Fact (`main.tex:743-745`): Superadditivity of `x ↦ x^p` for `p ≥ 1` -/

/-- **Fact (`main.tex:743-745`)**: For nonnegative reals `n_1, ..., n_m` and `p ≥ 1`,
`∑_{i} n_i ^ p ≤ (∑_{i} n_i) ^ p`. -/
public theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, (f i) ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  have hp0 : p ≠ 0 := by linarith
  by_cases hS : ∑ i ∈ s, f i = 0
  · rw [hS, Real.zero_rpow hp0]
    have hall0 : ∀ i ∈ s, f i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS
    have hsum0 : ∑ i ∈ s, (f i) ^ p = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hall0 i hi, Real.zero_rpow hp0]
    exact hsum0.le
  · have hSpos : 0 < ∑ i ∈ s, f i := lt_of_le_of_ne (Finset.sum_nonneg hf) (Ne.symm hS)
    have hSp_pos : 0 < (∑ i ∈ s, f i) ^ p := Real.rpow_pos_of_pos hSpos p
    have hterm : ∀ i ∈ s, (f i) ^ p ≤ (f i / ∑ j ∈ s, f j) * (∑ j ∈ s, f j) ^ p := by
      intro i hi
      have hfi : 0 ≤ f i := hf i hi
      by_cases hfi0 : f i = 0
      · rw [hfi0, Real.zero_rpow hp0, zero_div, zero_mul]
      · have hfi_pos : 0 < f i := lt_of_le_of_ne hfi (Ne.symm hfi0)
        have hle1 : f i / ∑ j ∈ s, f j ≤ 1 :=
          (div_le_one hSpos).mpr (Finset.single_le_sum hf hi)
        have hpow : (f i / ∑ j ∈ s, f j) ^ p ≤ f i / ∑ j ∈ s, f j := by
          simpa using Real.rpow_le_rpow_of_exponent_ge (div_pos hfi_pos hSpos) hle1 hp
        rw [Real.div_rpow hfi hSpos.le, div_le_iff₀ hSp_pos] at hpow
        exact hpow
    calc ∑ i ∈ s, (f i) ^ p
        ≤ ∑ i ∈ s, (f i / ∑ j ∈ s, f j) * (∑ j ∈ s, f j) ^ p := Finset.sum_le_sum hterm
      _ = (∑ i ∈ s, f i / ∑ j ∈ s, f j) * (∑ j ∈ s, f j) ^ p := (Finset.sum_mul ..).symm
      _ = ((∑ i ∈ s, f i) / ∑ j ∈ s, f j) * (∑ j ∈ s, f j) ^ p := by rw [Finset.sum_div]
      _ = (∑ i ∈ s, f i) ^ p := by rw [div_self hSpos.ne', one_mul]

/-! ### Truncation Probability Helper -/

private theorem prob_truncate_join_isSome_ge {Q : Type → Type} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) (budget : ℕ) (p : RandFreeM Q (Option α)) :
    (p.eval oracle).toOuterMeasure {x | x.1.isSome ∧ x.2 ≤ budget} ≤
      (PMF.map (fun x => (Option.join x.1, x.2))
        ((p.truncate budget).eval oracle)).toOuterMeasure {x | x.1.isSome} := by
  classical
  rw [toOuterMeasure_map, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  let f : Option α × ℕ → Option (Option α) × ℕ := fun x => (some x.1, x.2)
  have hinj : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq, Option.some.injEq] at h
    exact Prod.ext h.1 h.2
  calc ∑' x, ({x : Option α × ℕ | x.1.isSome ∧ x.2 ≤ budget}).indicator (p.eval oracle) x
      = ∑' x, ({y : Option (Option α) × ℕ | (Option.join y.1).isSome ∧ y.2 ≤ budget}).indicator
          ((p.truncate budget).eval oracle) (f x) := by
        congr 1
        ext ⟨o, q⟩
        by_cases hq : q ≤ budget
        · by_cases ho : o.isSome
          · simp [f, Set.indicator, hq, ho, RandFreeM.truncate_eval_some_eq oracle budget p o hq]
          · simp [f, Set.indicator, hq, ho]
        · simp [f, Set.indicator, hq]
    _ ≤ ∑' y, ({y : Option (Option α) × ℕ | (Option.join y.1).isSome ∧ y.2 ≤ budget}).indicator
          ((p.truncate budget).eval oracle) y :=
        tsum_comp_le_tsum_of_injective hinj _
    _ ≤ ∑' y, ((fun z : Option (Option α) × ℕ => (Option.join z.1, z.2)) ⁻¹'
          {x | x.1.isSome}).indicator ((p.truncate budget).eval oracle) y := by
        refine tsum_le_tsum fun y => ?_
        by_cases hy : (Option.join y.1).isSome ∧ y.2 ≤ budget
        · simp [Set.indicator, hy.1, hy.2]
        · simp [Set.indicator, hy]

private theorem rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  by_cases h0 : x = 0
  · subst h0; norm_num
  · rw [Real.rpow_add (lt_of_le_of_ne hx (Ne.symm h0)), Real.rpow_one]

/-! ### Lemma (`main.tex:677-679`): Query Complexity of `RECONSTRUCT` -/

/-- Explicit query truncation threshold `Q` for Algorithm 6 (`RECONSTRUCT`, `main.tex:655`),
matching `O(D^3 n^{3/2} log^2 n log log n)` for `n ≥ 16` and exact one-round budget for `n < 16`. -/
public noncomputable def reconstructBudget (D n : ℕ) : ℕ :=
  if 16 ≤ n then
    ⌈2856 * ((D : ℝ) ^ 3) * ((n : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 *
      Real.log (Real.log (n : ℝ))⌉₊
  else
    n * n + n * ecSampleSize 36 ((D : ℝ) * Real.sqrt (n : ℝ)) n +
      n * ((1 + D) * n + n * n + n * n)

/-- On any connected component `c` of `G[w ≥ thr]` with `16 ≤ |c|`, `1 ≤ D`, and max degree `≤ D`,
`reconstructAttempt` with `reconstructBudget D |c|` succeeds with probability at least `1 / 4`. -/
public theorem reconstructAttempt_prob_ge_quarter {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D) (thr : ℝ)
    {c : Finset V} (hc : c.Nonempty) (hn : 16 ≤ c.card)
    (hcomp : ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w) :
    (1 / 4 : ℝ≥0∞) ≤
      ((reconstructAttempt c hc D thr 36 (reconstructBudget D c.card)).eval
        G.compositeOracle).toOuterMeasure {x | x.1.isSome} := by
  classical
  set n : ℕ := c.card
  set s : ℝ := (D : ℝ) * Real.sqrt (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  have hs1 : 1 ≤ s := by dsimp only [s]; nlinarith
  have hlog2 : 2 < Real.log (n : ℝ) := two_lt_log_of_ge_sixteen hn
  have hll1 : 1 < Real.log (Real.log (n : ℝ)) := one_lt_log_log_of_ge_sixteen hn
  have hcard2 : 2 ≤ n := by omega
  have hkmz := estimatedCenters_kmz_lemma (fun u v => CompositeQuery.dist u v thr)
    G.compositeOracle G thr (fun u v => G.compositeOracle_dist u v thr) c hc hn hs1
  have hQ_def : 2856 * ((D : ℝ) ^ 3) * ((n : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ 2 *
      Real.log (Real.log (n : ℝ)) ≤ (reconstructBudget D n : ℝ) := by
    unfold reconstructBudget
    rw [ite_eq_left hn]
    exact Nat.le_ceil _
  set GoodEC : Set (Option (EstimatedCentersOutput V) × ℕ) :=
    {x | ∃ out, x.1 = some out ∧
      (out.centers.card : ℝ) ≤ 12 * s * Real.log (n : ℝ) ∧
      (∀ w ∈ c, ((voronoiCluster G thr out.centers w ∩ c).card : ℝ) ≤ 6 * (n : ℝ) / s) ∧
      (x.2 : ℝ) ≤ 456 * s * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ))}
  have hsub_ge : ((estimatedCenters (fun u v => CompositeQuery.dist u v thr) c hc s 36).eval
      G.compositeOracle).toOuterMeasure GoodEC ≤
      ((reconstructSub c hc D thr 36).eval G.compositeOracle).toOuterMeasure
        {x | x.1.isSome ∧ x.2 ≤ reconstructBudget D n} := by
    rw [eval_reconstructSub, toOuterMeasure_bind,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun x => ?_
    by_cases hx_supp : x ∈ ((estimatedCenters (fun u v => CompositeQuery.dist u v thr) c hc s
        36).eval G.compositeOracle).support
    · refine mul_le_mul_right ?_ _
      by_cases hxG : x ∈ GoodEC
      · rw [Set.indicator_of_mem hxG, Pi.one_apply]
        obtain ⟨out, hx1, hcardA, hclust, hqEC⟩ := hxG
        have hx_mem : (some out, x.2) ∈
            ((estimatedCenters (fun u v => CompositeQuery.dist u v thr) c hc s 36).eval
              G.compositeOracle).support := by rwa [← hx1]
        obtain ⟨hAc, hdA, -⟩ := estimatedCenters_support_tables
          (fun u v => CompositeQuery.dist u v thr) G.compositeOracle G thr
          (fun u v => G.compositeOracle_dist u v thr) c hc s 36 hx_mem
        rw [hx1]
        dsimp only
        rw [PMF.toOuterMeasure_pure_apply]
        -- Bound `countQueries (reconstructSubCells c thr out)` by `|centers| * (200 * D^2 * n)`.
        have hcells : (reconstructSubCells c thr out).countQueries G.compositeOracle ≤
            out.centers.card * (200 * D ^ 2 * n) := by
          refine countQueries_reconstructSubCells_le G c thr out fun a haA => ?_
          have hN2_eq : (findNeighbors c a thr).eval G.compositeOracle =
              twoHopNeighborhood (G.layer thr) a :=
            findNeighbors_eq_twoHopNeighborhood G c a thr (hAc haA) hcard2 hcomp
          have hN2_sub : twoHopNeighborhood (G.layer thr) a ⊆ c := by
            intro b hb
            rw [mem_twoHopNeighborhood_iff] at hb
            have hne : (G.layer thr).edist a b ≠ ⊤ := ne_top_of_le_ne_top (by simp) hb
            exact (hcomp a (hAc haA) b).mpr (SimpleGraph.edist_ne_top_iff_reachable.mp hne)
          have hN2_card : (twoHopNeighborhood (G.layer thr) a).card ≤ 2 * D ^ 2 := by
            have h1 := card_twoHopNeighborhood_le G hD1 hD thr a
            have hDsq : 1 ≤ D ^ 2 := by nlinarith
            omega
          have hfn : (findNeighbors c a thr).countQueries G.compositeOracle ≤ 2 * D ^ 2 * n := by
            have h1 := findNeighbors_countQueries_le G c a thr (hD a)
            have h2 : 1 + D ≤ 2 * D ^ 2 := by nlinarith
            exact h1.trans (Nat.mul_le_mul_right n h2)
          set N2 := (findNeighbors c a thr).eval G.compositeOracle
          set tbl := (queryDistFromSet (fun b v => CompositeQuery.dist b v thr) N2 c).eval
            G.compositeOracle
          set Da := N2 ∪ N2.biUnion (fun b => c.filter (fun v => tbl b v < out.distSet v))
          have hDa_sub_c : Da ⊆ c := by
            intro v hv
            rw [Finset.mem_union, Finset.mem_biUnion] at hv
            rcases hv with hvN | ⟨_, _, hvF⟩
            · exact hN2_sub (hN2_eq ▸ hvN)
            · exact (Finset.mem_filter.mp hvF).1
          have hDa_sq : Da.card * Da.card ≤ 196 * D ^ 2 * n := by
            have hDa_real : (Da.card : ℝ) ≤ 14 * (D : ℝ) * Real.sqrt (n : ℝ) := by
              by_cases hDle : (D : ℝ) ≤ Real.sqrt (n : ℝ)
              · have hDa_le : Da.card ≤ N2.card +
                    ∑ b ∈ N2, (voronoiCluster G thr out.centers b ∩ c).card := by
                  have hsub_u :
                      Da ⊆ N2 ∪ N2.biUnion (fun b => voronoiCluster G thr out.centers b ∩ c) := by
                    intro v hv
                    rw [Finset.mem_union, Finset.mem_biUnion] at hv ⊢
                    rcases hv with hvN | ⟨b, hbN, hvF⟩
                    · exact Or.inl hvN
                    · right
                      refine ⟨b, hbN, ?_⟩
                      obtain ⟨hvc, hlt⟩ := Finset.mem_filter.mp hvF
                      dsimp only [tbl] at hlt
                      rw [eval_queryDistFromSet _ _ _ _ b hbN v hvc, G.compositeOracle_dist,
                        hdA v hvc] at hlt
                      exact Finset.mem_inter.mpr
                        ⟨(mem_voronoiCluster_iff G thr out.centers b v).mpr hlt, hvc⟩
                  exact (Finset.card_le_card hsub_u).trans
                    ((Finset.card_union_le _ _).trans
                      (Nat.add_le_add_left Finset.card_biUnion_le _))
                have hcast : (Da.card : ℝ) ≤ (N2.card : ℝ) +
                    ∑ b ∈ N2, ((voronoiCluster G thr out.centers b ∩ c).card : ℝ) := by
                  exact_mod_cast hDa_le
                have hsum_le : ∑ b ∈ N2, ((voronoiCluster G thr out.centers b ∩ c).card : ℝ) ≤
                    (N2.card : ℝ) * (6 * (n : ℝ) / s) := by
                  calc ∑ b ∈ N2, ((voronoiCluster G thr out.centers b ∩ c).card : ℝ)
                      ≤ ∑ _b ∈ N2, (6 * (n : ℝ) / s) :=
                        Finset.sum_le_sum fun b hb => hclust b (hN2_sub (hN2_eq ▸ hb))
                    _ = (N2.card : ℝ) * (6 * (n : ℝ) / s) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                have hN2_r : (N2.card : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
                  rw [hN2_eq]; exact_mod_cast hN2_card
                have hfrac : 6 * (n : ℝ) / s = 6 * Real.sqrt (n : ℝ) / (D : ℝ) := by
                  dsimp only [s]
                  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                    Real.mul_self_sqrt hn_pos.le
                  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
                  field_simp
                  linarith
                have h1le : 1 ≤ Real.sqrt (n : ℝ) / (D : ℝ) := (one_le_div hD_pos).mpr hDle
                calc (Da.card : ℝ)
                    ≤ (N2.card : ℝ) * (1 + 6 * (n : ℝ) / s) := by linarith
                  _ ≤ (2 * (D : ℝ) ^ 2) * (1 + 6 * Real.sqrt (n : ℝ) / (D : ℝ)) := by
                      rw [hfrac]
                      exact mul_le_mul_of_nonneg_right hN2_r (by positivity)
                  _ ≤ (2 * (D : ℝ) ^ 2) * (7 * Real.sqrt (n : ℝ) / (D : ℝ)) := by
                      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                      have h7 : 7 * Real.sqrt (n : ℝ) / (D : ℝ) =
                          Real.sqrt (n : ℝ) / (D : ℝ) + 6 * Real.sqrt (n : ℝ) / (D : ℝ) := by ring
                      linarith
                  _ = 14 * (D : ℝ) * Real.sqrt (n : ℝ) := by field_simp; ring
              · push Not at hDle
                have hcard_c : (Da.card : ℝ) ≤ (n : ℝ) := by
                  exact_mod_cast Finset.card_le_card hDa_sub_c
                have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
                  Real.mul_self_sqrt hn_pos.le
                nlinarith
            have hsq_r : ((Da.card * Da.card : ℕ) : ℝ) ≤ ((196 * D ^ 2 * n : ℕ) : ℝ) := by
              have h1 : (Da.card : ℝ) * (Da.card : ℝ) ≤
                  (14 * (D : ℝ) * Real.sqrt (n : ℝ)) * (14 * (D : ℝ) * Real.sqrt (n : ℝ)) :=
                mul_le_mul hDa_real hDa_real (Nat.cast_nonneg _) (by positivity)
              have h2 : (14 * (D : ℝ) * Real.sqrt (n : ℝ)) * (14 * (D : ℝ) * Real.sqrt (n : ℝ)) =
                  196 * (D : ℝ) ^ 2 * (n : ℝ) := by
                have hsq := Real.sq_sqrt hn_pos.le
                nlinarith
              push_cast
              linarith
            exact_mod_cast hsq_r
          have hN2n : N2.card * n ≤ 2 * D ^ 2 * n := by
            rw [hN2_eq]; exact Nat.mul_le_mul_right n hN2_card
          calc (findNeighbors c a thr).countQueries G.compositeOracle + N2.card * n +
                  Da.card * Da.card
              ≤ 2 * D ^ 2 * n + 2 * D ^ 2 * n + 196 * D ^ 2 * n :=
                Nat.add_le_add (Nat.add_le_add hfn hN2n) hDa_sq
            _ = 200 * D ^ 2 * n := by ring
        have htot_real :
            ((x.2 + (reconstructSubCells c thr out).countQueries G.compositeOracle : ℕ) : ℝ) ≤
              (reconstructBudget D n : ℝ) := by
          have hcells_r : ((reconstructSubCells c thr out).countQueries G.compositeOracle : ℝ) ≤
              2400 * (D : ℝ) ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 *
                Real.log (Real.log (n : ℝ)) := by
            have h1 : ((reconstructSubCells c thr out).countQueries G.compositeOracle : ℝ) ≤
                (out.centers.card : ℝ) * (200 * (D : ℝ) ^ 2 * (n : ℝ)) := by
              exact_mod_cast hcells
            have h2 : (out.centers.card : ℝ) * (200 * (D : ℝ) ^ 2 * (n : ℝ)) ≤
                (12 * s * Real.log (n : ℝ)) * (200 * (D : ℝ) ^ 2 * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hcardA (by positivity)
            have h3 : (12 * s * Real.log (n : ℝ)) * (200 * (D : ℝ) ^ 2 * (n : ℝ)) =
                2400 * (D : ℝ) ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) := by
              dsimp only [s]
              rw [rpow_three_halves_eq_mul_sqrt hn_pos.le]
              ring
            have hlog_ge : Real.log (n : ℝ) ≤
                (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ)) := by
              have h1' : 1 ≤ Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith
              nlinarith
            have h4 : 2400 * (D : ℝ) ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ≤
                2400 * (D : ℝ) ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) *
                  ((Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hlog_ge (by positivity)
            linarith
          have hqEC_r : (x.2 : ℝ) ≤
              456 * (D : ℝ) ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 *
                Real.log (Real.log (n : ℝ)) := by
            have hD3 : (D : ℝ) ≤ (D : ℝ) ^ 3 := le_self_pow₀ hD_ge1 (by norm_num)
            have hsn : s * (n : ℝ) = (D : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
              dsimp only [s]; rw [rpow_three_halves_eq_mul_sqrt hn_pos.le]; ring
            have hmul : 456 * (D : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 *
                Real.log (Real.log (n : ℝ)) ≤
                456 * (D : ℝ) ^ 3 * (n : ℝ) ^ (3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 *
                  Real.log (Real.log (n : ℝ)) := by
              have hfac : 0 ≤ 456 * (n : ℝ) ^ (3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 *
                  Real.log (Real.log (n : ℝ)) := by positivity
              nlinarith
            have heq : 456 * s * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 *
                Real.log (Real.log (n : ℝ)) =
                456 * (D : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 *
                  Real.log (Real.log (n : ℝ)) := by
              have : 456 * s * (n : ℝ) = 456 * (s * (n : ℝ)) := by ring
              rw [this, hsn]; ring
            linarith
          push_cast
          linarith
        have htot_nat : x.2 + (reconstructSubCells c thr out).countQueries G.compositeOracle ≤
            reconstructBudget D n := by exact_mod_cast htot_real
        have hmem : (some ((reconstructSubCells c thr out).eval G.compositeOracle),
            x.2 + (reconstructSubCells c thr out).countQueries G.compositeOracle) ∈
            {y : Option (Sym2 V → ℝ) × ℕ | y.1.isSome ∧ y.2 ≤ reconstructBudget D n} :=
          ⟨rfl, htot_nat⟩
        rw [ite_eq_left hmem]
      · rw [Set.indicator_of_notMem hxG]
        exact bot_le
    · rw [PMF.mem_support_iff, not_not] at hx_supp
      simp [hx_supp]
  rw [eval_reconstructAttempt]
  exact (hkmz.trans hsub_ge).trans (prob_truncate_join_isSome_ge G.compositeOracle _ _)

/-- Small-component (`2 ≤ |c| < 16`) success probability lower bound for `reconstructAttempt`. -/
public theorem reconstructAttempt_prob_small {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D) (thr : ℝ)
    {c : Finset V} (hc : c.Nonempty) (h2 : 2 ≤ c.card) (h16 : c.card < 16)
    (hcomp : ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w) :
    ENNReal.ofReal ((1 / 15 : ℝ) ^ (15 : ℕ)) ≤
      ((reconstructAttempt c hc D thr 36 (reconstructBudget D c.card)).eval
        G.compositeOracle).toOuterMeasure {x | x.1.isSome} := by
  classical
  set n : ℕ := c.card
  set s : ℝ := (D : ℝ) * Real.sqrt (n : ℝ)
  have hs0 : 0 < s := by
    have hD0 : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact mul_pos hD0 (Real.sqrt_pos.mpr hn0)
  have hprob_ge : ENNReal.ofReal ((1 / 15 : ℝ) ^ (15 : ℕ)) ≤
      ENNReal.ofReal ((min 1 (s / (n : ℝ))) ^ n) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hs1 : 1 ≤ s := by
      have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
      dsimp only [s]; nlinarith
    have hn15 : (n : ℝ) ≤ 15 := by exact_mod_cast (by omega : n ≤ 15)
    have h15_le : (1 / 15 : ℝ) ≤ min 1 (s / (n : ℝ)) := by
      refine le_min (by norm_num) ?_
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 15) (by exact_mod_cast (by omega : 0 < n))]
      nlinarith
    have hle1 : min 1 (s / (n : ℝ)) ≤ 1 := min_le_left _ _
    calc (1 / 15 : ℝ) ^ (15 : ℕ)
        ≤ (min 1 (s / (n : ℝ))) ^ (15 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) h15_le 15
      _ ≤ (min 1 (s / (n : ℝ))) ^ n :=
          pow_le_pow_of_le_one (by linarith) hle1 (by omega)
  have hall := estimatedCenters_all_centers_prob_ge (fun u v => CompositeQuery.dist u v thr)
    G.compositeOracle G thr (fun u v => G.compositeOracle_dist u v thr) c hc hs0 36
  set S : Set (Option (EstimatedCentersOutput V) × ℕ) :=
    {x | ∃ out, x.1 = some out ∧ out.centers = c ∧
      x.2 = n * n + n * ecSampleSize 36 s n}
  have hQ_eq : reconstructBudget D n =
      n * n + n * ecSampleSize 36 s n + n * ((1 + D) * n + n * n + n * n) := by
    unfold reconstructBudget
    rw [ite_eq_right (not_le.mpr h16)]
  have hsub_ge : ((estimatedCenters (fun u v => CompositeQuery.dist u v thr) c hc s 36).eval
      G.compositeOracle).toOuterMeasure S ≤
      ((reconstructSub c hc D thr 36).eval G.compositeOracle).toOuterMeasure
        {x | x.1.isSome ∧ x.2 ≤ reconstructBudget D n} := by
    rw [eval_reconstructSub, toOuterMeasure_bind,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun x => ?_
    refine mul_le_mul_right ?_ _
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, Pi.one_apply]
      obtain ⟨out, hx1, hout_c, hq⟩ := hxS
      rw [hx1]
      dsimp only
      rw [PMF.toOuterMeasure_pure_apply]
      have hcells : (reconstructSubCells c thr out).countQueries G.compositeOracle ≤
          n * ((1 + D) * n + n * n + n * n) := by
        have h1 := countQueries_reconstructSubCells_le G c thr out
          (M := (1 + D) * n + n * n + n * n) fun a haA => by
          have hac : a ∈ c := hout_c ▸ haA
          have hN2_eq : (findNeighbors c a thr).eval G.compositeOracle =
              twoHopNeighborhood (G.layer thr) a :=
            findNeighbors_eq_twoHopNeighborhood G c a thr hac h2 hcomp
          have hN2_sub : (findNeighbors c a thr).eval G.compositeOracle ⊆ c := by
            rw [hN2_eq]
            intro b hb
            rw [mem_twoHopNeighborhood_iff] at hb
            have hne : (G.layer thr).edist a b ≠ ⊤ := ne_top_of_le_ne_top (by simp) hb
            exact (hcomp a hac b).mpr (SimpleGraph.edist_ne_top_iff_reachable.mp hne)
          have hN2_le : ((findNeighbors c a thr).eval G.compositeOracle).card ≤ n :=
            Finset.card_le_card hN2_sub
          have hDa_sub : ((findNeighbors c a thr).eval G.compositeOracle ∪
              ((findNeighbors c a thr).eval G.compositeOracle).biUnion (fun b =>
                c.filter (fun v =>
                  (queryDistFromSet (fun b v => CompositeQuery.dist b v thr)
                    ((findNeighbors c a thr).eval G.compositeOracle) c).eval G.compositeOracle b v <
                      out.distSet v))) ⊆ c := by
            intro v hv
            rw [Finset.mem_union, Finset.mem_biUnion] at hv
            rcases hv with hvN | ⟨_, _, hvF⟩
            · exact hN2_sub hvN
            · exact (Finset.mem_filter.mp hvF).1
          have hDa_le : _ ≤ n := Finset.card_le_card hDa_sub
          have hfn := findNeighbors_countQueries_le G c a thr (hD a)
          exact Nat.add_le_add (Nat.add_le_add hfn (Nat.mul_le_mul_right n hN2_le))
            (Nat.mul_le_mul hDa_le hDa_le)
        rwa [hout_c] at h1
      have hmem : (some ((reconstructSubCells c thr out).eval G.compositeOracle),
          x.2 + (reconstructSubCells c thr out).countQueries G.compositeOracle) ∈
          {y : Option (Sym2 V → ℝ) × ℕ | y.1.isSome ∧ y.2 ≤ reconstructBudget D n} := by
        refine ⟨rfl, ?_⟩
        rw [hq, hQ_eq]
        exact Nat.add_le_add_left hcells _
      rw [ite_eq_left hmem]
    · rw [Set.indicator_of_notMem hxS]
      exact bot_le
  rw [eval_reconstructAttempt]
  exact (hprob_ge.trans (hall.trans hsub_ge)).trans
    (prob_truncate_join_isSome_ge G.compositeOracle _ _)

/-- Constructive discharge of Las Vegas retry nonemptiness for `reconstructAttempt` on any
connected component `c` of `G[w ≥ thr]` with `2 ≤ |c|` and `1 ≤ D`. -/
public theorem reconstructAttempt_exists_some {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D) (thr : ℝ)
    {c : Finset V} (hc : c.Nonempty) (h2 : 2 ≤ c.card)
    (hcomp : ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w) :
    ∃ E q, (some E, q) ∈
      ((reconstructAttempt c hc D thr 36 (reconstructBudget D c.card)).eval
        G.compositeOracle).support := by
  have hpos : 0 < (((reconstructAttempt c hc D thr 36 (reconstructBudget D c.card)).eval
      G.compositeOracle).toOuterMeasure {x | x.1.isSome}).toReal := by
    by_cases h16 : 16 ≤ c.card
    · have h := reconstructAttempt_prob_ge_quarter G hD1 hD thr hc h16 hcomp
      have hq : (1 / 4 : ℝ) = ((1 / 4 : ℝ≥0∞)).toReal := by
        rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
          ENNReal.toReal_ofReal (by norm_num)]
      have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) h
      linarith
    · have h := reconstructAttempt_prob_small G hD1 hD thr hc h2 (by omega) hcomp
      have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) h
      rw [ENNReal.toReal_ofReal (by positivity)] at hle
      exact lt_of_lt_of_le (by positivity) hle
  obtain ⟨⟨o, q⟩, ho, hsupp⟩ := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
  cases o with
  | none => simp at ho
  | some E => exact ⟨E, q, hsupp⟩

/-- **Lemma (Extension of §2.2.2 in Kannan–Mathieu–Zhou 2018, `main.tex:677-679`)**: For any
connected component `c` of `G[w ≥ thr]` with `16 ≤ |c|` and max degree `≤ D` (`1 ≤ D`), Algorithm 6
(`RECONSTRUCT`) has expected query complexity `O(D^3 |c|^{3/2} log^2 |c| log log |c|)`
(explicitly at most `11428 * D^3 * |c|^{3/2} * (log |c|)^2 * log (log |c|)`). -/
public theorem reconstruct_expected_queries {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D) (thr : ℝ)
    {c : Finset V} (hc : c.Nonempty) (hn : 16 ≤ c.card)
    (hcomp : ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w)
    (hsucc : ∃ E q, (some E, q) ∈
      ((reconstructAttempt c hc D thr 36 (reconstructBudget D c.card)).eval
        G.compositeOracle).support) :
    pmfExpectedQueries (reconstruct G c hc D thr 36 (reconstructBudget D c.card) hsucc) ≤
      ENNReal.ofReal (11428 * ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ)) *
        (Real.log (c.card : ℝ)) ^ 2 * Real.log (Real.log (c.card : ℝ))) := by
  have hwald := pmfExpectedQueries_reconstruct_le G c hc D thr 36 (reconstructBudget D c.card) hsucc
  have hp := reconstructAttempt_prob_ge_quarter G hD1 hD thr hc hn hcomp
  have hdiv : (reconstructBudget D c.card : ℝ≥0∞) /
      ((reconstructAttempt c hc D thr 36 (reconstructBudget D c.card)).eval
        G.compositeOracle).toOuterMeasure {x | x.1.isSome} ≤
      (reconstructBudget D c.card : ℝ≥0∞) / (1 / 4 : ℝ≥0∞) :=
    ENNReal.div_le_div_left hp _
  have h4Q : (reconstructBudget D c.card : ℝ≥0∞) / (1 / 4 : ℝ≥0∞) =
      ENNReal.ofReal (4 * (reconstructBudget D c.card : ℝ)) := by
    rw [div_eq_mul_inv, show (1 / 4 : ℝ≥0∞)⁻¹ = 4 by norm_num, mul_comm,
      ← ENNReal.ofReal_natCast, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
  have hQ_ub : (reconstructBudget D c.card : ℝ) ≤
      2857 * ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (c.card : ℝ)) ^ 2 *
        Real.log (Real.log (c.card : ℝ)) := by
    unfold reconstructBudget
    rw [ite_eq_left hn]
    have hlog2 := two_lt_log_of_ge_sixteen hn
    have hll1 := one_lt_log_log_of_ge_sixteen hn
    have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hn_ge1 : (1 : ℝ) ≤ (c.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ c.card)
    have hrpow_ge1 : (1 : ℝ) ≤ (c.card : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hD3 : (1 : ℝ) ≤ (D : ℝ) ^ 3 := one_le_pow₀ hD_ge1
    have hprod1 : (1 : ℝ) ≤ ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ)) := by nlinarith
    have hlog_ge1 : (1 : ℝ) ≤ (Real.log (c.card : ℝ)) ^ 2 * Real.log (Real.log (c.card : ℝ)) := by
      have : (1 : ℝ) ≤ (Real.log (c.card : ℝ)) ^ 2 := by nlinarith
      nlinarith
    have hbase : 1 ≤ ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ)) *
        (Real.log (c.card : ℝ)) ^ 2 * Real.log (Real.log (c.card : ℝ)) := by
      have := mul_le_mul hprod1 hlog_ge1 zero_le_one (by linarith)
      linarith
    have hceil := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2856 * ((D : ℝ) ^ 3) *
      ((c.card : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (c.card : ℝ)) ^ 2 *
        Real.log (Real.log (c.card : ℝ)))).le
    linarith
  calc pmfExpectedQueries (reconstruct G c hc D thr 36 (reconstructBudget D c.card) hsucc)
      ≤ (reconstructBudget D c.card : ℝ≥0∞) / (1 / 4 : ℝ≥0∞) := hwald.trans hdiv
    _ = ENNReal.ofReal (4 * (reconstructBudget D c.card : ℝ)) := h4Q
    _ ≤ ENNReal.ofReal (11428 * ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (c.card : ℝ)) ^ 2 * Real.log (Real.log (c.card : ℝ))) :=
        ENNReal.ofReal_le_ofReal (by linarith)

/-- Uniform expected-query upper bound for `reconstruct` covering ALL components `2 ≤ |c| ≤ N`
in a graph of size `16 ≤ N` (`1 ≤ D`), used in Lemma `lem:inner`. -/
private theorem reconstruct_expected_queries_uniform {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D) (thr : ℝ)
    {c : Finset V} (hc : c.Nonempty) (h2 : 2 ≤ c.card) (hN : 16 ≤ Fintype.card V)
    (hcomp : ∀ u ∈ c, ∀ w : V, w ∈ c ↔ (G.layer thr).Reachable u w)
    (hsucc : ∃ E q, (some E, q) ∈
      ((reconstructAttempt c hc D thr 36 (reconstructBudget D c.card)).eval
        G.compositeOracle).support) :
    pmfExpectedQueries (reconstruct G c hc D thr 36 (reconstructBudget D c.card) hsucc) ≤
      ENNReal.ofReal ((25000 * (15 : ℝ) ^ (15 : ℕ)) * ((D : ℝ) ^ 3) *
        ((c.card : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (Fintype.card V : ℝ)) ^ 2 *
        Real.log (Real.log (Fintype.card V : ℝ))) := by
  set N : ℕ := Fintype.card V
  have hc_le_N : c.card ≤ N := Finset.card_le_univ c
  have hlogN : 2 < Real.log (N : ℝ) := two_lt_log_of_ge_sixteen hN
  have hllN : 1 < Real.log (Real.log (N : ℝ)) := one_lt_log_log_of_ge_sixteen hN
  by_cases h16 : 16 ≤ c.card
  · refine (reconstruct_expected_queries G hD1 hD thr hc h16 hcomp hsucc).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have hlogc : 2 < Real.log (c.card : ℝ) := two_lt_log_of_ge_sixteen h16
    have hllc : 1 < Real.log (Real.log (c.card : ℝ)) := one_lt_log_log_of_ge_sixteen h16
    have hlog_mono : Real.log (c.card : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < c.card)) (by exact_mod_cast hc_le_N)
    have hll_mono : Real.log (Real.log (c.card : ℝ)) ≤ Real.log (Real.log (N : ℝ)) :=
      Real.log_le_log (by linarith) hlog_mono
    have hsq_mono : (Real.log (c.card : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hlogprod : (Real.log (c.card : ℝ)) ^ 2 * Real.log (Real.log (c.card : ℝ)) ≤
        (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) :=
      mul_le_mul hsq_mono hll_mono (by linarith) (by positivity)
    have hC : (11428 : ℝ) ≤ 25000 * (15 : ℝ) ^ (15 : ℕ) := by norm_num
    have h1 := mul_le_mul hC le_rfl
      (by positivity : 0 ≤ ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ))) (by positivity)
    have h2' := mul_le_mul h1 hlogprod (by positivity) (by positivity)
    linarith
  · push Not at h16
    have hwald := pmfExpectedQueries_reconstruct_le G c hc D thr 36
      (reconstructBudget D c.card) hsucc
    have hp := reconstructAttempt_prob_small G hD1 hD thr hc h2 h16 hcomp
    have hdiv := ENNReal.div_le_div_left hp (reconstructBudget D c.card : ℝ≥0∞)
    have hQ_bound : (reconstructBudget D c.card : ℝ) ≤ 25000 * (D : ℝ) := by
      unfold reconstructBudget
      rw [ite_eq_right (not_le.mpr h16)]
      have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hc15 : c.card ≤ 15 := by omega
      have hc15r : (c.card : ℝ) ≤ 15 := by exact_mod_cast hc15
      have hsqrt4 : Real.sqrt (c.card : ℝ) ≤ 4 := by
        calc Real.sqrt (c.card : ℝ) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt ((4 : ℝ) ^ 2) := by norm_num
          _ = 4 := Real.sqrt_sq (by norm_num)
      have hlog3 : Real.log (c.card : ℝ) ≤ 3 := by
        have h16l : Real.log (c.card : ℝ) ≤ Real.log 16 :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < c.card)) (by linarith)
        have hl16 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have hll2 : Real.log (Real.log (c.card : ℝ)) ≤ 2 := by
        have hlog_pos : 0 < Real.log (c.card : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < c.card))
        exact (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
      have hT_le : (ecSampleSize 36 ((D : ℝ) * Real.sqrt (c.card : ℝ)) c.card : ℝ) ≤
          865 * (D : ℝ) := by
        by_cases hnn : 0 ≤ 36 * ((D : ℝ) * Real.sqrt (c.card : ℝ)) * Real.log (c.card : ℝ) *
            Real.log (Real.log (c.card : ℝ))
        · have hle := ecSampleSize_le 36 ((D : ℝ) * Real.sqrt (c.card : ℝ)) c.card hnn
          have hlog0 : 0 ≤ Real.log (c.card : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ c.card))
          have h1 : (D : ℝ) * Real.sqrt (c.card : ℝ) ≤ 4 * (D : ℝ) := by nlinarith
          have h2' : 36 * ((D : ℝ) * Real.sqrt (c.card : ℝ)) * Real.log (c.card : ℝ) ≤
              432 * (D : ℝ) := by nlinarith
          have hpos_pre : 0 ≤ 36 * ((D : ℝ) * Real.sqrt (c.card : ℝ)) * Real.log (c.card : ℝ) := by
            positivity
          have h3' : 36 * ((D : ℝ) * Real.sqrt (c.card : ℝ)) * Real.log (c.card : ℝ) *
              Real.log (Real.log (c.card : ℝ)) ≤ 864 * (D : ℝ) :=
            (mul_le_mul_of_nonneg_left hll2 hpos_pre).trans (by linarith)
          linarith
        · push Not at hnn
          have h1 := ecSampleSize_eq_one_of_nonpos 36 ((D : ℝ) * Real.sqrt (c.card : ℝ)) c.card
            hnn.le
          rw [h1, Nat.cast_one]
          linarith
      have hcc : (c.card : ℝ) * (c.card : ℝ) ≤ 225 := by nlinarith
      have hcT : (c.card : ℝ) * (ecSampleSize 36 ((D : ℝ) * Real.sqrt (c.card : ℝ)) c.card : ℝ) ≤
          15 * (865 * (D : ℝ)) :=
        mul_le_mul hc15r hT_le (Nat.cast_nonneg _) (by norm_num)
      have hc3 : (c.card : ℝ) * ((c.card : ℝ) * (c.card : ℝ)) ≤ 3375 := by nlinarith
      have hcD : (c.card : ℝ) * ((1 + (D : ℝ)) * (c.card : ℝ)) ≤ 225 * (1 + (D : ℝ)) := by
        have : (1 + (D : ℝ)) * (c.card : ℝ) * (c.card : ℝ) ≤ (1 + (D : ℝ)) * 225 := by nlinarith
        linarith
      push_cast
      linarith
    have hRHS_ge : 25000 * (15 : ℝ) ^ (15 : ℕ) * (D : ℝ) ≤
        (25000 * (15 : ℝ) ^ (15 : ℕ)) * ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
      have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hD3 : (D : ℝ) ≤ (D : ℝ) ^ 3 := le_self_pow₀ hD_ge1 (by norm_num)
      have hcr : (1 : ℝ) ≤ (c.card : ℝ) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ c.card)) (by norm_num)
      have hlog1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
        have : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
        nlinarith
      have hfac : (D : ℝ) ≤ ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ)) *
          ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
        have h1 : (D : ℝ) ≤ ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ)) := by nlinarith
        nlinarith
      have hposC : (0 : ℝ) ≤ 25000 * (15 : ℝ) ^ (15 : ℕ) := by positivity
      nlinarith
    calc pmfExpectedQueries (reconstruct G c hc D thr 36 (reconstructBudget D c.card) hsucc)
        ≤ (reconstructBudget D c.card : ℝ≥0∞) / ENNReal.ofReal ((1 / 15 : ℝ) ^ (15 : ℕ)) :=
          hwald.trans hdiv
      _ = ENNReal.ofReal ((reconstructBudget D c.card : ℝ) / ((1 / 15 : ℝ) ^ (15 : ℕ))) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity)]
      _ ≤ ENNReal.ofReal ((25000 * (15 : ℝ) ^ (15 : ℕ)) * ((D : ℝ) ^ 3) *
            ((c.card : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 2 *
            Real.log (Real.log (N : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hdiv_eq : (reconstructBudget D c.card : ℝ) / ((1 / 15 : ℝ) ^ (15 : ℕ)) =
              (reconstructBudget D c.card : ℝ) * (15 : ℝ) ^ (15 : ℕ) := by
            rw [one_div, inv_pow, div_inv_eq_mul]
          rw [hdiv_eq]
          have h1 : (reconstructBudget D c.card : ℝ) * (15 : ℝ) ^ (15 : ℕ) ≤
              25000 * (D : ℝ) * (15 : ℝ) ^ (15 : ℕ) :=
            mul_le_mul_of_nonneg_right hQ_bound (by positivity)
          linarith

/-! ### Lemma `lem:inner` (`main.tex:746-763`): Inner Loop Query Complexity of `LBL-R` -/

/-- Exact decomposition of `pmfExpectedQueries` over `lblrInnerLoop` as a sum over components. -/
private theorem pmfExpectedQueries_lblrInnerLoop_le {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) (D : ℕ) (thr K : ℝ) (budgetFn : ℕ → ℕ)
    (cs : List (Finset V)) (hne : ∀ c ∈ cs, c.Nonempty)
    (hsucc : ∀ c (hc : c ∈ cs), ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c (hne c hc) D thr K (budgetFn c.card)).eval
          G.compositeOracle).support)
    (f : Finset V → ℝ≥0∞)
    (hsm_le : ∀ c ∈ cs, isSmallComponent (Fintype.card V) c.card →
      ((c.card * c.card : ℕ) : ℝ≥0∞) ≤ f c)
    (hlg_le : ∀ c (hc : c ∈ cs) (hlg : ¬ isSmallComponent (Fintype.card V) c.card),
      pmfExpectedQueries (reconstruct G c (hne c hc) D thr K (budgetFn c.card)
        (hsucc c hc hlg)) ≤ f c) :
    pmfExpectedQueries (lblrInnerLoop G D thr K budgetFn cs hne hsucc) ≤ (cs.map f).sum := by
  induction cs with
  | nil =>
    rw [lblrInnerLoop_nil, pmfExpectedQueries_pure]
    simp
  | cons c rest ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases hsm : isSmallComponent (Fintype.card V) c.card
    · rw [lblrInnerLoop_cons_small G D thr K budgetFn c rest hne hsucc hsm,
        pmfExpectedQueries_bind_map_add, RandFreeM.eval_ofFreeM, pmfExpectedQueries_pure,
        countQueries_exhaustiveQuery]
      exact add_le_add (hsm_le c (List.mem_cons_self ..) hsm)
        (ih _ _ (fun c' hc' => hsm_le c' (List.mem_cons_of_mem c hc'))
          (fun c' hc' => hlg_le c' (List.mem_cons_of_mem c hc')))
    · rw [lblrInnerLoop_cons_large G D thr K budgetFn c rest hne hsucc hsm,
        pmfExpectedQueries_bind_map_add]
      exact add_le_add (hlg_le c (List.mem_cons_self ..) hsm)
        (ih _ _ (fun c' hc' => hsm_le c' (List.mem_cons_of_mem c hc'))
          (fun c' hc' => hlg_le c' (List.mem_cons_of_mem c hc')))

/-- Universal constant for `lblrInnerLoop_expected_queries`. -/
public noncomputable def lblrInnerConst : ℝ := 25000 * (15 : ℝ) ^ (15 : ℕ) + 1

/-- Universal constant for one full outer iteration `lblrIteration` (including
`FIND-CONNECTED-COMPONENTS`). -/
public noncomputable def lblrIterConst : ℝ := lblrInnerConst + 4

/-- `lblrIterConst` is strictly positive. -/
public theorem lblrIterConst_pos : 0 < lblrIterConst := by
  unfold lblrIterConst lblrInnerConst
  positivity

/-- Constructive discharge of `hsucc` for any list of connected components returned by
`findConnectedComponents` (`1 ≤ D`). -/
public theorem lblr_hsucc_of_degree_le {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D)
    (thr : ℝ) :
    ∀ c (hc : c ∈ (findConnectedComponents (V := V) thr).eval G.compositeOracle),
      ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c ((findConnectedComponents_correct G thr).1 c hc)
          D thr 36 (reconstructBudget D c.card)).eval G.compositeOracle).support := by
  intro c hc hlg
  have hpos := Finset.card_pos.mpr ((findConnectedComponents_correct G thr).1 c hc)
  have hV1 : 1 ≤ Fintype.card V := hpos.trans_le (Finset.card_le_univ c)
  have hcard2 : 2 ≤ c.card := by
    by_contra hlt
    have hc1 : c.card = 1 := by omega
    apply hlg
    rw [isSmallComponent_iff, hc1, Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast hV1) (by norm_num)
  exact reconstructAttempt_exists_some G hD1 hD thr
    ((findConnectedComponents_correct G thr).1 c hc) hcard2
    ((findConnectedComponents_correct G thr).2.2.2 c hc)

/-- **Lemma `lem:inner` (`main.tex:746-763`)**: For EVERY weighted graph `G` on `N ≥ 16` vertices
with max degree `≤ D` (`1 ≤ D`) and ANY threshold `thr`, the inner `for` loop of `LBL-R` has
expected query complexity `O(D^3 N^{3/2} log^2 N log log N)` (explicitly at most
`lblrInnerConst * D^3 * N^{3/2} * (log N)^2 * log (log N)`). -/
public theorem lblrInnerLoop_expected_queries {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D) (hN : 16 ≤ Fintype.card V)
    (thr : ℝ)
    (hsucc : ∀ c (hc : c ∈ (findConnectedComponents (V := V) thr).eval G.compositeOracle),
      ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c ((findConnectedComponents_correct G thr).1 c hc)
          D thr 36 (reconstructBudget D c.card)).eval G.compositeOracle).support) :
    pmfExpectedQueries
        (lblrInnerLoop G D thr 36 (reconstructBudget D)
          ((findConnectedComponents (V := V) thr).eval G.compositeOracle)
          (findConnectedComponents_correct G thr).1 hsucc) ≤
      ENNReal.ofReal (lblrInnerConst * ((D : ℝ) ^ 3) * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) *
        (Real.log (Fintype.card V : ℝ)) ^ 2 * Real.log (Real.log (Fintype.card V : ℝ))) := by
  classical
  set N : ℕ := Fintype.card V
  set cs := (findConnectedComponents (V := V) thr).eval G.compositeOracle
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN := two_lt_log_of_ge_sixteen hN
  have hllN := one_lt_log_log_of_ge_sixteen hN
  set C0 : ℝ := 25000 * (15 : ℝ) ^ (15 : ℕ)
  set Flog : ℝ := (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))
  have hFlog1 : 1 ≤ Flog := by
    have : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    dsimp only [Flog]; nlinarith
  let g : Finset V → ℝ := fun c =>
    if isSmallComponent N c.card then (c.card : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)
    else C0 * ((D : ℝ) ^ 3) * ((c.card : ℝ) ^ (3 / 2 : ℝ)) * Flog
  have hgnn : ∀ c, 0 ≤ g c := by
    intro c; dsimp only [g]; split_ifs <;> positivity
  have hlist_le : pmfExpectedQueries (lblrInnerLoop G D thr 36 (reconstructBudget D) cs
      (findConnectedComponents_correct G thr).1 hsucc) ≤
      (cs.map (fun c => ENNReal.ofReal (g c))).sum := by
    refine pmfExpectedQueries_lblrInnerLoop_le G D thr 36 (reconstructBudget D) cs _ hsucc
      (fun c => ENNReal.ofReal (g c)) ?_ ?_
    · intro c _ hsm
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [g]
      rw [ite_eq_left hsm, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left ((isSmallComponent_iff N c.card).mp hsm) (Nat.cast_nonneg _)
    · intro c hc hlg
      have hcard2 : 2 ≤ c.card := by
        by_contra hlt
        have hc1 : c.card = 1 := by
          have hpos := Finset.card_pos.mpr ((findConnectedComponents_correct G thr).1 c hc)
          omega
        apply hlg
        rw [isSmallComponent_iff, hc1, Nat.cast_one]
        exact Real.one_le_rpow hN_ge1 (by norm_num)
      dsimp only [g]
      rw [ite_eq_right hlg]
      have hrec := reconstruct_expected_queries_uniform G hD1 hD thr
        ((findConnectedComponents_correct G thr).1 c hc) hcard2 hN
        ((findConnectedComponents_correct G thr).2.2.2 c hc) (hsucc c hc hlg)
      simpa only [Flog, C0, mul_assoc] using hrec
  have hsum_ofReal : (cs.map (fun c => ENNReal.ofReal (g c))).sum =
      ENNReal.ofReal (cs.map g).sum := by
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hrest_nn : 0 ≤ (rest.map g).sum := List.sum_nonneg (by
        intro r hr
        obtain ⟨c', _, rfl⟩ := List.mem_map.mp hr
        exact hgnn c')
      rw [ENNReal.ofReal_add (hgnn c) hrest_nn]
  -- Bound `(cs.map g).sum` by splitting into small and large contributions via index sum.
  have hsum_card : (cs.map Finset.card).sum = N := findConnectedComponents_sum_card G thr
  have hsum_real :
      (cs.map g).sum ≤ lblrInnerConst * ((D : ℝ) ^ 3) * ((N : ℝ) ^ (3 / 2 : ℝ)) * Flog := by
    have hidx : (cs.map g).sum = ∑ i : Fin cs.length, g cs[i] := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) (fun i hi _ => by simp)
    have hidx_card : ∑ i : Fin cs.length, (cs[i].card : ℝ) = (N : ℝ) := by
      have h1 : (cs.map Finset.card).sum = ∑ i : Fin cs.length, cs[i].card := by
        rw [← List.sum_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (fun i hi _ => by simp)
      rw [← hsum_card, h1, Nat.cast_sum]
    rw [hidx]
    have hpt : ∀ i : Fin cs.length,
        g cs[i] ≤ (cs[i].card : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) +
          C0 * ((D : ℝ) ^ 3) * ((cs[i].card : ℝ) ^ (3 / 2 : ℝ)) * Flog := by
      intro i
      dsimp only [g]
      split_ifs
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    calc ∑ i : Fin cs.length, g cs[i]
        ≤ ∑ i : Fin cs.length, ((cs[i].card : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) +
            C0 * ((D : ℝ) ^ 3) * ((cs[i].card : ℝ) ^ (3 / 2 : ℝ)) * Flog) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (∑ i : Fin cs.length, (cs[i].card : ℝ)) * (N : ℝ) ^ (1 / 4 : ℝ) +
            (C0 * ((D : ℝ) ^ 3) * Flog) *
              ∑ i : Fin cs.length, ((cs[i].card : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) +
            (C0 * ((D : ℝ) ^ 3) * Flog) * ((N : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [hidx_card]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have hfact := sum_rpow_le_rpow_sum (Finset.univ : Finset (Fin cs.length))
            (fun i => (cs[i].card : ℝ)) (fun i _ => Nat.cast_nonneg _)
            (by norm_num : (1 : ℝ) ≤ 3 / 2)
          rwa [hidx_card] at hfact
      _ ≤ (N : ℝ) ^ (3 / 2 : ℝ) * ((D : ℝ) ^ 3 * Flog) +
            (C0 * ((D : ℝ) ^ 3) * Flog) * ((N : ℝ) ^ (3 / 2 : ℝ)) := by
          refine add_le_add ?_ le_rfl
          have h54 : (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
            have h1 : (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (5 / 4 : ℝ) := by
              rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hN_pos, Real.rpow_one]
            rw [h1]
            exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
          have hD3F : 1 ≤ (D : ℝ) ^ 3 * Flog := by
            have : (1 : ℝ) ≤ (D : ℝ) ^ 3 := one_le_pow₀ hD_ge1
            nlinarith
          nlinarith [Real.rpow_nonneg hN_pos.le (3 / 2 : ℝ)]
      _ = lblrInnerConst * ((D : ℝ) ^ 3) * ((N : ℝ) ^ (3 / 2 : ℝ)) * Flog := by
          unfold lblrInnerConst; dsimp only [C0]; ring
  calc pmfExpectedQueries (lblrInnerLoop G D thr 36 (reconstructBudget D) cs
        (findConnectedComponents_correct G thr).1 hsucc)
      ≤ ENNReal.ofReal (cs.map g).sum := hsum_ofReal ▸ hlist_le
    _ ≤ ENNReal.ofReal (lblrInnerConst * ((D : ℝ) ^ 3) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simpa only [Flog, mul_assoc] using hsum_real

/-- Expected query complexity of one full outer iteration `lblrIteration` (including
`FIND-CONNECTED-COMPONENTS` + `lblrInnerLoop`). -/
public theorem lblrIteration_expected_queries {V : Type} [Fintype V] [LinearOrder V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D) (hN : 16 ≤ Fintype.card V)
    (j : ℕ)
    (hsucc : ∀ c (hc : c ∈ (findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval
        G.compositeOracle),
      ¬ isSmallComponent (Fintype.card V) c.card →
      ∃ E q, (some E, q) ∈
        ((reconstructAttempt c ((findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 c hc)
          D ((2 : ℝ) ^ j) 36 (reconstructBudget D c.card)).eval G.compositeOracle).support) :
    ((findConnectedComponents (V := V) ((2 : ℝ) ^ j)).countQueries G.compositeOracle : ℝ≥0∞) +
      pmfExpectedQueries
        (lblrInnerLoop G D ((2 : ℝ) ^ j) 36 (reconstructBudget D)
          ((findConnectedComponents (V := V) ((2 : ℝ) ^ j)).eval G.compositeOracle)
          (findConnectedComponents_correct G ((2 : ℝ) ^ j)).1 hsucc) ≤
      ENNReal.ofReal (lblrIterConst * ((D : ℝ) ^ 3) * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) *
        (Real.log (Fintype.card V : ℝ)) ^ 2 * Real.log (Real.log (Fintype.card V : ℝ))) := by
  set N : ℕ := Fintype.card V
  have hinner := lblrInnerLoop_expected_queries G hD1 hD hN ((2 : ℝ) ^ j) hsucc
  have hcomp := findConnectedComponents_countQueries_le G.compositeOracle ((2 : ℝ) ^ j)
  have hcomp_real :
      ((findConnectedComponents (V := V) ((2 : ℝ) ^ j)).countQueries G.compositeOracle : ℝ) ≤
        4 * ((D : ℝ) ^ 3) * ((N : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 2 *
          Real.log (Real.log (N : ℝ)) := by
    have hlog2 := two_lt_log_of_ge_sixteen hN
    have hll1 := one_lt_log_log_of_ge_sixteen hN
    have hD1r : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hq_le : ((findConnectedComponents (V := V) ((2 : ℝ) ^ j)).countQueries
        G.compositeOracle : ℝ) ≤ (N : ℝ) * ((Nat.log 2 N : ℝ) + 2) := by
      exact_mod_cast hcomp
    have hlog_nat : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
      have hln := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 N)) hpow
      rw [Real.log_pow] at hln
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have hN_le_32 : (N : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
    have hD3 : (1 : ℝ) ≤ (D : ℝ) ^ 3 := one_le_pow₀ hD1r
    have hN_log : (N : ℝ) * ((Nat.log 2 N : ℝ) + 2) ≤ 4 * (N : ℝ) * Real.log (N : ℝ) := by
      nlinarith
    have hlog_ge : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
      have : 1 ≤ Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by nlinarith
      nlinarith
    have h1 : 4 * (N : ℝ) * Real.log (N : ℝ) ≤
        4 * (N : ℝ) ^ (3 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
      have ha : 4 * (N : ℝ) ≤ 4 * (N : ℝ) ^ (3 / 2 : ℝ) := by linarith
      exact mul_le_mul ha hlog_ge (by linarith) (by positivity)
    have h2 : 4 * (N : ℝ) ^ (3 / 2 : ℝ) * ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) ≤
        4 * ((D : ℝ) ^ 3) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
          ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
      have hpos : 0 ≤ 4 * (N : ℝ) ^ (3 / 2 : ℝ) *
          ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by positivity
      nlinarith
    linarith
  calc ((findConnectedComponents (V := V) ((2 : ℝ) ^ j)).countQueries G.compositeOracle : ℝ≥0∞) + _
      ≤ ENNReal.ofReal (4 * ((D : ℝ) ^ 3) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) +
        ENNReal.ofReal (lblrInnerConst * ((D : ℝ) ^ 3) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
        refine add_le_add ?_ hinner
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hcomp_real
    _ = ENNReal.ofReal (lblrIterConst * ((D : ℝ) ^ 3) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
        have hlog_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by
          linarith [one_lt_log_log_of_ge_sixteen hN]
        have hC_nn : 0 ≤ lblrInnerConst := by unfold lblrInnerConst; positivity
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        unfold lblrIterConst; ring

/-! ### Theorem `thm:complexity:without` (`main.tex:995-997, 1030-1050`): `NT-R` Complexity -/

/-- Explicit query truncation threshold `Q` for `NT-R` (`main.tex:971, 1045`). -/
public noncomputable def ntrBudget (D : ℕ) (Wmax : ℝ) (N : ℕ) : ℕ :=
  ⌈1056 * ((ntBallBound D Wmax : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
    (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))⌉₊

/-- On any connected graph of size `N ≥ 16`, max degree `≤ D` (`2 ≤ D`), and `1 ≤ Wmax`,
`ntrAttempt` succeeds within `ntrBudget D Wmax N` queries with probability at least `1 / 4`. -/
public theorem ntrAttempt_prob_ge_quarter {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    {D : ℕ} (hD2 : 2 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D)
    {Wmax : ℝ} (hW1 : 1 ≤ Wmax) (hN : 16 ≤ Fintype.card V) :
    (1 / 4 : ℝ≥0∞) ≤
      ((ntrAttempt (V := V) D Wmax 36 (ntrBudget D Wmax (Fintype.card V))).eval
        G.noThresholdOracle).toOuterMeasure {x | x.1.isSome} := by
  classical
  set N : ℕ := Fintype.card V
  set b : ℕ := ntBallBound D Wmax
  set s : ℝ := Real.sqrt ((b : ℝ) * (N : ℝ))
  have hb7 : 7 ≤ b := ntBallBound_ge_seven hD2 hW1
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hs1 : 1 ≤ s := by
    dsimp only [s]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hlog2 : 2 < Real.log (N : ℝ) := two_lt_log_of_ge_sixteen hN
  have hll1 : 1 < Real.log (Real.log (N : ℝ)) := one_lt_log_log_of_ge_sixteen hN
  have hkmz := estimatedCenters_kmz_lemma NoThresholdQuery.dist G.noThresholdOracle G 1
    (fun u v => G.noThresholdOracle_dist u v) Finset.univ Finset.univ_nonempty
    (by simpa [Finset.card_univ] using hN) hs1
  have hQ_def : 1056 * ((b : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
      (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) ≤ (ntrBudget D Wmax N : ℝ) :=
    Nat.le_ceil _
  set GoodEC : Set (Option (EstimatedCentersOutput V) × ℕ) :=
    {x | ∃ out, x.1 = some out ∧
      (out.centers.card : ℝ) ≤ 12 * s * Real.log (N : ℝ) ∧
      (∀ w ∈ (Finset.univ : Finset V),
        ((voronoiCluster G 1 out.centers w ∩ Finset.univ).card : ℝ) ≤ 6 * (N : ℝ) / s) ∧
      (x.2 : ℝ) ≤ 456 * s * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))}
  have hkmz' : (1 / 4 : ℝ≥0∞) ≤
      ((estimatedCenters NoThresholdQuery.dist Finset.univ Finset.univ_nonempty s 36).eval
        G.noThresholdOracle).toOuterMeasure GoodEC := by
    simpa only [Finset.card_univ, N, GoodEC] using hkmz
  have hsub_ge :
      ((estimatedCenters NoThresholdQuery.dist Finset.univ Finset.univ_nonempty s 36).eval
        G.noThresholdOracle).toOuterMeasure GoodEC ≤
      ((ntrs (V := V) D Wmax 36).eval G.noThresholdOracle).toOuterMeasure
        {x | x.1.isSome ∧ x.2 ≤ ntrBudget D Wmax N} := by
    rw [eval_ntrs, toOuterMeasure_bind,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_le_tsum fun x => ?_
    by_cases hx_supp : x ∈ ((estimatedCenters NoThresholdQuery.dist Finset.univ
        Finset.univ_nonempty s 36).eval G.noThresholdOracle).support
    · refine mul_le_mul_right ?_ _
      by_cases hxG : x ∈ GoodEC
      · rw [Set.indicator_of_mem hxG, Pi.one_apply]
        obtain ⟨out, hx1, hcardA, hclust, hqEC⟩ := hxG
        have hx_mem : (some out, x.2) ∈
            ((estimatedCenters NoThresholdQuery.dist Finset.univ Finset.univ_nonempty s 36).eval
              G.noThresholdOracle).support := by rwa [← hx1]
        obtain ⟨-, hdA, hdt⟩ := estimatedCenters_support_tables NoThresholdQuery.dist
          G.noThresholdOracle G 1 (fun u v => G.noThresholdOracle_dist u v) Finset.univ
          Finset.univ_nonempty s 36 hx_mem
        rw [hx1]
        dsimp only
        rw [PMF.toOuterMeasure_pure_apply]
        have hcells : (ntrsCells Wmax out).countQueries G.noThresholdOracle ≤
            out.centers.card * (50 * b * N) := by
          refine countQueries_ntrsCells_le G Wmax out fun a haA => ?_
          have hBa_eq : Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ)) =
              weightedClosedBall G 1 a (2 * Wmax) := by
            ext v
            rw [Finset.mem_filter, mem_weightedClosedBall_iff, hdt a haA v (Finset.mem_univ v)]
            simp
          have hBa_le :
              (Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))).card ≤
                b := by
            rw [hBa_eq]
            exact card_weightedClosedBall_le G hD a Wmax
          set Ba := Finset.univ.filter (fun v => out.distTable a v ≤ (2 * Wmax : WithTop ℝ))
          set tbl :=
            (queryDistFromSet NoThresholdQuery.dist Ba Finset.univ).eval G.noThresholdOracle
          set Da := Ba ∪ Ba.biUnion
            (fun b' => Finset.univ.filter (fun v => tbl b' v < out.distSet v))
          have hDa_sq : Da.card * Da.card ≤ 49 * b * N := by
            have hDa_r : (Da.card : ℝ) ≤ 7 * s := by
              by_cases hbN : (b : ℝ) ≤ (N : ℝ)
              · have hsub_u : Da ⊆ Ba ∪ Ba.biUnion
                    (fun b' => voronoiCluster G 1 out.centers b' ∩ Finset.univ) := by
                  intro v hv
                  rw [Finset.mem_union, Finset.mem_biUnion] at hv ⊢
                  rcases hv with hvB | ⟨b', hb'B, hvF⟩
                  · exact Or.inl hvB
                  · right
                    refine ⟨b', hb'B, ?_⟩
                    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hvF
                    dsimp only [tbl] at hlt
                    rw [eval_queryDistFromSet _ _ _ _ b' hb'B v (Finset.mem_univ v),
                      G.noThresholdOracle_dist, hdA v (Finset.mem_univ v)] at hlt
                    exact Finset.mem_inter.mpr
                      ⟨(mem_voronoiCluster_iff G 1 out.centers b' v).mpr hlt, Finset.mem_univ v⟩
                have hcard_le : Da.card ≤ Ba.card +
                    ∑ b' ∈ Ba, (voronoiCluster G 1 out.centers b' ∩ Finset.univ).card :=
                  (Finset.card_le_card hsub_u).trans
                    ((Finset.card_union_le _ _).trans
                      (Nat.add_le_add_left Finset.card_biUnion_le _))
                have hcast : (Da.card : ℝ) ≤ (Ba.card : ℝ) +
                    ∑ b' ∈ Ba, ((voronoiCluster G 1 out.centers b' ∩ Finset.univ).card : ℝ) := by
                  exact_mod_cast hcard_le
                have hsum_le :
                    ∑ b' ∈ Ba, ((voronoiCluster G 1 out.centers b' ∩ Finset.univ).card : ℝ) ≤
                      (Ba.card : ℝ) * (6 * (N : ℝ) / s) := by
                  calc ∑ b' ∈ Ba, ((voronoiCluster G 1 out.centers b' ∩ Finset.univ).card : ℝ)
                      ≤ ∑ _b' ∈ Ba, (6 * (N : ℝ) / s) :=
                        Finset.sum_le_sum fun b' _ => hclust b' (Finset.mem_univ b')
                    _ = (Ba.card : ℝ) * (6 * (N : ℝ) / s) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                have hBa_r : (Ba.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hBa_le
                have hs_sq : s * s = (b : ℝ) * (N : ℝ) := Real.mul_self_sqrt (by positivity)
                have hs_pos : 0 < s := by linarith
                have hb_le_s : (b : ℝ) ≤ s := by
                  have hsq : (b : ℝ) ^ 2 ≤ (b : ℝ) * (N : ℝ) := by nlinarith
                  calc (b : ℝ) = Real.sqrt ((b : ℝ) ^ 2) := (Real.sqrt_sq hb_pos.le).symm
                    _ ≤ Real.sqrt ((b : ℝ) * (N : ℝ)) := Real.sqrt_le_sqrt hsq
                have hbN_div : (b : ℝ) * (6 * (N : ℝ) / s) = 6 * s := by
                  field_simp; linarith
                have hmul1 : (Ba.card : ℝ) * (6 * (N : ℝ) / s) ≤ (b : ℝ) * (6 * (N : ℝ) / s) :=
                  mul_le_mul_of_nonneg_right hBa_r (by positivity)
                linarith
              · push Not at hbN
                have hcardN : (Da.card : ℝ) ≤ (N : ℝ) := by
                  exact_mod_cast Finset.card_le_univ Da
                have hN_le_s : (N : ℝ) ≤ s := by
                  have hsq : (N : ℝ) ^ 2 ≤ (b : ℝ) * (N : ℝ) := by nlinarith
                  calc (N : ℝ) = Real.sqrt ((N : ℝ) ^ 2) := (Real.sqrt_sq hN_pos.le).symm
                    _ ≤ Real.sqrt ((b : ℝ) * (N : ℝ)) := Real.sqrt_le_sqrt hsq
                linarith
            have hsq_r : ((Da.card * Da.card : ℕ) : ℝ) ≤ ((49 * b * N : ℕ) : ℝ) := by
              have h1 : (Da.card : ℝ) * (Da.card : ℝ) ≤ (7 * s) * (7 * s) :=
                mul_le_mul hDa_r hDa_r (Nat.cast_nonneg _) (by positivity)
              have hs_sq : s * s = (b : ℝ) * (N : ℝ) := Real.mul_self_sqrt (by positivity)
              push_cast
              nlinarith
            exact_mod_cast hsq_r
          have hBaN : Ba.card * N ≤ b * N := Nat.mul_le_mul_right N hBa_le
          calc Ba.card * N + Da.card * Da.card
              ≤ b * N + 49 * b * N := Nat.add_le_add hBaN hDa_sq
            _ = 50 * b * N := by ring
        have htot_real : ((x.2 + (ntrsCells Wmax out).countQueries G.noThresholdOracle : ℕ) : ℝ) ≤
            (ntrBudget D Wmax N : ℝ) := by
          have hs_eq : s = Real.sqrt (b : ℝ) * Real.sqrt (N : ℝ) :=
            Real.sqrt_mul hb_pos.le (N : ℝ)
          have hcells_r : ((ntrsCells Wmax out).countQueries G.noThresholdOracle : ℝ) ≤
              600 * ((b : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
                (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
            have h1 : ((ntrsCells Wmax out).countQueries G.noThresholdOracle : ℝ) ≤
                (out.centers.card : ℝ) * (50 * (b : ℝ) * (N : ℝ)) := by
              exact_mod_cast hcells
            have h2 : (out.centers.card : ℝ) * (50 * (b : ℝ) * (N : ℝ)) ≤
                (12 * s * Real.log (N : ℝ)) * (50 * (b : ℝ) * (N : ℝ)) :=
              mul_le_mul_of_nonneg_right hcardA (by positivity)
            have h3 : (12 * s * Real.log (N : ℝ)) * (50 * (b : ℝ) * (N : ℝ)) =
                600 * ((b : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) * Real.log (N : ℝ) := by
              rw [hs_eq, rpow_three_halves_eq_mul_sqrt hb_pos.le,
                rpow_three_halves_eq_mul_sqrt hN_pos.le]
              ring
            have hlog_ge : Real.log (N : ℝ) ≤
                (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
              have : 1 ≤ Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by nlinarith
              nlinarith
            have h4 : 600 * ((b : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) * Real.log (N : ℝ) ≤
                600 * ((b : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
                  ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :=
              mul_le_mul_of_nonneg_left hlog_ge (by positivity)
            linarith
          have hqEC_r : (x.2 : ℝ) ≤
              456 * ((b : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
                (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
            have hb_sqrt_le : Real.sqrt (b : ℝ) ≤ (b : ℝ) ^ (3 / 2 : ℝ) := by
              rw [rpow_three_halves_eq_mul_sqrt hb_pos.le]
              nlinarith [Real.sqrt_nonneg (b : ℝ)]
            have hsn : s * (N : ℝ) ≤ ((b : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) := by
              rw [hs_eq, rpow_three_halves_eq_mul_sqrt hN_pos.le]
              have : Real.sqrt (b : ℝ) * Real.sqrt (N : ℝ) * (N : ℝ) =
                  Real.sqrt (b : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ)) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hb_sqrt_le (by positivity)
            have hfac : 0 ≤ 456 * ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
              positivity
            have hmul :
                456 * (s * (N : ℝ)) * ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) ≤
                  456 * (((b : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ))) *
                    ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
              nlinarith
            linarith
          push_cast
          linarith
        have htot_nat : x.2 + (ntrsCells Wmax out).countQueries G.noThresholdOracle ≤
            ntrBudget D Wmax N := by exact_mod_cast htot_real
        have hmem : (some ((ntrsCells Wmax out).eval G.noThresholdOracle),
            x.2 + (ntrsCells Wmax out).countQueries G.noThresholdOracle) ∈
            {y : Option (Sym2 V → ℝ) × ℕ | y.1.isSome ∧ y.2 ≤ ntrBudget D Wmax N} :=
          ⟨rfl, htot_nat⟩
        rw [ite_eq_left hmem]
      · rw [Set.indicator_of_notMem hxG]
        exact bot_le
    · rw [PMF.mem_support_iff, not_not] at hx_supp
      simp [hx_supp]
  rw [eval_ntrAttempt]
  exact (hkmz'.trans hsub_ge).trans (prob_truncate_join_isSome_ge G.noThresholdOracle _ _)

/-- **Theorem `thm:complexity:without` (`main.tex:995-997, 1030-1050`)**: For any connected
weighted graph `G` on `N ≥ 16` vertices with max degree `≤ D` (`2 ≤ D`) and edge weights in
`[1, Wmax]` (`1 ≤ Wmax`), the randomized algorithm `NT-R` (which uses ONLY `NoThresholdQuery`,
i.e., distance and edge-weight queries with `W_thr = 1`) reconstructs `G.weight` exactly on every
outcome in its support and has expected query complexity `O(N^{3/2} D^{3 Wmax} log^2 N log log N)`
(explicitly at most `12684 * N^{3/2} * D^{3 Wmax} * (log N)^2 * log (log N)`). -/
public theorem ntr_query_complexity {V : Type} [Fintype V] [LinearOrder V] [Nonempty V]
    (G : WeightedSimpleGraph V) [DecidableRel G.graph.Adj]
    (hconn : G.graph.Connected) {D : ℕ} (hD2 : 2 ≤ D) (hD : ∀ v, G.graph.degree v ≤ D)
    {Wmax : ℝ} (hW1 : 1 ≤ Wmax)
    (hW : ∀ x y : V, G.graph.Adj x y → G.weight s(x, y) ≤ Wmax)
    (hN : 16 ≤ Fintype.card V) :
    ∃ hsucc : ∃ E q, (some E, q) ∈
        ((ntrAttempt (V := V) D Wmax 36 (ntrBudget D Wmax (Fintype.card V))).eval
          G.noThresholdOracle).support,
      (∀ E q, (E, q) ∈ (ntr G D Wmax 36 (ntrBudget D Wmax (Fintype.card V)) hsucc).support →
        E = G.weight) ∧
      pmfExpectedQueries (ntr G D Wmax 36 (ntrBudget D Wmax (Fintype.card V)) hsucc) ≤
        ENNReal.ofReal (12684 * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) *
          ((D : ℝ) ^ (3 * Wmax)) * (Real.log (Fintype.card V : ℝ)) ^ 2 *
          Real.log (Real.log (Fintype.card V : ℝ))) := by
  set N : ℕ := Fintype.card V
  have hp := ntrAttempt_prob_ge_quarter G hD2 hD hW1 hN
  have hsucc : ∃ E q, (some E, q) ∈
      ((ntrAttempt (V := V) D Wmax 36 (ntrBudget D Wmax N)).eval
        G.noThresholdOracle).support := by
    have hpos : 0 < (((ntrAttempt (V := V) D Wmax 36 (ntrBudget D Wmax N)).eval
        G.noThresholdOracle).toOuterMeasure {x | x.1.isSome}).toReal := by
      have hq : (1 / 4 : ℝ) = ((1 / 4 : ℝ≥0∞)).toReal := by
        rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
          ENNReal.toReal_ofReal (by norm_num)]
      have hle := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hp
      linarith
    obtain ⟨⟨o, q⟩, ho, hsupp⟩ := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff _ _).mp hpos
    cases o with
    | none => simp at ho
    | some E => exact ⟨E, q, hsupp⟩
  refine ⟨hsucc, fun E q hmem => ntr_correct G hconn hD2 hW1 hW hsucc hmem, ?_⟩
  have hwald := pmfExpectedQueries_ntr_le G D Wmax 36 (ntrBudget D Wmax N) hsucc
  have hdiv := ENNReal.div_le_div_left hp (ntrBudget D Wmax N : ℝ≥0∞)
  have h4Q : (ntrBudget D Wmax N : ℝ≥0∞) / (1 / 4 : ℝ≥0∞) =
      ENNReal.ofReal (4 * (ntrBudget D Wmax N : ℝ)) := by
    rw [div_eq_mul_inv, show (1 / 4 : ℝ≥0∞)⁻¹ = 4 by norm_num, mul_comm,
      ← ENNReal.ofReal_natCast, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
  have hb_rpow : ((ntBallBound D Wmax : ℝ) ^ (3 / 2 : ℝ)) ≤ 3 * ((D : ℝ) ^ (3 * Wmax)) := by
    have hb_le := ntBallBound_le_two_mul_rpow hD2 (by linarith : 0 ≤ Wmax)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h2_32 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
      rw [rpow_three_halves_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : Real.sqrt 2 ≤ 3 / 2 := by
        calc Real.sqrt 2 ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 3 / 2 := Real.sqrt_sq (by norm_num)
      linarith
    calc ((ntBallBound D Wmax : ℝ) ^ (3 / 2 : ℝ))
        ≤ (2 * (D : ℝ) ^ (2 * Wmax)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hb_le (by norm_num)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * ((D : ℝ) ^ (2 * Wmax)) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * (D : ℝ) ^ (3 * Wmax) := by
          rw [← Real.rpow_mul hD_pos.le]
          congr 2; ring
      _ ≤ 3 * (D : ℝ) ^ (3 * Wmax) := mul_le_mul_of_nonneg_right h2_32 (by positivity)
  have hQ_ub : 4 * (ntrBudget D Wmax N : ℝ) ≤
      12684 * ((N : ℝ) ^ (3 / 2 : ℝ)) * ((D : ℝ) ^ (3 * Wmax)) *
        (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
    have hlog2 := two_lt_log_of_ge_sixteen hN
    have hll1 := one_lt_log_log_of_ge_sixteen hN
    have hb7 := ntBallBound_ge_seven hD2 hW1
    have hb1 : (1 : ℝ) ≤ (ntBallBound D Wmax : ℝ) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ ntBallBound D Wmax)) (by norm_num)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
    have hlog1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
      have : 1 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
      nlinarith
    have hbase : 1 ≤ ((ntBallBound D Wmax : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
        ((Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
      have h1 : 1 ≤ ((ntBallBound D Wmax : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) := by
        nlinarith
      nlinarith
    have hceil : (ntrBudget D Wmax N : ℝ) ≤
        1057 * ((ntBallBound D Wmax : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)) := by
      unfold ntrBudget
      have h1 := (Nat.ceil_lt_add_one (by positivity :
        0 ≤ 1056 * ((ntBallBound D Wmax : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ)))).le
      linarith
    have hmul : 4 * (1057 * ((ntBallBound D Wmax : ℝ) ^ (3 / 2 : ℝ)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
        (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) ≤
        4 * (1057 * (3 * (D : ℝ) ^ (3 * Wmax)) * ((N : ℝ) ^ (3 / 2 : ℝ)) *
          (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) := by
      have hfac : 0 ≤ 4 * 1057 * ((N : ℝ) ^ (3 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 2 *
          Real.log (Real.log (N : ℝ)) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hb_rpow hfac
      linarith
    linarith
  calc pmfExpectedQueries (ntr G D Wmax 36 (ntrBudget D Wmax N) hsucc)
      ≤ (ntrBudget D Wmax N : ℝ≥0∞) / (1 / 4 : ℝ≥0∞) := hwald.trans hdiv
    _ = ENNReal.ofReal (4 * (ntrBudget D Wmax N : ℝ)) := h4Q
    _ ≤ ENNReal.ofReal (12684 * ((N : ℝ) ^ (3 / 2 : ℝ)) * ((D : ℝ) ^ (3 * Wmax)) *
          (Real.log (N : ℝ)) ^ 2 * Real.log (Real.log (N : ℝ))) :=
        ENNReal.ofReal_le_ofReal hQ_ub

end Papers.arxiv_2511_14882
