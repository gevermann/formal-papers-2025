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

public import Papers.arxiv_2511_14882.RandAlgorithms
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling and Chernoff Bounds for `ESTIMATED-CENTERS`

Single-round probabilistic bounds for `SAMPLE(W, s)` and `filterActiveSet` used in the proof of
Kannan–Mathieu–Zhou Lemma 2.3 (`main.tex:1026-1029`) in Michael T. Goodrich, Songyu Liu, and
Ioannis Panageas, *"Exact Learning of Weighted Graphs Using Composite Queries"*
(`arXiv:2511.14882`).

## Main results

* `sampleSubset_expect_card_le`: `E[|SAMPLE(W, s)|] ≤ s`.
* `sampleSubset_expect_closer_le`: rank-order bound `E[|{w ∈ W : d(w, v) < d(A ∪ A', v)}|] ≤ |W|/s`.
* `sampleSubset_expect_heavy_le`: `E[|{w ∈ W : |C_{A ∪ A'}(w) ∩ c| ≥ 4|c|/s}|] ≤ |W| / 4`.
* `filterActiveSet_bad_prob_le`: Chernoff estimation error bound for one round of
  `ESTIMATED-CENTERS` via `CslibFrontier.Probability.Chernoff`.
* `filterActiveSet_eq_pure_empty_of_zero`: deterministic empty output when `dA = 0` on `c`.
-/

public section

open scoped ENNReal unitInterval
open Finset SimpleGraph

namespace Papers.arxiv_2511_14882

/-! ### Elementary `log` and `PMF` Probability Helpers -/

/-- For `n ≥ 16`, `log n > 2`. -/
public theorem two_lt_log_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 2 < Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hle : Real.log 16 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h16
  linarith [Real.log_two_gt_d9]

/-- For `n ≥ 16`, `log (log n) > 1` (since `log 16 = 4 log 2 > e`). -/
public theorem one_lt_log_log_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) :
    1 < Real.log (Real.log (n : ℝ)) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have he : Real.exp 1 < Real.log (n : ℝ) := by
    have hle : Real.log 16 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h16
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) he

/-- For `n ≥ 16`, `ecRoundBudget n ≤ 3 * log n`. -/
public theorem ecRoundBudget_le_three_mul_log {n : ℕ} (hn : 16 ≤ n) :
    (ecRoundBudget n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  linarith [ecRoundBudget_le (by omega : 1 ≤ n), two_lt_log_of_ge_sixteen hn]

/-- For `n ≥ 16` and `0 ≤ s`, `36 * s * log n ≤ ecSampleSize 36 s n`. -/
public theorem le_ecSampleSize_36 {s : ℝ} {n : ℕ} (hs : 0 ≤ s) (hn : 16 ≤ n) :
    36 * s * Real.log (n : ℝ) ≤ (ecSampleSize 36 s n : ℝ) := by
  have h1 := one_lt_log_log_of_ge_sixteen hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith [two_lt_log_of_ge_sixteen hn]
  have hmul : 36 * s * Real.log (n : ℝ) ≤
      36 * s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    nlinarith [mul_nonneg hs hlog0]
  exact hmul.trans (le_ecSampleSize 36 s n)

/-- For `n ≥ 16` and `1 ≤ s`, `ecSampleSize 36 s n ≤ 37 * s * log n * log (log n)`. -/
public theorem ecSampleSize_36_le {s : ℝ} {n : ℕ} (hs : 1 ≤ s) (hn : 16 ≤ n) :
    (ecSampleSize 36 s n : ℝ) ≤ 37 * s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  have hlog2 := two_lt_log_of_ge_sixteen hn
  have hll1 := one_lt_log_log_of_ge_sixteen hn
  have hslog : 1 ≤ s * Real.log (n : ℝ) := by nlinarith
  have hprod : 1 ≤ s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by nlinarith
  have hnn : 0 ≤ 36 * s * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by linarith
  linarith [ecSampleSize_le 36 s n hnn]

/-- Event probability under `PMF.bind`. -/
public theorem toOuterMeasure_bind {α β : Type*} (μ : PMF α) (f : α → PMF β) (s : Set β) :
    (μ.bind f).toOuterMeasure s = ∑' a, μ a * (f a).toOuterMeasure s := by
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
    Cslib.Probability.PMF.tsum_bind_mul]
  simp_rw [← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]

/-- Event probability under `PMF.map`. -/
public theorem toOuterMeasure_map {α β : Type*} (μ : PMF α) (f : α → β) (s : Set β) :
    (μ.map f).toOuterMeasure s = μ.toOuterMeasure (f ⁻¹' s) := by
  rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
    Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
    Cslib.Probability.PMF.tsum_map_mul]
  congr 1

/-- Mapping a point mass gives a point mass. -/
public theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map]

/-- Unconditional `ℝ≥0∞` Markov inequality for arbitrary `PMF`s. -/
public theorem pmf_markov_ennreal {α : Type*} (μ : PMF α) (f : α → ℝ≥0∞) {t : ℝ≥0∞}
    (ht0 : t ≠ 0) (ht_top : t ≠ ⊤) :
    μ.toOuterMeasure {a | t ≤ f a} ≤ (∑' a, μ a * f a) / t := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl ht0) (Or.inl ht_top), mul_comm,
    Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : t ≤ f a
  · simp only [Set.mem_ofPred_eq, ha, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [mul_comm t (μ a)]
    exact mul_le_mul_right ha (μ a)
  · simp [Set.indicator, ha]

/-- Layer distances are always nonnegative in `WithTop ℝ`. -/
public theorem layerDist_nonneg {V : Type} (G : WeightedSimpleGraph V) (thr : ℝ) (u v : V) :
    (0 : WithTop ℝ) ≤ G.layerDist thr u v := by
  by_cases h : (G.layer thr).Reachable u v
  · rw [G.layerDist_of_reachable h]
    exact WithTop.coe_le_coe.mpr
      (SimpleGraph.vertexDist_nonneg (fun _ _ hab => (G.layer_weight_pos hab).le) u v)
  · rw [G.layerDist_of_not_reachable h]
    exact le_top

private theorem tsum_finset_sum_ennreal {α β : Type*} (s : Finset α)
    (f : α → β → ℝ≥0∞) :
    (∑' b, ∑ a ∈ s, f a b) = ∑ a ∈ s, ∑' b, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

/-! ### Expected Sample Size and Rank-Order Voronoi Bound for `SAMPLE(W, s)` -/

/-- Expected cardinality of `SAMPLE(W, s)` is at most `s` whenever `0 ≤ s`. -/
public theorem sampleSubset_expect_card_le {V : Type} (W : Finset V) {s : ℝ}
    (hs : 0 ≤ s) :
    ∑' A', sampleSubset W s A' * (A'.card : ℝ≥0∞) ≤ ENNReal.ofReal s := by
  classical
  by_cases hle : (W.card : ℝ) ≤ s
  · rw [sampleSubset_of_le hle, tsum_eq_single W (fun x hx => by simp [PMF.pure_apply, hx])]
    simp only [PMF.pure_apply_self, one_mul]
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hle
  · push Not at hle
    have hWpos : (0 : ℝ) < (W.card : ℝ) := lt_of_le_of_lt hs hle
    have hp_mem : s / (W.card : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hs hWpos.le, (div_le_one hWpos).mpr hle.le⟩
    set p : I := ⟨s / (W.card : ℝ), hp_mem⟩
    rw [sampleSubset_of_lt hs hle, Cslib.Probability.PMF.tsum_map_mul]
    have hcard_eq : ∀ ω : W → Bool,
        (((W.attach.filter (fun x => ω x)).map ⟨Subtype.val, Subtype.val_injective⟩).card : ℝ≥0∞) =
          ∑ x : W, if ω x then (1 : ℝ≥0∞) else 0 := by
      intro ω
      rw [Finset.card_map, Finset.card_filter, Nat.cast_sum, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases ω x <;> simp
    simp_rw [hcard_eq]
    rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ x : W,
        ∑ ω : W → Bool, Cslib.Probability.PMF.pi (fun _ : W => Cslib.Probability.PMF.coin p) ω *
            (if ω x then (1 : ℝ≥0∞) else 0) =
          ENNReal.ofReal (s / (W.card : ℝ)) := by
      intro x
      have hmarg := congrArg (fun μ : PMF Bool => μ true)
        (Cslib.Probability.PMF.pi_map_eval (fun _ : W => Cslib.Probability.PMF.coin p) x)
      rw [PMF.map_apply, Cslib.Probability.PMF.coin_apply, ite_eq_left rfl] at hmarg
      rw [← hmarg, tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases ω x <;> simp
    rw [Finset.sum_congr rfl (fun x _ => hterm x), Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_div_cancel₀ _ hWpos.ne']

/-- Exact probability under independent `coin p` draws that all coordinates in a subset `S` come up
`false` equals `(1 - p) ^ |S|`. -/
private theorem pi_coin_all_false {α : Type*} [Fintype α] [DecidableEq α] (p : I) (S : Finset α) :
    ∑ ω : α → Bool, Cslib.Probability.PMF.pi (fun _ : α => Cslib.Probability.PMF.coin p) ω *
        (if ∀ x ∈ S, ω x = false then (1 : ℝ≥0∞) else 0) =
      (ENNReal.ofReal (1 - (p : ℝ))) ^ S.card := by
  let g : α → Bool → ℝ≥0∞ := fun x b =>
    if x ∈ S then (if b = false then Cslib.Probability.PMF.coin p b else 0)
    else Cslib.Probability.PMF.coin p b
  have hprod_eq : ∀ ω : α → Bool,
      Cslib.Probability.PMF.pi (fun _ : α => Cslib.Probability.PMF.coin p) ω *
          (if ∀ x ∈ S, ω x = false then (1 : ℝ≥0∞) else 0) =
        ∏ x : α, g x (ω x) := by
    intro ω
    rw [Cslib.Probability.PMF.pi_apply]
    by_cases hall : ∀ x ∈ S, ω x = false
    · rw [ite_eq_left hall, mul_one]
      refine Finset.prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S
      · simp [g, hx, hall x hx]
      · simp [g, hx]
    · rw [ite_eq_right hall, mul_zero]
      push Not at hall
      obtain ⟨x, hxS, hxT⟩ := hall
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [g, hxS, hxT])
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum g]
  have hcol : ∀ x : α, ∑ b : Bool, g x b = if x ∈ S then ENNReal.ofReal (1 - (p : ℝ)) else 1 := by
    intro x
    by_cases hx : x ∈ S
    · simp [g, hx, Cslib.Probability.PMF.coin_apply]
    · simp only [g, hx, ↓reduceIte, Fintype.sum_bool, Cslib.Probability.PMF.coin_apply,
        Bool.false_eq_true]
      rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)]
      norm_num
  simp_rw [hcol, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  simp

/-- Rank-order expectation bound: for a fixed vertex `v`, the expected number of vertices `w ∈ W`
strictly closer to `v` than `A ∪ SAMPLE(W, s)` is at most `|W| / s`. -/
public theorem sampleSubset_expect_closer_le {V : Type} [DecidableEq V]
    (G : WeightedSimpleGraph V) (thr : ℝ) (A W : Finset V) {s : ℝ} (hs : 0 < s) (v : V) :
    ∑' A', sampleSubset W s A' *
        ((W.filter (fun w => G.layerDist thr w v < G.layerDistSet thr (A ∪ A') v)).card : ℝ≥0∞) ≤
      ENNReal.ofReal ((W.card : ℝ) / s) := by
  by_cases hle : (W.card : ℝ) ≤ s
  · rw [sampleSubset_of_le hle, tsum_eq_single W (fun x hx => by simp [PMF.pure_apply, hx])]
    simp only [PMF.pure_apply_self, one_mul]
    have hemp : W.filter (fun w => G.layerDist thr w v < G.layerDistSet thr (A ∪ W) v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw
      exact not_lt.mpr (G.layerDistSet_le thr (Finset.mem_union_right A hw) v)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact bot_le
  · push Not at hle
    have hWpos : (0 : ℝ) < (W.card : ℝ) := lt_trans hs hle
    have hp_pos : 0 < s / (W.card : ℝ) := div_pos hs hWpos
    have hp_mem : s / (W.card : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hp_pos.le, (div_le_one hWpos).mpr hle.le⟩
    set p : I := ⟨s / (W.card : ℝ), hp_mem⟩
    rw [sampleSubset_of_lt hs.le hle, Cslib.Probability.PMF.tsum_map_mul]
    let e0 : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    let distFn : Fin W.card → WithTop ℝ := fun i => G.layerDist thr (e0 i).1 v
    let perm : Equiv.Perm (Fin W.card) := Tuple.sort distFn
    let e : Fin W.card ≃ W := perm.trans e0
    have hmono : Monotone (fun i : Fin W.card => G.layerDist thr (e i).1 v) :=
      Tuple.monotone_sort distFn
    have hcard_le : ∀ ω : W → Bool,
        let A' := (W.attach.filter (fun x => ω x)).map ⟨Subtype.val, Subtype.val_injective⟩
        ((W.filter (fun w => G.layerDist thr w v < G.layerDistSet thr (A ∪ A') v)).card : ℝ≥0∞) ≤
          ∑ k : Fin W.card,
            if ∀ j : Fin W.card, j ≤ k → ω (e j) = false then (1 : ℝ≥0∞) else 0 := by
      intro ω A'
      have hcard_eq :
          ((W.filter (fun w => G.layerDist thr w v < G.layerDistSet thr (A ∪ A') v)).card : ℝ≥0∞) =
            ∑ k : Fin W.card,
              if G.layerDist thr (e k).1 v < G.layerDistSet thr (A ∪ A') v then (1 : ℝ≥0∞) else 0 :=
        by
          rw [Finset.card_filter, Nat.cast_sum]
          simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [← Finset.sum_attach W
              (fun w => if G.layerDist thr w v < G.layerDistSet thr (A ∪ A') v then (1 : ℝ≥0∞)
                else 0), ← Finset.univ_eq_attach]
          exact (Equiv.sum_comp e _).symm
      rw [hcard_eq]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        push Not at h2
        obtain ⟨j, hjk, htrue⟩ := h2
        have hmemA' : (e j).1 ∈ A' := by
          simp only [A', Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
            Function.Embedding.coeFn_mk]
          exact ⟨e j, Bool.eq_true_of_not_eq_false htrue, rfl⟩
        have hle1 : G.layerDist thr (e j).1 v ≤ G.layerDist thr (e k).1 v := hmono hjk
        have hle2 : G.layerDistSet thr (A ∪ A') v ≤ G.layerDist thr (e j).1 v :=
          G.layerDistSet_le thr (Finset.mem_union_right A hmemA') v
        exact not_lt.mpr (hle2.trans hle1) h1
      · exact bot_le
      · exact le_rfl
    calc ∑' ω : W → Bool,
            Cslib.Probability.PMF.pi (fun _ : W => Cslib.Probability.PMF.coin p) ω *
              ((W.filter (fun w => G.layerDist thr w v <
                G.layerDistSet thr (A ∪ (W.attach.filter (fun x => ω x)).map
                  ⟨Subtype.val, Subtype.val_injective⟩) v)).card : ℝ≥0∞)
        ≤ ∑' ω : W → Bool,
            Cslib.Probability.PMF.pi (fun _ : W => Cslib.Probability.PMF.coin p) ω *
              ∑ k : Fin W.card,
                if ∀ j : Fin W.card, j ≤ k → ω (e j) = false then (1 : ℝ≥0∞) else 0 :=
          tsum_le_tsum fun ω => mul_le_mul_right (hcard_le ω) _
      _ = ∑ k : Fin W.card, ∑ ω : W → Bool,
            Cslib.Probability.PMF.pi (fun _ : W => Cslib.Probability.PMF.coin p) ω *
              (if ∀ j : Fin W.card, j ≤ k → ω (e j) = false then (1 : ℝ≥0∞) else 0) := by
          rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h)]
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ k : Fin W.card, (ENNReal.ofReal (1 - (p : ℝ))) ^ (k.val + 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          let Sk : Finset W := (Finset.univ.filter (fun j : Fin W.card => j ≤ k)).map e.toEmbedding
          have hcond : ∀ ω : W → Bool,
              (∀ j : Fin W.card, j ≤ k → ω (e j) = false) ↔ (∀ x ∈ Sk, ω x = false) := by
            intro ω
            constructor
            · intro h x hx
              obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
              exact h j (Finset.mem_filter.mp hj).2
            · intro h j hj
              exact h (e j) (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩,
                rfl⟩)
          have hcardSk : Sk.card = k.val + 1 := by
            rw [Finset.card_map]
            have hfilt : Finset.univ.filter (fun j : Fin W.card => j ≤ k) = Finset.Iic k := by
              ext j; simp
            rw [hfilt, Fin.card_Iic]
          simp_rw [hcond]
          rw [pi_coin_all_false p Sk, hcardSk]
      _ ≤ ENNReal.ofReal ((W.card : ℝ) / s) := by
          have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
          have hq1 : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
          have hsum_real :
              ∑ k : Fin W.card, (1 - (p : ℝ)) ^ (k.val + 1) ≤ (W.card : ℝ) / s := by
            have hle_geom :
                ∑ k : Fin W.card, (1 - (p : ℝ)) ^ (k.val + 1) ≤
                  ∑ k ∈ Finset.range W.card, (1 - (p : ℝ)) ^ k := by
              rw [Fin.sum_univ_eq_sum_range (fun k => (1 - (p : ℝ)) ^ (k + 1))]
              refine Finset.sum_le_sum fun k _ => ?_
              rw [pow_succ]
              exact mul_le_of_le_one_right (pow_nonneg hq0 k) hq1
            have hgeom : (∑ k ∈ Finset.range W.card, (1 - (p : ℝ)) ^ k) * (p : ℝ) =
                1 - (1 - (p : ℝ)) ^ W.card := by
              have hmul := geom_sum_mul (1 - (p : ℝ)) W.card
              have hsub : (1 - (p : ℝ)) - 1 = -(p : ℝ) := by ring
              rw [hsub] at hmul
              linarith
            have hge0 : 0 ≤ (1 - (p : ℝ)) ^ W.card := pow_nonneg hq0 W.card
            have hp_real : (p : ℝ) = s / (W.card : ℝ) := rfl
            have hbound : ∑ k ∈ Finset.range W.card, (1 - (p : ℝ)) ^ k ≤ (W.card : ℝ) / s := by
              rw [le_div_iff₀ hs]
              have : (∑ k ∈ Finset.range W.card, (1 - (p : ℝ)) ^ k) * (s / (W.card : ℝ)) ≤ 1 := by
                rw [← hp_real, hgeom]; linarith
              have := mul_le_mul_of_nonneg_right this hWpos.le
              rwa [mul_assoc, div_mul_cancel₀ _ hWpos.ne', one_mul] at this
            exact hle_geom.trans hbound
          calc ∑ k : Fin W.card, ENNReal.ofReal (1 - (p : ℝ)) ^ (k.val + 1)
              = ∑ k : Fin W.card, ENNReal.ofReal ((1 - (p : ℝ)) ^ (k.val + 1)) := by
                refine Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_pow hq0 _).symm
            _ = ENNReal.ofReal (∑ k : Fin W.card, (1 - (p : ℝ)) ^ (k.val + 1)) :=
                (ENNReal.ofReal_sum_of_nonneg (fun k _ => pow_nonneg hq0 _)).symm
            _ ≤ ENNReal.ofReal ((W.card : ℝ) / s) := ENNReal.ofReal_le_ofReal hsum_real

/-- Expected number of heavy vertices (`|C_{A ∪ A'}(w) ∩ c| ≥ 4 |c| / s`) remaining after adding
`A' ~ SAMPLE(W, s)` is at most `|W| / 4`. -/
public theorem sampleSubset_expect_heavy_le {V : Type} [Fintype V] [DecidableEq V]
    (G : WeightedSimpleGraph V) (thr : ℝ) (c : Finset V) (hc : c.Nonempty) (A W : Finset V)
    {s : ℝ} (hs : 0 < s) :
    ∑' A', sampleSubset W s A' *
        ((W.filter (fun w =>
          4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card : ℝ≥0∞) ≤
      (W.card : ℝ≥0∞) / 4 := by
  classical
  have hcpos : (0 : ℝ) < (c.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hc)
  have h4pos : (0 : ℝ) < 4 * (c.card : ℝ) / s := by positivity
  have h4ne0 : ENNReal.ofReal (4 * (c.card : ℝ) / s) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr h4pos).ne'
  have hdouble : ∀ A' : Finset V,
      ∑ w ∈ W, ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ≥0∞) =
        ∑ v ∈ c, ((W.filter (fun w => G.layerDist thr w v <
          G.layerDistSet thr (A ∪ A') v)).card : ℝ≥0∞) := by
    intro A'
    have hL : ∀ w ∈ W,
        ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ≥0∞) =
          ∑ v ∈ c, if G.layerDist thr w v < G.layerDistSet thr (A ∪ A') v then (1 : ℝ≥0∞) else 0 :=
      by
        intro w _
        have hfilt : voronoiCluster G thr (A ∪ A') w ∩ c =
            c.filter (fun v => G.layerDist thr w v < G.layerDistSet thr (A ∪ A') v) := by
          ext v
          simp [mem_voronoiCluster_iff, and_comm]
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    have hR : ∀ v ∈ c,
        ((W.filter (fun w => G.layerDist thr w v < G.layerDistSet thr (A ∪ A') v)).card : ℝ≥0∞) =
          ∑ w ∈ W, if G.layerDist thr w v < G.layerDistSet thr (A ∪ A') v then (1 : ℝ≥0∞) else 0 :=
      by
        intro v _
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
  have hpt : ∀ A' : Finset V,
      ENNReal.ofReal (4 * (c.card : ℝ) / s) *
          ((W.filter (fun w =>
            4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card :
            ℝ≥0∞) ≤
        ∑ v ∈ c, ((W.filter (fun w => G.layerDist thr w v <
          G.layerDistSet thr (A ∪ A') v)).card : ℝ≥0∞) := by
    intro A'
    rw [← hdouble A']
    calc ENNReal.ofReal (4 * (c.card : ℝ) / s) *
            ((W.filter (fun w =>
              4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card :
              ℝ≥0∞)
        = ∑ _w ∈ W.filter (fun w =>
            4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ)),
            ENNReal.ofReal (4 * (c.card : ℝ) / s) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ W.filter (fun w =>
            4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ)),
            ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [Finset.mem_filter] at hw
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hw.2
      _ ≤ ∑ w ∈ W, ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ≥0∞) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ W)
  have hmul_le :
      ENNReal.ofReal (4 * (c.card : ℝ) / s) *
          (∑' A', sampleSubset W s A' *
            ((W.filter (fun w =>
              4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card :
              ℝ≥0∞)) ≤
        ENNReal.ofReal ((c.card : ℝ) * ((W.card : ℝ) / s)) := by
    rw [← ENNReal.tsum_mul_left]
    calc ∑' A', ENNReal.ofReal (4 * (c.card : ℝ) / s) *
            (sampleSubset W s A' *
              ((W.filter (fun w =>
                4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card :
                ℝ≥0∞))
        = ∑' A', sampleSubset W s A' *
            (ENNReal.ofReal (4 * (c.card : ℝ) / s) *
              ((W.filter (fun w =>
                4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr (A ∪ A') w ∩ c).card : ℝ))).card :
                ℝ≥0∞)) := by
          refine tsum_congr fun A' => by ring
      _ ≤ ∑' A', sampleSubset W s A' *
            ∑ v ∈ c, ((W.filter (fun w => G.layerDist thr w v <
              G.layerDistSet thr (A ∪ A') v)).card : ℝ≥0∞) :=
          tsum_le_tsum fun A' => mul_le_mul_right (hpt A') _
      _ = ∑ v ∈ c, ∑' A', sampleSubset W s A' *
            ((W.filter (fun w => G.layerDist thr w v <
              G.layerDistSet thr (A ∪ A') v)).card : ℝ≥0∞) := by
          simp_rw [Finset.mul_sum]
          exact tsum_finset_sum_ennreal c _
      _ ≤ ∑ _v ∈ c, ENNReal.ofReal ((W.card : ℝ) / s) :=
          Finset.sum_le_sum fun v _ => sampleSubset_expect_closer_le G thr A W hs v
      _ = ENNReal.ofReal ((c.card : ℝ) * ((W.card : ℝ) / s)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hcancel : ENNReal.ofReal (4 * (c.card : ℝ) / s) * ((W.card : ℝ≥0∞) / 4) =
      ENNReal.ofReal ((c.card : ℝ) * ((W.card : ℝ) / s)) := by
    rw [← ENNReal.ofReal_natCast W.card, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_mul h4pos.le]
    congr 1
    field_simp
  exact (ENNReal.mul_le_mul_iff_right h4ne0 ENNReal.ofReal_ne_top).mp (hcancel.symm ▸ hmul_le)

/-- Probability that `SAMPLE(c, s)` returns all of `c` is at least `(min 1 (s / |c|)) ^ |c|`. -/
public theorem sampleSubset_self_ge {V : Type} (c : Finset V) {s : ℝ}
    (hs : 0 ≤ s) :
    ENNReal.ofReal ((min 1 (s / (c.card : ℝ))) ^ c.card) ≤ sampleSubset c s c := by
  classical
  by_cases hle : (c.card : ℝ) ≤ s
  · rw [sampleSubset_of_le hle, PMF.pure_apply_self]
    have hmin : min 1 (s / (c.card : ℝ)) ≤ 1 := min_le_left _ _
    have hnn : 0 ≤ min 1 (s / (c.card : ℝ)) :=
      le_min zero_le_one (div_nonneg hs (Nat.cast_nonneg _))
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hnn hmin)
  · push Not at hle
    have hcpos : (0 : ℝ) < (c.card : ℝ) := lt_of_le_of_lt hs hle
    have hp_le1 : s / (c.card : ℝ) ≤ 1 := (div_le_one hcpos).mpr hle.le
    have hp_nn : 0 ≤ s / (c.card : ℝ) := div_nonneg hs hcpos.le
    have hmin : min 1 (s / (c.card : ℝ)) = s / (c.card : ℝ) := min_eq_right hp_le1
    rw [hmin, sampleSubset_of_lt hs hle, PMF.map_apply]
    let ωall : c → Bool := fun _ => true
    have hmap :
        (c.attach.filter (fun x => ωall x)).map ⟨Subtype.val, Subtype.val_injective⟩ = c := by
      ext x; simp [ωall]
    have hterm := le_tsum (f := fun ω : c → Bool =>
      if c = (c.attach.filter (fun x => ω x)).map ⟨Subtype.val, Subtype.val_injective⟩ then
        Cslib.Probability.PMF.pi (fun _ : c =>
          Cslib.Probability.PMF.coin ⟨s / (c.card : ℝ), ⟨hp_nn, hp_le1⟩⟩) ω
      else 0) ωall
    rw [ite_eq_left hmap.symm, Cslib.Probability.PMF.pi_apply] at hterm
    have hprod : ∏ x : c, Cslib.Probability.PMF.coin
        ⟨s / (c.card : ℝ), ⟨hp_nn, hp_le1⟩⟩ (ωall x) =
        ENNReal.ofReal (s / (c.card : ℝ)) ^ c.card := by
      simp [ωall, Cslib.Probability.PMF.coin_apply]
    rw [hprod] at hterm
    rw [ENNReal.ofReal_pow hp_nn]
    exact hterm.trans_eq (tsum_congr fun a => by split_ifs <;> rfl)

/-! ### Chernoff Estimation Bound for `filterActiveSet` -/

/-- Single-vertex estimation failure bound via `CslibFrontier.Probability.Chernoff`. -/
private theorem sampleMultiSubset_est_fail_le {V : Type} [Fintype V] [DecidableEq V]
    (G : WeightedSimpleGraph V) (thr : ℝ) (c : Finset V) (hc : c.Nonempty)
    (A : Finset V) (w : V) {s : ℝ} (hs : 0 < s) {T : ℕ} (hT : 0 < T) :
    (sampleMultiSubset c hc T).toOuterMeasure
        {X : Fin T → V |
          let cnt : ℕ :=
            (Finset.univ.filter (fun i : Fin T =>
              G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card
          let keep : Prop := 5 * (c.card : ℝ) / s ≤ (cnt : ℝ) * (c.card : ℝ) / (T : ℝ)
          (6 * (c.card : ℝ) / s < ((voronoiCluster G thr A w ∩ c).card : ℝ) ∧ ¬ keep) ∨
          (((voronoiCluster G thr A w ∩ c).card : ℝ) < 4 * (c.card : ℝ) / s ∧ keep)} ≤
      ENNReal.ofReal (Real.exp (-((T : ℝ) / (12 * s)))) := by
  classical
  set badX : Set (Fin T → V) :=
    {X : Fin T → V |
      let cnt : ℕ :=
        (Finset.univ.filter (fun i : Fin T =>
          G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card
      let keep : Prop := 5 * (c.card : ℝ) / s ≤ (cnt : ℝ) * (c.card : ℝ) / (T : ℝ)
      (6 * (c.card : ℝ) / s < ((voronoiCluster G thr A w ∩ c).card : ℝ) ∧ ¬ keep) ∨
      (((voronoiCluster G thr A w ∩ c).card : ℝ) < 4 * (c.card : ℝ) / s ∧ keep)}
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcpos : (0 : ℝ) < (c.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hc)
  let score : Fin T → V → ℝ := fun _ v =>
    if G.layerDist thr v w < G.layerDistSet thr A v then 1 else 0
  have hscore : ∀ i v, v ∈ (Cslib.Probability.PMF.uniformOfFinset c hc).support →
      score i v ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ v _
    dsimp only [score]
    split_ifs <;> simp
  have hsum_eq : ∀ X : Fin T → V,
      ∑ i : Fin T, score i (X i) =
        ((Finset.univ.filter (fun i : Fin T =>
          G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card : ℝ) := by
    intro X
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [score]
    split_ifs <;> simp
  have hmean :
      ∑ i : Fin T, ∑ v : V,
        (Cslib.Probability.PMF.uniformOfFinset c hc v).toReal * score i v =
        (T : ℝ) * (((voronoiCluster G thr A w ∩ c).card : ℝ) / (c.card : ℝ)) := by
    have hinner : ∀ i : Fin T,
        ∑ v : V, (Cslib.Probability.PMF.uniformOfFinset c hc v).toReal * score i v =
          ((voronoiCluster G thr A w ∩ c).card : ℝ) / (c.card : ℝ) := by
      intro i
      have hfilt : voronoiCluster G thr A w ∩ c =
          c.filter (fun v => G.layerDist thr v w < G.layerDistSet thr A v) := by
        ext v
        simp [mem_voronoiCluster_iff, G.layerDist_comm thr w v, and_comm]
      rw [hfilt, Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      calc ∑ v : V, (Cslib.Probability.PMF.uniformOfFinset c hc v).toReal * score i v
          = ∑ v ∈ c, (Cslib.Probability.PMF.uniformOfFinset c hc v).toReal * score i v := by
            symm
            refine Finset.sum_subset (Finset.subset_univ c) fun v _ hv => ?_
            rw [Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_right hv]
            simp
        _ = ∑ v ∈ c,
              ((if G.layerDist thr v w < G.layerDistSet thr A v then (1 : ℕ) else 0 : ℕ) : ℝ) /
                (c.card : ℝ) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_left hv,
              ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]
            dsimp only [score]
            split_ifs <;> simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sampleMultiSubset_eq]
  by_cases hhi : 6 * (c.card : ℝ) / s < ((voronoiCluster G thr A w ∩ c).card : ℝ)
  · have hμ : 6 * (T : ℝ) / s ≤
        ∑ i : Fin T, ∑ v : V,
          (Cslib.Probability.PMF.uniformOfFinset c hc v).toReal * score i v := by
      rw [hmean]
      have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hhi.le hcpos.le) hTpos.le
      have h2 : (T : ℝ) * (6 * (c.card : ℝ) / s / (c.card : ℝ)) = 6 * (T : ℝ) / s := by
        field_simp
      linarith
    have hsub : badX ⊆ {X : Fin T → V | ∑ i : Fin T, score i (X i) ≤
        (1 - (1 / 6 : ℝ)) * (6 * (T : ℝ) / s)} := by
      intro X hX
      rcases hX with ⟨_, hnot⟩ | ⟨hlo, _⟩
      · simp only [Set.mem_ofPred_eq, hsum_eq]
        push Not at hnot
        have hlt : ((Finset.univ.filter (fun i : Fin T =>
            G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card : ℝ) <
            5 * (T : ℝ) / s := by
          have hmul := mul_lt_mul_of_pos_right hnot (div_pos hTpos hcpos)
          have hL : ((Finset.univ.filter (fun i : Fin T =>
              G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card : ℝ) *
              (c.card : ℝ) / (T : ℝ) * ((T : ℝ) / (c.card : ℝ)) =
              ((Finset.univ.filter (fun i : Fin T =>
                G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card : ℝ) := by
            field_simp
          have hR : 5 * (c.card : ℝ) / s * ((T : ℝ) / (c.card : ℝ)) = 5 * (T : ℝ) / s := by
            field_simp
          linarith
        have hEq : (1 - (1 / 6 : ℝ)) * (6 * (T : ℝ) / s) = 5 * (T : ℝ) / s := by ring
        linarith
      · exfalso
        have hlt46 : 4 * (c.card : ℝ) / s < 6 * (c.card : ℝ) / s := by
          rw [div_lt_div_iff_of_pos_right hs]
          linarith
        linarith
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun _ : Fin T => Cslib.Probability.PMF.uniformOfFinset c hc) score hscore hμ
      (by norm_num : (0 : ℝ) ≤ 1 / 6)
    have hexp_eq : -((1 / 6 : ℝ) ^ 2 * (6 * (T : ℝ) / s) / 2) = -((T : ℝ) / (12 * s)) := by
      field_simp; ring
    rw [hexp_eq] at hch
    have hmono : ((Cslib.Probability.PMF.pi _).toOuterMeasure badX).toReal ≤
        Real.exp (-((T : ℝ) / (12 * s))) :=
      (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono hsub)).trans hch
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ badX)]
    exact ENNReal.ofReal_le_ofReal hmono
  · by_cases hlo : ((voronoiCluster G thr A w ∩ c).card : ℝ) < 4 * (c.card : ℝ) / s
    · have hμ : ∑ i : Fin T, ∑ v : V,
            (Cslib.Probability.PMF.uniformOfFinset c hc v).toReal * score i v ≤
          4 * (T : ℝ) / s := by
        rw [hmean]
        have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlo.le hcpos.le) hTpos.le
        have h2 : (T : ℝ) * (4 * (c.card : ℝ) / s / (c.card : ℝ)) = 4 * (T : ℝ) / s := by
          field_simp
        linarith
      have hsub : badX ⊆ {X : Fin T → V |
          (1 + (1 / 4 : ℝ)) * (4 * (T : ℝ) / s) ≤ ∑ i : Fin T, score i (X i)} := by
        intro X hX
        rcases hX with ⟨hhi', _⟩ | ⟨_, hkeep⟩
        · exact absurd hhi' hhi
        · simp only [Set.mem_ofPred_eq, hsum_eq]
          have hge : 5 * (T : ℝ) / s ≤
              ((Finset.univ.filter (fun i : Fin T =>
                G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right hkeep (div_pos hTpos hcpos).le
            have hL : 5 * (c.card : ℝ) / s * ((T : ℝ) / (c.card : ℝ)) = 5 * (T : ℝ) / s := by
              field_simp
            have hR : ((Finset.univ.filter (fun i : Fin T =>
                G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card : ℝ) *
                (c.card : ℝ) / (T : ℝ) * ((T : ℝ) / (c.card : ℝ)) =
                ((Finset.univ.filter (fun i : Fin T =>
                  G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card : ℝ) := by
              field_simp
            linarith
          have hEq : (1 + (1 / 4 : ℝ)) * (4 * (T : ℝ) / s) = 5 * (T : ℝ) / s := by ring
          linarith
      have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
        (fun _ : Fin T => Cslib.Probability.PMF.uniformOfFinset c hc) score hscore hμ
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have hexp_eq : -((1 / 4 : ℝ) ^ 2 * (4 * (T : ℝ) / s) / 3) = -((T : ℝ) / (12 * s)) := by
        field_simp; ring
      rw [hexp_eq] at hch
      have hmono : ((Cslib.Probability.PMF.pi _).toOuterMeasure badX).toReal ≤
          Real.exp (-((T : ℝ) / (12 * s))) :=
        (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono hsub)).trans hch
      rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ badX)]
      exact ENNReal.ofReal_le_ofReal hmono
    · have hemp : badX = ∅ := by
        ext X
        simp only [badX, Set.mem_empty_iff_false, iff_false]
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hhi h1
        · exact hlo h2
      rw [hemp, MeasureTheory.measure_empty]
      exact bot_le

/-- Good estimation predicate for one round of `filterActiveSet` on `W` relative to center set `A`:
no vertex with `|C_A(w) ∩ c| > 6|c|/s` is dropped, and no vertex with `|C_A(w) ∩ c| < 4|c|/s` is
retained. -/
public def GoodEst {V : Type} [Fintype V] [DecidableEq V]
    (G : WeightedSimpleGraph V) (thr : ℝ) (c : Finset V) (s : ℝ)
    (A W Wnext : Finset V) : Prop :=
  (∀ w ∈ W, w ∉ Wnext → ((voronoiCluster G thr A w ∩ c).card : ℝ) ≤ 6 * (c.card : ℝ) / s) ∧
  (∀ w ∈ Wnext, 4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr A w ∩ c).card : ℝ))

/-- Projection of `GoodEst`: any dropped vertex has cluster size at most `6 |c| / s`. -/
public theorem GoodEst.dropped_le {V : Type} [Fintype V] [DecidableEq V]
    {G : WeightedSimpleGraph V} {thr : ℝ} {c : Finset V} {s : ℝ} {A W Wnext : Finset V}
    (h : GoodEst G thr c s A W Wnext) {w : V} (hw : w ∈ W) (hnot : w ∉ Wnext) :
    ((voronoiCluster G thr A w ∩ c).card : ℝ) ≤ 6 * (c.card : ℝ) / s :=
  h.1 w hw hnot

/-- Projection of `GoodEst`: any retained vertex has cluster size at least `4 |c| / s`. -/
public theorem GoodEst.kept_ge {V : Type} [Fintype V] [DecidableEq V]
    {G : WeightedSimpleGraph V} {thr : ℝ} {c : Finset V} {s : ℝ} {A W Wnext : Finset V}
    (h : GoodEst G thr c s A W Wnext) {w : V} (hw : w ∈ Wnext) :
    4 * (c.card : ℝ) / s ≤ ((voronoiCluster G thr A w ∩ c).card : ℝ) :=
  h.2 w hw

/-- Union bound over `ws` for one execution of `filterActiveSet`: probability that `GoodEst` fails
is at most `ws.length * exp(-T / (12 s))`. -/
public theorem filterActiveSet_bad_prob_le {V : Type} {Q : Type → Type} [Fintype V] [DecidableEq V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (c : Finset V) (hc : c.Nonempty) (A : Finset V) (dA : V → WithTop ℝ)
    (hdA : ∀ v ∈ c, dA v = G.layerDistSet thr A v)
    {s : ℝ} (hs : 0 < s) {T : ℕ} (hT : 0 < T) (ws : List V) :
    ((filterActiveSet askD c hc s T dA ws).eval oracle).toOuterMeasure
        {x | ¬ GoodEst G thr c s A ws.toFinset x.1} ≤
      (ws.length : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((T : ℝ) / (12 * s)))) := by
  classical
  induction ws with
  | nil =>
    rw [filterActiveSet_nil, RandFreeM.eval_pure, PMF.toOuterMeasure_pure_apply]
    have hgood : GoodEst G thr c s A ([] : List V).toFinset ∅ :=
      ⟨fun _ hw => by simp at hw, fun _ hw => by simp at hw⟩
    have hnot : ((∅ : Finset V), (0 : ℕ)) ∉
        {x : Finset V × ℕ | ¬ GoodEst G thr c s A ([] : List V).toFinset x.1} := by
      simpa using hgood
    rw [ite_eq_right hnot]
    exact bot_le
  | cons w rest ih =>
    rw [filterActiveSet_cons, RandFreeM.eval_sample, toOuterMeasure_bind]
    let badX : Set (Fin T → V) :=
      {X : Fin T → V |
        let cnt : ℕ :=
          (Finset.univ.filter (fun i : Fin T =>
            G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card
        let keep : Prop := 5 * (c.card : ℝ) / s ≤ (cnt : ℝ) * (c.card : ℝ) / (T : ℝ)
        (6 * (c.card : ℝ) / s < ((voronoiCluster G thr A w ∩ c).card : ℝ) ∧ ¬ keep) ∨
        (((voronoiCluster G thr A w ∩ c).card : ℝ) < 4 * (c.card : ℝ) / s ∧ keep)}
    have hstep : ∀ X ∈ (sampleMultiSubset c hc T).support,
        (((RandFreeM.ofFreeM (countCloserSamples askD dA w X)).bind fun cnt =>
          (filterActiveSet askD c hc s T dA rest).bind fun restW =>
            .pure (if 5 * (c.card : ℝ) / s ≤ (cnt : ℝ) * (c.card : ℝ) / (T : ℝ)
              then insert w restW else restW)).eval oracle).toOuterMeasure
            {x | ¬ GoodEst G thr c s A (w :: rest).toFinset x.1} ≤
          badX.indicator 1 X +
            ((filterActiveSet askD c hc s T dA rest).eval oracle).toOuterMeasure
              {x | ¬ GoodEst G thr c s A rest.toFinset x.1} := by
      intro X hX
      have hXmem : ∀ i : Fin T, X i ∈ c := by
        intro i
        rw [sampleMultiSubset_eq, Cslib.Probability.PMF.mem_support_pi_iff] at hX
        exact (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hc _).mp (hX i)
      have hcnt_eq : (countCloserSamples askD dA w X).eval oracle =
          (Finset.univ.filter (fun i : Fin T =>
            G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card := by
        rw [eval_countCloserSamples]
        congr 1
        ext i
        simp [horacle, hdA (X i) (hXmem i)]
      by_cases hbad : X ∈ badX
      · simp only [Set.indicator_of_mem hbad, Pi.one_apply]
        exact (Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans le_self_add
      · simp only [Set.indicator_of_notMem hbad, zero_add]
        rw [RandFreeM.eval_bind, RandFreeM.eval_ofFreeM, PMF.pure_bind, toOuterMeasure_map,
          RandFreeM.eval_bind, toOuterMeasure_bind]
        simp_rw [RandFreeM.eval_pure, toOuterMeasure_map, PMF.toOuterMeasure_pure_apply]
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
        by_cases hx : GoodEst G thr c s A rest.toFinset x.1
        · have hgood_cons : GoodEst G thr c s A (w :: rest).toFinset
              (if 5 * (c.card : ℝ) / s ≤
                (((countCloserSamples askD dA w X).eval oracle : ℕ) : ℝ) * (c.card : ℝ) / (T : ℝ)
                then insert w x.1 else x.1) := by
            rw [hcnt_eq]
            have hnot1 : ¬ (6 * (c.card : ℝ) / s < ((voronoiCluster G thr A w ∩ c).card : ℝ) ∧
                ¬ (5 * (c.card : ℝ) / s ≤
                  (((Finset.univ.filter (fun i : Fin T =>
                    G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card : ℕ) : ℝ) *
                    (c.card : ℝ) / (T : ℝ))) := fun h => hbad (Or.inl h)
            have hnot2 : ¬ (((voronoiCluster G thr A w ∩ c).card : ℝ) < 4 * (c.card : ℝ) / s ∧
                5 * (c.card : ℝ) / s ≤
                  (((Finset.univ.filter (fun i : Fin T =>
                    G.layerDist thr (X i) w < G.layerDistSet thr A (X i))).card : ℕ) : ℝ) *
                    (c.card : ℝ) / (T : ℝ)) := fun h => hbad (Or.inr h)
            split_ifs with hkeep
            · refine ⟨fun u hu hunot => ?_, fun u hu => ?_⟩
              · rw [List.toFinset_cons, Finset.mem_insert] at hu
                rcases hu with rfl | hurest
                · exact absurd (Finset.mem_insert_self u x.1) hunot
                · exact hx.1 u hurest (fun h => hunot (Finset.mem_insert_of_mem h))
              · rcases Finset.mem_insert.mp hu with rfl | hux
                · by_contra hlt
                  push Not at hlt
                  exact hnot2 ⟨hlt, hkeep⟩
                · exact hx.2 u hux
            · refine ⟨fun u hu hunot => ?_, fun u hu => ?_⟩
              · rw [List.toFinset_cons, Finset.mem_insert] at hu
                rcases hu with rfl | hurest
                · by_contra hgt
                  push Not at hgt
                  exact hnot1 ⟨hgt, hkeep⟩
                · exact hx.1 u hurest hunot
              · exact hx.2 u hu
          have hnot_mem : (if 5 * (c.card : ℝ) / s ≤
              (((countCloserSamples askD dA w X).eval oracle : ℕ) : ℝ) * (c.card : ℝ) / (T : ℝ)
              then insert w x.1 else x.1, 0) ∉
              (fun y : Finset V × ℕ => (y.1, x.2 + y.2)) ⁻¹'
                ((fun y : Finset V × ℕ =>
                  (y.1, (countCloserSamples askD dA w X).countQueries oracle + y.2)) ⁻¹'
                    {y : Finset V × ℕ | ¬ GoodEst G thr c s A (w :: rest).toFinset y.1}) := by
            simpa using hgood_cons
          rw [ite_eq_right hnot_mem]
          exact bot_le
        · have hxmem : x ∈ {y : Finset V × ℕ | ¬ GoodEst G thr c s A rest.toFinset y.1} := hx
          rw [Set.indicator_of_mem hxmem, Pi.one_apply]
          split_ifs <;> simp
    calc ∑' X, sampleMultiSubset c hc T X * _
        ≤ ∑' X, sampleMultiSubset c hc T X *
            (badX.indicator 1 X +
              ((filterActiveSet askD c hc s T dA rest).eval oracle).toOuterMeasure
                {x | ¬ GoodEst G thr c s A rest.toFinset x.1}) := by
          refine tsum_le_tsum fun X => ?_
          by_cases hX : X ∈ (sampleMultiSubset c hc T).support
          · exact mul_le_mul_right (hstep X hX) _
          · rw [PMF.mem_support_iff, not_not] at hX
            simp [hX]
      _ = (sampleMultiSubset c hc T).toOuterMeasure badX +
            ((filterActiveSet askD c hc s T dA rest).eval oracle).toOuterMeasure
              {x | ¬ GoodEst G thr c s A rest.toFinset x.1} := by
          simp_rw [mul_add]
          rw [tsum_add, ← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
            ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-((T : ℝ) / (12 * s)))) +
            (rest.length : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((T : ℝ) / (12 * s)))) :=
          add_le_add (sampleMultiSubset_est_fail_le G thr c hc A w hs hT) ih
      _ = ((w :: rest).length : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((T : ℝ) / (12 * s)))) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

/-- When `dA v = 0` for all `v ∈ c` and `0 < s`, `filterActiveSet` deterministically drops
every element in `ws`, returning `(∅, ws.length * T)`. -/
public theorem filterActiveSet_eq_pure_empty_of_zero {V : Type} {Q : Type → Type}
    [Fintype V] [DecidableEq V]
    (askD : V → V → Q (WithTop ℝ)) (oracle : {ι : Type} → Q ι → ι)
    (G : WeightedSimpleGraph V) (thr : ℝ)
    (horacle : ∀ u v, oracle (askD u v) = G.layerDist thr u v)
    (c : Finset V) (hc : c.Nonempty) {s : ℝ} (hs : 0 < s) (T : ℕ)
    (dA : V → WithTop ℝ) (hdA : ∀ v ∈ c, dA v = 0) (ws : List V) :
    (filterActiveSet askD c hc s T dA ws).eval oracle = PMF.pure (∅, ws.length * T) := by
  classical
  induction ws with
  | nil =>
    rw [filterActiveSet_nil, RandFreeM.eval_pure]
    simp
  | cons w rest ih =>
    rw [filterActiveSet_cons, RandFreeM.eval_sample]
    have hstep : ∀ X ∈ (sampleMultiSubset c hc T).support,
        ((RandFreeM.ofFreeM (countCloserSamples askD dA w X)).bind fun cnt =>
          (filterActiveSet askD c hc s T dA rest).bind fun restW =>
            .pure (if 5 * (c.card : ℝ) / s ≤ (cnt : ℝ) * (c.card : ℝ) / (T : ℝ)
              then insert w restW else restW)).eval oracle =
          PMF.pure (∅, (w :: rest).length * T) := by
      intro X hX
      have hXmem : ∀ i : Fin T, X i ∈ c := by
        intro i
        rw [sampleMultiSubset_eq, Cslib.Probability.PMF.mem_support_pi_iff] at hX
        exact (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff hc _).mp (hX i)
      have hcnt0 : (countCloserSamples askD dA w X).eval oracle = 0 := by
        rw [eval_countCloserSamples, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        rw [horacle, hdA (X i) (hXmem i)]
        exact not_lt.mpr (layerDist_nonneg G thr (X i) w)
      have hnotkeep : ¬ (5 * (c.card : ℝ) / s ≤
          (((countCloserSamples askD dA w X).eval oracle : ℕ) : ℝ) * (c.card : ℝ) / (T : ℝ)) := by
        rw [hcnt0, Nat.cast_zero, zero_mul, zero_div]
        have hcpos : (0 : ℝ) < (c.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hc)
        exact not_le.mpr (by positivity)
      rw [RandFreeM.eval_bind, RandFreeM.eval_ofFreeM, PMF.pure_bind, RandFreeM.eval_bind, ih,
        PMF.pure_bind, RandFreeM.eval_pure]
      simp only [ite_eq_right hnotkeep, pmf_map_pure, countQueries_countCloserSamples, add_zero,
        List.length_cons]
      congr 2
      ring
    ext y
    rw [PMF.bind_apply]
    have hcongr : ∀ X, sampleMultiSubset c hc T X *
        ((RandFreeM.ofFreeM (countCloserSamples askD dA w X)).bind fun cnt =>
          (filterActiveSet askD c hc s T dA rest).bind fun restW =>
            .pure (if 5 * (c.card : ℝ) / s ≤ (cnt : ℝ) * (c.card : ℝ) / (T : ℝ)
              then insert w restW else restW)).eval oracle y =
        sampleMultiSubset c hc T X * PMF.pure (∅, (w :: rest).length * T) y := by
      intro X
      by_cases hX : X ∈ (sampleMultiSubset c hc T).support
      · rw [hstep X hX]
      · rw [PMF.mem_support_iff, not_not] at hX
        simp [hX]
    simp_rw [hcongr]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Papers.arxiv_2511_14882
