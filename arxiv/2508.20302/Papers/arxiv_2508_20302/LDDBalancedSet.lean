module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, Yonggang Jiang,
   Thatchaphol Saranurak, "Reducing Shortcut and Hopset Constructions to Shallow Graphs",
   arXiv:2508.20302v1, https://arxiv.org/abs/2508.20302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
public import «Papers».arxiv_2508_20302.Distances

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated Geometric Distribution and Balanced-Set Carving (Algorithm 2)

Formalizes the truncated geometric distribution and Algorithm 2 (`FindBalancedSet`,
`alg:smallsizedecomposition`, `main.tex:625-636`) of Haeupler–Jiang–Saranurak,
*Reducing Shortcut and Hopset Constructions to Shallow Graphs* (`arXiv:2508.20302`), proving
both its deterministic balanced-or-covering property and its memoryless boundary-cut
probability bound under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2508.20302».WeightedDigraph.truncGeomPMF`: truncated geometric `PMF` on
  `Fin (R + 1)` with parameter `p ∈ [0, 1]`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.findBalancedSetOut`: deterministic evaluation of
  Algorithm 2 (`* = out`) for a radius tuple `d : Fin ℓ → Fin (R + 1)`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.findBalancedSetOutPMF`: randomized Algorithm 2
  (`* = out`) using `Cslib.Probability.PMF.iid`.

## Main results

- `Papers.«arxiv-2508.20302».WeightedDigraph.truncGeomPMF_cut_window_le`: memoryless
  cut-window bound `Pr[t ≤ r < t + w] ≤ w * p * Pr[t ≤ r] + (1 - p)^R`.
- `Papers.«arxiv-2508.20302».WeightedDigraph.findBalancedSetOut_det`: every outcome is either
  balanced (`0.1 |W| < |A| ≤ 0.8 |W|`) or small and covering (`|A| ≤ 0.1 |W| ∧ V' ⊆ A`).
- `Papers.«arxiv-2508.20302».WeightedDigraph.findBalancedSetOutPMF_cut_prob_le`: for every
  edge `e = (x, y)` of `G[W]`, `Pr[x ∈ A ∧ y ∉ A] ≤ ℓ(e) * p + |V'| * (1 - p)^R`.
-/

public section

namespace Papers.arxiv_2508_20302

open scoped ENNReal BigOperators
open Cslib.Probability.PMF

namespace WeightedDigraph

variable {V : Type*}

/-! ### Truncated Geometric Distribution -/

/-- Real-valued probability mass of the truncated geometric distribution on `{0, ..., R}` with
parameter `p ∈ [0, 1]`: `Pr[r] = (1 - p)^r * p` for `r < R`, and `Pr[R] = (1 - p)^R`. -/
@[expose]
def truncGeomMass (p : ℝ) (R : ℕ) (r : Fin (R + 1)) : ℝ :=
  if r.1 < R then (1 - p) ^ r.1 * p else (1 - p) ^ R

/-- Nonnegativity of `truncGeomMass`. -/
theorem truncGeomMass_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) (r : Fin (R + 1)) :
    0 ≤ truncGeomMass p R r := by
  unfold truncGeomMass
  split_ifs
  · exact mul_nonneg (pow_nonneg (by linarith) _) hp0
  · exact pow_nonneg (by linarith) _

/-- Tail sum identity: for every `t ≤ R`,
`∑_{r : Fin (R + 1), t ≤ r} truncGeomMass p R r = (1 - p) ^ t`. -/
theorem sum_truncGeomMass_ge (p : ℝ) :
    ∀ (R t : ℕ), t ≤ R →
      (∑ r : Fin (R + 1), if t ≤ r.1 then truncGeomMass p R r else 0) = (1 - p) ^ t := by
  intro R
  induction R with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    simp [truncGeomMass]
  | succ R' ih =>
    intro t ht
    rw [Fin.sum_univ_castSucc]
    have hlast : (if t ≤ (Fin.last (R' + 1)).1 then truncGeomMass p (R' + 1) (Fin.last (R' + 1))
        else 0) = (1 - p) ^ (R' + 1) := by
      simp [truncGeomMass, ht]
    rw [hlast]
    by_cases htR : t = R' + 1
    · subst htR
      have hzero : (∑ i : Fin (R' + 1),
          if R' + 1 ≤ (Fin.castSucc i).1 then truncGeomMass p (R' + 1) (Fin.castSucc i) else 0) =
          0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi : ¬R' + 1 ≤ (Fin.castSucc i).1 := by simp only [Fin.val_castSucc]; omega
        simp only [hi, ↓reduceIte]
      rw [hzero, zero_add]
    · have ht_le : t ≤ R' := by omega
      have hsplit : (∑ i : Fin (R' + 1),
          if t ≤ (Fin.castSucc i).1 then truncGeomMass p (R' + 1) (Fin.castSucc i) else 0) =
          (∑ i : Fin (R' + 1), if t ≤ i.1 then truncGeomMass p R' i else 0) -
            (1 - p) ^ R' * (1 - p) := by
        have hdiff : ∀ i : Fin (R' + 1),
            (if t ≤ (Fin.castSucc i).1 then truncGeomMass p (R' + 1) (Fin.castSucc i) else 0) +
              (if i = Fin.last R' then (1 - p) ^ R' * (1 - p) else 0) =
            (if t ≤ i.1 then truncGeomMass p R' i else 0) := by
          intro i
          by_cases hlast_i : i = Fin.last R'
          · subst hlast_i
            simp only [Fin.val_castSucc, Fin.val_last, ht_le, ↓reduceIte, truncGeomMass,
              lt_add_iff_pos_right, zero_lt_one, lt_self_iff_false]
            ring
          · have hlt : i.1 < R' := by
              have hne : i.1 ≠ R' := fun h ↦ hlast_i (Fin.ext h)
              omega
            have hlt1 : i.1 < R' + 1 := by omega
            simp [hlast_i, truncGeomMass, hlt, hlt1]
        have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
          (fun i _ ↦ hdiff i)
        rw [Finset.sum_add_distrib] at hsum
        have hsingle : (∑ i : Fin (R' + 1),
            if i = Fin.last R' then (1 - p) ^ R' * (1 - p) else 0) =
            (1 - p) ^ R' * (1 - p) := by
          simp
        rw [hsingle] at hsum
        linarith
      rw [hsplit, ih t ht_le, pow_succ]
      ring

/-- Total mass of `truncGeomMass` sums to `1`. -/
theorem sum_truncGeomMass_eq_one (p : ℝ) (R : ℕ) :
    (∑ r : Fin (R + 1), truncGeomMass p R r) = 1 := by
  have h := sum_truncGeomMass_ge p R 0 (Nat.zero_le R)
  simpa using h

/-- Truncated geometric `PMF` on `Fin (R + 1)` with parameter `p ∈ [0, 1]`. -/
noncomputable def truncGeomPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) :
    PMF (Fin (R + 1)) :=
  PMF.ofFintype (fun r ↦ ENNReal.ofReal (truncGeomMass p R r)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ truncGeomMass_nonneg hp0 hp1 R r),
      sum_truncGeomMass_eq_one, ENNReal.ofReal_one]

/-- Exact real value of `truncGeomPMF` at `r`. -/
theorem truncGeomPMF_apply_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ)
    (r : Fin (R + 1)) :
    (truncGeomPMF p hp0 hp1 R r).toReal = truncGeomMass p R r := by
  simp [truncGeomPMF, ENNReal.toReal_ofReal (truncGeomMass_nonneg hp0 hp1 R r)]

/-- Tail probability of `truncGeomPMF`: for `t ≤ R`, `Pr[t ≤ r] = (1 - p)^t`. -/
theorem truncGeomPMF_tail_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R t : ℕ) (ht : t ≤ R) :
    ((truncGeomPMF p hp0 hp1 R).toOuterMeasure {r : Fin (R + 1) | t ≤ r.1}).toReal =
      (1 - p) ^ t := by
  rw [toOuterMeasure_apply_toReal]
  simp only [Set.mem_ofPred_eq, truncGeomPMF_apply_toReal]
  exact sum_truncGeomMass_ge p R t ht

/-- Bernoulli inequality `1 - (1 - p)^w ≤ w * p` for `p ∈ [0, 1]`. -/
theorem one_sub_one_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : ℕ) :
    1 - (1 - p) ^ w ≤ (w : ℝ) * p := by
  induction w with
  | zero => simp
  | succ k ih =>
    have hpow : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) k
    have hpow1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

/-- Memoryless cut-window inequality for `truncGeomPMF`:
for EVERY `t, w : ℕ`,
`Pr[t ≤ r < t + w] ≤ w * p * Pr[t ≤ r] + (1 - p)^R`. -/
theorem truncGeomPMF_cut_window_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R t w : ℕ) :
    ((truncGeomPMF p hp0 hp1 R).toOuterMeasure
        {r : Fin (R + 1) | t ≤ r.1 ∧ r.1 < t + w}).toReal ≤
      (w : ℝ) * p * ((truncGeomPMF p hp0 hp1 R).toOuterMeasure
        {r : Fin (R + 1) | t ≤ r.1}).toReal + (1 - p) ^ R := by
  have h1pR_nn : 0 ≤ (1 - p) ^ R := pow_nonneg (by linarith) R
  by_cases ht : t ≤ R
  · rw [truncGeomPMF_tail_eq hp0 hp1 R t ht]
    by_cases htw : t + w ≤ R
    · have hsum_diff :
          ((truncGeomPMF p hp0 hp1 R).toOuterMeasure
              {r : Fin (R + 1) | t ≤ r.1 ∧ r.1 < t + w}).toReal +
            ((truncGeomPMF p hp0 hp1 R).toOuterMeasure
              {r : Fin (R + 1) | t + w ≤ r.1}).toReal =
          ((truncGeomPMF p hp0 hp1 R).toOuterMeasure
              {r : Fin (R + 1) | t ≤ r.1}).toReal := by
        simp only [toOuterMeasure_apply_toReal, Set.mem_ofPred_eq, truncGeomPMF_apply_toReal,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases h1 : t ≤ r.1 <;> by_cases h2 : t + w ≤ r.1 <;> simp [h1, h2]; omega
      rw [truncGeomPMF_tail_eq hp0 hp1 R (t + w) htw,
        truncGeomPMF_tail_eq hp0 hp1 R t ht] at hsum_diff
      have hval : ((truncGeomPMF p hp0 hp1 R).toOuterMeasure
          {r : Fin (R + 1) | t ≤ r.1 ∧ r.1 < t + w}).toReal =
          (1 - p) ^ t * (1 - (1 - p) ^ w) := by
        rw [pow_add] at hsum_diff; linarith
      rw [hval]
      have hbern := one_sub_one_sub_pow_le hp0 hp1 w
      have h1pt_nn : 0 ≤ (1 - p) ^ t := pow_nonneg (by linarith) t
      nlinarith
    · have hmono : ((truncGeomPMF p hp0 hp1 R).toOuterMeasure
          {r : Fin (R + 1) | t ≤ r.1 ∧ r.1 < t + w}).toReal ≤
          ((truncGeomPMF p hp0 hp1 R).toOuterMeasure
          {r : Fin (R + 1) | t ≤ r.1}).toReal := by
        refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
        exact ((truncGeomPMF p hp0 hp1 R).toOuterMeasure).mono (fun r hr ↦ hr.1)
      rw [truncGeomPMF_tail_eq hp0 hp1 R t ht] at hmono
      have hdiff_le : R - t ≤ w := by omega
      have hpow_split : (1 - p) ^ t - (1 - p) ^ R = (1 - p) ^ t * (1 - (1 - p) ^ (R - t)) := by
        have hadd : t + (R - t) = R := by omega
        calc (1 - p) ^ t - (1 - p) ^ R = (1 - p) ^ t - (1 - p) ^ (t + (R - t)) := by rw [hadd]
          _ = (1 - p) ^ t * (1 - (1 - p) ^ (R - t)) := by rw [pow_add]; ring
      have hbern := one_sub_one_sub_pow_le hp0 hp1 (R - t)
      have h1pt_nn : 0 ≤ (1 - p) ^ t := pow_nonneg (by linarith) t
      have hcast : ((R - t : ℕ) : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr hdiff_le
      have hprod : ((R - t : ℕ) : ℝ) * p ≤ (w : ℝ) * p := mul_le_mul_of_nonneg_right hcast hp0
      have hstep : (1 - p) ^ t * (1 - (1 - p) ^ (R - t)) ≤ (1 - p) ^ t * ((w : ℝ) * p) :=
        mul_le_mul_of_nonneg_left (le_trans hbern hprod) h1pt_nn
      linarith
  · have hemp : {r : Fin (R + 1) | t ≤ r.1 ∧ r.1 < t + w} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle; omega
    rw [hemp]
    simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity

/-! ### Independence of a Coordinate Under `iid` -/

/-- Under `iid μ ℓ`, any event `P` independent of coordinate `i` and any single-coordinate event
`Q (d i)` factor multiplicatively: `Pr[P d ∧ Q (d i)] = Pr[P d] * Pr[Q a]`. -/
theorem iid_toOuterMeasure_indep_coord {α : Type*} (μ : PMF α) {ℓ : ℕ} (i : Fin ℓ)
    (P : (Fin ℓ → α) → Prop) (hP : ∀ d a, P (Function.update d i a) ↔ P d)
    (Q : α → Prop) :
    (iid μ ℓ).toOuterMeasure {d | P d ∧ Q (d i)} =
      (iid μ ℓ).toOuterMeasure {d | P d} * μ.toOuterMeasure {a | Q a} := by
  classical
  have hresamp : iid μ ℓ = (iid μ ℓ).bind (fun d ↦ μ.map (Function.update d i)) := by
    have h := (iid_bind_update μ i).symm
    simpa only [PMF.map, Function.comp_def] using h
  conv_lhs => rw [hresamp, PMF.toOuterMeasure_bind_apply]
  have hinner : ∀ d : Fin ℓ → α,
      (μ.map (Function.update d i)).toOuterMeasure {v | P v ∧ Q (v i)} =
        (if P d then 1 else 0) * μ.toOuterMeasure {a | Q a} := by
    intro d
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : Function.update d i ⁻¹' {v | P v ∧ Q (v i)} =
        if P d then {a | Q a} else ∅ := by
      ext a
      by_cases hpd : P d <;> simp [hpd, hP d a]
    rw [hpre]
    by_cases hpd : P d <;> simp [hpd]
  simp_rw [hinner, ← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  have hleft : (∑' d, (iid μ ℓ) d * (if P d then 1 else 0)) =
      (iid μ ℓ).toOuterMeasure {d | P d} := by
    rw [toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_congr fun d ↦ ?_
    by_cases hpd : P d <;> simp [Set.indicator, hpd]
  rw [hleft]

/-! ### Algorithm 2: `FindBalancedSet` (`* = out`) -/

/-- Prefix union `⋃_{j < m} Ball_{G[W]}^{out}(vs[j], d_j)` for a list of vertices `vs` and
radius vector `d`. -/
noncomputable def prefixBallUnion [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {R : ℕ} (d : Fin vs.length → Fin (R + 1)) (m : ℕ) : Finset V :=
  (Finset.univ.filter (fun j : Fin vs.length ↦ j.1 < m)).biUnion
    (fun j ↦ (G.restrict W).outBall vs[j] (d j).1)

/-- Stopping prefix count `k` of Algorithm 2 (`main.tex:632`): smallest `m ∈ {1, ..., ℓ}` with
`10 * |U_m| > |W|`, or `ℓ` if `10 * |U_ℓ| ≤ |W|`. -/
noncomputable def balancedStopIndex [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {R : ℕ} (d : Fin vs.length → Fin (R + 1)) : ℕ := by
  classical
  exact if h : ∃ m : Fin vs.length, W.card < 10 * (prefixBallUnion G W vs d (m.1 + 1)).card then
    Nat.find (⟨h.choose.1, h.choose.2, h.choose_spec⟩ :
      ∃ m, m < vs.length ∧ W.card < 10 * (prefixBallUnion G W vs d (m + 1)).card) + 1
  else vs.length

/-- Deterministic output `A` of Algorithm 2 (`FindBalancedSet`, `* = out`) given radius vector
`d : Fin vs.length → Fin (R + 1)`. -/
noncomputable def findBalancedSetOut [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {R : ℕ} (d : Fin vs.length → Fin (R + 1)) : Finset V :=
  prefixBallUnion G W vs d (balancedStopIndex G W vs d)

/-- Randomized Algorithm 2 (`FindBalancedSet`, `* = out`): samples independent truncated
geometric radii `d_i` and returns `findBalancedSetOut G W vs d`. -/
noncomputable def findBalancedSetOutPMF [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) :
    PMF (Finset V) :=
  (iid (truncGeomPMF p hp0 hp1 R) vs.length).map (findBalancedSetOut G W vs)

/-- Any vertex in `(G.restrict W).outBall v r` lies in `W` whenever `v ∈ W`. -/
theorem outBall_restrict_subset [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) {v : V} (hv : v ∈ W) (r : ℕ) :
    (G.restrict W).outBall v r ⊆ W := by
  intro x hx
  have hle : (G.restrict W).dist v x ≤ r := (mem_outBall_iff _ v x r).mp hx
  have hr : (G.restrict W).Reachable v x :=
    (dist_lt_top_iff _ v x).mp (lt_of_le_of_lt hle (WithTop.coe_lt_top r))
  obtain ⟨p⟩ := hr.exists_walk
  cases p with
  | nil => exact hv
  | cons hadj q =>
    have hlast : ∀ {a b : V} (r : Walk (G.restrict W) a b), a ∈ W → b ∈ W := by
      intro a b r ha
      induction r with
      | nil => exact ha
      | cons h2 _ ih2 => exact ih2 ((adj_restrict_iff G W _ _).mp h2).2.1
    exact hlast q ((adj_restrict_iff G W _ _).mp hadj).2.1

/-- `prefixBallUnion` at `m + 1` equals `prefixBallUnion m ∪ outBall vs[m] (d m)`. -/
theorem prefixBallUnion_succ [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {R : ℕ} (d : Fin vs.length → Fin (R + 1))
    (m : Fin vs.length) :
    prefixBallUnion G W vs d (m.1 + 1) =
      prefixBallUnion G W vs d m.1 ∪ (G.restrict W).outBall vs[m] (d m).1 := by
  ext x
  simp only [prefixBallUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨j, hj, hxj⟩
    by_cases hjm : j.1 < m.1
    · exact Or.inl ⟨j, hjm, hxj⟩
    · have heq : j = m := Fin.ext (by omega)
      subst heq
      exact Or.inr hxj
  · rintro (⟨j, hj, hxj⟩ | hxm)
    · exact ⟨j, by omega, hxj⟩
    · exact ⟨m, Nat.lt_succ_self m.1, hxm⟩

/-- `prefixBallUnion` is monotone in `m`. -/
theorem prefixBallUnion_mono [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {R : ℕ} (d : Fin vs.length → Fin (R + 1))
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    prefixBallUnion G W vs d m₁ ⊆ prefixBallUnion G W vs d m₂ := by
  intro x hx
  simp only [prefixBallUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hx ⊢
  rcases hx with ⟨j, hj, hxj⟩
  exact ⟨j, lt_of_lt_of_le hj hm, hxj⟩

/-- `prefixBallUnion` at `m = 0` is empty. -/
@[simp]
theorem prefixBallUnion_zero [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {R : ℕ} (d : Fin vs.length → Fin (R + 1)) :
    prefixBallUnion G W vs d 0 = ∅ := by
  ext x; simp [prefixBallUnion]

/-- `prefixBallUnion` at index `m` does not depend on coordinate `i` whenever `m ≤ i`. -/
theorem prefixBallUnion_update_of_le [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {R : ℕ} (d : Fin vs.length → Fin (R + 1))
    (i : Fin vs.length) (a : Fin (R + 1)) {m : ℕ} (hm : m ≤ i.1) :
    prefixBallUnion G W vs (Function.update d i a) m = prefixBallUnion G W vs d m := by
  ext x
  simp only [prefixBallUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
  have hne : j ≠ i := fun h ↦ by subst h; omega
  simp [Function.update_of_ne hne]

/-- **Deterministic properties of Algorithm 2 (`FindBalancedSet`)**:
assuming every `v ∈ vs` lies in `W` and satisfies `|Ball_{G[W]}^{out}(v, R)| ≤ 0.7 |W|`,
every output `A = findBalancedSetOut G W vs d` satisfies `A ⊆ W` and is EITHER:
- small and covering all of `vs`: `10 * |A| ≤ |W|` and `∀ v ∈ vs, v ∈ A`, OR
- balanced: `0.1 |W| < |A| ≤ 0.8 |W|` (i.e. `|W| < 10 * |A| ∧ 10 * |A| ≤ 8 * |W|`). -/
theorem findBalancedSetOut_det [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {R : ℕ} (d : Fin vs.length → Fin (R + 1))
    (hvs_sub : ∀ v ∈ vs, v ∈ W)
    (hlight : ∀ v ∈ vs, 10 * ((G.restrict W).outBall v R).card ≤ 7 * W.card) :
    let A := findBalancedSetOut G W vs d
    A ⊆ W ∧
    ((10 * A.card ≤ W.card ∧ ∀ v ∈ vs, v ∈ A) ∨
      (W.card < 10 * A.card ∧ 10 * A.card ≤ 8 * W.card)) := by
  dsimp only [findBalancedSetOut]
  have hsubW : ∀ m, prefixBallUnion G W vs d m ⊆ W := by
    intro m x hx
    simp only [prefixBallUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hx
    rcases hx with ⟨j, _, hxj⟩
    exact outBall_restrict_subset G W (hvs_sub vs[j] (List.getElem_mem _)) _ hxj
  refine ⟨hsubW _, ?_⟩
  classical
  unfold balancedStopIndex
  split_ifs with hex
  · right
    let hexN : ∃ m, m < vs.length ∧ W.card < 10 * (prefixBallUnion G W vs d (m + 1)).card :=
      ⟨hex.choose.1, hex.choose.2, hex.choose_spec⟩
    set m₀ := Nat.find hexN
    have hspec : m₀ < vs.length ∧ W.card < 10 * (prefixBallUnion G W vs d (m₀ + 1)).card :=
      Nat.find_spec hexN
    have hmin : ∀ m' < m₀, ¬(m' < vs.length ∧
        W.card < 10 * (prefixBallUnion G W vs d (m' + 1)).card) := fun m' hm' ↦
      Nat.find_min hexN hm'
    have hprev_le : 10 * (prefixBallUnion G W vs d m₀).card ≤ W.card := by
      cases hm0 : m₀ with
      | zero => simp
      | succ k =>
        have hnot := hmin k (by omega)
        have hlt : k < vs.length := by omega
        have : ¬W.card < 10 * (prefixBallUnion G W vs d (k + 1)).card := fun hgt ↦ hnot ⟨hlt, hgt⟩
        omega
    have hball_le : 10 * ((G.restrict W).outBall vs[Fin.mk m₀ hspec.1] (d ⟨m₀, hspec.1⟩).1).card ≤
        7 * W.card := by
      have hsub := outBall_mono (G.restrict W) vs[Fin.mk m₀ hspec.1]
        (Nat.le_of_lt_succ (d ⟨m₀, hspec.1⟩).2)
      have hcard := Finset.card_le_card hsub
      have hl := hlight vs[Fin.mk m₀ hspec.1] (List.getElem_mem _)
      omega
    have hunion : (prefixBallUnion G W vs d (m₀ + 1)).card ≤
        (prefixBallUnion G W vs d m₀).card +
          ((G.restrict W).outBall vs[Fin.mk m₀ hspec.1] (d ⟨m₀, hspec.1⟩).1).card := by
      have hsucc := prefixBallUnion_succ G W vs d ⟨m₀, hspec.1⟩
      have hcard := Finset.card_union_le (prefixBallUnion G W vs d m₀)
        ((G.restrict W).outBall vs[Fin.mk m₀ hspec.1] (d ⟨m₀, hspec.1⟩).1)
      simpa only [Fin.getElem_fin, hsucc] using hcard
    exact ⟨hspec.2, by omega⟩
  · left
    push Not at hex
    have hle : 10 * (prefixBallUnion G W vs d vs.length).card ≤ W.card := by
      cases hlen : vs.length with
      | zero => simp
      | succ k =>
        have hlast := hex ⟨k, by omega⟩
        simpa [hlen] using hlast
    refine ⟨hle, fun v hv ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    simp only [prefixBallUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨j, hj⟩, hj, self_mem_outBall _ _ _⟩

/-- **Cut-probability theorem for Algorithm 2 (`FindBalancedSet`, `* = out`)**:
for every directed edge `e = (x, y)` of `G.restrict W` with length `w = (G.restrict W).edgeLen h`,
the probability that `e ∈ δ⁺(A)` (i.e. `x ∈ A` and `y ∉ A`) is at most
`w * p + vs.length * (1 - p)^R`. -/
theorem findBalancedSetOutPMF_cut_prob_le [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ)
    {x y : V} (hadj : (G.restrict W).Adj x y) :
    ((findBalancedSetOutPMF G W vs p hp0 hp1 R).toOuterMeasure
        {A : Finset V | x ∈ A ∧ y ∉ A}).toReal ≤
      (((G.restrict W).edgeLen hadj : ℕ) : ℝ) * p + (vs.length : ℝ) * (1 - p) ^ R := by
  classical
  set μ := truncGeomPMF p hp0 hp1 R
  set D := iid μ vs.length
  set w : ℕ := ((G.restrict W).edgeLen hadj : ℕ)
  have hmap : (findBalancedSetOutPMF G W vs p hp0 hp1 R).toOuterMeasure
      {A : Finset V | x ∈ A ∧ y ∉ A} =
      D.toOuterMeasure {d | x ∈ findBalancedSetOut G W vs d ∧
        y ∉ findBalancedSetOut G W vs d} := by
    rw [findBalancedSetOutPMF, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap]
  let E : Fin vs.length → (Fin vs.length → Fin (R + 1)) → Prop := fun i d ↦
    x ∉ prefixBallUnion G W vs d i.1 ∧ 10 * (prefixBallUnion G W vs d i.1).card ≤ W.card
  let H : Fin vs.length → Fin (R + 1) → Prop := fun i r ↦
    x ∈ (G.restrict W).outBall vs[i] r.1
  let C : Fin vs.length → Fin (R + 1) → Prop := fun i r ↦
    x ∈ (G.restrict W).outBall vs[i] r.1 ∧ y ∉ (G.restrict W).outBall vs[i] r.1
  have hincl : {d | x ∈ findBalancedSetOut G W vs d ∧ y ∉ findBalancedSetOut G W vs d} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin vs.length)), {d | E i d ∧ C i (d i)} := by
    intro d ⟨hxA, hyA⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_ofPred_eq]
    have hex : ∃ j : Fin vs.length, j.1 < balancedStopIndex G W vs d ∧
        x ∈ (G.restrict W).outBall vs[j] (d j).1 := by
      simpa [findBalancedSetOut, prefixBallUnion] using hxA
    have hexNat : ∃ j, j < vs.length ∧ j < balancedStopIndex G W vs d ∧
        ∃ hj : j < vs.length, x ∈ (G.restrict W).outBall vs[j] (d ⟨j, hj⟩).1 :=
      ⟨hex.choose.1, hex.choose.2, hex.choose_spec.1, hex.choose.2, hex.choose_spec.2⟩
    set i0 := Nat.find hexNat
    have hi0 := Nat.find_spec hexNat
    let fi : Fin vs.length := ⟨i0, hi0.1⟩
    refine ⟨fi, ⟨?_, ?_⟩, hi0.2.2.choose_spec, ?_⟩
    · intro hxprev
      simp only [prefixBallUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and] at hxprev
      rcases hxprev with ⟨j, hjlt, hxj⟩
      exact Nat.find_min hexNat hjlt ⟨j.2, lt_trans hjlt hi0.2.1, j.2, hxj⟩
    · cases hi0_eq : i0 with
      | zero =>
        change 10 * (prefixBallUnion G W vs d i0).card ≤ W.card
        simp only [hi0_eq, prefixBallUnion_zero, Finset.card_empty, mul_zero, Nat.zero_le]
      | succ k =>
        have hk_lt_stop : k + 1 < balancedStopIndex G W vs d := hi0_eq ▸ hi0.2.1
        have hk_lt_len : k < vs.length := by omega
        unfold balancedStopIndex at hk_lt_stop
        split_ifs at hk_lt_stop with hstop
        · let hstopN : ∃ m, m < vs.length ∧
              W.card < 10 * (prefixBallUnion G W vs d (m + 1)).card :=
            ⟨hstop.choose.1, hstop.choose.2, hstop.choose_spec⟩
          have hk_lt_find : k < Nat.find hstopN := by omega
          have hnot := Nat.find_min hstopN hk_lt_find
          have : ¬W.card < 10 * (prefixBallUnion G W vs d (k + 1)).card :=
            fun hgt ↦ hnot ⟨hk_lt_len, hgt⟩
          change 10 * (prefixBallUnion G W vs d i0).card ≤ W.card
          rw [hi0_eq]
          omega
        · push Not at hstop
          change 10 * (prefixBallUnion G W vs d i0).card ≤ W.card
          rw [hi0_eq]
          exact hstop ⟨k, hk_lt_len⟩
    · intro hyball
      apply hyA
      simp only [findBalancedSetOut, prefixBallUnion, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fi, hi0.2.1, hyball⟩
  -- Step 2: Union bound.
  have hunion : (D.toOuterMeasure
      {d | x ∈ findBalancedSetOut G W vs d ∧ y ∉ findBalancedSetOut G W vs d}).toReal ≤
      ∑ i : Fin vs.length, (D.toOuterMeasure {d | E i d ∧ C i (d i)}).toReal := by
    calc (D.toOuterMeasure
            {d | x ∈ findBalancedSetOut G W vs d ∧ y ∉ findBalancedSetOut G W vs d}).toReal
        ≤ (D.toOuterMeasure (⋃ i ∈ (Finset.univ : Finset (Fin vs.length)),
            {d | E i d ∧ C i (d i)})).toReal :=
          ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((D.toOuterMeasure).mono hincl)
      _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin vs.length)),
            (D.toOuterMeasure {d | E i d ∧ C i (d i)}).toReal :=
          toOuterMeasure_toReal_biUnion_finset_le D Finset.univ _
  -- Step 3: Coordinate independence of `E i`.
  have hE_indep : ∀ (i : Fin vs.length) d a, E i (Function.update d i a) ↔ E i d := by
    intro i d a
    simp only [E, prefixBallUnion_update_of_le G W vs d i a le_rfl]
  -- Step 4: Bound `Pr[C i] ≤ w * p * Pr[H i] + (1 - p)^R` via `truncGeomPMF_cut_window_le`.
  have hCi_bound : ∀ i : Fin vs.length,
      (μ.toOuterMeasure {r | C i r}).toReal ≤
        (w : ℝ) * p * (μ.toOuterMeasure {r | H i r}).toReal + (1 - p) ^ R := by
    intro i
    by_cases hreach : (G.restrict W).Reachable vs[i] x
    · obtain ⟨px, _, hpx⟩ := exists_walk_weight_eq_dist hreach
      set t := px.weight
      have hH_eq : {r : Fin (R + 1) | H i r} = {r : Fin (R + 1) | t ≤ r.1} := by
        ext r
        simp only [Set.mem_ofPred_eq, H, mem_outBall_iff, ← hpx, Nat.cast_le]
      have hC_sub : {r : Fin (R + 1) | C i r} ⊆ {r : Fin (R + 1) | t ≤ r.1 ∧ r.1 < t + w} := by
        intro r ⟨hxr, hyr⟩
        have h1 : t ≤ r.1 := by
          have : (G.restrict W).dist vs[i] x ≤ r.1 := (mem_outBall_iff _ _ _ _).mp hxr
          rw [← hpx] at this
          exact Nat.cast_le.mp this
        have h2 : r.1 < t + w := by
          by_contra hge
          have htri : (G.restrict W).dist vs[i] y ≤ (t + w : ℕ) := by
            calc (G.restrict W).dist vs[i] y
                ≤ (G.restrict W).dist vs[i] x + (G.restrict W).dist x y := dist_triangle _ _ _ _
              _ ≤ (t : ℕ∞) + (w : ℕ∞) := add_le_add (by rw [← hpx]) (dist_le_edgeLen hadj)
              _ = ((t + w : ℕ) : ℕ∞) := by simp
          apply hyr
          rw [mem_outBall_iff]
          exact le_trans htri (Nat.cast_le.mpr (by omega))
        exact ⟨h1, h2⟩
      rw [hH_eq]
      calc (μ.toOuterMeasure {r | C i r}).toReal
          ≤ (μ.toOuterMeasure {r : Fin (R + 1) | t ≤ r.1 ∧ r.1 < t + w}).toReal :=
            ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ((μ.toOuterMeasure).mono hC_sub)
        _ ≤ (w : ℝ) * p * (μ.toOuterMeasure {r : Fin (R + 1) | t ≤ r.1}).toReal + (1 - p) ^ R :=
            truncGeomPMF_cut_window_le hp0 hp1 R t w
    · have hC_emp : {r : Fin (R + 1) | C i r} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, C, mem_outBall_iff,
          (dist_eq_top_iff _ _ _).mpr hreach]
        rintro ⟨htop, _⟩
        exact absurd htop (by simp)
      rw [hC_emp]
      simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      have h1pR_nn : 0 ≤ (1 - p) ^ R := pow_nonneg (by linarith) R
      positivity
  -- Step 5: Pairwise disjointness of `{E i d ∧ H i (d i)}`.
  have hdisj : ((Finset.univ : Finset (Fin vs.length)) : Set (Fin vs.length)).PairwiseDisjoint
      (fun i ↦ {d | E i d ∧ H i (d i)}) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro d ⟨hEi, hHi⟩ ⟨hEj, hHj⟩
    have hlt_or_gt : i.1 < j.1 ∨ j.1 < i.1 := lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h))
    rcases hlt_or_gt with hlt | hgt
    · apply hEj.1
      simp only [prefixBallUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hlt, hHi⟩
    · apply hEi.1
      simp only [prefixBallUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hgt, hHj⟩
  have hsum_EH_le_one : (∑ i : Fin vs.length,
      (D.toOuterMeasure {d | E i d ∧ H i (d i)}).toReal) ≤ 1 := by
    have hsum_enn := sum_toOuterMeasure_le_one D Finset.univ hdisj
    have hne : ∀ i ∈ (Finset.univ : Finset (Fin vs.length)),
        D.toOuterMeasure {d | E i d ∧ H i (d i)} ≠ ⊤ := fun i _ ↦ toOuterMeasure_ne_top _ _
    rw [← ENNReal.toReal_sum hne]
    exact (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr hne) ENNReal.one_ne_top).mpr hsum_enn
  -- Step 6: Factor and sum!
  have hterm : ∀ i : Fin vs.length,
      (D.toOuterMeasure {d | E i d ∧ C i (d i)}).toReal ≤
        (w : ℝ) * p * (D.toOuterMeasure {d | E i d ∧ H i (d i)}).toReal + (1 - p) ^ R := by
    intro i
    have hfacC := iid_toOuterMeasure_indep_coord μ i (E i) (hE_indep i) (C i)
    have hfacH := iid_toOuterMeasure_indep_coord μ i (E i) (hE_indep i) (H i)
    rw [hfacC, hfacH, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hE_nn : 0 ≤ (D.toOuterMeasure {d | E i d}).toReal := ENNReal.toReal_nonneg
    have hE_le1 : (D.toOuterMeasure {d | E i d}).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one D {d | E i d})
    have h1pR_nn : 0 ≤ (1 - p) ^ R := pow_nonneg (by linarith) R
    calc (D.toOuterMeasure {d | E i d}).toReal * (μ.toOuterMeasure {r | C i r}).toReal
        ≤ (D.toOuterMeasure {d | E i d}).toReal *
            ((w : ℝ) * p * (μ.toOuterMeasure {r | H i r}).toReal + (1 - p) ^ R) :=
          mul_le_mul_of_nonneg_left (hCi_bound i) hE_nn
      _ = (w : ℝ) * p *
            ((D.toOuterMeasure {d | E i d}).toReal * (μ.toOuterMeasure {r | H i r}).toReal) +
            (D.toOuterMeasure {d | E i d}).toReal * (1 - p) ^ R := by ring
      _ ≤ (w : ℝ) * p *
            ((D.toOuterMeasure {d | E i d}).toReal * (μ.toOuterMeasure {r | H i r}).toReal) +
            1 * (1 - p) ^ R := by nlinarith
      _ = (w : ℝ) * p *
            ((D.toOuterMeasure {d | E i d}).toReal * (μ.toOuterMeasure {r | H i r}).toReal) +
            (1 - p) ^ R := by ring
  calc (D.toOuterMeasure
          {d | x ∈ findBalancedSetOut G W vs d ∧ y ∉ findBalancedSetOut G W vs d}).toReal
      ≤ ∑ i : Fin vs.length, (D.toOuterMeasure {d | E i d ∧ C i (d i)}).toReal := hunion
    _ ≤ ∑ i : Fin vs.length,
          ((w : ℝ) * p * (D.toOuterMeasure {d | E i d ∧ H i (d i)}).toReal + (1 - p) ^ R) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (w : ℝ) * p * (∑ i : Fin vs.length, (D.toOuterMeasure {d | E i d ∧ H i (d i)}).toReal) +
          (vs.length : ℝ) * (1 - p) ^ R := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (w : ℝ) * p * 1 + (vs.length : ℝ) * (1 - p) ^ R := by
        have hwp_nn : 0 ≤ (w : ℝ) * p := by positivity
        nlinarith
    _ = (w : ℝ) * p + (vs.length : ℝ) * (1 - p) ^ R := by ring

/-- Every output `A` in the support of `findBalancedSetOutPMF` satisfies the deterministic
guarantee of `findBalancedSetOut_det`. -/
theorem findBalancedSetOutPMF_support_det [Fintype V] [DecidableEq V] (G : WeightedDigraph V)
    (W : Finset V) (vs : List V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ)
    (hvs_sub : ∀ v ∈ vs, v ∈ W)
    (hlight : ∀ v ∈ vs, 10 * ((G.restrict W).outBall v R).card ≤ 7 * W.card)
    {A : Finset V} (hA : A ∈ (findBalancedSetOutPMF G W vs p hp0 hp1 R).support) :
    A ⊆ W ∧
    ((10 * A.card ≤ W.card ∧ ∀ v ∈ vs, v ∈ A) ∨
      (W.card < 10 * A.card ∧ 10 * A.card ≤ 8 * W.card)) := by
  rw [findBalancedSetOutPMF, PMF.mem_support_map_iff] at hA
  rcases hA with ⟨d, _, rfl⟩
  exact findBalancedSetOut_det G W vs d hvs_sub hlight

end WeightedDigraph

end Papers.arxiv_2508_20302
