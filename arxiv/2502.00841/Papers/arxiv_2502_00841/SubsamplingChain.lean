module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import Papers.arxiv_2502_00841.Examples
public import Papers.arxiv_2502_00841.DPDecomp
public import Papers.arxiv_2502_00841.BravermanMosselPrep
public import Papers.arxiv_2502_00841.QueryModel
public import Cslib.Probability.PMF
public import Mathlib.MeasureTheory.Measure.Real

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Banded DP Refinement and Independent Subsampling Chain

This module provides two core building blocks for the Braverman–Mossel `O(n log n)`-query
algorithm (Theorem 1, `theorem:mainbraverman`):

1. **Banded query proxy and DP refinement (`bandedRefineProg`)**: given a pre-sorted ordering
   `π₀ : Equiv.Perm (Fin m)` on a subset `e : Fin m ↪ Fin n` and a displacement radius `D`,
   querying only pairs `(π₀ i, π₀ j)` with `|i - j| ≤ 2 * D` (`≤ min (2 * D * m) (m * m)` queries)
   and running `dpDecompMax` on `decomposition_score` recovers an exact `s`-optimal permutation on
   the subset whenever one exists within displacement `D` of `π₀`.
2. **Independent `Bernoulli(1/2)` subsampling chain (`CoinSpace`, `coinMeasure`, `subSet`)**:
   a nested chain `S_0 ⊆ S_1 ⊆ ... ⊆ S_K = Finset.univ` over `CoinSpace n K = Fin n → Fin K → Bool`
   with uniform measure `(Cslib.Probability.PMF.uniformOfFintype _).toMeasure`, together with
   exact finite-sum Chernoff bounds on subset sizes (`coinMeasure_card_subSet_gt_le`) and
   interval densities (`coinMeasure_hasSparseInterval_le`).

## Main definitions

- `Papers.arxiv_2502_00841.subsetOrderEmb`: monotone enumeration of `S : Finset (Fin n)`.
- `Papers.arxiv_2502_00841.inducedPerm`: restriction of `σStar` to `S`.
- `Papers.arxiv_2502_00841.bandedRefineProg`: `2 * D * m`-query banded DP refinement program.
- `Papers.arxiv_2502_00841.CoinSpace`, `coinMeasure`, `subSet`: nested subsampling chain.

## Main results

- `Papers.arxiv_2502_00841.IsNoisyPredictionModel.restrict_subset`: subset model invariance.
- `Papers.arxiv_2502_00841.bandedRefineProg_isSOptimal`: exact `s`-optimality of banded DP.
- `Papers.arxiv_2502_00841.coinMeasure_card_subSet_gt_le`: upper-tail size concentration.
- `Papers.arxiv_2502_00841.coinMeasure_hasSparseInterval_le`: lower-tail interval-density bound.
-/

public section

namespace Papers.arxiv_2502_00841

open MeasureTheory ProbabilityTheory Finset

/-! ### Subset Restriction and Induced Hidden Permutation -/

/-- Canonical strictly increasing enumeration `Fin S.card ↪o Fin n` of a subset `S ⊆ Fin n`. -/
def subsetOrderEmb {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪o Fin n :=
  S.orderEmbOfFin rfl

theorem subsetOrderEmb_mem {n : ℕ} (S : Finset (Fin n)) (i : Fin S.card) :
    subsetOrderEmb S i ∈ S :=
  S.orderEmbOfFin_mem rfl i

theorem mem_iff_exists_subsetOrderEmb {n : ℕ} {S : Finset (Fin n)} {x : Fin n} :
    x ∈ S ↔ ∃ i : Fin S.card, subsetOrderEmb S i = x := by
  constructor
  · intro hx
    have hrange : Set.range (subsetOrderEmb S) = (S : Set (Fin n)) :=
      Finset.range_orderEmbOfFin S rfl
    have hx' : x ∈ Set.range (subsetOrderEmb S) := hrange.symm ▸ hx
    exact hx'
  · rintro ⟨i, rfl⟩
    exact subsetOrderEmb_mem S i

/-- The image of `S` under `σStar.symm` (the set of `σStar`-ranks of elements in `S`). -/
private def rankSet {n : ℕ} (σStar : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.image σStar.symm

private theorem card_rankSet {n : ℕ} (σStar : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (rankSet σStar S).card = S.card :=
  Finset.card_image_of_injective S σStar.symm.injective

private theorem sigma_orderEmb_rankSet_mem {n : ℕ} (σStar : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (r : Fin S.card) :
    σStar ((rankSet σStar S).orderEmbOfFin (card_rankSet σStar S) r) ∈ S := by
  have h1 : (rankSet σStar S).orderEmbOfFin (card_rankSet σStar S) r ∈ rankSet σStar S :=
    (rankSet σStar S).orderEmbOfFin_mem (card_rankSet σStar S) r
  rcases Finset.mem_image.mp h1 with ⟨x, hx, hxe⟩
  rw [← hxe, Equiv.apply_symm_apply]
  exact hx

/-- Induced hidden permutation `σStar|_S : Equiv.Perm (Fin S.card)` enumerating `S` (indexed via
`subsetOrderEmb S`) in increasing `σStar`-order. -/
noncomputable def inducedPerm {n : ℕ} (σStar : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Equiv.Perm (Fin S.card) :=
  let eS := subsetOrderEmb S
  let eT : Fin S.card ↪o Fin n := (rankSet σStar S).orderEmbOfFin (card_rankSet σStar S)
  let toFun : Fin S.card → Fin S.card := fun r ↦
    (mem_iff_exists_subsetOrderEmb.mp (sigma_orderEmb_rankSet_mem σStar S r)).choose
  have hspec : ∀ r, eS (toFun r) = σStar (eT r) := fun r ↦
    (mem_iff_exists_subsetOrderEmb.mp (sigma_orderEmb_rankSet_mem σStar S r)).choose_spec
  have hinj : Function.Injective toFun := fun r₁ r₂ heq ↦ by
    have h1 := congrArg eS heq
    rw [hspec, hspec] at h1
    exact eT.injective (σStar.injective h1)
  Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)

private theorem subsetOrderEmb_inducedPerm {n : ℕ} (σStar : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (r : Fin S.card) :
    subsetOrderEmb S (inducedPerm σStar S r) =
      σStar ((rankSet σStar S).orderEmbOfFin (card_rankSet σStar S) r) := by
  unfold inducedPerm
  exact (mem_iff_exists_subsetOrderEmb.mp (sigma_orderEmb_rankSet_mem σStar S r)).choose_spec

/-- `r₁ < r₂` in `Fin S.card` iff the `r₁`-th element of `inducedPerm σStar S` precedes the
`r₂`-th element in `σStar`. -/
theorem inducedPerm_lt_iff {n : ℕ} (σStar : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (r₁ r₂ : Fin S.card) :
    σStar.symm (subsetOrderEmb S (inducedPerm σStar S r₁)) <
      σStar.symm (subsetOrderEmb S (inducedPerm σStar S r₂)) ↔ r₁ < r₂ := by
  rw [subsetOrderEmb_inducedPerm, subsetOrderEmb_inducedPerm,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ((rankSet σStar S).orderEmbOfFin (card_rankSet σStar S)).lt_iff_lt

/-- Order preservation for arbitrary elements `u, v : Fin S.card`:
`u` precedes `v` in `inducedPerm σStar S` iff `subsetOrderEmb S u` precedes `subsetOrderEmb S v`
in `σStar`. -/
theorem inducedPerm_symm_lt_iff {n : ℕ} (σStar : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (u v : Fin S.card) :
    (inducedPerm σStar S).symm u < (inducedPerm σStar S).symm v ↔
      σStar.symm (subsetOrderEmb S u) < σStar.symm (subsetOrderEmb S v) := by
  have h := inducedPerm_lt_iff σStar S ((inducedPerm σStar S).symm u) ((inducedPerm σStar S).symm v)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Restricting a noisy prediction model to any subset `S ⊆ Fin n` yields a noisy prediction model
on `Fin S.card` with hidden permutation `inducedPerm σStar S` and the same bias `ε`. -/
theorem IsNoisyPredictionModel.restrict_subset {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {σStar : Equiv.Perm (Fin n)} {ε : ℝ} {q : Ω → QueryMatrix n}
    (h : IsNoisyPredictionModel μ σStar ε q) (S : Finset (Fin n)) :
    IsNoisyPredictionModel μ (inducedPerm σStar S) ε
      (fun ω ↦ (q ω).restrict (subsetOrderEmb S).toEmbedding) where
  isProb := h.isProb
  eps_pos := h.eps_pos
  eps_lt_half := h.eps_lt_half
  measurable_entry i j := by
    simp only [QueryMatrix.restrict_val]
    exact h.measurable_entry (subsetOrderEmb S i) (subsetOrderEmb S j)
  prob_correct i j hij := by
    simp only [QueryMatrix.restrict_val]
    change 1 / 2 + ε ≤ μ.real {ω | (q ω).val (subsetOrderEmb S (inducedPerm σStar S i))
      (subsetOrderEmb S (inducedPerm σStar S j)) = 1}
    rw [subsetOrderEmb_inducedPerm, subsetOrderEmb_inducedPerm]
    exact h.prob_correct _ _
      (((rankSet σStar S).orderEmbOfFin (card_rankSet σStar S)).strictMono hij)
  indep := by
    let φ : UpperPair S.card → UpperPair n := fun p ↦
      ⟨(subsetOrderEmb S p.1.1, subsetOrderEmb S p.1.2), (subsetOrderEmb S).strictMono p.2⟩
    have hφ_inj : Function.Injective φ := fun p₁ p₂ heq ↦ by
      have hval := Prod.mk.inj (congrArg Subtype.val heq)
      exact Subtype.ext (Prod.ext ((subsetOrderEmb S).injective hval.1)
        ((subsetOrderEmb S).injective hval.2))
    simp only [QueryMatrix.restrict_val]
    exact h.indep.precomp hφ_inj

/-- The order embedding of `Finset.univ` is the identity map (up to `Fintype.card_fin`). -/
theorem subsetOrderEmb_univ_val {n : ℕ} (i : Fin (Finset.univ : Finset (Fin n)).card) :
    (subsetOrderEmb (Finset.univ : Finset (Fin n)) i).val = i.val := by
  have hle : ∀ (m : ℕ) (k : Fin (Finset.univ : Finset (Fin n)).card),
      k.val = m → k.val ≤ (subsetOrderEmb (Finset.univ : Finset (Fin n)) k).val := by
    intro m
    induction m with
    | zero => intro k hk; omega
    | succ m ih =>
      intro k hk
      have hm : m < (Finset.univ : Finset (Fin n)).card := by omega
      have hprev := ih ⟨m, hm⟩ rfl
      have hlt := (subsetOrderEmb (Finset.univ : Finset (Fin n))).strictMono
        (show (⟨m, hm⟩ : Fin (Finset.univ : Finset (Fin n)).card) < k by
          change m < k.val; omega)
      have hlt' : (subsetOrderEmb (Finset.univ : Finset (Fin n)) ⟨m, hm⟩).val <
          (subsetOrderEmb (Finset.univ : Finset (Fin n)) k).val := hlt
      dsimp only at hprev
      omega
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
  have hge : ∀ (d : ℕ) (k : Fin (Finset.univ : Finset (Fin n)).card),
      (Finset.univ : Finset (Fin n)).card - 1 - k.val = d →
      (subsetOrderEmb (Finset.univ : Finset (Fin n)) k).val ≤ k.val := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hlt := (subsetOrderEmb (Finset.univ : Finset (Fin n)) k).isLt
      omega
    | succ d ih =>
      intro k hk
      have hk1 : k.val + 1 < (Finset.univ : Finset (Fin n)).card := by omega
      have hlt : (subsetOrderEmb (Finset.univ : Finset (Fin n)) k).val <
          (subsetOrderEmb (Finset.univ : Finset (Fin n)) ⟨k.val + 1, hk1⟩).val :=
        (subsetOrderEmb (Finset.univ : Finset (Fin n))).strictMono
          (show k < ⟨k.val + 1, hk1⟩ from Nat.lt_succ_self k.val)
      have hnext := ih ⟨k.val + 1, hk1⟩ (by dsimp only; omega)
      dsimp only at hnext
      omega
  exact le_antisymm (hge _ i rfl) (hle _ i rfl)

/-! ### Banded Query Proxy and Exact DP Refinement -/

/-- Set of all canonical upper-triangular pairs with both endpoints in `image e`. -/
def subsetPairs {n m : ℕ} (e : Fin m ↪ Fin n) : Finset (UpperPair n) :=
  (Finset.univ : Finset (UpperPair m)).image
    fun p ↦ QueryProg.pairOf (e p.1.1) (e p.1.2) (fun h ↦ p.2.ne (e.injective h))

/-- Membership characterization of `subsetPairs`. -/
theorem mem_subsetPairs {n m : ℕ} {e : Fin m ↪ Fin n} {r : UpperPair n} :
    r ∈ subsetPairs e ↔
      ∃ p : UpperPair m,
        QueryProg.pairOf (e p.1.1) (e p.1.2) (fun h ↦ p.2.ne (e.injective h)) = r := by
  simp [subsetPairs]

/-- Pairs `(i, j)` in `Fin m` with `i < j` and `j - i ≤ 2 * D`. -/
private def bandPairs (m D : ℕ) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap fun i ↦
    ((List.finRange m).filter fun j ↦ decide (i.val < j.val ∧ j.val - i.val ≤ 2 * D)).map
      fun j ↦ (i, j)

private theorem mem_bandPairs {m D : ℕ} {p : Fin m × Fin m} :
    p ∈ bandPairs m D ↔ p.1.val < p.2.val ∧ p.2.val - p.1.val ≤ 2 * D := by
  simp only [bandPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, hij, heq⟩
    have := Prod.mk.inj heq
    rw [← this.1, ← this.2]
    exact hij
  · intro hp
    exact ⟨p.1, p.2, hp, rfl⟩

private theorem length_bandPairs_le (m D : ℕ) :
    (bandPairs m D).length ≤ 2 * D * m ∧ (bandPairs m D).length ≤ m * m := by
  unfold bandPairs
  rw [List.length_flatMap]
  have hrow : ∀ i : Fin m,
      (((List.finRange m).filter fun j ↦
          decide (i.val < j.val ∧ j.val - i.val ≤ 2 * D)).map fun j ↦ (i, j)).length ≤
        min (2 * D) m := by
    intro i
    rw [List.length_map]
    refine le_min ?_ ?_
    · have hnd : ((List.finRange m).filter fun j ↦
          decide (i.val < j.val ∧ j.val - i.val ≤ 2 * D)).Nodup :=
        (List.nodup_finRange m).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hinj : Set.InjOn (fun j : Fin m ↦ j.val - (i.val + 1))
          (((List.finRange m).filter fun j ↦
            decide (i.val < j.val ∧ j.val - i.val ≤ 2 * D)).toFinset) := by
        intro j₁ hj₁ j₂ hj₂ heq
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq] at hj₁ hj₂
        dsimp only at heq
        exact Fin.ext (by omega)
      have hsub : (((List.finRange m).filter fun j ↦
            decide (i.val < j.val ∧ j.val - i.val ≤ 2 * D)).toFinset).image
            (fun j : Fin m ↦ j.val - (i.val + 1)) ⊆ Finset.range (2 * D) := by
        intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨j, hj, rfl⟩ := hv
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hj
        exact Finset.mem_range.mpr (by omega)
      calc _ = _ := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (2 * D)).card := Finset.card_le_card hsub
        _ = 2 * D := Finset.card_range _
    · exact (List.length_filter_le _ _).trans (by simp)
  have hsum_le : ∀ B : ℕ, (∀ i ∈ List.finRange m,
        (((List.finRange m).filter fun j ↦
          decide (i.val < j.val ∧ j.val - i.val ≤ 2 * D)).map fun j ↦ (i, j)).length ≤ B) →
      ((List.finRange m).map fun i ↦
        (((List.finRange m).filter fun j ↦
          decide (i.val < j.val ∧ j.val - i.val ≤ 2 * D)).map fun j ↦ (i, j)).length).sum ≤
        B * m := by
    intro B hB
    calc _ ≤ ((List.finRange m).map fun _ ↦ B).sum :=
          List.sum_le_sum fun i hi ↦ hB i hi
      _ = B * m := by simp [List.sum_replicate, mul_comm]
  exact ⟨hsum_le (2 * D) fun i _ ↦ (hrow i).trans (min_le_left _ _),
    hsum_le m fun i _ ↦ (hrow i).trans (min_le_right _ _)⟩

/-- Banded query matrix agreeing with `q.restrict e` on pairs within `π₀`-distance `≤ 2 * D` and
pointing forward in `π₀`-order outside the band. -/
def bandedQueryMatrix {n m : ℕ} (q : QueryMatrix n) (e : Fin m ↪ Fin n)
    (π₀ : Equiv.Perm (Fin m)) (D : ℕ) : QueryMatrix m where
  val u v :=
    if Int.natAbs ((π₀.symm u : ℤ) - (π₀.symm v : ℤ)) ≤ 2 * D then
      (q.restrict e).val u v
    else if π₀.symm u < π₀.symm v then 1 else -1
  antisymm u v := by
    have habs : Int.natAbs ((π₀.symm u : ℤ) - (π₀.symm v : ℤ)) =
        Int.natAbs ((π₀.symm v : ℤ) - (π₀.symm u : ℤ)) := by
      rw [← Int.natAbs_neg, neg_sub]
    rw [habs]
    by_cases h1 : Int.natAbs ((π₀.symm v : ℤ) - (π₀.symm u : ℤ)) ≤ 2 * D
    · simp only [h1, ↓reduceIte]
      exact (q.restrict e).antisymm u v
    · simp only [h1, ↓reduceIte]
      by_cases h2 : π₀.symm u < π₀.symm v
      · have h3 : ¬π₀.symm v < π₀.symm u := not_lt.mpr h2.le
        simp [h2, h3]
      · have hne : π₀.symm u ≠ π₀.symm v := fun heq ↦ by
          simp only [heq, sub_self, Int.natAbs_zero, Nat.zero_le, not_true_eq_false] at h1
        have h3 : π₀.symm v < π₀.symm u := lt_of_le_of_ne (not_lt.mp h2) hne.symm
        simp [h2, h3]
  pm_one u v huv := by
    split_ifs with h1 h2
    · exact (q.restrict e).pm_one u v huv
    · exact Or.inl rfl
    · exact Or.inr rfl

private def bandInit {m : ℕ} (π₀ : Equiv.Perm (Fin m)) (u v : Fin m) : ℤ :=
  if π₀.symm u < π₀.symm v then 1 else if π₀.symm v < π₀.symm u then -1 else 0

private def fillBandProg {n m : ℕ} (e : Fin m ↪ Fin n) (π₀ : Equiv.Perm (Fin m)) :
    List (Fin m × Fin m) → (Fin m → Fin m → ℤ) → QueryProg n (Fin m → Fin m → ℤ)
  | [], acc => .ret acc
  | (i, j) :: rest, acc =>
    .query (e (π₀ i)) (e (π₀ j)) fun z ↦
      fillBandProg e π₀ rest fun u v ↦
        if u = π₀ i ∧ v = π₀ j then z
        else if u = π₀ j ∧ v = π₀ i then -z
        else acc u v

private theorem fillBandProg_maxQueries {n m : ℕ} (e : Fin m ↪ Fin n) (π₀ : Equiv.Perm (Fin m)) :
    ∀ (l : List (Fin m × Fin m)) (acc : Fin m → Fin m → ℤ),
      (fillBandProg e π₀ l acc).maxQueries ≤ l.length := by
  intro l
  induction l with
  | nil => intro acc; simp [fillBandProg]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    intro acc
    unfold fillBandProg
    rw [QueryProg.maxQueries_query]
    have h1 := ih (fun u v ↦ if u = π₀ i ∧ v = π₀ j then 1
      else if u = π₀ j ∧ v = π₀ i then -1 else acc u v)
    have h2 := ih (fun u v ↦ if u = π₀ i ∧ v = π₀ j then -1
      else if u = π₀ j ∧ v = π₀ i then -(-1) else acc u v)
    have h3 := ih (fun u v ↦ if u = π₀ i ∧ v = π₀ j then 0
      else if u = π₀ j ∧ v = π₀ i then -0 else acc u v)
    simp only [List.length_cons]
    omega

private theorem fillBandProg_queriesIn {n m : ℕ} (e : Fin m ↪ Fin n) (π₀ : Equiv.Perm (Fin m)) :
    ∀ (l : List (Fin m × Fin m)), (∀ p ∈ l, p.1 < p.2) →
      ∀ acc, QueryProg.QueriesIn (subsetPairs e) (fillBandProg e π₀ l acc) := by
  intro l
  induction l with
  | nil => intro _ acc; exact QueryProg.queriesIn_ret _ _
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    intro hlt acc
    unfold fillBandProg
    have hij : i < j := hlt (i, j) (List.mem_cons_self ..)
    have hne : e (π₀ i) ≠ e (π₀ j) := fun h ↦ hij.ne (π₀.injective (e.injective h))
    refine QueryProg.queriesIn_query ⟨hne, ?_⟩ fun _ ↦
      ih (fun r hr ↦ hlt r (List.mem_cons_of_mem _ hr)) _
    simp only [subsetPairs, Finset.mem_image, Finset.mem_univ, true_and]
    by_cases hord : π₀ i < π₀ j
    · refine ⟨⟨(π₀ i, π₀ j), hord⟩, rfl⟩
    · have hgt : π₀ j < π₀ i :=
        lt_of_le_of_ne (not_lt.mp hord) (fun h ↦ hij.ne (π₀.injective h).symm)
      refine ⟨⟨(π₀ j, π₀ i), hgt⟩, ?_⟩
      rw [QueryProg.pairOf_eq_iff]
      exact Or.inr ⟨rfl, rfl⟩

private theorem fillBandProg_run {n m : ℕ} (q : QueryMatrix n) (e : Fin m ↪ Fin n)
    (π₀ : Equiv.Perm (Fin m)) :
    ∀ (l : List (Fin m × Fin m)), (∀ p ∈ l, p.1 < p.2) →
      ∀ (acc : Fin m → Fin m → ℤ) (u v : Fin m),
        (fillBandProg e π₀ l acc).run q u v =
          if (π₀.symm u, π₀.symm v) ∈ l ∨ (π₀.symm v, π₀.symm u) ∈ l then
            (q.restrict e).val u v
          else acc u v := by
  intro l
  induction l with
  | nil => intro _ acc u v; simp [fillBandProg]
  | cons p rest ih =>
    rcases p with ⟨i, j⟩
    intro hlt acc u v
    unfold fillBandProg
    rw [QueryProg.run_query, ih (fun r hr ↦ hlt r (List.mem_cons_of_mem _ hr))]
    have hij : i < j := hlt (i, j) (List.mem_cons_self ..)
    by_cases hrest : (π₀.symm u, π₀.symm v) ∈ rest ∨ (π₀.symm v, π₀.symm u) ∈ rest
    · have hmem : (π₀.symm u, π₀.symm v) ∈ (i, j) :: rest ∨
          (π₀.symm v, π₀.symm u) ∈ (i, j) :: rest :=
        hrest.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      simp only [hrest, hmem, ↓reduceIte]
    · simp only [hrest, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
      by_cases huv : u = π₀ i ∧ v = π₀ j
      · rcases huv with ⟨rfl, rfl⟩
        simp [QueryMatrix.restrict_val]
      · by_cases hvu : u = π₀ j ∧ v = π₀ i
        · rcases hvu with ⟨rfl, rfl⟩
          simp only [huv, ↓reduceIte, and_self, Equiv.symm_apply_apply, true_or, or_true,
            QueryMatrix.restrict_val]
          exact (q.antisymm (e (π₀ j)) (e (π₀ i))).symm
        · have hnot : ¬((π₀.symm u = i ∧ π₀.symm v = j ∨ (π₀.symm u, π₀.symm v) ∈ rest) ∨
              (π₀.symm v = i ∧ π₀.symm u = j ∨ (π₀.symm v, π₀.symm u) ∈ rest)) := by
            push Not at hrest ⊢
            refine ⟨⟨fun h1 h2 ↦ huv ⟨by rw [← h1, Equiv.apply_symm_apply],
              by rw [← h2, Equiv.apply_symm_apply]⟩, hrest.1⟩,
              ⟨fun h1 h2 ↦ hvu ⟨by rw [← h2, Equiv.apply_symm_apply],
                by rw [← h1, Equiv.apply_symm_apply]⟩, hrest.2⟩⟩
          simp [huv, hvu, hnot]

/-- Coerce a raw matrix `M : Fin m → Fin m → ℤ` to a valid `QueryMatrix m` (preserving it whenever
`M` is already antisymmetric and `±1` off-diagonal). -/
private def toQueryMatrix {m : ℕ} (M : Fin m → Fin m → ℤ) : QueryMatrix m where
  val u v :=
    if u < v then (if M u v = -1 then -1 else 1)
    else if v < u then (if M v u = -1 then 1 else -1)
    else 0
  antisymm u v := by
    by_cases h1 : u < v
    · have h2 : ¬v < u := not_lt.mpr h1.le
      simp only [h1, h2, ↓reduceIte]
      split_ifs <;> ring
    · by_cases h2 : v < u
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> ring
      · simp [h1, h2]
  pm_one u v huv := by
    by_cases h1 : u < v
    · simp only [h1, ↓reduceIte]
      split_ifs <;> simp
    · have h2 : v < u := lt_of_le_of_ne (not_lt.mp h1) huv.symm
      simp only [h1, h2, ↓reduceIte]
      split_ifs <;> simp

private theorem toQueryMatrix_eq {m : ℕ} (q : QueryMatrix m) :
    toQueryMatrix q.val = q := by
  ext u v
  unfold toQueryMatrix
  dsimp only
  by_cases h1 : u < v
  · simp only [h1, ↓reduceIte]
    rcases q.pm_one u v h1.ne with h | h <;> simp [h]
  · by_cases h2 : v < u
    · simp only [h1, h2, ↓reduceIte]
      have hanti := q.antisymm v u
      rcases q.pm_one v u h2.ne with h | h
      · simp only [h, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]; omega
      · simp only [h, ↓reduceIte]; omega
    · have heq : u = v := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst heq
      simp

/-- Query program computing `bandedQueryMatrix q e π₀ D` in `≤ min (2 * D * m) (m * m)` queries. -/
def bandedQueryProg {n m : ℕ} (e : Fin m ↪ Fin n) (π₀ : Equiv.Perm (Fin m)) (D : ℕ) :
    QueryProg n (QueryMatrix m) :=
  (fillBandProg e π₀ (bandPairs m D) (bandInit π₀)).map toQueryMatrix

theorem bandedQueryProg_maxQueries_le {n m : ℕ} (e : Fin m ↪ Fin n)
    (π₀ : Equiv.Perm (Fin m)) (D : ℕ) :
    (bandedQueryProg e π₀ D).maxQueries ≤ 2 * D * m ∧
    (bandedQueryProg e π₀ D).maxQueries ≤ m * m := by
  unfold bandedQueryProg
  rw [QueryProg.maxQueries_map]
  have h1 := fillBandProg_maxQueries e π₀ (bandPairs m D) (bandInit π₀)
  have h2 := length_bandPairs_le m D
  exact ⟨h1.trans h2.1, h1.trans h2.2⟩

theorem bandedQueryProg_queriesIn {n m : ℕ} (e : Fin m ↪ Fin n)
    (π₀ : Equiv.Perm (Fin m)) (D : ℕ) :
    QueryProg.QueriesIn (subsetPairs e) (bandedQueryProg e π₀ D) := by
  unfold bandedQueryProg
  refine QueryProg.QueriesIn.map _ (fillBandProg_queriesIn e π₀ (bandPairs m D) ?_ _)
  intro p hp
  exact (mem_bandPairs.mp hp).1

theorem bandedQueryProg_run {n m : ℕ} (q : QueryMatrix n) (e : Fin m ↪ Fin n)
    (π₀ : Equiv.Perm (Fin m)) (D : ℕ) :
    (bandedQueryProg e π₀ D).run q = bandedQueryMatrix q e π₀ D := by
  unfold bandedQueryProg
  rw [QueryProg.run_map]
  have hfn : (fillBandProg e π₀ (bandPairs m D) (bandInit π₀)).run q =
      (bandedQueryMatrix q e π₀ D).val := by
    funext u v
    rw [fillBandProg_run q e π₀ (bandPairs m D) (fun p hp ↦ (mem_bandPairs.mp hp).1)]
    unfold bandedQueryMatrix bandInit
    dsimp only
    by_cases huv : u = v
    · subst huv
      have hnot : ¬((π₀.symm u, π₀.symm u) ∈ bandPairs m D ∨
          (π₀.symm u, π₀.symm u) ∈ bandPairs m D) := by
        simp [mem_bandPairs]
      simp
    · have hiff : ((π₀.symm u, π₀.symm v) ∈ bandPairs m D ∨
            (π₀.symm v, π₀.symm u) ∈ bandPairs m D) ↔
          Int.natAbs ((π₀.symm u : ℤ) - (π₀.symm v : ℤ)) ≤ 2 * D := by
        simp only [mem_bandPairs]
        have hne : (π₀.symm u).val ≠ (π₀.symm v).val := fun h ↦ huv (π₀.symm.injective (Fin.ext h))
        omega
      by_cases hband : Int.natAbs ((π₀.symm u : ℤ) - (π₀.symm v : ℤ)) ≤ 2 * D
      · simp [hiff.mpr hband, hband]
      · have hnot : ¬((π₀.symm u, π₀.symm v) ∈ bandPairs m D ∨
            (π₀.symm v, π₀.symm u) ∈ bandPairs m D) := mt hiff.mp hband
        simp only [hnot, hband, ↓reduceIte]
        by_cases hlt : π₀.symm u < π₀.symm v
        · simp [hlt]
        · have hgt : π₀.symm v < π₀.symm u :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ huv (π₀.symm.injective h.symm))
          simp [hlt, hgt]
  rw [hfn, toQueryMatrix_eq]

/-- **Score invariance of the banded matrix on `D`-close permutations**: for any `π` with
`posDisplacement π₀ π ≤ D`, the score difference `score q π - score q π₀` coincides identically
with `score (bandedQueryMatrix q e π₀ D) π - score (bandedQueryMatrix q e π₀ D) π₀`. -/
theorem score_bandedQueryMatrix_sub_eq {n m : ℕ} (q : QueryMatrix n) (e : Fin m ↪ Fin n)
    (π₀ π : Equiv.Perm (Fin m)) (D : ℕ) (hdisp : posDisplacement π₀ π ≤ D) :
    score (q.restrict e) π₀ - score (q.restrict e) π =
      score (bandedQueryMatrix q e π₀ D) π₀ - score (bandedQueryMatrix q e π₀ D) π := by
  let τ : Equiv.Perm (Fin m) := π₀.symm * π
  have hτ_k : IsKClose D τ := posDisplacement_le_iff_isKClose.mp (posDisplacement_comm π₀ π ▸ hdisp)
  have hτ_symm : IsKClose D τ.symm := isKClose_symm_iff.mpr hτ_k
  have hrelabel_one : ∀ q' : QueryMatrix m, score (q'.relabel π₀) 1 = score q' π₀ := fun q' ↦ by
    rw [score_relabel, mul_one]
  have hrelabel_τ : ∀ q' : QueryMatrix m, score (q'.relabel π₀) τ = score q' π := fun q' ↦ by
    rw [score_relabel]
    have hmul : π₀ * τ = π := by ext i; simp [τ]
    rw [hmul]
  rw [← hrelabel_one (q.restrict e), ← hrelabel_τ (q.restrict e),
    ← hrelabel_one (bandedQueryMatrix q e π₀ D), ← hrelabel_τ (bandedQueryMatrix q e π₀ D),
    score_one_sub_score, score_one_sub_score]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mem_inversions] at hp
  have ha := hτ_symm.apply p.1
  have hb := hτ_symm.apply p.2
  have hdiff : Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)) ≤ 2 * D := by omega
  simp only [QueryMatrix.relabel_val, bandedQueryMatrix, Equiv.symm_apply_apply, hdiff, ↓reduceIte]

/-- Banded DP refinement program: queries only pairs within `π₀`-distance `2 * D` and runs
`dpDecompMax` with radius `D` on the relabeled banded matrix. -/
noncomputable def bandedRefineProg {n m : ℕ} (e : Fin m ↪ Fin n)
    (π₀ : Equiv.Perm (Fin m)) (D : ℕ) : QueryProg n (Equiv.Perm (Fin m)) :=
  (bandedQueryProg e π₀ D).map fun qB ↦
    π₀ * dpDecompMax (decomposition_score (qB.relabel π₀)) D

theorem bandedRefineProg_maxQueries_le {n m : ℕ} (e : Fin m ↪ Fin n)
    (π₀ : Equiv.Perm (Fin m)) (D : ℕ) :
    (bandedRefineProg e π₀ D).maxQueries ≤ 2 * D * m ∧
    (bandedRefineProg e π₀ D).maxQueries ≤ m * m := by
  unfold bandedRefineProg
  rw [QueryProg.maxQueries_map]
  exact bandedQueryProg_maxQueries_le e π₀ D

theorem bandedRefineProg_queriesIn {n m : ℕ} (e : Fin m ↪ Fin n)
    (π₀ : Equiv.Perm (Fin m)) (D : ℕ) :
    QueryProg.QueriesIn (subsetPairs e) (bandedRefineProg e π₀ D) :=
  QueryProg.QueriesIn.map _ (bandedQueryProg_queriesIn e π₀ D)

/-- **Exact optimality of banded DP refinement**: if `q.restrict e` admits an `s`-optimal
permutation `π*` within displacement `D` of `π₀`, then `(bandedRefineProg e π₀ D).run q` is
globally `s`-optimal for `q.restrict e`. -/
theorem bandedRefineProg_isSOptimal {n m : ℕ} (q : QueryMatrix n) (e : Fin m ↪ Fin n)
    (π₀ : Equiv.Perm (Fin m)) (D : ℕ)
    (hclose : ∃ πStar : Equiv.Perm (Fin m), IsSOptimal (q.restrict e) πStar ∧
      posDisplacement π₀ πStar ≤ D) :
    IsSOptimal (q.restrict e) ((bandedRefineProg e π₀ D).run q) := by
  obtain ⟨πStar, hopt, hdispStar⟩ := hclose
  unfold bandedRefineProg
  rw [QueryProg.run_map, bandedQueryProg_run]
  set qB := bandedQueryMatrix q e π₀ D
  set τ_dp := dpDecompMax (decomposition_score (qB.relabel π₀)) D
  have hdp_k : IsKClose D τ_dp := dpDecompMax_isKClose _ D
  have hdisp_out : posDisplacement π₀ (π₀ * τ_dp) ≤ D := by
    rw [posDisplacement_comm, posDisplacement_le_iff_isKClose]
    have hmul : π₀.symm * (π₀ * τ_dp) = τ_dp := by ext i; simp
    rw [hmul]
    exact hdp_k
  have hstar_k : IsKClose D (π₀.symm * πStar) :=
    posDisplacement_le_iff_isKClose.mp (posDisplacement_comm π₀ πStar ▸ hdispStar)
  have hdp_ge : score (qB.relabel π₀) (π₀.symm * πStar) ≤ score (qB.relabel π₀) τ_dp :=
    dpDecompMax_ge_of_isKClose (decomposition_score (qB.relabel π₀)) D hstar_k
  have hscore_star : score (qB.relabel π₀) (π₀.symm * πStar) = score qB πStar := by
    rw [score_relabel]
    have hmul : π₀ * (π₀.symm * πStar) = πStar := by ext i; simp
    rw [hmul]
  have hscore_out : score (qB.relabel π₀) τ_dp = score qB (π₀ * τ_dp) :=
    score_relabel qB π₀ τ_dp
  rw [hscore_star, hscore_out] at hdp_ge
  have hinv_star := score_bandedQueryMatrix_sub_eq q e π₀ πStar D hdispStar
  have hinv_out := score_bandedQueryMatrix_sub_eq q e π₀ (π₀ * τ_dp) D hdisp_out
  have hdp_ge' : score (bandedQueryMatrix q e π₀ D) πStar ≤
      score (bandedQueryMatrix q e π₀ D) (π₀ * τ_dp) := hdp_ge
  have hge_star : score (q.restrict e) πStar ≤ score (q.restrict e) (π₀ * τ_dp) := by omega
  rw [isSOptimal_iff]
  intro τ
  exact (hopt.le τ).trans hge_star

/-! ### Independent `Bernoulli(1/2)` Subsampling Chain and Concentration -/

/-- Coin-flip space `Fin n → Fin K → Bool` for generating a nested subsampling chain. -/
abbrev CoinSpace (n K : ℕ) := Fin n → Fin K → Bool

/-- Uniform probability measure on `CoinSpace n K` via `Cslib.Probability.PMF.uniformOfFintype`. -/
noncomputable def coinMeasure (n K : ℕ) : Measure (CoinSpace n K) :=
  (Cslib.Probability.PMF.uniformOfFintype (CoinSpace n K)).toMeasure

theorem coinMeasure_isProb (n K : ℕ) : IsProbabilityMeasure (coinMeasure n K) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Level-`t` subsampled set `S_t(c) = {x : Fin n | ∀ r ≥ t, c x r = true}`. -/
def subSet {n K : ℕ} (c : CoinSpace n K) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ ∀ r : Fin K, t ≤ r.val → c x r = true

theorem subSet_mono {n K : ℕ} (c : CoinSpace n K) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    subSet c t₁ ⊆ subSet c t₂ := by
  intro x hx
  simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro r hr
  exact hx r (hle.trans hr)

theorem subSet_top {n K : ℕ} (c : CoinSpace n K) {t : ℕ} (ht : K ≤ t) :
    subSet c t = Finset.univ := by
  ext x
  simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  intro r hr
  have := r.isLt
  omega

/-- Exact finite-counting formula for `(coinMeasure n K).real` on any decidable event. -/
theorem coinMeasure_real_eq {n K : ℕ} (P : CoinSpace n K → Prop) [DecidablePred P] :
    (coinMeasure n K).real {c | P c} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (CoinSpace n K) : ℝ) := by
  have h1 := Cslib.Probability.PMF.toMeasure_uniformOfFintype (α := CoinSpace n K)
    (event := {c | P c}) MeasurableSet.of_discrete
  change ((coinMeasure n K) {c | P c}).toReal = _
  rw [coinMeasure, h1, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]
  rfl

private theorem card_coinRow_tail (K t : ℕ) (ht : t ≤ K) :
    ((Finset.univ : Finset (Fin K → Bool)).filter fun v ↦
      ∀ r : Fin K, t ≤ r.val → v r = true).card = 2 ^ t := by
  let e : {v : Fin K → Bool // ∀ r : Fin K, t ≤ r.val → v r = true} ≃ (Fin t → Bool) :=
    { toFun := fun ⟨v, _⟩ i ↦ v ⟨i.val, by omega⟩
      invFun := fun f ↦
        ⟨fun r ↦ if hr : r.val < t then f ⟨r.val, hr⟩ else true, fun r hr ↦ by
          have hnot : ¬r.val < t := by omega
          simp [hnot]⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext; funext r
        by_cases hr : r.val < t
        · simp [hr]
        · simp [hr, hv r (by omega)]
      right_inv := fun f ↦ by
        funext i; simp [i.isLt] }
  have hcard1 := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard1
  exact hcard1

/-- **Upper-tail Chernoff bound for `|(subSet c t)|`**: letting `μ_t = n * (1/2)^(K - t)`,
`Pr[|(subSet c t)| > 4 * μ_t] ≤ exp(-μ_t)`. -/
theorem coinMeasure_card_subSet_gt_le {n K t : ℕ} (ht : t ≤ K) :
    let μt : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ (K - t)
    (coinMeasure n K).real {c | 4 * μt < ((subSet c t).card : ℝ)} ≤ Real.exp (-μt) := by
  intro μt
  let Bad := (Finset.univ : Finset (CoinSpace n K)).filter fun c ↦
    4 * μt < ((subSet c t).card : ℝ)
  have hcard_pos : (0 : ℝ) < (Fintype.card (CoinSpace n K) : ℝ) := by positivity
  have hcard_eq : (Fintype.card (CoinSpace n K) : ℝ) = ((2 : ℝ) ^ K) ^ n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  -- Exact MGF `∑ c, 2 ^ |(subSet c t)| = (2^K + 2^t)^n`.
  have hmgf : ∑ c : CoinSpace n K, (2 : ℝ) ^ (subSet c t).card =
      ((2 : ℝ) ^ K + (2 : ℝ) ^ t) ^ n := by
    have hterm : ∀ c : CoinSpace n K, (2 : ℝ) ^ (subSet c t).card =
        ∏ x : Fin n, if ∀ r : Fin K, t ≤ r.val → c x r = true then (2 : ℝ) else 1 := by
      intro c
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_x : Fin n) (v : Fin K → Bool) ↦
      if ∀ r : Fin K, t ≤ r.val → v r = true then (2 : ℝ) else 1)]
    have hrow : ∀ _x : Fin n,
        (∑ v : Fin K → Bool,
          if ∀ r : Fin K, t ≤ r.val → v r = true then (2 : ℝ) else 1) =
        (2 : ℝ) ^ K + (2 : ℝ) ^ t := by
      intro _
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      set S := (Finset.univ : Finset (Fin K → Bool)).filter
        fun v ↦ ∀ r : Fin K, t ≤ r.val → v r = true
      have hS : (S.card : ℝ) = (2 : ℝ) ^ t := by exact_mod_cast card_coinRow_tail K t ht
      have hSc : ((Finset.univ.filter fun v : Fin K → Bool ↦
            ¬∀ r : Fin K, t ≤ r.val → v r = true).card : ℝ) =
          (2 : ℝ) ^ K - (2 : ℝ) ^ t := by
        have hsum_card := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin K → Bool)))
          (p := fun v ↦ ∀ r : Fin K, t ≤ r.val → v r = true)
        have htot : ((Finset.univ : Finset (Fin K → Bool)).card : ℝ) = (2 : ℝ) ^ K := by
          simp
        have hcast : (S.card : ℝ) + ((Finset.univ.filter fun v : Fin K → Bool ↦
              ¬∀ r : Fin K, t ≤ r.val → v r = true).card : ℝ) = (2 : ℝ) ^ K := by
          rw [← htot]; exact_mod_cast hsum_card
        linarith
      rw [hS, hSc]
      ring
    rw [Finset.prod_congr rfl fun x _ ↦ hrow x, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have havg : (∑ c : CoinSpace n K, (2 : ℝ) ^ (subSet c t).card) /
      (Fintype.card (CoinSpace n K) : ℝ) ≤ Real.exp μt := by
    rw [hmgf, hcard_eq, ← div_pow]
    have hbase : ((2 : ℝ) ^ K + (2 : ℝ) ^ t) / (2 : ℝ) ^ K = 1 + (1 / 2 : ℝ) ^ (K - t) := by
      have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
      have hpow : (2 : ℝ) ^ t / (2 : ℝ) ^ K = (1 / 2 : ℝ) ^ (K - t) := by
        rw [one_div, inv_pow]
        conv_lhs => rw [show K = t + (K - t) by omega, pow_add]
        have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
        have h2d : (2 : ℝ) ^ (K - t) ≠ 0 := by positivity
        field_simp
      rw [add_div, div_self h2K, hpow]
    rw [hbase]
    calc (1 + (1 / 2 : ℝ) ^ (K - t)) ^ n
        ≤ (Real.exp ((1 / 2 : ℝ) ^ (K - t))) ^ n :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ (K - t))]) n
      _ = Real.exp μt := by rw [← Real.exp_nat_mul]
  -- On `Bad`, `2 ^ card ≥ exp (2 * μt)` since `Real.exp (1 / 2) ≤ 2`.
  have hexp_half_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hexp_half_le
  have hmarkov : Real.exp (2 * μt) * (Bad.card : ℝ) ≤
      ∑ c : CoinSpace n K, (2 : ℝ) ^ (subSet c t).card := by
    calc Real.exp (2 * μt) * (Bad.card : ℝ)
        = ∑ _c ∈ Bad, Real.exp (2 * μt) := by simp [mul_comm]
      _ ≤ ∑ c ∈ Bad, (2 : ℝ) ^ (subSet c t).card := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          have hgt : 4 * μt < ((subSet c t).card : ℝ) := (Finset.mem_filter.mp hc).2
          have hμ_nn : 0 ≤ μt := by positivity
          calc Real.exp (2 * μt)
              ≤ Real.exp (Real.log 2 * ((subSet c t).card : ℝ)) := by
                refine Real.exp_le_exp.mpr ?_
                nlinarith
            _ = (2 : ℝ) ^ (subSet c t).card := by
                rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ ∑ c : CoinSpace n K, (2 : ℝ) ^ (subSet c t).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  rw [coinMeasure_real_eq]
  change (Bad.card : ℝ) / (Fintype.card (CoinSpace n K) : ℝ) ≤ Real.exp (-μt)
  rw [Real.exp_neg]
  have hexp_pos : 0 < Real.exp (2 * μt) := Real.exp_pos _
  have h1 : (Bad.card : ℝ) / (Fintype.card (CoinSpace n K) : ℝ) ≤
      Real.exp μt / Real.exp (2 * μt) := by
    rw [le_div_iff₀ hexp_pos, div_mul_eq_mul_div, div_le_iff₀ hcard_pos]
    calc (Bad.card : ℝ) * Real.exp (2 * μt)
        = Real.exp (2 * μt) * (Bad.card : ℝ) := mul_comm _ _
      _ ≤ ∑ c : CoinSpace n K, (2 : ℝ) ^ (subSet c t).card := hmarkov
      _ ≤ Real.exp μt * (Fintype.card (CoinSpace n K) : ℝ) := (div_le_iff₀ hcard_pos).mp havg
  calc (Bad.card : ℝ) / (Fintype.card (CoinSpace n K) : ℝ)
      ≤ Real.exp μt / Real.exp (2 * μt) := h1
    _ = (Real.exp μt)⁻¹ := by
        rw [show (2 : ℝ) * μt = μt + μt by ring, Real.exp_add,
          div_mul_eq_div_div, div_self (Real.exp_pos _).ne', one_div]

/-- `HasSparseInterval σStar c t L` holds if some contiguous `σStar`-block of `L` elements inside
`subSet c (t + 1)` has at most `L / 4` elements surviving into `subSet c t`. -/
def HasSparseInterval {n K : ℕ} (σStar : Equiv.Perm (Fin n)) (c : CoinSpace n K)
    (t L : ℕ) : Prop :=
  ∃ (a : ℕ) (ha : a + L ≤ (subSet c (t + 1)).card),
    ((Finset.univ : Finset (Fin L)).filter fun r ↦
      subsetOrderEmb (subSet c (t + 1))
        (inducedPerm σStar (subSet c (t + 1)) ⟨a + r.val, by omega⟩) ∈ subSet c t).card ≤ L / 4

/-- Characterization of `HasSparseInterval`. -/
theorem hasSparseInterval_iff {n K : ℕ} {σStar : Equiv.Perm (Fin n)} {c : CoinSpace n K}
    {t L : ℕ} :
    HasSparseInterval σStar c t L ↔
      ∃ (a : ℕ) (ha : a + L ≤ (subSet c (t + 1)).card),
        ((Finset.univ : Finset (Fin L)).filter fun r ↦
          subsetOrderEmb (subSet c (t + 1))
            (inducedPerm σStar (subSet c (t + 1)) ⟨a + r.val, by omega⟩) ∈ subSet c t).card ≤
          L / 4 := by
  rfl

private theorem binom_lower_quarter_le {n : ℕ} (I : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin n → Bool)).filter fun f ↦
        (I.filter fun x ↦ f x = true).card ≤ I.card / 4).card : ℝ) / (2 : ℝ) ^ n ≤
      Real.exp (-(I.card : ℝ) / 16) := by
  let L := I.card
  let Bad := (Finset.univ : Finset (Fin n → Bool)).filter fun f ↦
    (I.filter fun x ↦ f x = true).card ≤ L / 4
  -- Exact MGF `∑ f : Fin n → Bool, (1/2) ^ |{x ∈ I | f x = true}| = (3/2)^L * 2^(n - L)`.
  have hmgf : ∑ f : Fin n → Bool, (1 / 2 : ℝ) ^ (I.filter fun x ↦ f x = true).card =
      (3 / 4 : ℝ) ^ L * (2 : ℝ) ^ n := by
    have hterm : ∀ f : Fin n → Bool, (1 / 2 : ℝ) ^ (I.filter fun x ↦ f x = true).card =
        ∏ x : Fin n, if x ∈ I then (if f x = true then (1 / 2 : ℝ) else 1) else 1 := by
      intro f
      rw [← Finset.prod_filter (s := Finset.univ) (p := fun x ↦ x ∈ I)]
      have hfilt : (Finset.univ : Finset (Fin n)).filter (fun x ↦ x ∈ I) = I := by ext x; simp
      rw [hfilt, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (x : Fin n) (b : Bool) ↦
      if x ∈ I then (if b = true then (1 / 2 : ℝ) else 1) else 1)]
    have hfac : ∀ x : Fin n,
        (∑ b : Bool, if x ∈ I then (if b = true then (1 / 2 : ℝ) else 1) else 1) =
        if x ∈ I then (3 / 2 : ℝ) else 2 := by
      intro x
      by_cases hx : x ∈ I
      · simp only [hx, ↓reduceIte, Fintype.sum_bool]; norm_num
      · simp only [hx, ↓reduceIte, Fintype.sum_bool]; norm_num
    simp_rw [hfac]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcard_in : ((Finset.univ : Finset (Fin n)).filter fun x ↦ x ∈ I).card = L := by
      have : (Finset.univ : Finset (Fin n)).filter (fun x ↦ x ∈ I) = I := by ext x; simp
      rw [this]
    have hcard_out : ((Finset.univ : Finset (Fin n)).filter fun x ↦ x ∉ I).card = n - L := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun x ↦ x ∈ I)
      rw [hcard_in, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hLn : L ≤ n := by
      calc L = I.card := rfl
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
        _ = n := Fintype.card_fin n
    rw [hcard_in, hcard_out]
    calc (3 / 2 : ℝ) ^ L * (2 : ℝ) ^ (n - L)
        = (3 / 4 : ℝ) ^ L * (2 : ℝ) ^ L * (2 : ℝ) ^ (n - L) := by
          rw [← mul_pow]; norm_num
      _ = (3 / 4 : ℝ) ^ L * ((2 : ℝ) ^ L * (2 : ℝ) ^ (n - L)) := by ring
      _ = (3 / 4 : ℝ) ^ L * (2 : ℝ) ^ n := by rw [← pow_add, Nat.add_sub_of_le hLn]
  -- On `Bad`, `(1/2)^(L/4) ≤ (1/2)^card`.
  have hmarkov : (1 / 2 : ℝ) ^ (L / 4) * (Bad.card : ℝ) ≤ (3 / 4 : ℝ) ^ L * (2 : ℝ) ^ n := by
    rw [← hmgf]
    calc (1 / 2 : ℝ) ^ (L / 4) * (Bad.card : ℝ)
        = ∑ _f ∈ Bad, (1 / 2 : ℝ) ^ (L / 4) := by simp [mul_comm]
      _ ≤ ∑ f ∈ Bad, (1 / 2 : ℝ) ^ (I.filter fun x ↦ f x = true).card := by
          refine Finset.sum_le_sum fun f hf ↦ ?_
          have hle : (I.filter fun x ↦ f x = true).card ≤ L / 4 := (Finset.mem_filter.mp hf).2
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      _ ≤ ∑ f : Fin n → Bool, (1 / 2 : ℝ) ^ (I.filter fun x ↦ f x = true).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  -- Algebraic bound: `2^(L/4) * (3/4)^L ≤ exp(-L / 16)`.
  have h81_le : (81 / 128 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by
    have h4 : Real.exp (1 / 4 : ℝ) ^ 4 ≤ (128 / 81 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    have hexp_le : Real.exp (1 / 4 : ℝ) ≤ 128 / 81 := by
      by_contra hgt
      push Not at hgt
      have hpow : (128 / 81 : ℝ) ^ 4 < Real.exp (1 / 4 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.exp_neg, ← one_div,
      le_div_iff₀ (Real.exp_pos _)]
    linarith
  have h2pow_le : (2 : ℝ) ^ (L / 4) * (3 / 4 : ℝ) ^ L ≤ Real.exp (-(L : ℝ) / 16) := by
    have h4_le : ((2 : ℝ) ^ (L / 4) * (3 / 4 : ℝ) ^ L) ^ 4 ≤ Real.exp (-(L : ℝ) / 16) ^ 4 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
      have h4q : 4 * (L / 4) ≤ L := Nat.mul_div_le L 4
      have hpow2 : (2 : ℝ) ^ (L / 4 * 4) ≤ (2 : ℝ) ^ L :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ (L / 4 * 4) * (3 / 4 : ℝ) ^ (L * 4)
          ≤ (2 : ℝ) ^ L * ((3 / 4 : ℝ) ^ 4) ^ L := by
            rw [show (3 / 4 : ℝ) ^ (L * 4) = ((3 / 4 : ℝ) ^ 4) ^ L by rw [mul_comm, pow_mul]]
            exact mul_le_mul_of_nonneg_right hpow2
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ (3 / 4) ^ 4) L)
        _ = (81 / 128 : ℝ) ^ L := by rw [← mul_pow]; norm_num
        _ ≤ Real.exp (-1 / 4 : ℝ) ^ L := pow_le_pow_left₀ (by norm_num) h81_le L
        _ = Real.exp (4 * (-(L : ℝ) / 16)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    by_contra hgt
    push Not at hgt
    have h4lt := pow_lt_pow_left₀ hgt (Real.exp_pos _).le (by norm_num : 4 ≠ 0)
    linarith
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiv : (Bad.card : ℝ) / (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (L / 4) * (3 / 4 : ℝ) ^ L := by
    rw [div_le_iff₀ h2n_pos]
    have hmul := mul_le_mul_of_nonneg_left hmarkov (show (0 : ℝ) ≤ (2 : ℝ) ^ (L / 4) by positivity)
    have hcancel : (2 : ℝ) ^ (L / 4) * ((1 / 2 : ℝ) ^ (L / 4) * (Bad.card : ℝ)) =
        (Bad.card : ℝ) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    linarith
  exact hdiv.trans h2pow_le

/-- **Lower-tail interval-density Chernoff bound**: for any `t < K` and `L ≥ 1`,
`Pr[HasSparseInterval σStar c t L] ≤ n * exp(-L / 16)`. -/
theorem coinMeasure_hasSparseInterval_le {n K t L : ℕ} (σStar : Equiv.Perm (Fin n))
    (ht : t < K) (hL : 1 ≤ L) :
    (coinMeasure n K).real {c | HasSparseInterval σStar c t L} ≤
      (n : ℝ) * Real.exp (-(L : ℝ) / 16) := by
  classical
  -- Split `CoinSpace n K ≃ (Fin n → Bool) × (Fin n → {r : Fin K // r.val ≠ t} → Bool)`.
  let RestType := Fin n → {r : Fin K // r.val ≠ t} → Bool
  let merge : (Fin n → Bool) × RestType → CoinSpace n K := fun ⟨col, rest⟩ x r ↦
    if hr : r.val = t then col x else rest x ⟨r, hr⟩
  let split : CoinSpace n K → (Fin n → Bool) × RestType := fun c ↦
    (fun x ↦ c x ⟨t, ht⟩, fun x r ↦ c x r.1)
  let eSplit : (Fin n → Bool) × RestType ≃ CoinSpace n K :=
    { toFun := merge
      invFun := split
      left_inv := fun ⟨col, rest⟩ ↦ Prod.ext
        (funext fun x ↦ by simp [split, merge])
        (funext fun x ↦ funext fun ⟨r, hr⟩ ↦ by simp [split, merge, hr])
      right_inv := fun c ↦ funext fun x ↦ funext fun r ↦ by
        dsimp only [merge, split]
        split_ifs with hr
        · congr 1; exact Fin.ext hr.symm
        · rfl }
  -- `subSet (merge (col, rest)) (t + 1)` depends only on `rest`.
  have hS1_indep : ∀ (col₁ col₂ : Fin n → Bool) (rest : RestType),
      subSet (merge (col₁, rest)) (t + 1) = subSet (merge (col₂, rest)) (t + 1) := by
    intro col₁ col₂ rest
    ext x
    simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and, merge]
    refine forall_congr' fun r ↦ imp_congr_right fun hr ↦ ?_
    have hne : r.val ≠ t := by omega
    simp [hne]
  -- For `x ∈ subSet (merge (col, rest)) (t + 1)`, membership in level `t` is just `col x = true`.
  have hSt_iff : ∀ (col : Fin n → Bool) (rest : RestType) {x : Fin n},
      x ∈ subSet (merge (col, rest)) (t + 1) →
      (x ∈ subSet (merge (col, rest)) t ↔ col x = true) := by
    intro col rest x hx
    simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    constructor
    · intro h
      have ht' := h ⟨t, ht⟩ le_rfl
      simpa [merge] using ht'
    · intro hcol r hr
      by_cases hrt : r.val = t
      · simp [merge, hrt, hcol]
      · exact hx r (by omega)
  -- For any fixed `rest`, bound the number of `col` making `HasSparseInterval` true.
  have hper_rest : ∀ rest : RestType,
      (((Finset.univ : Finset (Fin n → Bool)).filter fun col ↦
          HasSparseInterval σStar (merge (col, rest)) t L).card : ℝ) ≤
        (n : ℝ) * Real.exp (-(L : ℝ) / 16) * (2 : ℝ) ^ n := by
    intro rest
    let S₁ : Finset (Fin n) := subSet (merge (fun _ ↦ false, rest)) (t + 1)
    let Iof (a : ℕ) (ha : a + L ≤ S₁.card) : Finset (Fin n) :=
      (Finset.univ : Finset (Fin L)).image fun r ↦
        subsetOrderEmb S₁ (inducedPerm σStar S₁ ⟨a + r.val, by omega⟩)
    have hIof_card : ∀ (a : ℕ) (ha : a + L ≤ S₁.card), (Iof a ha).card = L := by
      intro a ha
      unfold Iof
      rw [Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ heq
        have h1 := (inducedPerm σStar S₁).injective ((subsetOrderEmb S₁).injective heq)
        exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
    have hIof_sub : ∀ (a : ℕ) (ha : a + L ≤ S₁.card), Iof a ha ⊆ S₁ := by
      intro a ha x hx
      rw [Finset.mem_image] at hx
      obtain ⟨r, _, rfl⟩ := hx
      exact subsetOrderEmb_mem S₁ _
    let A : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter fun a ↦ a.val + L ≤ S₁.card
    have hsub_union : ((Finset.univ : Finset (Fin n → Bool)).filter fun col ↦
          HasSparseInterval σStar (merge (col, rest)) t L) ⊆
        A.biUnion fun a ↦
          if ha : a.val + L ≤ S₁.card then
            (Finset.univ : Finset (Fin n → Bool)).filter fun col ↦
              ((Iof a.val ha).filter fun x ↦ col x = true).card ≤ L / 4
          else ∅ := by
      intro col hcol
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcol
      obtain ⟨a, ha, hcard⟩ := hcol
      have hS1_eq : subSet (merge (col, rest)) (t + 1) = S₁ := hS1_indep col (fun _ ↦ false) rest
      have ha' : a + L ≤ S₁.card := by simpa only [hS1_eq] using ha
      have ha_lt : a < n := by
        have hS1_le : S₁.card ≤ n := (Finset.card_le_univ S₁).trans_eq (Fintype.card_fin n)
        omega
      rw [Finset.mem_biUnion]
      refine ⟨⟨a, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, ?_⟩
      simp only [ha', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard_eq : ((Iof a ha').filter fun x ↦ col x = true).card =
          ((Finset.univ : Finset (Fin L)).filter fun r ↦
            subsetOrderEmb (subSet (merge (col, rest)) (t + 1))
              (inducedPerm σStar (subSet (merge (col, rest)) (t + 1)) ⟨a + r.val, by omega⟩) ∈
              subSet (merge (col, rest)) t).card := by
        have heq_set : (Iof a ha').filter (fun x ↦ col x = true) =
            ((Finset.univ : Finset (Fin L)).filter fun r ↦
              subsetOrderEmb S₁ (inducedPerm σStar S₁ ⟨a + r.val, by omega⟩) ∈
                subSet (merge (col, rest)) t).image fun r ↦
              subsetOrderEmb S₁ (inducedPerm σStar S₁ ⟨a + r.val, by omega⟩) := by
          ext x
          simp only [Iof, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨r, rfl⟩, hcx⟩
            refine ⟨r, ?_, rfl⟩
            have hmem1 : subsetOrderEmb S₁ (inducedPerm σStar S₁ ⟨a + r.val, by omega⟩) ∈
                subSet (merge (col, rest)) (t + 1) := by
              rw [hS1_eq]; exact subsetOrderEmb_mem S₁ _
            exact (hSt_iff col rest hmem1).mpr hcx
          · rintro ⟨r, hmem, rfl⟩
            refine ⟨⟨r, rfl⟩, ?_⟩
            have hmem1 : subsetOrderEmb S₁ (inducedPerm σStar S₁ ⟨a + r.val, by omega⟩) ∈
                subSet (merge (col, rest)) (t + 1) := by
              rw [hS1_eq]; exact subsetOrderEmb_mem S₁ _
            exact (hSt_iff col rest hmem1).mp hmem
        rw [heq_set, Finset.card_image_of_injective]
        · have hcongr : ∀ {A B : Finset (Fin n)} (hAB : A = B) (hA : a + L ≤ A.card)
              (hB : a + L ≤ B.card) (T : Finset (Fin n)),
              ((Finset.univ : Finset (Fin L)).filter fun r ↦
                subsetOrderEmb A (inducedPerm σStar A ⟨a + r.val, by omega⟩) ∈ T).card =
              ((Finset.univ : Finset (Fin L)).filter fun r ↦
                subsetOrderEmb B (inducedPerm σStar B ⟨a + r.val, by omega⟩) ∈ T).card := by
            rintro A _ rfl _ _ _; rfl
          exact hcongr hS1_eq.symm ha' ha (subSet (merge (col, rest)) t)
        · intro r₁ r₂ heq
          have h1 := (inducedPerm σStar S₁).injective ((subsetOrderEmb S₁).injective heq)
          exact Fin.ext (by have := congrArg Fin.val h1; dsimp only at this; omega)
      omega
    calc (((Finset.univ : Finset (Fin n → Bool)).filter fun col ↦
            HasSparseInterval σStar (merge (col, rest)) t L).card : ℝ)
        ≤ ((A.biUnion fun a ↦
            if ha : a.val + L ≤ S₁.card then
              (Finset.univ : Finset (Fin n → Bool)).filter fun col ↦
                ((Iof a.val ha).filter fun x ↦ col x = true).card ≤ L / 4
            else ∅).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_union
      _ ≤ ∑ a ∈ A, ((if ha : a.val + L ≤ S₁.card then
            (Finset.univ : Finset (Fin n → Bool)).filter fun col ↦
              ((Iof a.val ha).filter fun x ↦ col x = true).card ≤ L / 4
            else ∅).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, Real.exp (-(L : ℝ) / 16) * (2 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun a haA ↦ ?_
          have ha : a.val + L ≤ S₁.card := (Finset.mem_filter.mp haA).2
          simp only [ha, ↓reduceDIte]
          have hb := binom_lower_quarter_le (Iof a.val ha)
          rw [hIof_card a.val ha, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at hb
          exact hb
      _ = (A.card : ℝ) * (Real.exp (-(L : ℝ) / 16) * (2 : ℝ) ^ n) := by simp
      _ ≤ (n : ℝ) * (Real.exp (-(L : ℝ) / 16) * (2 : ℝ) ^ n) := by
          have hA_le : (A.card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
          exact mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = (n : ℝ) * Real.exp (-(L : ℝ) / 16) * (2 : ℝ) ^ n := by ring
  -- Average over `rest : RestType`.
  rw [coinMeasure_real_eq]
  have hcard_eq : (Fintype.card (CoinSpace n K) : ℝ) =
      (2 : ℝ) ^ n * (Fintype.card RestType : ℝ) := by
    have h1 := Fintype.card_congr eSplit
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact_mod_cast h1.symm
  have hsum_card : (((Finset.univ : Finset (CoinSpace n K)).filter fun c ↦
        HasSparseInterval σStar c t L).card : ℝ) =
      ∑ rest : RestType,
        (((Finset.univ : Finset (Fin n → Bool)).filter fun col ↦
          HasSparseInterval σStar (merge (col, rest)) t L).card : ℝ) := by
    have hnat : ((Finset.univ : Finset (CoinSpace n K)).filter fun c ↦
          HasSparseInterval σStar c t L).card =
        ∑ rest : RestType,
          ((Finset.univ : Finset (Fin n → Bool)).filter fun col ↦
            HasSparseInterval σStar (merge (col, rest)) t L).card := by
      rw [Finset.card_filter, ← Equiv.sum_comp eSplit, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      rw [Finset.card_filter]; rfl
    exact_mod_cast hnat
  rw [hsum_card, hcard_eq]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ n * (Fintype.card RestType : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  calc ∑ rest : RestType, (((Finset.univ : Finset (Fin n → Bool)).filter fun col ↦
            HasSparseInterval σStar (merge (col, rest)) t L).card : ℝ)
      ≤ ∑ _rest : RestType, (n : ℝ) * Real.exp (-(L : ℝ) / 16) * (2 : ℝ) ^ n :=
        Finset.sum_le_sum fun rest _ ↦ hper_rest rest
    _ = (Fintype.card RestType : ℝ) * ((n : ℝ) * Real.exp (-(L : ℝ) / 16) * (2 : ℝ) ^ n) := by
        simp
    _ = (n : ℝ) * Real.exp (-(L : ℝ) / 16) * ((2 : ℝ) ^ n * (Fintype.card RestType : ℝ)) := by
        ring

end Papers.arxiv_2502_00841
