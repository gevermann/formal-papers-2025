module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bertram, "Online Metric TSP",
   arXiv:2504.17716, https://arxiv.org/abs/2504.17716. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2504_17716.Defs
public import Papers.arxiv_2504_17716.LowerBoundEngine

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Impossibility of Simultaneous Uniform and General Optimality (Section 5 & Appendix A.2)

Unconditionally proves all results of Section 4.2 / Appendix A.2 of Christian Bertram,
*Online Metric TSP* (`arXiv:2504.17716`, `main.tex:123-125, 430-490, 525-635`):

- `AdversarySpace u`: the `(u + 1)`-point metric space `U ∪ {x}` with `|U| = u`, pairwise
  unit distances inside `U`, and distance `u` between `x` and every point of `U`.
- `fifthRootNat`, `ImpAdvIdx`, `impAdvWeight`, `impAdvSeq`, `expectedAdversaryCost`: the
  `Oblivious-Random-Adversary(n)` distribution (`main.tex:454-470`).
- Explicit Appendix A.2 Claims (`main.tex:556-627`):
  - `appendix_claim1`: Claim 1 (`main.tex:556-569`).
  - `appendix_claim2_repaired`: sharp repaired Claim 2 (`main.tex:573-580`) with
    `0 < occupiedCount`.
  - `appendix_claim2_counterexample`: counterexample to the literal Claim 2 at the empty array.
  - `appendix_claim3`: Claim 3 recurrence lower bound (`main.tex:602-627`).
  - `appendix_claims_nonvacuous`: concrete joint non-vacuity witness on `AdversarySpace 16`.
- `impossibility_lb_fifth_power`, `impossibility_lb`, `impossibility_lb_general`:
  Lemma `impossibility-lb` (`main.tex:530-534`).
- `no_log_n_and_sqrt_n`: Theorem `no-log-n-and-sqrt-n` (`main.tex:123-125, 438-490`).

## References

- Christian Bertram, *Online Metric TSP*, `arXiv:2504.17716` (2025).
-/

public section

namespace Papers.arxiv_2504_17716

open MeasureTheory

/-! ### The Adversary Metric Space `U ∪ {x}` (`main.tex:442, 456-457`) -/

/-- The `(u + 1)`-point metric space `U ∪ {x}` used by `Oblivious-Random-Adversary`
(`main.tex:442, 456-457`): `u` unit-separated points `pt i` (`i : Fin u`) together with a
distant point `far` at distance `u` from every `pt i`. -/
inductive AdversarySpace (u : ℕ) where
  /-- One of the `u` points of the uniform cluster `U`. -/
  | pt (i : Fin u)
  /-- The distant point `x` at distance `u` from every point of `U`. -/
  | far
  deriving DecidableEq

/-- Discrete topological space on `AdversarySpace u`. -/
local instance instTopologicalSpaceAdversarySpace (u : ℕ) :
    TopologicalSpace (AdversarySpace u) := ⊥

/-- Metric space structure on `AdversarySpace u`, valid unconditionally for all `u : ℕ`. -/
noncomputable instance instMetricSpaceAdversarySpace (u : ℕ) :
    MetricSpace (AdversarySpace u) := by
  let d : AdversarySpace u → AdversarySpace u → ℝ := fun a b ↦
    match a, b with
    | .pt i, .pt j => if i = j then 0 else 1
    | .pt _, .far => (u : ℝ)
    | .far, .pt _ => (u : ℝ)
    | .far, .far => 0
  refine MetricSpace.ofDistTopology d ?_ ?_ ?_ ?_ ?_
  · intro x
    cases x <;> simp [d]
  · intro x y
    cases x <;> cases y <;> simp [d, eq_comm]
  · intro x y z
    cases x with
    | far =>
      cases y with
      | far => cases z <;> simp [d]
      | pt j =>
        cases z with
        | far => simp [d]
        | pt k =>
          simp only [d]
          split_ifs <;> linarith
    | pt i =>
      have hu : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.pos
      cases y with
      | far =>
        cases z with
        | far => simp [d]
        | pt k =>
          simp only [d]
          split_ifs <;> linarith
      | pt j =>
        cases z with
        | far =>
          simp only [d]
          split_ifs <;> linarith
        | pt k =>
          simp only [d]
          by_cases hik : i = k
          · simp only [hik, ↓reduceIte]
            split_ifs <;> norm_num
          · simp only [hik, ↓reduceIte]
            by_cases hij : i = j
            · subst hij; simp [hik]
            · by_cases hjk : j = k
              · subst hjk; simp [hij]
              · simp [hij, hjk]
  · intro s
    have hopen : IsOpen s := trivial
    refine ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩, fun _ ↦ hopen⟩
    have hyx : y = x := by
      cases y with
      | far =>
        cases x with
        | far => rfl
        | pt i =>
          have hu : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.pos
          simp only [d] at hy
          linarith
      | pt j =>
        have hu : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.pos
        cases x with
        | far =>
          simp only [d] at hy
          linarith
        | pt i =>
          simp only [d] at hy
          by_cases hji : j = i
          · exact congrArg AdversarySpace.pt hji
          · simp only [Ne.symm hji, ↓reduceIte] at hy
            linarith
    exact hyx ▸ hx
  · intro x y h
    cases x with
    | far =>
      cases y with
      | far => rfl
      | pt j =>
        have hu : (0 : ℝ) < (u : ℝ) := by exact_mod_cast j.pos
        simp only [d] at h
        linarith
    | pt i =>
      cases y with
      | far =>
        have hu : (0 : ℝ) < (u : ℝ) := by exact_mod_cast i.pos
        simp only [d] at h
        linarith
      | pt j =>
        simp only [d] at h
        by_cases hij : i = j
        · exact congrArg AdversarySpace.pt hij
        · simp [hij] at h

/-- Distance between two points of the uniform cluster `U` in `AdversarySpace u`. -/
theorem dist_adversarySpace_pt_pt {u : ℕ} (i j : Fin u) :
    dist (AdversarySpace.pt i) (AdversarySpace.pt j) = if i = j then 0 else 1 := by
  change (if i = j then (0 : ℝ) else 1) = _
  rfl

/-- Distance from a cluster point `pt i` to `far` in `AdversarySpace u`. -/
theorem dist_adversarySpace_pt_far {u : ℕ} (i : Fin u) :
    dist (AdversarySpace.pt i) AdversarySpace.far = (u : ℝ) := by
  change (u : ℝ) = _
  rfl

/-- Distance from `far` to a cluster point `pt i` in `AdversarySpace u`. -/
theorem dist_adversarySpace_far_pt {u : ℕ} (i : Fin u) :
    dist AdversarySpace.far (AdversarySpace.pt i) = (u : ℝ) := by
  change (u : ℝ) = _
  rfl

/-- The uniform `u`-point subset `U ⊆ AdversarySpace u`. -/
def uSet (u : ℕ) : Finset (AdversarySpace u) :=
  Finset.univ.image AdversarySpace.pt

/-- Cardinality of `uSet u` equals `u`. -/
theorem card_uSet (u : ℕ) : (uSet u).card = u := by
  unfold uSet
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦ AdversarySpace.pt.inj h)]
  simp

/-- Membership characterization for `uSet u`. -/
theorem mem_uSet_iff {u : ℕ} (z : AdversarySpace u) :
    z ∈ uSet u ↔ ∃ i : Fin u, z = AdversarySpace.pt i := by
  unfold uSet
  simp [eq_comm]

/-- `far` does not belong to `uSet u`. -/
theorem far_notMem_uSet (u : ℕ) : AdversarySpace.far ∉ uSet u := by
  rw [mem_uSet_iff]
  rintro ⟨i, hi⟩
  cases hi

/-- The full `(u + 1)`-point subset `U ∪ {x}` of `AdversarySpace u`. -/
def fullSet (u : ℕ) : Finset (AdversarySpace u) :=
  insert AdversarySpace.far (uSet u)

/-- Every point of `AdversarySpace u` belongs to `fullSet u`. -/
theorem mem_fullSet {u : ℕ} (z : AdversarySpace u) : z ∈ fullSet u := by
  unfold fullSet
  cases z with
  | far => exact Finset.mem_insert_self _ _
  | pt i => exact Finset.mem_insert_of_mem ((mem_uSet_iff _).mpr ⟨i, rfl⟩)

/-- Optimal offline TSP cost of the uniform cluster `uSet u` is at most `u`. -/
theorem optSet_uSet_le (u : ℕ) : optSet (uSet u) ≤ (u : ℝ) := by
  have hcov : ∀ z ∈ uSet u, z ∈ List.ofFn (AdversarySpace.pt (u := u)) := by
    intro z hz
    obtain ⟨i, rfl⟩ := (mem_uSet_iff z).mp hz
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  calc
    optSet (uSet u) ≤ listWalkCost (List.ofFn (AdversarySpace.pt (u := u))) :=
      optSet_le_listWalkCost _ _ hcov
    _ = arrayCost (AdversarySpace.pt (u := u)) := listWalkCost_ofFn _
    _ = ∑ i : Fin u,
          if h : i.1 + 1 < u then
            dist (AdversarySpace.pt i) (AdversarySpace.pt ⟨i.1 + 1, h⟩)
          else 0 := arrayCost_eq_sum _
    _ ≤ ∑ _i : Fin u, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with h
          · rw [dist_adversarySpace_pt_pt]
            split_ifs <;> norm_num
          · norm_num
    _ = (u : ℝ) := by simp

/-- Optimal offline TSP cost of `fullSet u` is at most `2 * u`. -/
theorem optSet_fullSet_le (u : ℕ) : optSet (fullSet u) ≤ 2 * (u : ℝ) := by
  let arr : Fin (u + 1) → AdversarySpace u := fun i ↦
    if h : i.1 < u then AdversarySpace.pt ⟨i.1, h⟩ else AdversarySpace.far
  have hcov : ∀ z ∈ fullSet u, z ∈ List.ofFn arr := by
    intro z _
    cases z with
    | far =>
      refine List.mem_ofFn.mpr ⟨⟨u, Nat.lt_succ_self u⟩, ?_⟩
      simp [arr]
    | pt i =>
      refine List.mem_ofFn.mpr ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
      simp [arr, i.2]
  have hcost : arrayCost arr ≤ 2 * (u : ℝ) := by
    rw [arrayCost_eq_sum]
    cases u with
    | zero => simp
    | succ v =>
      let w : Fin (v + 2) → ℝ := fun i ↦
        if i.1 < v then (1 : ℝ) else if i.1 = v then ((v + 1 : ℕ) : ℝ) else 0
      have hterm : ∀ i : Fin (v + 2),
          (if h : i.1 + 1 < v + 2 then dist (arr i) (arr ⟨i.1 + 1, h⟩) else 0) ≤ w i := by
        intro i
        dsimp only [w]
        split_ifs with h1 h2 h3
        · have hi : i.1 < v + 1 := by omega
          have hi1 : i.1 + 1 < v + 1 := by omega
          simp only [arr, hi, hi1, ↓reduceDIte, dist_adversarySpace_pt_pt]
          split_ifs <;> norm_num
        · have hi : i.1 < v + 1 := by omega
          have hi1 : ¬(i.1 + 1 < v + 1) := by omega
          simp only [arr, hi, hi1, ↓reduceDIte, dist_adversarySpace_pt_far]
          exact le_rfl
        · omega
        · omega
        · omega
        · exact le_rfl
      have hsum_w : ∑ i : Fin (v + 2), w i ≤ 2 * ((v + 1 : ℕ) : ℝ) := by
        have hsplit :
            ∑ i : Fin (v + 2), w i =
              (∑ i : Fin (v + 2), if i.1 < v then (1 : ℝ) else 0) +
              (∑ i : Fin (v + 2), if i.1 = v then ((v + 1 : ℕ) : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [w]
          split_ifs <;> first | omega | ring
        rw [hsplit]
        have h1 : (∑ i : Fin (v + 2), if i.1 < v then (1 : ℝ) else 0) ≤ ((v + 1 : ℕ) : ℝ) := by
          have hle :
              (∑ i : Fin (v + 2), if i.1 < v then (1 : ℝ) else 0) ≤
                ((Finset.univ.filter fun i : Fin (v + 2) ↦ i.1 < v).card : ℝ) := by
            rw [Finset.sum_boole]
          have hcard : (Finset.univ.filter fun i : Fin (v + 2) ↦ i.1 < v).card ≤ v + 1 := by
            have hsub :
                (Finset.univ.filter fun i : Fin (v + 2) ↦ i.1 < v) ⊆
                  (Finset.univ : Finset (Fin (v + 1))).image
                    (fun k ↦ ⟨k.1, Nat.lt_succ_of_lt k.2⟩) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              refine Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
            exact (Finset.card_le_card hsub).trans
              ((Finset.card_image_le).trans (by simp))
          exact hle.trans (by exact_mod_cast hcard)
        have h2 :
            (∑ i : Fin (v + 2), if i.1 = v then ((v + 1 : ℕ) : ℝ) else 0) =
              ((v + 1 : ℕ) : ℝ) := by
          have hite : ∀ i : Fin (v + 2),
              (if i.1 = v then ((v + 1 : ℕ) : ℝ) else 0) =
                if i = ⟨v, by omega⟩ then ((v + 1 : ℕ) : ℝ) else 0 := by
            intro i
            by_cases h : i.1 = v
            · have hi : i = ⟨v, by omega⟩ := Fin.ext h
              simp [hi]
            · have hi : i ≠ ⟨v, by omega⟩ := fun heq ↦ h (congrArg Fin.val heq)
              simp [h, hi]
          simp_rw [hite]
          simp
        linarith
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans hsum_w
  calc
    optSet (fullSet u) ≤ listWalkCost (List.ofFn arr) := optSet_le_listWalkCost _ _ hcov
    _ = arrayCost arr := listWalkCost_ofFn arr
    _ ≤ 2 * (u : ℝ) := hcost

/-- Every sequence in `AdversarySpace u` has optimal offline TSP cost at most `2 * u`. -/
theorem optSeq_adversarySpace_le {u n : ℕ} (x : Fin n → AdversarySpace u) :
    optSeq x ≤ 2 * (u : ℝ) := by
  rw [optSeq_eq_optSet_image]
  exact (optSet_mono fun z _ ↦ mem_fullSet z).trans (optSet_fullSet_le u)

/-- Any sequence in `AdversarySpace u` avoiding `far` has optimal offline TSP cost at most `u`. -/
theorem optSeq_adversarySpace_le_of_ne_far {u n : ℕ} (x : Fin n → AdversarySpace u)
    (hne : ∀ k : Fin n, x k ≠ AdversarySpace.far) :
    optSeq x ≤ (u : ℝ) := by
  rw [optSeq_eq_optSet_image]
  refine (optSet_mono fun z hz ↦ ?_).trans (optSet_uSet_le u)
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  cases hxk : x k with
  | far => exact absurd hxk (hne k)
  | pt i => exact (mem_uSet_iff _).mpr ⟨i, rfl⟩

/-! ### Floor Fifth Root and `Oblivious-Random-Adversary(n)` (`main.tex:454-470`) -/

/-- Floor of the fifth root `⌊n^{1/5}⌋`, i.e., the greatest natural number `m` with `m ^ 5 ≤ n`. -/
def fifthRootNat (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦ k ^ 5 ≤ n).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), by simp⟩⟩

/-- `(fifthRootNat n) ^ 5 ≤ n`. -/
theorem fifthRootNat_pow_five_le (n : ℕ) : (fifthRootNat n) ^ 5 ≤ n := by
  unfold fifthRootNat
  exact (Finset.mem_filter.mp
    (Finset.max'_mem ((Finset.range (n + 1)).filter fun k ↦ k ^ 5 ≤ n) _)).2

/-- `n < (fifthRootNat n + 1) ^ 5`. -/
theorem lt_succ_fifthRootNat_pow_five (n : ℕ) : n < (fifthRootNat n + 1) ^ 5 := by
  by_contra hle
  have hle' : (fifthRootNat n + 1) ^ 5 ≤ n := Nat.le_of_not_gt hle
  have hk_le : fifthRootNat n + 1 ≤ (fifthRootNat n + 1) ^ 5 :=
    Nat.le_self_pow (by norm_num) (fifthRootNat n + 1)
  have hmem : fifthRootNat n + 1 ∈ (Finset.range (n + 1)).filter (fun k ↦ k ^ 5 ≤ n) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle'⟩
  have hmax : fifthRootNat n + 1 ≤ fifthRootNat n := Finset.le_max' _ _ hmem
  omega

/-- `fifthRootNat (k ^ 5) = k` for every `k : ℕ`. -/
theorem fifthRootNat_pow_five (k : ℕ) : fifthRootNat (k ^ 5) = k := by
  have h1 : (fifthRootNat (k ^ 5)) ^ 5 ≤ k ^ 5 := fifthRootNat_pow_five_le (k ^ 5)
  have h2 : k ^ 5 < (fifthRootNat (k ^ 5) + 1) ^ 5 := lt_succ_fifthRootNat_pow_five (k ^ 5)
  have hle : fifthRootNat (k ^ 5) ≤ k := by
    by_contra hgt
    have hge : k + 1 ≤ fifthRootNat (k ^ 5) := Nat.lt_of_not_ge hgt
    have hpow : (k + 1) ^ 5 ≤ (fifthRootNat (k ^ 5)) ^ 5 := Nat.pow_le_pow_left hge 5
    have hlt : k ^ 5 < (k + 1) ^ 5 := Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by norm_num)
    omega
  have hge : k ≤ fifthRootNat (k ^ 5) := by
    by_contra hlt
    have hle' : fifthRootNat (k ^ 5) + 1 ≤ k := Nat.lt_of_not_ge hlt
    have hpow : (fifthRootNat (k ^ 5) + 1) ^ 5 ≤ k ^ 5 := Nat.pow_le_pow_left hle' 5
    omega
  exact Nat.le_antisymm hle hge

/-- For `n ≥ 32`, `2 ≤ fifthRootNat n`. -/
theorem two_le_fifthRootNat {n : ℕ} (hn : 32 ≤ n) : 2 ≤ fifthRootNat n := by
  by_contra hlt
  have hle : fifthRootNat n + 1 ≤ 2 := by omega
  have hpow : (fifthRootNat n + 1) ^ 5 ≤ 2 ^ 5 := Nat.pow_le_pow_left hle 5
  have hstrict := lt_succ_fifthRootNat_pow_five n
  omega

/-- Outcome index of `Oblivious-Random-Adversary(n)` with `m = ⌊n^{1/5}⌋` epochs:
`none` means all `m` epochs of `U` are served without stopping; `some j` means the adversary
stops before epoch `j` (after `j` epochs of `U`) and fills all remaining positions with `far`. -/
abbrev ImpAdvIdx (m : ℕ) := Option (Fin m)

/-- Probability weight assigned to outcome `idx : ImpAdvIdx m` with per-epoch stop probability
`p = 1 / m^3` (`main.tex:460`). -/
noncomputable def impAdvWeight (m : ℕ) : ImpAdvIdx m → ℝ
  | none => (1 - 1 / (m : ℝ) ^ 3) ^ m
  | some j => (1 - 1 / (m : ℝ) ^ 3) ^ j.1 * (1 / (m : ℝ) ^ 3)

/-- Elementary Bernoulli inequality `1 - m * p ≤ (1 - p) ^ m` for `0 ≤ p ≤ 1`. -/
private theorem bernoulli_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * p ≤ (1 - p) ^ m
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_one_sub hp0 hp1 k
    have h1p : 0 ≤ 1 - p := by linarith
    have hmul : (1 - (k : ℝ) * p) * (1 - p) ≤ (1 - p) ^ k * (1 - p) :=
      mul_le_mul_of_nonneg_right ih h1p
    rw [← pow_succ] at hmul
    have hsq : 0 ≤ (k : ℝ) * p ^ 2 := by positivity
    push_cast
    linarith

/-- Telescoping sum of geometric stopping probabilities:
`∑ j : Fin m, (1 - p)^j * p = 1 - (1 - p)^m`. -/
private theorem sum_geom_stop (p : ℝ) :
    ∀ m : ℕ, ∑ j : Fin m, (1 - p) ^ j.1 * p = 1 - (1 - p) ^ m
  | 0 => by simp
  | k + 1 => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    have hfactor :
        ∑ i : Fin k, (1 - p) ^ (i.1 + 1) * p =
          (1 - p) * ∑ i : Fin k, (1 - p) ^ i.1 * p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hfactor, sum_geom_stop p k, pow_succ']
    ring

/-- Every weight `impAdvWeight m idx` is nonnegative for `m ≥ 2`. -/
theorem impAdvWeight_nonneg {m : ℕ} (hm : 2 ≤ m) (idx : ImpAdvIdx m) :
    0 ≤ impAdvWeight m idx := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [sq_nonneg (m : ℝ)]
  have hp1 : (1 : ℝ) / (m : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hm3
  have h1p : 0 ≤ 1 - 1 / (m : ℝ) ^ 3 := by linarith
  cases idx with
  | none => exact pow_nonneg h1p m
  | some j => exact mul_nonneg (pow_nonneg h1p j.1) (by positivity)

/-- Sum of stopping weights equals `1 - (1 - 1 / m^3)^m`. -/
theorem sum_impAdvWeight_some (m : ℕ) :
    ∑ j : Fin m, impAdvWeight m (some j) = 1 - (1 - 1 / (m : ℝ) ^ 3) ^ m := by
  unfold impAdvWeight
  exact sum_geom_stop (1 / (m : ℝ) ^ 3) m

/-- Total probability mass of `Oblivious-Random-Adversary` equals `1`. -/
theorem sum_impAdvWeight (m : ℕ) : ∑ idx : ImpAdvIdx m, impAdvWeight m idx = 1 := by
  rw [Fintype.sum_option, sum_impAdvWeight_some]
  unfold impAdvWeight
  ring

/-- Total stopping probability `Pr[x ∈ X] ≤ 1 / m^2` by Bernoulli's inequality
(`main.tex:480`). -/
theorem sum_impAdvWeight_some_le {m : ℕ} (hm : 2 ≤ m) :
    ∑ j : Fin m, impAdvWeight m (some j) ≤ 1 / (m : ℝ) ^ 2 := by
  rw [sum_impAdvWeight_some]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hp0 : 0 ≤ (1 : ℝ) / (m : ℝ) ^ 3 := by positivity
  have hp1 : (1 : ℝ) / (m : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [sq_nonneg (m : ℝ)]
  have hb := bernoulli_one_sub hp0 hp1 m
  have hsimp : (m : ℝ) * (1 / (m : ℝ) ^ 3) = 1 / (m : ℝ) ^ 2 := by
    field_simp
  linarith

/-- Survival probability bound `(1 - 1 / m^3)^m ≥ 3 / 4` (and hence `≥ 3 / 10`,
matching `main.tex:626`) for all `m ≥ 2`. -/
theorem one_sub_inv_cube_pow_ge {m : ℕ} (hm : 2 ≤ m) :
    (3 / 4 : ℝ) ≤ (1 - 1 / (m : ℝ) ^ 3) ^ m := by
  have hstop := sum_impAdvWeight_some_le hm
  rw [sum_impAdvWeight_some] at hstop
  have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  have hinv : (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Input sequence served by `Oblivious-Random-Adversary(n)` (`main.tex:454-470`) for `n ≥ 32`,
with `m = ⌊n^{1/5}⌋` and `u = m^4`:
- `none`: serves `m` consecutive copies of `U = {pt 0, ..., pt (u - 1)}` (padding any
  leftover `n - m^5` slots with `pt 0`, so `far` never appears);
- `some j`: serves `j` copies of `U` followed by `n - j * u` copies of `far`. -/
def impAdvSeq (n : ℕ) (hn : 32 ≤ n) :
    ImpAdvIdx (fifthRootNat n) → Fin n → AdversarySpace ((fifthRootNat n) ^ 4)
  | none => fun k ↦
      let m := fifthRootNat n
      let u := m ^ 4
      have hu : 0 < u := Nat.pow_pos (Nat.lt_of_lt_of_le (by norm_num) (two_le_fifthRootNat hn))
      if k.1 < m * u then AdversarySpace.pt ⟨k.1 % u, Nat.mod_lt _ hu⟩
      else AdversarySpace.pt ⟨0, hu⟩
  | some j => fun k ↦
      let m := fifthRootNat n
      let u := m ^ 4
      have hu : 0 < u := Nat.pow_pos (Nat.lt_of_lt_of_le (by norm_num) (two_le_fifthRootNat hn))
      if k.1 < j.1 * u then AdversarySpace.pt ⟨k.1 % u, Nat.mod_lt _ hu⟩
      else AdversarySpace.far

/-- The surviving sequence `impAdvSeq n hn none` never serves `far`. -/
theorem impAdvSeq_none_ne_far {n : ℕ} (hn : 32 ≤ n) (k : Fin n) :
    impAdvSeq n hn none k ≠ AdversarySpace.far := by
  unfold impAdvSeq
  dsimp only
  split_ifs <;> intro h <;> cases h

/-- Expected cost of a deterministic fixed-space algorithm `A` on the
`Oblivious-Random-Adversary(n)` input distribution. -/
noncomputable def expectedAdversaryCost {n : ℕ} (hn : 32 ≤ n)
    (A : FixedOnlineTSPAlg (AdversarySpace ((fifthRootNat n) ^ 4)) n) : ℝ :=
  ∑ idx : ImpAdvIdx (fifthRootNat n),
    impAdvWeight (fifthRootNat n) idx * A.algCost (impAdvSeq n hn idx)

/-! ### Explicit Appendix A.2 Claims (`main.tex:556-627`) -/

/-- Appendix A.2 Claim 1 (`main.tex:556-569`, adapted from Lemma 9 of [ESA'24]):
for any two `LowGaps u` partial arrays `T₁, T₂` in `AdversarySpace u` separated by an epoch
transition inserting `uSet u`, the incremental cost satisfies `costDiff T₁ T₂ ≥ 3u / 16`. -/
theorem appendix_claim1 {u n : ℕ} {T₁ T₂ : Fin n → Option (AdversarySpace u)}
    (hlow1 : LowGaps u T₁) (hlow2 : LowGaps u T₂)
    (hepoch : EpochTransition T₁ T₂ (uSet u)) :
    3 * (u : ℝ) / 16 ≤ costDiff T₁ T₂ := by
  have hsep : ∀ x ∈ uSet u, ∀ y ∈ uSet u, x ≠ y → (1 : ℝ) ≤ dist x y := by
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := (mem_uSet_iff x).mp hx
    obtain ⟨j, rfl⟩ := (mem_uSet_iff y).mp hy
    have hij : i ≠ j := fun h ↦ hxy (congrArg AdversarySpace.pt h)
    rw [dist_adversarySpace_pt_pt]
    simp [hij]
  have h := claim1_low_to_low (δ := 1) (by norm_num) hsep hepoch
    (by rw [card_uSet]; exact hlow1) (by rw [card_uSet]; exact hlow2)
  rw [card_uSet] at h
  simpa using h

/-- Repaired Appendix A.2 Claim 2 (`main.tex:573-580`, adapted from Lemma 10 of [ESA'24]):
for any *nonempty* partially filled array `T` (`0 < occupiedCount T`) in `AdversarySpace u`
not containing `far`, filling every empty cell with `far` incurs incremental cost at least
`gapCount T * u`. -/
theorem appendix_claim2_repaired {u n : ℕ} {T : Fin n → Option (AdversarySpace u)}
    (hocc : 0 < occupiedCount T)
    (hnofar : ∀ i : Fin n, T i ≠ some AdversarySpace.far) :
    (gapCount T : ℝ) * (u : ℝ) ≤ costDiff T (fillRemaining T AdversarySpace.far) := by
  refine claim2_fillRemaining_ge hocc (D := (u : ℝ)) ?_
  intro i y hy
  cases y with
  | far => exact absurd hy (hnofar i)
  | pt k => rw [dist_adversarySpace_pt_far]

/-- Counterexample to the literal statement of Appendix A.2 Claim 2 (`main.tex:573-580`) when
the partially filled array `T` is completely empty: `T` avoids `far` and has `gapCount T = 1`,
yet filling `T` with `far` produces a constant array of cost `0 < 1 * u`. -/
theorem appendix_claim2_counterexample {u n : ℕ} (hu : 1 ≤ u) (hn : 1 ≤ n) :
    let T : Fin n → Option (AdversarySpace u) := fun _ ↦ none
    (∀ i : Fin n, T i ≠ some AdversarySpace.far) ∧
      costDiff T (fillRemaining T AdversarySpace.far) < (gapCount T : ℝ) * (u : ℝ) :=
  claim2_empty_counterexample (by omega) AdversarySpace.far
    (by exact_mod_cast (show 0 < u by omega))

/-- Appendix A.2 Claim 3 (`main.tex:602-627`, adapted from Lemma 11 of [ESA'24]):
for `m ≥ 2` (`u = m^4`, `p = 1 / m^3`), any nonnegative sequences `Low, High : ℕ → ℝ`
satisfying the Appendix A.2 recurrences (`main.tex:596-598`) obey the inductive bounds at all
`i ≤ m`, `(1 - 1 / m^3)^m ≥ 3 / 10`, and `Low m ≥ (3 / 128) * m^5`. -/
theorem appendix_claim3 {m : ℕ} (hm : 2 ≤ m) (Low High : ℕ → ℝ)
    (hL0 : 0 ≤ Low 0) (hH0 : 0 ≤ High 0)
    (hLstep : ∀ i, 1 ≤ i → i ≤ m →
      (1 - 1 / (m : ℝ) ^ 3) * min (3 * ((m ^ 4 : ℕ) : ℝ) / 16 + Low (i - 1)) (High (i - 1)) ≤
        Low i)
    (hHstep : ∀ i, 1 ≤ i → i ≤ m →
      ((m ^ 4 : ℕ) : ℝ) / 8 + (1 - 1 / (m : ℝ) ^ 3) * min (Low (i - 1)) (High (i - 1)) ≤
        High i) :
    (∀ i ≤ m,
      (i : ℝ) * ((m ^ 4 : ℕ) : ℝ) * (1 - 1 / (m : ℝ) ^ 3) ^ i / 16 ≤ High i ∧
      ((i : ℝ) - 1) * ((m ^ 4 : ℕ) : ℝ) * (1 - 1 / (m : ℝ) ^ 3) ^ i / 16 ≤ Low i) ∧
    (3 / 10 : ℝ) ≤ (1 - 1 / (m : ℝ) ^ 3) ^ m ∧
    (3 / 128 : ℝ) * ((m ^ 5 : ℕ) : ℝ) ≤ Low m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp0 : 0 ≤ (1 : ℝ) / (m : ℝ) ^ 3 := by positivity
  have hp1 : (1 : ℝ) / (m : ℝ) ^ 3 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [sq_nonneg (m : ℝ)]
  have hΔ : 0 ≤ ((m ^ 4 : ℕ) : ℝ) := by positivity
  have hind := claim3_recurrence_min hp0 hp1 hΔ Low High hL0 hH0 hLstep hHstep
  have hpow := one_sub_inv_cube_pow_ge hm
  refine ⟨hind, by linarith, ?_⟩
  have hLm := (hind m le_rfl).2
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_ge : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
  have hprod :
      (3 / 128 : ℝ) * ((m ^ 5 : ℕ) : ℝ) ≤
        ((m : ℝ) - 1) * ((m ^ 4 : ℕ) : ℝ) * (1 - 1 / (m : ℝ) ^ 3) ^ m / 16 := by
    have hpow5 : ((m ^ 5 : ℕ) : ℝ) = (m : ℝ) * ((m ^ 4 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hpow5]
    have h1 :
        ((m : ℝ) / 2) * ((m ^ 4 : ℕ) : ℝ) * (3 / 4 : ℝ) ≤
          ((m : ℝ) - 1) * ((m ^ 4 : ℕ) : ℝ) * (1 - 1 / (m : ℝ) ^ 3) ^ m := by
      have ha : ((m : ℝ) / 2) * ((m ^ 4 : ℕ) : ℝ) ≤ ((m : ℝ) - 1) * ((m ^ 4 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hm1_ge hΔ
      exact mul_le_mul ha hpow (by norm_num) (mul_nonneg (by linarith) hΔ)
    linarith
  exact hprod.trans hLm

/-- Joint non-vacuity witness on `AdversarySpace 16` (`n = 32`): exhibits non-degenerate partial
arrays `T₁, T₂` simultaneously satisfying every hypothesis of `appendix_claim1` and
`appendix_claim2_repaired`. -/
theorem appendix_claims_nonvacuous :
    ∃ (T₁ T₂ : Fin 32 → Option (AdversarySpace 16)),
      LowGaps 16 T₁ ∧ LowGaps 16 T₂ ∧ EpochTransition T₁ T₂ (uSet 16) ∧
      0 < occupiedCount T₁ ∧ (∀ i : Fin 32, T₁ i ≠ some AdversarySpace.far) := by
  let T₁ : Fin 32 → Option (AdversarySpace 16) := fun i ↦
    if i.1 = 0 then some (AdversarySpace.pt ⟨0, by norm_num⟩) else none
  let T₂ : Fin 32 → Option (AdversarySpace 16) := fun i ↦
    if i.1 = 0 then some (AdversarySpace.pt ⟨0, by norm_num⟩)
    else if h : i.1 ≤ 16 then some (AdversarySpace.pt ⟨i.1 - 1, by omega⟩)
    else none
  have hgs1 : Finset.univ.filter (fun i : Fin 32 ↦ IsGapStart T₁ i) = {⟨1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hnone, hprev⟩
      by_cases hi0 : i.1 = 0
      · simp only [T₁, hi0, ↓reduceIte, Option.isNone_some, Bool.false_eq_true] at hnone
      · by_cases hi1 : i.1 = 1
        · exact Fin.ext hi1
        · have hge : 0 < i.1 := by omega
          have hprev' := hprev hge
          have hne0 : i.1 - 1 ≠ 0 := by omega
          simp only [T₁, hne0, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hprev'
    · rintro rfl
      refine ⟨by simp [T₁], fun _ ↦ by simp [T₁]⟩
  have hg1 : gapCount T₁ = 1 := by
    rw [gapCount_eq_card_gapStart, hgs1]
    simp
  have hgs2 : Finset.univ.filter (fun i : Fin 32 ↦ IsGapStart T₂ i) = {⟨17, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hnone, hprev⟩
      have hgt16 : 16 < i.1 := by
        by_contra hle
        have hle' : i.1 ≤ 16 := Nat.le_of_not_gt hle
        by_cases hi0 : i.1 = 0
        · simp only [T₂, hi0, ↓reduceIte, Option.isNone_some, Bool.false_eq_true] at hnone
        · simp only [T₂, hi0, hle', ↓reduceIte, ↓reduceDIte, Option.isNone_some,
            Bool.false_eq_true] at hnone
      by_cases hi17 : i.1 = 17
      · exact Fin.ext hi17
      · have hprev' := hprev (by omega)
        have hgt16' : ¬(i.1 - 1 ≤ 16) := by omega
        have hne0 : i.1 - 1 ≠ 0 := by omega
        simp only [T₂, hne0, hgt16', ↓reduceIte, ↓reduceDIte, Option.isSome_none,
          Bool.false_eq_true] at hprev'
    · rintro rfl
      refine ⟨by simp [T₂], fun _ ↦ by simp [T₂]⟩
  have hg2 : gapCount T₂ = 1 := by
    rw [gapCount_eq_card_gapStart, hgs2]
    simp
  have hocc1 : 0 < occupiedCount T₁ := by
    rw [occupiedCount_eq_card_isSome]
    exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, by simp [T₁]⟩
  have hlow1 : LowGaps 16 T₁ := by
    rw [lowGaps_iff, hg1]; norm_num
  have hlow2 : LowGaps 16 T₂ := by
    rw [lowGaps_iff, hg2]; norm_num
  have hobt : ObtainedFrom T₁ T₂ := by
    intro i y hy
    dsimp only [T₁] at hy
    split_ifs at hy with hi0
    · simp only [T₂, hi0, ↓reduceIte]
      exact hy
  have hnc : newCells T₁ T₂ =
      Finset.univ.image (fun k : Fin 16 ↦ (⟨k.1 + 1, by omega⟩ : Fin 32)) := by
    ext i
    simp only [mem_newCells, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hn1, hs2⟩
      have hi0 : i.1 ≠ 0 := by
        intro h
        simp only [T₁, h, ↓reduceIte, Option.isNone_some, Bool.false_eq_true] at hn1
      have hi16 : i.1 ≤ 16 := by
        by_contra hgt
        simp only [T₂, hi0, hgt, ↓reduceIte, ↓reduceDIte, Option.isSome_none,
          Bool.false_eq_true] at hs2
      exact ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    · rintro ⟨k, rfl⟩
      have hne0 : k.1 + 1 ≠ 0 := by omega
      have hle16 : k.1 + 1 ≤ 16 := by omega
      simp only [T₁, T₂, hne0, hle16, ↓reduceIte, ↓reduceDIte, Option.isNone_none,
        Option.isSome_some, and_self]
  have hepoch : EpochTransition T₁ T₂ (uSet 16) := by
    refine ⟨hobt, ?_, ?_, ?_⟩
    · rw [hnc, card_uSet, Finset.card_image_of_injective]
      · simp
      · intro a b h
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)
    · intro i hi
      rw [hnc] at hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      refine ⟨AdversarySpace.pt k, (mem_uSet_iff _).mpr ⟨k, rfl⟩, ?_⟩
      have hne0 : k.1 + 1 ≠ 0 := by omega
      have hle16 : k.1 + 1 ≤ 16 := by omega
      simp only [T₂, hne0, hle16, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel]
    · intro c₁ hc₁ c₂ hc₂ heq
      rw [hnc] at hc₁ hc₂
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hc₂
      have h10 : k₁.1 + 1 ≠ 0 := by omega
      have h16 : k₁.1 + 1 ≤ 16 := by omega
      have h20 : k₂.1 + 1 ≠ 0 := by omega
      have h26 : k₂.1 + 1 ≤ 16 := by omega
      simp only [T₂, h10, h16, h20, h26, ↓reduceIte, ↓reduceDIte, Option.some.injEq,
        AdversarySpace.pt.injEq, Nat.add_sub_cancel] at heq
      have hk : k₁ = k₂ := Fin.ext (by simpa using congrArg Fin.val heq)
      subst hk; rfl
  refine ⟨T₁, T₂, hlow1, hlow2, hepoch, hocc1, ?_⟩
  intro i
  dsimp only [T₁]
  split_ifs <;> simp

/-! ### Lemma `impossibility-lb` (`main.tex:530-534`) -/

/-- Core lower bound of Lemma `impossibility-lb` (`main.tex:530-534`): for every `n ≥ 32`
(with `m = ⌊n^{1/5}⌋ ≥ 2`) and every deterministic fixed-space online algorithm `A`, the
expected cost under `Oblivious-Random-Adversary(n)` is at least `(3 / 128) * m^5`. -/
theorem impossibility_lb_fifth_power {n : ℕ} (hn : 32 ≤ n)
    (A : FixedOnlineTSPAlg (AdversarySpace ((fifthRootNat n) ^ 4)) n) :
    (3 / 128 : ℝ) * (((fifthRootNat n) ^ 5 : ℕ) : ℝ) ≤ expectedAdversaryCost hn A := by
  let m := fifthRootNat n
  let u := m ^ 4
  have hm2 : 2 ≤ m := two_le_fifthRootNat hn
  have hm_pos : 0 < m := by omega
  have hu_pos : 0 < u := Nat.pow_pos hm_pos
  have hmu_eq : m * u = m ^ 5 := by dsimp [u]; ring
  have hmu_le : m * u ≤ n := by rw [hmu_eq]; exact fifthRootNat_pow_five_le n
  let p : ℝ := 1 / (m : ℝ) ^ 3
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith [sq_nonneg (m : ℝ)]
  have h1p_nn : 0 ≤ 1 - p := by linarith
  let baseSeq : Fin n → AdversarySpace u := impAdvSeq n hn none
  let T : ℕ → Fin n → Option (AdversarySpace u) := fun j ↦ partialArr A baseSeq (j * u)
  let Arr : ℕ → Fin n → Option (AdversarySpace u) := fun k ↦ T (m - k)
  let F : ℕ → ℝ := fun k ↦
    if k ≤ m then
      let j := m - k
      (1 - p) ^ k * costDiff (T j) (partialArr A baseSeq n) +
      ∑ r : Fin k, (1 - p) ^ r.1 * p *
        costDiff (T j) (fillRemaining (T (j + r.1)) AdversarySpace.far)
    else 0
  have hF0 : 0 ≤ F 0 := by
    simp only [F, Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, one_mul, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    exact costDiff_nonneg_of_obtainedFrom (obtainedFrom_partialArr A baseSeq hmu_le)
  have hF_step_eq : ∀ k : ℕ, k + 1 ≤ m →
      F (k + 1) =
        p * costDiff (T (m - (k + 1))) (fillRemaining (T (m - (k + 1))) AdversarySpace.far) +
        (1 - p) * (costDiff (T (m - (k + 1))) (T (m - k)) + F k) := by
    intro k hk1
    have hk : k ≤ m := Nat.le_of_succ_le hk1
    set j := m - (k + 1)
    have hj_succ : m - k = j + 1 := by omega
    simp only [F, hk1, hk, ↓reduceIte]
    change
      (1 - p) ^ (k + 1) * costDiff (T j) (partialArr A baseSeq n) +
        ∑ r : Fin (k + 1), (1 - p) ^ r.1 * p *
          costDiff (T j) (fillRemaining (T (j + r.1)) AdversarySpace.far) =
      p * costDiff (T j) (fillRemaining (T j) AdversarySpace.far) +
        (1 - p) * (costDiff (T j) (T (m - k)) +
          ((1 - p) ^ k * costDiff (T (m - k)) (partialArr A baseSeq n) +
            ∑ r : Fin k, (1 - p) ^ r.1 * p *
              costDiff (T (m - k)) (fillRemaining (T ((m - k) + r.1)) AdversarySpace.far)))
    rw [hj_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.val_succ]
    have hsplit_surv :
        costDiff (T j) (partialArr A baseSeq n) =
          costDiff (T j) (T (j + 1)) + costDiff (T (j + 1)) (partialArr A baseSeq n) :=
      (costDiff_add (T j) (T (j + 1)) (partialArr A baseSeq n)).symm
    have hsplit_stop : ∀ r : Fin k,
        costDiff (T j) (fillRemaining (T (j + (r.1 + 1))) AdversarySpace.far) =
          costDiff (T j) (T (j + 1)) +
          costDiff (T (j + 1)) (fillRemaining (T (j + 1 + r.1)) AdversarySpace.far) := by
      intro r
      have hidx : j + (r.1 + 1) = j + 1 + r.1 := by omega
      rw [hidx]
      exact (costDiff_add (T j) (T (j + 1))
        (fillRemaining (T (j + 1 + r.1)) AdversarySpace.far)).symm
    rw [hsplit_surv]
    have hsum_eq :
        ∑ r : Fin k, (1 - p) ^ (r.1 + 1) * p *
            costDiff (T j) (fillRemaining (T (j + (r.1 + 1))) AdversarySpace.far) =
          (1 - p) * (∑ r : Fin k, (1 - p) ^ r.1 * p) * costDiff (T j) (T (j + 1)) +
          (1 - p) * ∑ r : Fin k, (1 - p) ^ r.1 * p *
            costDiff (T (j + 1)) (fillRemaining (T (j + 1 + r.1)) AdversarySpace.far) := by
      calc
        ∑ r : Fin k, (1 - p) ^ (r.1 + 1) * p *
            costDiff (T j) (fillRemaining (T (j + (r.1 + 1))) AdversarySpace.far)
          = ∑ r : Fin k,
              ((1 - p) * ((1 - p) ^ r.1 * p) * costDiff (T j) (T (j + 1)) +
               (1 - p) * ((1 - p) ^ r.1 * p *
                 costDiff (T (j + 1)) (fillRemaining (T (j + 1 + r.1)) AdversarySpace.far))) := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hsplit_stop r, pow_succ']
              ring
        _ = (∑ r : Fin k, (1 - p) * ((1 - p) ^ r.1 * p) * costDiff (T j) (T (j + 1))) +
            (∑ r : Fin k, (1 - p) * ((1 - p) ^ r.1 * p *
              costDiff (T (j + 1)) (fillRemaining (T (j + 1 + r.1)) AdversarySpace.far))) :=
              Finset.sum_add_distrib
        _ = (1 - p) * (∑ r : Fin k, (1 - p) ^ r.1 * p) * costDiff (T j) (T (j + 1)) +
            (1 - p) * ∑ r : Fin k, (1 - p) ^ r.1 * p *
              costDiff (T (j + 1)) (fillRemaining (T (j + 1 + r.1)) AdversarySpace.far) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum_eq, sum_geom_stop p k, pow_succ']
    ring
  have hstop_nn : ∀ j : ℕ, 0 ≤ costDiff (T j) (fillRemaining (T j) AdversarySpace.far) :=
    fun j ↦ costDiff_nonneg_of_obtainedFrom (obtainedFrom_fillRemaining (T j) AdversarySpace.far)
  have hstep_nn : ∀ j : ℕ, 0 ≤ costDiff (T j) (T (j + 1)) := fun j ↦
    costDiff_nonneg_of_obtainedFrom
      (obtainedFrom_partialArr A baseSeq (Nat.mul_le_mul_right u (Nat.le_succ j)))
  have hbound :=
    claim3_trajectory_bound (n := n) (m := m) (u := u) (p := p) (Δ := (u : ℝ))
      hp0 hp1 (by positivity) Arr F hF0
      (by
        intro i hi1 him hlow_i hlow_prev
        cases i with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel] at hlow_prev ⊢
          set j := m - (k + 1)
          have hj_succ : m - k = j + 1 := by omega
          have hj_lt : j < m := by omega
          let heU_def : Fin (uSet u).card ≃ uSet u :=
            (Fin.castOrderIso (card_uSet u)).toEquiv.trans
              { toFun := fun r ↦ ⟨AdversarySpace.pt r, (mem_uSet_iff _).mpr ⟨r, rfl⟩⟩
                invFun := fun z ↦
                  match hz : z.1 with
                  | .pt r => r
                  | .far => False.elim (far_notMem_uSet u (hz ▸ z.2))
                left_inv := fun r ↦ by simp
                right_inv := fun z ↦ by
                  rcases z with ⟨z, hz⟩
                  obtain ⟨r, rfl⟩ := (mem_uSet_iff z).mp hz
                  simp }
          have hT_succ : T (j + 1) = partialArr A baseSeq (j * u + (uSet u).card) := by
            dsimp only [T]
            rw [card_uSet, Nat.add_mul, one_mul]
          have hepoch : EpochTransition (T j) (T (j + 1)) (uSet u) := by
            rw [hT_succ]
            refine epochTransition_partialArr A baseSeq (uSet u) (j * u)
              (by rw [card_uSet]; nlinarith) heU_def fun r ↦ ?_
            have hr_lt_u : r.1 < u := Nat.lt_of_lt_of_eq r.2 (card_uSet u)
            have hlt_mu : j * u + r.1 < m * u := by nlinarith
            have hmod : (j * u + r.1) % u = r.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt_u]
            change (if j * u + r.1 < m * u then
              AdversarySpace.pt ⟨(j * u + r.1) % u, Nat.mod_lt _ hu_pos⟩
              else AdversarySpace.pt ⟨0, hu_pos⟩) = (heU_def r).1
            simp only [hlt_mu, ↓reduceIte, heU_def]
            exact congrArg AdversarySpace.pt (Fin.ext hmod)
          have hc1 : 3 * (u : ℝ) / 16 ≤ costDiff (T j) (T (j + 1)) := by
            apply appendix_claim1
            · exact hlow_i
            · simpa [Arr, hj_succ] using hlow_prev
            · exact hepoch
          rw [hF_step_eq k him]
          have h1 : 0 ≤ p * costDiff (T j) (fillRemaining (T j) AdversarySpace.far) :=
            mul_nonneg hp0 (hstop_nn j)
          have h2 : (1 - p) * (3 * (u : ℝ) / 16 + F k) ≤
              (1 - p) * (costDiff (T j) (T (m - k)) + F k) := by
            rw [hj_succ]
            exact mul_le_mul_of_nonneg_left (by linarith) h1p_nn
          linarith)
      (by
        intro i hi1 him _ _
        cases i with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          set j := m - (k + 1)
          have hj_succ : m - k = j + 1 := by omega
          rw [hF_step_eq k him, hj_succ]
          have h1 : 0 ≤ p * costDiff (T j) (fillRemaining (T j) AdversarySpace.far) :=
            mul_nonneg hp0 (hstop_nn j)
          have h2 : (1 - p) * F k ≤ (1 - p) * (costDiff (T j) (T (j + 1)) + F k) :=
            mul_le_mul_of_nonneg_left (by linarith [hstep_nn j]) h1p_nn
          linarith)
      (by
        intro i hi1 him hhigh_i
        cases i with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel]
          set j := m - (k + 1)
          have hj_succ : m - k = j + 1 := by omega
          have hj_pos : 0 < j := by
            by_contra hj0
            have hj0' : j = 0 := by omega
            have hT0 : Arr (k + 1) = fun _ ↦ none := by
              change partialArr A baseSeq (j * u) = _
              rw [hj0', zero_mul]
              exact partialArr_zero A baseSeq
            have hg1 : gapCount (Arr (k + 1)) = 1 := by
              rw [hT0]
              exact gapCount_empty (by omega)
            rw [highGaps_iff, hg1] at hhigh_i
            have hu16 : (16 : ℝ) ≤ (u : ℝ) := by
              have : 16 ≤ u := by
                have : 2 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm2 4
                omega
              exact_mod_cast this
            push_cast at hhigh_i
            linarith
          have hj_le : j ≤ m := by omega
          have hocc : 0 < occupiedCount (T j) := by
            dsimp only [T]
            rw [occupiedCount_partialArr A baseSeq (by nlinarith)]
            exact Nat.mul_pos hj_pos hu_pos
          have hnofar : ∀ cell : Fin n, T j cell ≠ some AdversarySpace.far := by
            intro cell hcell
            obtain ⟨_, hy⟩ := (partialArr_eq_some_iff A baseSeq (j * u) cell _).mp hcell
            exact impAdvSeq_none_ne_far hn _ hy
          have hc2 := appendix_claim2_repaired hocc hnofar
          have hgap_gt : (u : ℝ) / 8 < (gapCount (T j) : ℝ) := hhigh_i
          have hstop_ge : (u : ℝ) / 8 ≤
              p * costDiff (T j) (fillRemaining (T j) AdversarySpace.far) := by
            have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            have hm_ne : (m : ℝ) ≠ 0 := by positivity
            have hu_eq : (u : ℝ) = (m : ℝ) ^ 4 := by
              dsimp [u]; push_cast; ring
            have h1 : p * ((u : ℝ) / 8 * (u : ℝ)) ≤
                p * ((gapCount (T j) : ℝ) * (u : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ hp0
              exact mul_le_mul_of_nonneg_right (le_of_lt hgap_gt) (by positivity)
            have h2 : p * ((gapCount (T j) : ℝ) * (u : ℝ)) ≤
                p * costDiff (T j) (fillRemaining (T j) AdversarySpace.far) :=
              mul_le_mul_of_nonneg_left hc2 hp0
            have h3 : (u : ℝ) / 8 ≤ p * ((u : ℝ) / 8 * (u : ℝ)) := by
              dsimp [p]
              rw [hu_eq]
              have hsimp :
                  (1 / (m : ℝ) ^ 3) * ((m : ℝ) ^ 4 / 8 * (m : ℝ) ^ 4) =
                    (m : ℝ) * ((m : ℝ) ^ 4 / 8) := by
                field_simp
              rw [hsimp]
              have hnonneg : (0 : ℝ) ≤ (m : ℝ) ^ 4 / 8 := by positivity
              nlinarith
            exact h3.trans (h1.trans h2)
          rw [hF_step_eq k him, hj_succ]
          have h2 : (1 - p) * F k ≤ (1 - p) * (costDiff (T j) (T (j + 1)) + F k) :=
            mul_le_mul_of_nonneg_left (by linarith [hstep_nn j]) h1p_nn
          linarith)
  have hlow_m : LowGaps u (Arr m) := by
    have hT0 : Arr m = fun _ ↦ none := by
      change partialArr A baseSeq ((m - m) * u) = _
      rw [Nat.sub_self, zero_mul]
      exact partialArr_zero A baseSeq
    rw [lowGaps_iff, hT0, gapCount_empty (by omega)]
    have hu16 : (16 : ℝ) ≤ (u : ℝ) := by
      have : 16 ≤ u := by
        have : 2 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm2 4
        omega
      exact_mod_cast this
    push_cast
    linarith
  have hFm_ge : ((m : ℝ) - 1) * (u : ℝ) * (1 - p) ^ m / 16 ≤ F m :=
    (hbound m le_rfl).2 hlow_m
  have hFm_eq : F m = expectedAdversaryCost hn A := by
    simp only [F, le_refl, ↓reduceIte, Nat.sub_self]
    have hT0 : T 0 = fun _ ↦ none := by
      dsimp only [T]
      rw [zero_mul]
      exact partialArr_zero A baseSeq
    have hpc0 : partialCost (T 0) = 0 := by rw [hT0]; exact partialCost_none
    have hcd_eq : ∀ B : Fin n → Option (AdversarySpace u), costDiff (T 0) B = partialCost B := by
      intro B; rw [costDiff_eq, hpc0, sub_zero]
    rw [hcd_eq, partialCost_partialArr_full]
    have hterm_stop : ∀ r : Fin m,
        costDiff (T 0) (fillRemaining (T (0 + r.1)) AdversarySpace.far) =
          A.algCost (impAdvSeq n hn (some r)) := by
      intro r
      rw [hcd_eq, zero_add, partialCost_fillRemaining, A.algCost_eq_arrayCost]
      congr 1
      symm
      refine finalArray_eq_fillRemainingArray_of_prefix_eq A ?_ ?_
      · intro k hk
        have hlt_mu : k.1 < m * u := lt_of_lt_of_le hk (Nat.mul_le_mul_right u (le_of_lt r.2))
        change (if k.1 < r.1 * u then AdversarySpace.pt ⟨k.1 % u, Nat.mod_lt _ hu_pos⟩
          else AdversarySpace.far) =
          if k.1 < m * u then AdversarySpace.pt ⟨k.1 % u, Nat.mod_lt _ hu_pos⟩
          else AdversarySpace.pt ⟨0, hu_pos⟩
        simp only [hk, hlt_mu, ↓reduceIte]
      · intro k hk
        have hnot : ¬(k.1 < r.1 * u) := by omega
        change (if k.1 < r.1 * u then AdversarySpace.pt ⟨k.1 % u, Nat.mod_lt _ hu_pos⟩
          else AdversarySpace.far) = AdversarySpace.far
        simp only [hnot, ↓reduceIte]
    simp_rw [hterm_stop]
    unfold expectedAdversaryCost
    rw [Fintype.sum_option]
    rfl
  rw [hFm_eq] at hFm_ge
  have hpow_ge : (3 / 4 : ℝ) ≤ (1 - p) ^ m := one_sub_inv_cube_pow_ge hm2
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm1_ge : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
  have hfinal :
      (3 / 128 : ℝ) * ((m ^ 5 : ℕ) : ℝ) ≤ ((m : ℝ) - 1) * (u : ℝ) * (1 - p) ^ m / 16 := by
    have hpow5 : ((m ^ 5 : ℕ) : ℝ) = (m : ℝ) * (u : ℝ) := by
      dsimp [u]; push_cast; ring
    rw [hpow5]
    have h1 :
        ((m : ℝ) / 2) * (u : ℝ) * (3 / 4 : ℝ) ≤ ((m : ℝ) - 1) * (u : ℝ) * (1 - p) ^ m := by
      have ha : ((m : ℝ) / 2) * (u : ℝ) ≤ ((m : ℝ) - 1) * (u : ℝ) :=
        mul_le_mul_of_nonneg_right hm1_ge (by positivity)
      exact mul_le_mul ha hpow_ge (by norm_num) (mul_nonneg (by linarith) (by positivity))
    linarith
  exact hfinal.trans hFm_ge

/-- Lemma `impossibility-lb` (`main.tex:530-534`) for all `n ≥ 32`: any deterministic
fixed-space online algorithm `A` incurs expected cost at least `(1 / 324) * n` on
`Oblivious-Random-Adversary(n)`. -/
theorem impossibility_lb {n : ℕ} (hn : 32 ≤ n)
    (A : FixedOnlineTSPAlg (AdversarySpace ((fifthRootNat n) ^ 4)) n) :
    (1 / 324 : ℝ) * (n : ℝ) ≤ expectedAdversaryCost hn A := by
  have h5 := impossibility_lb_fifth_power hn A
  set m := fifthRootNat n
  have hm2 : 2 ≤ m := two_le_fifthRootNat hn
  have hlt : n < (m + 1) ^ 5 := lt_succ_fifthRootNat_pow_five n
  have h32n : 32 * n ≤ 243 * m ^ 5 := by
    have hle : 2 * (m + 1) ≤ 3 * m := by omega
    have hpow : (2 * (m + 1)) ^ 5 ≤ (3 * m) ^ 5 := Nat.pow_le_pow_left hle 5
    have h1 : (2 * (m + 1)) ^ 5 = 32 * (m + 1) ^ 5 := by ring
    have h2 : (3 * m) ^ 5 = 243 * m ^ 5 := by ring
    omega
  have h32nR : (32 : ℝ) * (n : ℝ) ≤ (243 : ℝ) * ((m ^ 5 : ℕ) : ℝ) := by
    exact_mod_cast h32n
  linarith

/-- Lemma `impossibility-lb` (`main.tex:530-534`) stated directly for deterministic general
distance-oracle algorithms `A : OnlineMetricTSPAlg n`. -/
theorem impossibility_lb_general {n : ℕ} (hn : 32 ≤ n) (A : OnlineMetricTSPAlg n) :
    (1 / 324 : ℝ) * (n : ℝ) ≤
      ∑ idx : ImpAdvIdx (fifthRootNat n),
        impAdvWeight (fifthRootNat n) idx * A.algCost (impAdvSeq n hn idx) := by
  have h := impossibility_lb hn (A.toFixed (M := AdversarySpace ((fifthRootNat n) ^ 4)))
  unfold expectedAdversaryCost at h
  simpa [OnlineMetricTSPAlg.algCost_toFixed] using h

/-! ### Theorem `no-log-n-and-sqrt-n` (`main.tex:123-125, 438-490`) -/

/-- Theorem `no-log-n-and-sqrt-n` (`main.tex:123-125, 438-490`):
no randomized online metric TSP algorithm obtains both `O(log n)` expected competitive ratio
for the uniform metric and `O(√n)` expected competitive ratio in general (for arbitrary
universe-polymorphic probability spaces `Ω : ℕ → Type u`, arbitrary metric-space universe `v`,
and arbitrary asymptotic threshold `N₀` and constants `C_unif, C_gen`). -/
theorem no_log_n_and_sqrt_n.{u, v} :
    ¬∃ (Ω : ℕ → Type u) (_ : ∀ n, MeasurableSpace (Ω n))
      (μ : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (μ n))
      (R : ∀ n, RandOnlineMetricTSPAlg (Ω n) (μ n) n)
      (N₀ : ℕ) (C_unif C_gen : ℝ),
      (∀ n ≥ N₀, ∀ (M : Type v) [MetricSpace M], IsUniformMetric M →
        ∀ x : Fin n → M,
          (R n).expectedCost x ≤ C_unif * (Real.log (n : ℝ) + 1) * optSeq x) ∧
      (∀ n ≥ N₀, ∀ (M : Type v) [MetricSpace M], ∀ x : Fin n → M,
        (R n).expectedCost x ≤ C_gen * Real.sqrt (n : ℝ) * optSeq x) := by
  rintro ⟨Ω, hms, μ, hprob, R, N₀, C_unif, C_gen, hUnif, hGen⟩
  let Cu : ℝ := max C_unif 0
  let Cg : ℝ := max C_gen 0
  let K : ℝ := 2 * Cg + 11 * Cu
  have hCu_nn : 0 ≤ Cu := le_max_right _ _
  have hCg_nn : 0 ≤ Cg := le_max_right _ _
  have hK_nn : 0 ≤ K := by positivity
  let s : ℕ := Nat.ceil (128 * (K + 1) / 3) + 2
  let m : ℕ := max (max N₀ 2) (s * s)
  have hm2 : 2 ≤ m := le_trans (le_max_right N₀ 2) (le_max_left _ _)
  have hmN₀ : N₀ ≤ m := le_trans (le_max_left N₀ 2) (le_max_left _ _)
  have hss_le : s * s ≤ m := le_max_right _ _
  let n : ℕ := m ^ 5
  have hn32 : 32 ≤ n := by
    have : 2 ^ 5 ≤ m ^ 5 := Nat.pow_le_pow_left hm2 5
    omega
  have hnN₀ : N₀ ≤ n := by
    have hm_le_n : m ≤ m ^ 5 := Nat.le_self_pow (by norm_num) m
    omega
  have hfifth : fifthRootNat n = m := fifthRootNat_pow_five m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let seq : ImpAdvIdx (fifthRootNat n) → Fin n → AdversarySpace ((fifthRootNat n) ^ 4) :=
    impAdvSeq n hn32
  let w : ImpAdvIdx (fifthRootNat n) → ℝ := impAdvWeight (fifthRootNat n)
  have hlb_pt : ∀ ω : Ω n,
      (3 / 128 : ℝ) * (((fifthRootNat n) ^ 5 : ℕ) : ℝ) ≤
        ∑ idx : ImpAdvIdx (fifthRootNat n), w idx * ((R n).alg ω).algCost (seq idx) := by
    intro ω
    have h := impossibility_lb_fifth_power hn32
      (((R n).alg ω).toFixed (M := AdversarySpace ((fifthRootNat n) ^ 4)))
    unfold expectedAdversaryCost at h
    simpa [OnlineMetricTSPAlg.algCost_toFixed, w, seq] using h
  have hlb_int :
      (3 / 128 : ℝ) * ((m ^ 5 : ℕ) : ℝ) ≤
        ∑ idx : ImpAdvIdx (fifthRootNat n), w idx * (R n).expectedCost (seq idx) := by
    have h1 :
        ∫ _ω : Ω n, (3 / 128 : ℝ) * (((fifthRootNat n) ^ 5 : ℕ) : ℝ) ∂(μ n) ≤
          ∫ ω : Ω n,
            (∑ idx : ImpAdvIdx (fifthRootNat n), w idx * ((R n).alg ω).algCost (seq idx)) ∂(μ n) :=
      integral_mono (integrable_const _)
        (integrable_finsetSum Finset.univ fun idx _ ↦
          ((R n).integrable_cost (seq idx)).const_mul (w idx))
        hlb_pt
    have hlhs :
        ∫ _ω : Ω n, (3 / 128 : ℝ) * (((fifthRootNat n) ^ 5 : ℕ) : ℝ) ∂(μ n) =
          (3 / 128 : ℝ) * ((m ^ 5 : ℕ) : ℝ) := by
      simp [integral_const, hfifth]
    have hrhs :
        ∫ ω : Ω n,
            (∑ idx : ImpAdvIdx (fifthRootNat n), w idx * ((R n).alg ω).algCost (seq idx)) ∂(μ n) =
          ∑ idx : ImpAdvIdx (fifthRootNat n), w idx * (R n).expectedCost (seq idx) := by
      rw [integral_finsetSum Finset.univ fun idx _ ↦
        ((R n).integrable_cost (seq idx)).const_mul (w idx)]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [integral_const_mul, (R n).expectedCost_eq]
    rw [hlhs, hrhs] at h1
    exact h1
  -- Upper bound on surviving (`none`) outcome using the uniform-metric hypothesis.
  have hub_none :
      w none * (R n).expectedCost (seq none) ≤ 11 * Cu * Real.sqrt (m : ℝ) * (m : ℝ) ^ 4 := by
    have hu_pos : 0 < (fifthRootNat n) ^ 4 :=
      Nat.pow_pos (Nat.lt_of_lt_of_le (by norm_num) (two_le_fifthRootNat hn32))
    let uSeq : Fin n → UniformMetric (ULift.{v} (Fin ((fifthRootNat n) ^ 4))) := fun k ↦
      match seq none k with
      | .pt i => ⟨ULift.up i⟩
      | .far => ⟨ULift.up ⟨0, hu_pos⟩⟩
    have hdist_eq : ∀ a b : Fin n, dist (seq none a) (seq none b) = dist (uSeq a) (uSeq b) := by
      intro a b
      cases ha : seq none a with
      | far => exact absurd ha (impAdvSeq_none_ne_far hn32 a)
      | pt i =>
        cases hb : seq none b with
        | far => exact absurd hb (impAdvSeq_none_ne_far hn32 b)
        | pt j =>
          dsimp only [uSeq]
          rw [ha, hb, dist_adversarySpace_pt_pt, dist_uniformMetric]
          by_cases hij : i = j
          · simp [hij]
          · have hne : ULift.up.{v} i ≠ ULift.up.{v} j :=
              fun heq ↦ hij (congrArg ULift.down heq)
            simp [hij, hne]
    have hexp_eq : (R n).expectedCost (seq none) = (R n).expectedCost uSeq := by
      rw [(R n).expectedCost_eq, (R n).expectedCost_eq]
      congr 1
      funext ω
      exact ((R n).alg ω).algCost_congr_dist hdist_eq
    have hopt_eq : optSeq (seq none) = optSeq uSeq := optSeq_congr_dist hdist_eq
    have hopt_le : optSeq uSeq ≤ (m : ℝ) ^ 4 := by
      rw [← hopt_eq]
      calc
        optSeq (seq none) ≤ (((fifthRootNat n) ^ 4 : ℕ) : ℝ) :=
          optSeq_adversarySpace_le_of_ne_far (seq none) (impAdvSeq_none_ne_far hn32)
        _ = (m : ℝ) ^ 4 := by rw [hfifth]; push_cast; ring
    have hlog_le : Real.log (n : ℝ) + 1 ≤ 11 * Real.sqrt (m : ℝ) := by
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        simpa using Real.sqrt_le_sqrt hm1
      have hlog_sqrt : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 := by
        have h := Real.add_one_le_exp (Real.log (Real.sqrt (m : ℝ)))
        rw [Real.exp_log hsqrt_pos] at h
        linarith
      have hlog_m : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt (le_of_lt hm_pos)]
        rw [Real.log_pow]
        push_cast
        ring
      have hlog_n : Real.log (n : ℝ) = 5 * Real.log (m : ℝ) := by
        have hn_eq : (n : ℝ) = (m : ℝ) ^ (5 : ℕ) := by dsimp [n]; push_cast; ring
        rw [hn_eq, Real.log_pow]
        push_cast
        ring
      linarith
    have hcost_u : (R n).expectedCost (seq none) ≤ 11 * Cu * Real.sqrt (m : ℝ) * (m : ℝ) ^ 4 := by
      rw [hexp_eq]
      have h1 := hUnif n hnN₀ (UniformMetric (ULift.{v} (Fin ((fifthRootNat n) ^ 4))))
        (isUniformMetric_uniformMetric _) uSeq
      have hlog_nn : 0 ≤ Real.log (n : ℝ) + 1 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith [Real.log_nonneg hn1]
      have h2 : C_unif * (Real.log (n : ℝ) + 1) * optSeq uSeq ≤
          Cu * (11 * Real.sqrt (m : ℝ)) * (m : ℝ) ^ 4 := by
        have ha : C_unif * (Real.log (n : ℝ) + 1) ≤ Cu * (11 * Real.sqrt (m : ℝ)) :=
          le_trans (mul_le_mul_of_nonneg_right (le_max_left C_unif 0) hlog_nn)
            (mul_le_mul_of_nonneg_left hlog_le hCu_nn)
        exact mul_le_mul ha hopt_le (optSeq_nonneg uSeq) (by positivity)
      linarith
    have hw_nn : 0 ≤ w none := impAdvWeight_nonneg (by rw [hfifth]; exact hm2) none
    have hw_le1 : w none ≤ 1 := by
      have h1 : w none + ∑ j : Fin (fifthRootNat n), w (some j) = 1 := by
        simpa [Fintype.sum_option] using sum_impAdvWeight (fifthRootNat n)
      have hsum_nn : 0 ≤ ∑ j : Fin (fifthRootNat n), w (some j) :=
        Finset.sum_nonneg fun j _ ↦ impAdvWeight_nonneg (by rw [hfifth]; exact hm2) (some j)
      linarith
    have hexp_nn : 0 ≤ (R n).expectedCost (seq none) := by
      rw [(R n).expectedCost_eq]
      exact integral_nonneg fun ω ↦ ((R n).alg ω).algCost_nonneg _
    calc
      w none * (R n).expectedCost (seq none)
        ≤ 1 * (R n).expectedCost (seq none) := mul_le_mul_of_nonneg_right hw_le1 hexp_nn
      _ = (R n).expectedCost (seq none) := one_mul _
      _ ≤ 11 * Cu * Real.sqrt (m : ℝ) * (m : ℝ) ^ 4 := hcost_u
  -- Upper bound on stopped (`some j`) outcomes using the general-metric hypothesis.
  have hub_some :
      ∑ j : Fin (fifthRootNat n), w (some j) * (R n).expectedCost (seq (some j)) ≤
        2 * Cg * Real.sqrt (m : ℝ) * (m : ℝ) ^ 4 := by
    have hsqrt_n : Real.sqrt (n : ℝ) = (m : ℝ) ^ 2 * Real.sqrt (m : ℝ) := by
      have hn_eq : (n : ℝ) = ((m : ℝ) ^ 2) ^ 2 * (m : ℝ) := by dsimp [n]; push_cast; ring
      rw [hn_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hpt : ∀ j : Fin (fifthRootNat n),
        (R n).expectedCost (seq (some j)) ≤
          2 * Cg * (m : ℝ) ^ 6 * Real.sqrt (m : ℝ) := by
      intro j
      let lSeq : Fin n → ULift.{v} (AdversarySpace ((fifthRootNat n) ^ 4)) :=
        fun k ↦ ULift.up (seq (some j) k)
      have hdist_eq : ∀ a b : Fin n, dist (seq (some j) a) (seq (some j) b) =
          dist (lSeq a) (lSeq b) := fun _ _ ↦ rfl
      have hexp_eq : (R n).expectedCost (seq (some j)) = (R n).expectedCost lSeq := by
        rw [(R n).expectedCost_eq, (R n).expectedCost_eq]
        congr 1
        funext ω
        exact ((R n).alg ω).algCost_congr_dist hdist_eq
      have hopt_le : optSeq lSeq ≤ 2 * (m : ℝ) ^ 4 := by
        rw [← optSeq_congr_dist hdist_eq]
        calc
          optSeq (seq (some j)) ≤ 2 * (((fifthRootNat n) ^ 4 : ℕ) : ℝ) :=
            optSeq_adversarySpace_le (seq (some j))
          _ = 2 * (m : ℝ) ^ 4 := by rw [hfifth]; push_cast; ring
      rw [hexp_eq]
      have h1 := hGen n hnN₀ (ULift.{v} (AdversarySpace ((fifthRootNat n) ^ 4))) lSeq
      have h2 : C_gen * Real.sqrt (n : ℝ) * optSeq lSeq ≤
          Cg * Real.sqrt (n : ℝ) * (2 * (m : ℝ) ^ 4) := by
        have ha : C_gen * Real.sqrt (n : ℝ) ≤ Cg * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left C_gen 0) (Real.sqrt_nonneg _)
        exact mul_le_mul ha hopt_le (optSeq_nonneg lSeq) (by positivity)
      have h3 : Cg * ((m : ℝ) ^ 2 * Real.sqrt (m : ℝ)) * (2 * (m : ℝ) ^ 4) =
          2 * Cg * (m : ℝ) ^ 6 * Real.sqrt (m : ℝ) := by ring
      rw [hsqrt_n] at h1 h2
      exact (h1.trans h2).trans_eq h3
    have hsum_le :
        ∑ j : Fin (fifthRootNat n), w (some j) * (R n).expectedCost (seq (some j)) ≤
          (∑ j : Fin (fifthRootNat n), w (some j)) *
            (2 * Cg * (m : ℝ) ^ 6 * Real.sqrt (m : ℝ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (hpt j)
        (impAdvWeight_nonneg (by rw [hfifth]; exact hm2) (some j))
    have hw_sum : ∑ j : Fin (fifthRootNat n), w (some j) ≤ 1 / (m : ℝ) ^ 2 := by
      calc
        ∑ j : Fin (fifthRootNat n), w (some j) ≤ 1 / ((fifthRootNat n : ℝ)) ^ 2 :=
          sum_impAdvWeight_some_le (m := fifthRootNat n) (by rw [hfifth]; exact hm2)
        _ = 1 / (m : ℝ) ^ 2 := by rw [hfifth]
    have hprod :
        (1 / (m : ℝ) ^ 2) * (2 * Cg * (m : ℝ) ^ 6 * Real.sqrt (m : ℝ)) =
          2 * Cg * Real.sqrt (m : ℝ) * (m : ℝ) ^ 4 := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp
    calc
      ∑ j : Fin (fifthRootNat n), w (some j) * (R n).expectedCost (seq (some j))
        ≤ (∑ j : Fin (fifthRootNat n), w (some j)) *
            (2 * Cg * (m : ℝ) ^ 6 * Real.sqrt (m : ℝ)) := hsum_le
      _ ≤ (1 / (m : ℝ) ^ 2) * (2 * Cg * (m : ℝ) ^ 6 * Real.sqrt (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hw_sum (by positivity)
      _ = 2 * Cg * Real.sqrt (m : ℝ) * (m : ℝ) ^ 4 := hprod
  -- Combine lower and upper bounds to reach a contradiction.
  have htot_ub :
      ∑ idx : ImpAdvIdx (fifthRootNat n), w idx * (R n).expectedCost (seq idx) ≤
        K * Real.sqrt (m : ℝ) * (m : ℝ) ^ 4 := by
    rw [Fintype.sum_option]
    dsimp [K]
    linarith
  have hsqrt_gt : 128 * (K + 1) / 3 < Real.sqrt (m : ℝ) := by
    have hceil : 128 * (K + 1) / 3 ≤ (Nat.ceil (128 * (K + 1) / 3) : ℝ) :=
      Nat.le_ceil _
    have hs_gt : 128 * (K + 1) / 3 < (s : ℝ) := by
      dsimp [s]
      push_cast
      linarith
    have hs_le : (s : ℝ) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by positivity) (le_of_lt hm_pos)]
      have hssR : ((s * s : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hss_le
      push_cast at hssR
      nlinarith
    exact lt_of_lt_of_le hs_gt hs_le
  have hK_lt : K * Real.sqrt (m : ℝ) * (m : ℝ) ^ 4 < (3 / 128 : ℝ) * ((m ^ 5 : ℕ) : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have h1 : K < (3 / 128 : ℝ) * Real.sqrt (m : ℝ) := by linarith
    have h2 : K * (Real.sqrt (m : ℝ) * (m : ℝ) ^ 4) <
        ((3 / 128 : ℝ) * Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) * (m : ℝ) ^ 4) :=
      mul_lt_mul_of_pos_right h1 (by positivity)
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hm_pos)
    have hpow5 : ((m ^ 5 : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) ^ 4 := by push_cast; ring
    have hrhs :
        ((3 / 128 : ℝ) * Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) * (m : ℝ) ^ 4) =
          (3 / 128 : ℝ) * ((m ^ 5 : ℕ) : ℝ) := by
      rw [hpow5]
      calc
        ((3 / 128 : ℝ) * Real.sqrt (m : ℝ)) * (Real.sqrt (m : ℝ) * (m : ℝ) ^ 4)
          = (3 / 128 : ℝ) * ((Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (m : ℝ) ^ 4) := by ring
        _ = (3 / 128 : ℝ) * ((m : ℝ) * (m : ℝ) ^ 4) := by rw [hsq]
    linarith
  linarith

end Papers.arxiv_2504_17716
