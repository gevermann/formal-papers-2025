module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Joshi, "Multi-Way Co-Ranking:
   Index-Space Partitioning of Sorted Sequences Without Merge", arXiv:2510.22882,
   https://arxiv.org/abs/2510.22882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22882.Algorithm
public import Papers.arxiv_2510_22882.Exchange

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Complexity Bounds, Adversarial Lower Bounds, and Non-Vacuity Witnesses

This module formalizes Section 6 (*Complexity Analysis*, `main.tex:299-333`) of
`arXiv:2510.22882` (also reflected in the Abstract `main.tex:55`, Introduction `main.tex:86-93`,
and Conclusion `main.tex:353`), separating the true complexity bounds from the claims that fail
uniformly in `(m, N)`:

## Main results

### Valid upper bounds (Section 6)
- `coRankRounds_le_roundBudget`: Algorithm 2 terminates in at most
  `∑_{t : n_t > 0} (1 + ⌈log_2 n_t⌉)` rounds (per-list `O(log n_t)` halving reductions,
  `main.tex:313-315`).
- `coRankRounds_le_m_mul_clog`: at most `m * (1 + ⌈log_2 N⌉)` rounds (recovering `O(log N)` for
  fixed `m`).
- `coRankHeapSwaps_le_roundBudget`, `coRankHeapSwaps_le_m_mul_clog`: total indexed-heap sift
  swaps bounded by `(2 * m + 4 * roundBudget L) * Nat.log 2 m` (`O(log m)` per round,
  `main.tex:322-323`).
- `coRankState_space_linear`: auxiliary state uses `9 * m + 2` words (`O(m)` space,
  `main.tex:325, 332`).

### Adversarial lower bound and Section 6 refutations
- `adversarialFamily`, `adversarialFamily_rounds_ge`: for every `k > 0` and `r : ℕ`, on `m = 2 * k`
  strictly sorted, pairwise-disjoint sequences of length `2 ^ r` (`N = 2 * k * 2 ^ r`,
  `K = k * 2 ^ r`), Algorithm 2 executes at least `k * (r + 1)` rounds, matching the upper bound
  `∑_t (1 + ⌈log_2 n_t⌉) = 2 * k * (r + 1)` up to a factor of `2`.
- `complexity_log_sum_rounds_refuted`: refutes `T = O(log(∑_t n_t))` (`main.tex:316-321, 86-88`)
  uniformly in `(m, N)`.
- `complexity_log_sum_log_m_refuted`: refutes the overall `O(log(∑_t n_t) * log m)` time bound
  (`main.tex:55, 92, 324, 330, 353`) uniformly in `(m, N)`.
- `sumBoundWidth_no_geometric_decay`: refutes geometric decay of `∑_t (Ub[t] - Lb[t])`
  (`main.tex:316-318`), showing that `∑_t (Ub[t] - Lb[t])` can remain strictly constant across
  rounds (`2 * k * 2 ^ r > 0` after round 1 for all `k > 0, r : ℕ`, and `2 * k` across all `k`
  rounds when `r = 0`).

### Unconditional non-degenerate witnesses
- `witness_theorem_convergence_and_validity`, `witness_lemma_local_extremal_optimality`,
  `witness_indexedMinHeap`: concrete multi-sequence witnesses confirming non-vacuity of all
  standing hypotheses and algorithmic specifications.
-/

namespace Papers.arxiv_2510_22882

public section

section UpperBounds

variable {α : Type*} [LinearOrder α] {m : ℕ}

/-- Per-list initial halving bound (`main.tex:313-315`): each sequence `t` starts with
`listPotential ≤ 1 + ⌈log_2 |L_t|⌉` (or `0` when `|L_t| = 0`), bounding the number of rounds in
which list `t` can be the limiting side of a halving update. -/
public theorem init_listPotential_le {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} (hK : K ≤ totalLen L) (t : Fin m) :
    listPotential (canonicalCoRank L K) (initCoRankStateWithCost L K).1 t ≤
      if (L t).length = 0 then 0 else 1 + Nat.clog 2 (L t).length :=
  listPotential_le_of_invariant
    (initCoRankStateWithCost_spec L hK (canonicalCoRank_isCanonical hL hK)).1 t

/-- Sharp upper bound on Algorithm 2 rounds: at most `roundBudget L = ∑_{t : n_t > 0}
(1 + ⌈log_2 n_t⌉)`. -/
public theorem coRankRounds_le_roundBudget {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} (hm : 0 < m) (hK : K ≤ totalLen L) :
    coRankRounds L K ≤ roundBudget L :=
  (theorem_convergence_and_validity hL hm hK).2.1

/-- Coarse `m`-factor round bound: `coRankRounds L K ≤ m * (1 + ⌈log_2 (∑_t |L_t|)⌉)`.
In particular, for fixed `m`, Algorithm 2 uses `O(log(∑_t n_t))` rounds. -/
public theorem coRankRounds_le_m_mul_clog {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} (hm : 0 < m) (hK : K ≤ totalLen L) :
    coRankRounds L K ≤ m * (1 + Nat.clog 2 (totalLen L)) :=
  le_trans (coRankRounds_le_roundBudget hL hm hK) (roundBudget_le_m_mul_clog L)

/-- Total indexed-heap sift swaps expressed in terms of executed rounds (`main.tex:322-323`):
at most `2 * m * ⌊log_2 m⌋` swaps during heap construction plus `4 * ⌊log_2 m⌋` swaps per round. -/
public theorem coRankHeapSwaps_le_of_rounds {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} (hm : 0 < m) (hK : K ≤ totalLen L) :
    coRankHeapSwaps L K ≤ 2 * m * Nat.log 2 m + coRankRounds L K * (4 * Nat.log 2 m) :=
  coRankHeapSwaps_le_init_add_rounds hL hm hK

/-- Sharp total indexed-heap sift swap bound:
`coRankHeapSwaps L K ≤ (2 * m + 4 * roundBudget L) * Nat.log 2 m`, giving total heap work
`O((m + ∑_t log(n_t + 1)) * log m)`. -/
public theorem coRankHeapSwaps_le_roundBudget {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} (hm : 0 < m) (hK : K ≤ totalLen L) :
    coRankHeapSwaps L K ≤ (2 * m + 4 * roundBudget L) * Nat.log 2 m := by
  have h1 := coRankHeapSwaps_le_of_rounds hL hm hK
  have h2 := coRankRounds_le_roundBudget hL hm hK
  have hmul :
      coRankRounds L K * (4 * Nat.log 2 m) ≤ roundBudget L * (4 * Nat.log 2 m) :=
    Nat.mul_le_mul_right _ h2
  have hlin :
      2 * m * Nat.log 2 m + roundBudget L * (4 * Nat.log 2 m) =
        (2 * m + 4 * roundBudget L) * Nat.log 2 m := by
    rw [Nat.add_mul]
    congr 1
    ac_rfl
  omega

/-- Total indexed-heap sift swap bound in `(m, N)`:
`coRankHeapSwaps L K ≤ (2 * m + 4 * m * (1 + ⌈log_2 N⌉)) * ⌊log_2 m⌋`. -/
public theorem coRankHeapSwaps_le_m_mul_clog {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} (hm : 0 < m) (hK : K ≤ totalLen L) :
    coRankHeapSwaps L K ≤
      (2 * m + 4 * (m * (1 + Nat.clog 2 (totalLen L)))) * Nat.log 2 m := by
  have h1 := coRankHeapSwaps_le_of_rounds hL hm hK
  have h2 := coRankRounds_le_m_mul_clog hL hm hK
  have hmul :
      coRankRounds L K * (4 * Nat.log 2 m) ≤
        m * (1 + Nat.clog 2 (totalLen L)) * (4 * Nat.log 2 m) :=
    Nat.mul_le_mul_right _ h2
  have hlin :
      2 * m * Nat.log 2 m + m * (1 + Nat.clog 2 (totalLen L)) * (4 * Nat.log 2 m) =
        (2 * m + 4 * (m * (1 + Nat.clog 2 (totalLen L)))) * Nat.log 2 m := by
    rw [Nat.add_mul]
    congr 1
    ac_rfl
  omega

/-- Auxiliary memory bound (`main.tex:325, 332`): `CoRankState` uses `9 * m + 2` words (`O(m)`),
independent of sequence lengths `n_t` and target rank `K`. -/
public theorem coRankState_space_linear (m : ℕ) :
    CoRankState.spaceWords m = 9 * m + 2 :=
  CoRankState.spaceWords_eq m

end UpperBounds

section AdversarialLowerBound

/-- Adversarial family of `m = 2 * k` strictly sorted, pairwise-disjoint sequences of length
`2 ^ r`:
- Lists `t < k` contain the large values `[(k + t) * 2^r, ..., (k + t + 1) * 2^r - 1]`.
- Lists `t ≥ k` contain the small values `[(t - k) * 2^r, ..., (t - k + 1) * 2^r - 1]`.
Water-filling for `K = k * 2 ^ r` initializes `i_0 = (2^r, ..., 2^r, 0, ..., 0)`, whereas the
unique canonical co-rank vector is `i* = (0, ..., 0, 2^r, ..., 2^r)`. -/
@[expose] public def adversarialFamily (k r : ℕ) : Fin (2 * k) → List ℕ :=
  fun t ↦
    if t.val < k then
      List.ofFn (fun j : Fin (2 ^ r) ↦ (k + t.val) * 2 ^ r + j.val)
    else
      List.ofFn (fun j : Fin (2 ^ r) ↦ (t.val - k) * 2 ^ r + j.val)

/-- Canonical co-rank vector for `adversarialFamily k r` at target rank `K = k * 2 ^ r`. -/
@[expose] public def adversarialStar (k r : ℕ) : Fin (2 * k) → ℕ :=
  fun t ↦ if t.val < k then 0 else 2 ^ r

/-- Total width of explicit bounds `∑_t (Ub[t] - Lb[t])`, the quantity denoted
`Φ = ∑_t (U_b[t] - L_b[t])` in Section 6 (`main.tex:316-318`). -/
@[expose] public def sumBoundWidth {α : Type*} {m : ℕ} (s : CoRankState m α) : ℕ :=
  ∑ t : Fin m, (s.ub t - s.lb t)

private theorem card_fin_two_mul_lt (k : ℕ) :
    (Finset.univ.filter (fun t : Fin (2 * k) ↦ t.val < k)).card = k := by
  calc
    (Finset.univ.filter (fun t : Fin (2 * k) ↦ t.val < k)).card
      = (Finset.univ : Finset (Fin k)).card := by
        symm
        refine Finset.card_bij (fun (i : Fin k) _ ↦ (⟨i.val, by omega⟩ : Fin (2 * k))) ?_ ?_ ?_
        · intro i _
          simp
        · intro a _ b _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨⟨t.val, ht⟩, Finset.mem_univ _, Fin.ext rfl⟩
    _ = k := by simp

private theorem card_fin_two_mul_ge (k : ℕ) :
    (Finset.univ.filter (fun t : Fin (2 * k) ↦ ¬t.val < k)).card = k := by
  calc
    (Finset.univ.filter (fun t : Fin (2 * k) ↦ ¬t.val < k)).card
      = (Finset.univ : Finset (Fin k)).card := by
        symm
        refine Finset.card_bij (fun (i : Fin k) _ ↦ (⟨k + i.val, by omega⟩ : Fin (2 * k)))
          ?_ ?_ ?_
        · intro i _
          simp
        · intro a _ b _ h
          have hv : k + a.val = k + b.val := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨⟨t.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    _ = k := by simp

/-- Every sequence in `adversarialFamily k r` has length `2 ^ r`. -/
public theorem adversarialFamily_length (k r : ℕ) (t : Fin (2 * k)) :
    (adversarialFamily k r t).length = 2 ^ r := by
  unfold adversarialFamily
  split_ifs <;> simp

/-- Total length of `adversarialFamily k r` is `2 * k * 2 ^ r`. -/
public theorem adversarialFamily_totalLen (k r : ℕ) :
    totalLen (adversarialFamily k r) = 2 * k * 2 ^ r := by
  rw [totalLen_eq_sum]
  simp [adversarialFamily_length]

/-- Every sequence in `adversarialFamily k r` is sorted non-decreasing (in fact strictly
increasing). -/
public theorem adversarialFamily_sorted (k r : ℕ) :
    ∀ t : Fin (2 * k), (adversarialFamily k r t).SortedLE := by
  intro t
  unfold adversarialFamily
  rw [List.sortedLE_iff_pairwise, List.pairwise_iff_getElem]
  split_ifs <;> intro i j hi hj hij <;> simp only [List.getElem_ofFn] <;> omega

/-- `adversarialStar k r` is the unique canonical co-rank vector for `adversarialFamily k r` at
target rank `K = k * 2 ^ r`. -/
public theorem adversarialStar_isCanonical (k r : ℕ) :
    IsCanonicalCoRank (adversarialFamily k r) (k * 2 ^ r) (adversarialStar k r) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t
    rw [adversarialFamily_length]
    unfold adversarialStar
    split_ifs
    · exact Nat.zero_le _
    · exact le_rfl
  · unfold adversarialStar
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
      card_fin_two_mul_ge k]
  · intro s t
    by_cases hs : s.val < k
    · have h0 : adversarialStar k r s = 0 := by simp [adversarialStar, hs]
      have hl : leftVal (adversarialFamily k r) (adversarialStar k r) s = negInf :=
        leftVal_zero _ _ h0
      rw [leftKey_le_rightKey_iff, hl]
      have hne : rightVal (adversarialFamily k r) (adversarialStar k r) t ≠ negInf :=
        rightVal_ne_negInf _ _ _
      exact Or.inl (lt_of_le_of_ne (negInf_le _) hne.symm)
    · by_cases ht : t.val < k
      · have hs_val : adversarialStar k r s = 2 ^ r := by simp [adversarialStar, hs]
        have ht_val : adversarialStar k r t = 0 := by simp [adversarialStar, ht]
        have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
        have hs_pos : 0 < adversarialStar k r s := by omega
        have hs_le : adversarialStar k r s ≤ (adversarialFamily k r s).length := by
          rw [adversarialFamily_length]; omega
        have ht_lt : adversarialStar k r t < (adversarialFamily k r t).length := by
          rw [adversarialFamily_length]; omega
        have hl :
            leftVal (adversarialFamily k r) (adversarialStar k r) s =
              ofVal ((s.val - k) * 2 ^ r + (2 ^ r - 1)) := by
          rw [leftVal_of_pos _ _ hs_pos hs_le]
          congr 1
          simp only [adversarialFamily, hs, ↓reduceIte, List.getElem_ofFn, hs_val]
        have hr :
            rightVal (adversarialFamily k r) (adversarialStar k r) t =
              ofVal ((k + t.val) * 2 ^ r) := by
          rw [rightVal_of_lt _ _ ht_lt]
          congr 1
          simp only [adversarialFamily, ht, ↓reduceIte, List.getElem_ofFn, ht_val, add_zero]
        have hlt_nat : (s.val - k) * 2 ^ r + (2 ^ r - 1) < (k + t.val) * 2 ^ r := by
          have h1 : s.val - k + 1 ≤ k + t.val := by omega
          have h2 : (s.val - k + 1) * 2 ^ r ≤ (k + t.val) * 2 ^ r := Nat.mul_le_mul_right _ h1
          rw [Nat.add_mul, Nat.one_mul] at h2
          omega
        rw [leftKey_le_rightKey_iff, hl, hr]
        exact Or.inl (ofVal_lt_ofVal.mpr hlt_nat)
      · have ht_ge : (adversarialFamily k r t).length ≤ adversarialStar k r t := by
          rw [adversarialFamily_length]; simp [adversarialStar, ht]
        have hr : rightVal (adversarialFamily k r) (adversarialStar k r) t = posInf :=
          rightVal_of_ge _ _ ht_ge
        rw [leftKey_le_rightKey_iff, hr]
        have hne : leftVal (adversarialFamily k r) (adversarialStar k r) s ≠ posInf :=
          leftVal_ne_posInf _ _ _
        exact Or.inl (lt_of_le_of_ne (le_posInf _) hne)

private theorem adversarialFamily_init_idx (k r : ℕ) (t : Fin (2 * k)) :
    (initCoRankStateWithCost (adversarialFamily k r) (k * 2 ^ r)).1.idx t =
      if t.val < k then 2 ^ r else 0 := by
  have hsum :
      k * 2 ^ r =
        ∑ s ∈ Finset.univ.filter (fun s : Fin (2 * k) ↦ s.val < k),
          (adversarialFamily k r s).length := by
    simp [adversarialFamily_length, card_fin_two_mul_lt k]
  have hwf := waterFill_eq_prefix (adversarialFamily k r) hsum t
  rw [initCoRankStateWithCost_idx]
  simpa [adversarialFamily_length] using hwf

private def lowerListPot (x : ℕ) : ℕ :=
  if x = 0 then 0 else Nat.log 2 x + 1

private def lowerPotential (k : ℕ) (idx : Fin (2 * k) → ℕ) : ℕ :=
  ∑ t : Fin (2 * k), if t.val < k then lowerListPot (idx t) else 0

private theorem lowerListPot_step {x y : ℕ} (hx : 0 < x) (hy : x / 2 ≤ y) :
    lowerListPot x ≤ lowerListPot y + 1 := by
  unfold lowerListPot
  simp only [Nat.ne_of_gt hx, ↓reduceIte]
  by_cases hy0 : y = 0
  · have hx1 : x = 1 := by omega
    subst hx1
    simp [hy0]
  · simp only [hy0, ↓reduceIte]
    by_cases hx2 : x < 2
    · have hx1 : x = 1 := by omega
      subst hx1
      simp
    · have hlog_pos : 1 ≤ Nat.log 2 x := Nat.log_pos (by decide) (by omega)
      have hpow_le : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
      have hpow_pred : 2 ^ (Nat.log 2 x - 1) ≤ y := by
        have hsub : (Nat.log 2 x - 1) + 1 = Nat.log 2 x := Nat.sub_add_cancel hlog_pos
        have h2 : 2 ^ (Nat.log 2 x - 1) * 2 = 2 ^ Nat.log 2 x := by
          conv_rhs => rw [← hsub]
          rw [Nat.pow_succ]
        omega
      have hle : Nat.log 2 x - 1 ≤ Nat.log 2 y := Nat.le_log_of_pow_le (by decide) hpow_pred
      omega

private theorem lowerPotential_le_runCoRankFuel (k r : ℕ) (hk : 0 < k) :
    ∀ (fuel : ℕ) (s : CoRankState (2 * k) ℕ),
      CoRankInvariant (adversarialFamily k r) (k * 2 ^ r) (adversarialStar k r) s →
      halvingPotential (adversarialStar k r) s < fuel →
      lowerPotential k s.idx ≤ (runCoRankFuel (adversarialFamily k r) fuel s).2.1 := by
  have hm : 0 < 2 * k := by omega
  have hL := adversarialFamily_sorted k r
  have hstar := adversarialStar_isCanonical k r
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro s hinv hlt
    by_cases heq : s.idx = adversarialStar k r
    · have hzero : lowerPotential k s.idx = 0 := by
        rw [heq]
        unfold lowerPotential
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        split_ifs with ht
        · simp [adversarialStar, ht, lowerListPot]
        · rfl
      rw [hzero]
      exact Nat.zero_le _
    · obtain ⟨s', p, q, delta, swaps, hstep, hp_gt, hq_lt, hpq, hdelta, _, _, _, hs'_idx,
          hinv', hpot_lt, _⟩ :=
        coRankStep_spec_of_ne hL hm hinv hstar heq
      have hp_lt_k : p.val < k := by
        by_contra hge
        have hsp : adversarialStar k r p = 2 ^ r := by simp [adversarialStar, hge]
        have hle := (hinv.bounds p).2.1.trans (hinv.bounds p).2.2
        rw [adversarialFamily_length] at hle
        omega
      have hq_ge_k : ¬q.val < k := by
        intro hlt_k
        have hsq : adversarialStar k r q = 0 := by simp [adversarialStar, hlt_k]
        omega
      have hlb_p : s.lb p = 0 := by
        have h1 := (hinv.contains_star p).1
        have h2 : adversarialStar k r p = 0 := by simp [adversarialStar, hp_lt_k]
        omega
      have hdelta_le : delta ≤ (s.idx p + 1) / 2 := by
        rw [hdelta, hlb_p, Nat.sub_zero]
        exact min_le_left _ _
      have hs'_p : s.idx p / 2 ≤ s'.idx p := by
        rw [hs'_idx, Function.update_of_ne hpq, Function.update_self]
        omega
      have hpot_drop : lowerPotential k s.idx ≤ lowerPotential k s'.idx + 1 := by
        unfold lowerPotential
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        have hrest :
            ∑ t ∈ Finset.univ.erase p, (if t.val < k then lowerListPot (s.idx t) else 0) =
              ∑ t ∈ Finset.univ.erase p, (if t.val < k then lowerListPot (s'.idx t) else 0) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have htp : t ≠ p := Finset.ne_of_mem_erase ht
          split_ifs with htk
          · have htq : t ≠ q := fun h ↦ hq_ge_k (h ▸ htk)
            rw [hs'_idx, Function.update_of_ne htq, Function.update_of_ne htp]
          · rfl
        have hp_step : lowerListPot (s.idx p) ≤ lowerListPot (s'.idx p) + 1 :=
          lowerListPot_step (by omega) hs'_p
        simp only [hp_lt_k, ↓reduceIte, hrest]
        omega
      have hrec := ih s' hinv' (by omega)
      rw [runCoRankFuel_succ_stepped_rounds hstep]
      omega

/-- **Exact adversarial lower bound**: On `adversarialFamily k r` (`m = 2 * k` strictly sorted,
pairwise-disjoint sequences of length `2 ^ r`, `N = 2 * k * 2 ^ r`, `K = k * 2 ^ r`), Algorithm 2
executes at least `k * (r + 1)` rounds, proving `Ω(m * (log(N / m) + 1))` rounds and matching the
upper bound `roundBudget = 2 * k * (r + 1)` within a factor of `2`. -/
public theorem adversarialFamily_rounds_ge (k r : ℕ) (hk : 0 < k) :
    k * (r + 1) ≤ coRankRounds (adversarialFamily k r) (k * 2 ^ r) := by
  have hL := adversarialFamily_sorted k r
  have hK : k * 2 ^ r ≤ totalLen (adversarialFamily k r) := by
    rw [adversarialFamily_totalLen]
    exact Nat.mul_le_mul_right _ (by omega)
  have hstar := adversarialStar_isCanonical k r
  have hinit := (initCoRankStateWithCost_spec (adversarialFamily k r) hK hstar).1
  have hpot_le := halvingPotential_le_roundBudget hinit
  have hlow := lowerPotential_le_runCoRankFuel k r hk
    (roundBudget (adversarialFamily k r) + 1)
    (initCoRankStateWithCost (adversarialFamily k r) (k * 2 ^ r)).1
    hinit (by omega)
  have hinit_pot :
      lowerPotential k (initCoRankStateWithCost (adversarialFamily k r) (k * 2 ^ r)).1.idx =
        k * (r + 1) := by
    unfold lowerPotential
    have hterm :
        ∀ t : Fin (2 * k),
          (if t.val < k then
              lowerListPot
                ((initCoRankStateWithCost (adversarialFamily k r) (k * 2 ^ r)).1.idx t)
            else 0) =
          if t.val < k then r + 1 else 0 := by
      intro t
      split_ifs with ht
      · rw [adversarialFamily_init_idx k r t, ite_eq_left ht]
        unfold lowerListPot
        simp [Nat.log_pow (by decide : 1 < 2) r]
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero,
      card_fin_two_mul_lt k]
  rw [hinit_pot] at hlow
  exact hlow

private theorem quad_step_lt (u : ℕ) (hu : 2 ≤ u) :
    (2 * (u + 1) + 2) ^ 2 < 2 * (2 * u + 2) ^ 2 := by
  have hlhs : (2 * (u + 1) + 2) ^ 2 = 4 * (u * u) + 16 * u + 16 := by
    rw [show 2 * (u + 1) + 2 = 2 * u + 4 by omega, Nat.pow_two, Nat.add_mul, Nat.mul_add,
      Nat.mul_add]
    have hm : 2 * u * (2 * u) = 4 * (u * u) := by ac_rfl
    omega
  have hrhs : 2 * (2 * u + 2) ^ 2 = 8 * (u * u) + 16 * u + 8 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hm : 2 * u * (2 * u) = 4 * (u * u) := by ac_rfl
    omega
  have hsq : 4 ≤ u * u := Nat.mul_le_mul hu hu
  omega

private theorem quad_lt_two_pow (t : ℕ) : (2 * t + 2) ^ 2 < 2 ^ (t + 6) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rcases t with _ | _ | t
    · decide
    · decide
    · calc
        (2 * (t + 2 + 1) + 2) ^ 2 < 2 * (2 * (t + 2) + 2) ^ 2 := quad_step_lt (t + 2) (by omega)
        _ < 2 * 2 ^ (t + 2 + 6) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (t + 2 + 1 + 6) := by
            have h1 : t + 2 + 1 + 6 = (t + 2 + 6) + 1 := by omega
            conv_rhs => rw [h1, Nat.pow_succ, Nat.mul_comm]

private theorem mul_sq_lt_two_pow (B : ℕ) :
    B * (2 * B + 14) ^ 2 < 2 ^ (2 * B + 12) := by
  have h1 : (2 * (B + 6) + 2) ^ 2 < 2 ^ (B + 6 + 6) := quad_lt_two_pow (B + 6)
  have h1' : (2 * B + 14) ^ 2 < 2 ^ (B + 12) := by
    simpa [show 2 * (B + 6) + 2 = 2 * B + 14 by omega, show B + 6 + 6 = B + 12 by omega] using h1
  have h2 : B ≤ 2 ^ B := le_of_lt Nat.lt_two_pow_self
  have hmul : B * (2 * B + 14) ^ 2 < 2 ^ B * 2 ^ (B + 12) :=
    Nat.mul_lt_mul_of_le_of_lt h2 h1' (Nat.two_pow_pos B)
  have hexp : 2 ^ B * 2 ^ (B + 12) = 2 ^ (2 * B + 12) := by
    rw [← Nat.pow_add, show B + (B + 12) = 2 * B + 12 by omega]
  omega

private theorem clog_two_pow (n : ℕ) : Nat.clog 2 (2 ^ n) = n := by
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le_rfl
  · by_cases hn : n = 0
    · omega
    · have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      have hgt : n - 1 < Nat.clog 2 (2 ^ n) :=
        (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hlt
      omega

/-- **Refutation of the Section 6 round bound (`main.tex:316-321`, `main.tex:86-88`)**:
Algorithm 2's round count is NOT `O(log(∑_t n_t))` uniformly in `(m, N)` (even allowing arbitrary
multiplicative constant `C`, additive offset `D`, and asymptotic threshold `N₀`). For all
`C D N₀ : ℕ`, there exists a valid instance `(m, L, K)` with `N₀ ≤ m`, `N₀ ≤ totalLen L`, and
strictly sorted, pairwise-disjoint sequences whose executed round count strictly exceeds
`C * (1 + ⌈log_2 (totalLen L)⌉) + D`. -/
public theorem complexity_log_sum_rounds_refuted :
    ∀ C D N₀ : ℕ, ∃ (m : ℕ) (_ : 0 < m) (L : Fin m → List ℕ) (K : ℕ),
      N₀ ≤ m ∧ N₀ ≤ totalLen L ∧ (∀ t, (L t).SortedLE) ∧ K ≤ totalLen L ∧
      C * (1 + Nat.clog 2 (totalLen L)) + D < coRankRounds L K := by
  intro C D N₀
  let B : ℕ := C + D + N₀ + 1
  let e : ℕ := 2 * B + 12
  let k : ℕ := 2 ^ e
  have hm_eq : 2 * k = 2 ^ (e + 1) := by
    simp [k, Nat.pow_succ, Nat.mul_comm]
  have hN : totalLen (adversarialFamily k 0) = 2 ^ (e + 1) := by
    rw [adversarialFamily_totalLen]
    simpa [Nat.pow_zero, Nat.mul_one] using hm_eq
  have hN0_le : N₀ ≤ 2 * k := by
    have h1 : B < 2 ^ B := Nat.lt_two_pow_self
    have h2 : 2 ^ B ≤ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  refine ⟨2 * k, Nat.mul_pos (by decide) (Nat.two_pow_pos e), adversarialFamily k 0, k * 2 ^ 0,
    hN0_le, ?_, adversarialFamily_sorted k 0, ?_, ?_⟩
  · rw [hN, ← hm_eq]; exact hN0_le
  · rw [adversarialFamily_totalLen]; omega
  · have hrounds : k ≤ coRankRounds (adversarialFamily k 0) (k * 2 ^ 0) := by
      simpa using adversarialFamily_rounds_ge k 0 (Nat.two_pow_pos e)
    rw [hN, clog_two_pow (e + 1)]
    have hsq := mul_sq_lt_two_pow B
    have he2 : 1 + (e + 1) = 2 * B + 14 := by omega
    rw [he2]
    have hle1 : 2 * B + 14 ≤ (2 * B + 14) ^ 2 :=
      Nat.le_self_pow (by decide : 2 ≠ 0) (2 * B + 14)
    have hle2 : D ≤ D * (2 * B + 14) ^ 2 :=
      Nat.le_mul_of_pos_right D (Nat.pow_pos (by omega))
    have hle3 : C * (2 * B + 14) + D ≤ (C + D) * (2 * B + 14) ^ 2 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left C hle1) hle2
    have hle4 : (C + D) * (2 * B + 14) ^ 2 ≤ B * (2 * B + 14) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    calc
      C * (2 * B + 14) + D ≤ (C + D) * (2 * B + 14) ^ 2 := hle3
      _ ≤ B * (2 * B + 14) ^ 2 := hle4
      _ < 2 ^ (2 * B + 12) := hsq
      _ = k := rfl
      _ ≤ coRankRounds (adversarialFamily k 0) (k * 2 ^ 0) := hrounds

/-- **Refutation of the Section 6 overall time bound (`main.tex:55, 92, 324, 330, 353`)**:
Because each round performs at least one unit of work, `coRankRounds L K` lower-bounds total
runtime; yet for all `C D N₀ : ℕ`, there exists a valid instance `(m, L, K)` with `N₀ ≤ m` and
`N₀ ≤ totalLen L` whose round count alone strictly exceeds
`C * (1 + ⌈log_2 (totalLen L)⌉) * (1 + ⌈log_2 m⌉) + D`. Thus Algorithm 2 is NOT
`O(log(∑_t n_t) * log m)` uniformly in `(m, N)`. -/
public theorem complexity_log_sum_log_m_refuted :
    ∀ C D N₀ : ℕ, ∃ (m : ℕ) (_ : 0 < m) (L : Fin m → List ℕ) (K : ℕ),
      N₀ ≤ m ∧ N₀ ≤ totalLen L ∧ (∀ t, (L t).SortedLE) ∧ K ≤ totalLen L ∧
      C * (1 + Nat.clog 2 (totalLen L)) * (1 + Nat.clog 2 m) + D < coRankRounds L K := by
  intro C D N₀
  let B : ℕ := C + D + N₀ + 1
  let e : ℕ := 2 * B + 12
  let k : ℕ := 2 ^ e
  have hm_eq : 2 * k = 2 ^ (e + 1) := by
    simp [k, Nat.pow_succ, Nat.mul_comm]
  have hN : totalLen (adversarialFamily k 0) = 2 ^ (e + 1) := by
    rw [adversarialFamily_totalLen]
    simpa [Nat.pow_zero, Nat.mul_one] using hm_eq
  have hN0_le : N₀ ≤ 2 * k := by
    have h1 : B < 2 ^ B := Nat.lt_two_pow_self
    have h2 : 2 ^ B ≤ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  refine ⟨2 * k, Nat.mul_pos (by decide) (Nat.two_pow_pos e), adversarialFamily k 0, k * 2 ^ 0,
    hN0_le, ?_, adversarialFamily_sorted k 0, ?_, ?_⟩
  · rw [hN, ← hm_eq]; exact hN0_le
  · rw [adversarialFamily_totalLen]; omega
  · have hrounds : k ≤ coRankRounds (adversarialFamily k 0) (k * 2 ^ 0) := by
      simpa using adversarialFamily_rounds_ge k 0 (Nat.two_pow_pos e)
    have hclog_m : Nat.clog 2 (2 * k) = e + 1 := by
      rw [hm_eq, clog_two_pow]
    rw [hN, clog_two_pow (e + 1), hclog_m]
    have hsq := mul_sq_lt_two_pow B
    have he2 : 1 + (e + 1) = 2 * B + 14 := by omega
    rw [he2, Nat.mul_assoc, ← Nat.pow_two]
    have hle2 : D ≤ D * (2 * B + 14) ^ 2 :=
      Nat.le_mul_of_pos_right D (Nat.pow_pos (by omega))
    have hle3 : C * (2 * B + 14) ^ 2 + D ≤ (C + D) * (2 * B + 14) ^ 2 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_left hle2 _
    have hle4 : (C + D) * (2 * B + 14) ^ 2 ≤ B * (2 * B + 14) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    calc
      C * (2 * B + 14) ^ 2 + D ≤ (C + D) * (2 * B + 14) ^ 2 := hle3
      _ ≤ B * (2 * B + 14) ^ 2 := hle4
      _ < 2 ^ (2 * B + 12) := hsq
      _ = k := rfl
      _ ≤ coRankRounds (adversarialFamily k 0) (k * 2 ^ 0) := hrounds

/-- **Refutation of geometric decay of `∑_t (Ub[t] - Lb[t])` (`main.tex:316-318`)**:
For every `k > 0` and `r : ℕ`, on `adversarialFamily k r` at `K = k * 2 ^ r`, round 1 of
Algorithm 2 leaves both `lb` and `ub` completely unchanged (so `sumBoundWidth s1 = sumBoundWidth s0
= 2 * k * 2 ^ r > 0`), showing zero decrease of `∑_t (Ub[t] - Lb[t])`. -/
public theorem sumBoundWidth_no_geometric_decay (k r : ℕ) (hk : 0 < k) :
    let L := adversarialFamily k r
    let K := k * 2 ^ r
    let s0 := (initCoRankStateWithCost L K).1
    (∀ t, (L t).SortedLE) ∧
    K ≤ totalLen L ∧
    sumBoundWidth s0 = 2 * k * 2 ^ r ∧
    ∃ s1 p q delta swaps,
      coRankStep L s0 = .stepped s1 p q delta swaps ∧
      s1.lb = s0.lb ∧ s1.ub = s0.ub ∧
      sumBoundWidth s1 = sumBoundWidth s0 := by
  dsimp only
  let L := adversarialFamily k r
  let K := k * 2 ^ r
  let s0 := (initCoRankStateWithCost L K).1
  have hm : 0 < 2 * k := by omega
  have hL := adversarialFamily_sorted k r
  have hK : K ≤ totalLen L := by
    rw [adversarialFamily_totalLen]; exact Nat.mul_le_mul_right _ (by omega)
  have hstar := adversarialStar_isCanonical k r
  have hinit := (initCoRankStateWithCost_spec L hK hstar).1
  have hwidth0 : sumBoundWidth s0 = 2 * k * 2 ^ r := by
    unfold sumBoundWidth
    simp [s0, initCoRankStateWithCost_lb, initCoRankStateWithCost_ub, L, adversarialFamily_length]
  have hne : s0.idx ≠ adversarialStar k r := by
    intro h
    have h0 := congrFun h ⟨0, hm⟩
    have hinit0 := adversarialFamily_init_idx k r ⟨0, hm⟩
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    simp only [s0, L, K, hk, ↓reduceIte] at h0 hinit0
    simp only [adversarialStar, hk, ↓reduceIte] at h0
    omega
  obtain ⟨s1, p, q, delta, swaps, hstep, hp_gt, hq_lt, _, _, _, hs1_lb, hs1_ub, _, _, _, _⟩ :=
    coRankStep_spec_of_ne hL hm hinit hstar hne
  have hp_lt_k : p.val < k := by
    by_contra hge
    have hsp : adversarialStar k r p = 2 ^ r := by simp [adversarialStar, hge]
    have hle := (hinit.bounds p).2.1.trans (hinit.bounds p).2.2
    rw [adversarialFamily_length] at hle
    omega
  have hq_ge_k : ¬q.val < k := by
    intro hlt_k
    have hsq : adversarialStar k r q = 0 := by simp [adversarialStar, hlt_k]
    omega
  have hlb_eq : s1.lb = s0.lb := by
    rw [hs1_lb]
    funext t
    by_cases htq : t = q
    · subst htq
      rw [Function.update_self]
      have hidx_q : s0.idx t = 0 := by
        simpa [s0, L, K, hq_ge_k] using adversarialFamily_init_idx k r t
      rw [hidx_q]
      rfl
    · rw [Function.update_of_ne htq]
  have hub_eq : s1.ub = s0.ub := by
    rw [hs1_ub]
    funext t
    by_cases htp : t = p
    · subst htp
      rw [Function.update_self]
      have hidx_p : s0.idx t = 2 ^ r := by
        simpa [s0, L, K, hp_lt_k] using adversarialFamily_init_idx k r t
      rw [hidx_p, initCoRankStateWithCost_ub]
      exact (adversarialFamily_length k r t).symm
    · rw [Function.update_of_ne htp]
  refine ⟨hL, hK, hwidth0, s1, p, q, delta, swaps, hstep, hlb_eq, hub_eq, ?_⟩
  unfold sumBoundWidth
  rw [hlb_eq, hub_eq]

end AdversarialLowerBound

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1
(`theorem_convergence_and_validity`)**: on 3 sorted lists with duplicate values (`4` appearing in
lists `0` and `1`) and `K = 6`, Algorithm 2 terminates cleanly at the unique canonical co-rank
vector `![3, 1, 2]` (honoring canonical tie-breaking `(4, 0) ≤ (4, 1)`). -/
public theorem witness_theorem_convergence_and_validity :
    let L : Fin 3 → List ℤ := ![[1, 4, 4, 9], [2, 4, 7], [0, 3, 5, 8]]
    (∀ t : Fin 3, (L t).SortedLE) ∧
    6 ≤ totalLen L ∧
    IsCanonicalCoRank L 6 ![3, 1, 2] ∧
    (multiWayCoRankExec L 6).2.2.2 = true ∧
    multiWayCoRank L 6 = ![3, 1, 2] := by
  dsimp only
  let L : Fin 3 → List ℤ := ![[1, 4, 4, 9], [2, 4, 7], [0, 3, 5, 8]]
  have hL : ∀ t : Fin 3, (L t).SortedLE := fun t ↦ by fin_cases t <;> decide
  have hK : 6 ≤ totalLen L := by decide
  have hstar : IsCanonicalCoRank L 6 ![3, 1, 2] := by
    refine ⟨⟨fun t ↦ by fin_cases t <;> decide, by decide⟩, fun s t ↦ ?_⟩
    fin_cases s <;> fin_cases t <;> decide
  have hthm := theorem_convergence_and_validity hL (by decide : 0 < 3) hK
  have heq : multiWayCoRank L 6 = ![3, 1, 2] :=
    hthm.2.2.1.unique hL hstar
  exact ⟨hL, hK, hstar, hthm.1, heq⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Lemma 1
(`lemma_local_extremal_optimality`)**: on `L = ![[1, 4, 4, 9], [2, 4, 7], [0, 3, 5, 8]]` (`K = 6`)
from feasible non-optimal `idx = ![4, 2, 0]`, the extremal transfer `(0, 2)` is strictly better
than the feasible non-extremal transfer `(1, 2)`. -/
public theorem witness_lemma_local_extremal_optimality :
    let L : Fin 3 → List ℤ := ![[1, 4, 4, 9], [2, 4, 7], [0, 3, 5, 8]]
    let hm : 0 < 3 := by decide
    let idx : Fin 3 → ℕ := ![4, 2, 0]
    (∀ t : Fin 3, (L t).SortedLE) ∧
    IsFeasible L 6 idx ∧
    IsExtremalTransfer L idx hm 0 2 ∧
    IsFeasibleTransfer L idx 0 2 ∧
    IsFeasibleTransfer L idx 1 2 ∧
    imbalancePotential L (unitTransfer idx 0 2) hm <
      imbalancePotential L (unitTransfer idx 1 2) hm := by
  dsimp only
  refine ⟨fun t ↦ by fin_cases t <;> decide,
    ⟨fun t ↦ by fin_cases t <;> decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, by decide⟩

/-- Unconditional non-degenerate witness for **Algorithm 1 (`IndexedMinHeap`)**: building a
3-element indexed min-heap on keys `![30, 10, 20]` yields a well-formed heap with minimum
`(10, 1)`, and `updateKey 0 5` preserves well-formedness and updates the minimum to `(5, 0)`. -/
public theorem witness_indexedMinHeap :
    let h0 := IndexedMinHeap.build (m := 3) (![30, 10, 20] : Fin 3 → ℕ)
    let h1 := h0.updateKey 0 5
    h0.WellFormed ∧ h0.size = 3 ∧ h0.peek = some (10, 1) ∧
    h1.WellFormed ∧ h1.size = 3 ∧ h1.peek = some (5, 0) := by
  dsimp only
  have hm : 0 < 3 := by decide
  have hb := IndexedMinHeap.buildWithCost_spec (m := 3) (![30, 10, 20] : Fin 3 → ℕ)
  set h0 := IndexedMinHeap.build (m := 3) (![30, 10, 20] : Fin 3 → ℕ)
  have hwf0 : h0.WellFormed := hb.1
  have hsize0 : h0.size = 3 := hb.2.1
  have hkey0 : ∀ t : Fin 3, h0.key t = some ((![30, 10, 20] : Fin 3 → ℕ) t) := hb.2.2.1
  have hpeek0 : h0.peek = some (10, 1) := by
    obtain ⟨id0, hpk, hmin⟩ := hwf0.peek_full_eq_inf' hm hkey0 hsize0
    have hinf :
        Finset.univ.inf' Finset.univ_nonempty (![30, 10, 20] : Fin 3 → ℕ) = 10 := by
      decide
    have hval : (![30, 10, 20] : Fin 3 → ℕ) id0 = 10 := hmin.trans hinf
    have hid1 : id0 = 1 := by
      fin_cases id0 <;> simp at hval ⊢
    subst hid1
    simpa [hval] using hpk
  have hu := IndexedMinHeap.updateKey_spec hwf0 (hkey0 0) 5
  set h1 := h0.updateKey 0 5
  have hwf1 : h1.WellFormed := hu.1
  have hsize1 : h1.size = 3 := hu.2.1.trans hsize0
  have hkey1 :
      ∀ t : Fin 3, h1.key t = some (Function.update (![30, 10, 20] : Fin 3 → ℕ) 0 5 t) := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp [hu.2.2]
    · rw [hu.2.2, Function.update_of_ne ht, Function.update_of_ne ht, hkey0 t]
  have hpeek1 : h1.peek = some (5, 0) := by
    obtain ⟨id1, hpk, hmin⟩ := hwf1.peek_full_eq_inf' hm hkey1 hsize1
    have hinf :
        Finset.univ.inf' Finset.univ_nonempty
          (Function.update (![30, 10, 20] : Fin 3 → ℕ) 0 5) = 5 := by
      decide
    have hval : Function.update (![30, 10, 20] : Fin 3 → ℕ) 0 5 id1 = 5 := hmin.trans hinf
    have hid0 : id1 = 0 := by
      fin_cases id1 <;> simp at hval ⊢
    subst hid0
    simpa [hval] using hpk
  exact ⟨hwf0, hsize0, hpeek0, hwf1, hsize1, hpeek1⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2510_22882
