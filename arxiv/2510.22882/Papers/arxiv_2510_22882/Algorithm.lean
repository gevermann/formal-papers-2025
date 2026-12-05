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

public import Papers.arxiv_2510_22882.Defs
public import Papers.arxiv_2510_22882.IndexedHeap

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multi-Way Co-Ranking Algorithm and Convergence Theorem

Computable formalization of Algorithm 2 (`alg:mwcorank`, Section 5, `main.tex:187-238`) using
indexed binary heaps `HL` (max-heap on `(ℓ_t, t)`) and `HR` (min-heap on `(r_t, t)`), together
with an unconditional proof of Theorem 1 (Convergence and validity, Section 6, `main.tex:279-282`)
under standard Lean axioms.

## Main definitions

- `waterFill`: greedy prefix water-fill initialization (`main.tex:195-200`).
- `CoRankState`: algorithm state `(lb, ub, idx, hl, hr)` with `O(m)` linear space (`spaceWords`).
- `StepResult`, `coRankStep`: single round of Algorithm 2 (`main.tex:213-236`), including the
  authoritative stop condition `x < y ∨ (x = y ∧ p ≤ q)`, halving magnitudes `Δ_p, Δ_q, Δ`,
  bound tightening `Ub[p] ← i_p`, `Lb[q] ← i_q`, and indexed-heap key refreshes.
- `CoRankInvariant`, `halvingPotential`, `roundBudget`: loop invariant and per-list halving
  termination potential.
- `multiWayCoRankExec`, `multiWayCoRank`, `coRankRounds`, `coRankHeapSwaps`: complete executable
  algorithm returning the cut vector, round count, total heap sift swaps, and clean-stop flag.

## Main results

- `waterFill_isFeasible`: water-fill initialization produces a feasible cut vector summing to `K`.
- `coRankStep_spec_of_ne`: every non-terminal round avoids the degenerate `Δ = 0` branch,
  preserves `CoRankInvariant`, strictly decreases `halvingPotential`, and incurs at most
  `4 * Nat.log 2 m` heap sift swaps.
- `theorem_convergence_and_validity`: Theorem 1 (`main.tex:279-282`) — Algorithm 2 terminates
  cleanly in at most `roundBudget L` rounds with the unique canonical co-rank vector `i*`
  satisfying `∑ t, i_t = K` and `max_t ℓ_t ≤ min_t r_t`.
-/

public section

namespace Papers.arxiv_2510_22882

section WaterFill

variable {α : Type*} {m : ℕ}

/-- Auxiliary loop for water-fill initialization over prefixes `0, ..., k - 1`
(`main.tex:196-200`). -/
@[expose] public def waterFillAux (L : Fin m → List α) :
    (k : ℕ) → k ≤ m → ℕ → (Fin m → ℕ) × ℕ
  | 0, _, need => (fun _ ↦ 0, need)
  | k + 1, hk, need =>
    let prev := waterFillAux L k (by omega) need
    let t : Fin m := ⟨k, hk⟩
    let take := min (L t).length prev.2
    (Function.update prev.1 t take, prev.2 - take)

/-- Greedy water-fill initialization of cut indices `i_0, ..., i_{m-1}` summing to `K`
(`main.tex:196-200`). -/
@[expose] public def waterFill (L : Fin m → List α) (K : ℕ) : Fin m → ℕ :=
  (waterFillAux L m le_rfl K).1

private theorem waterFillAux_spec (L : Fin m → List α) (K : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      let res := waterFillAux L k hk K
      (∀ t : Fin m, t.val < k → res.1 t ≤ (L t).length) ∧
      (∀ t : Fin m, k ≤ t.val → res.1 t = 0) ∧
      (∑ t : Fin m, res.1 t) + res.2 = K ∧
      res.2 = K - ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val < k), (L t).length
  | 0, _ => by
    refine ⟨fun t ht ↦ by omega, fun _ _ ↦ rfl, by simp [waterFillAux], ?_⟩
    simp [waterFillAux]
  | k + 1, hk => by
    have ih := waterFillAux_spec L K k (by omega)
    let prev := waterFillAux L k (by omega) K
    let tk : Fin m := ⟨k, hk⟩
    have hprev_tk : prev.1 tk = 0 := ih.2.1 tk (le_refl k)
    have hfilt_eq :
        Finset.univ.filter (fun t : Fin m ↦ t.val < k + 1) =
          insert tk (Finset.univ.filter (fun t : Fin m ↦ t.val < k)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ht
        by_cases htk : t.val = k
        · exact Or.inl (Fin.ext htk)
        · exact Or.inr (by omega)
      · rintro (rfl | ht)
        · dsimp [tk]; omega
        · omega
    have htk_not_mem : tk ∉ Finset.univ.filter (fun t : Fin m ↦ t.val < k) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tk, lt_self_iff_false,
        not_false_eq_true]
    dsimp only [waterFillAux]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      by_cases htk : t = tk
      · subst htk
        change Function.update prev.1 tk (min (L tk).length prev.2) tk ≤ (L tk).length
        rw [Function.update_self]
        exact Nat.min_le_left _ _
      · rw [Function.update_of_ne htk]
        have ht_lt : t.val < k := by
          have : t.val ≠ k := fun hEq ↦ htk (Fin.ext hEq)
          omega
        exact ih.1 t ht_lt
    · intro t ht
      have htk : t ≠ tk := by intro hEq; subst hEq; dsimp [tk] at ht; omega
      rw [Function.update_of_ne htk]
      exact ih.2.1 t (by omega)
    · have hsum_upd :
          ∑ t : Fin m, Function.update prev.1 tk (min (L tk).length prev.2) t =
            (∑ t : Fin m, prev.1 t) + min (L tk).length prev.2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tk),
          ← Finset.add_sum_erase _ prev.1 (Finset.mem_univ tk)]
        rw [Function.update_self, hprev_tk, zero_add]
        have hcongr :
            ∑ t ∈ Finset.univ.erase tk,
                Function.update prev.1 tk (min (L tk).length prev.2) t =
              ∑ t ∈ Finset.univ.erase tk, prev.1 t := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
        rw [hcongr, add_comm]
      rw [hsum_upd]
      have hmin_le : min (L tk).length prev.2 ≤ prev.2 := Nat.min_le_right _ _
      have hih_sum : (∑ t : Fin m, prev.1 t) + prev.2 = K := ih.2.2.1
      change (∑ t : Fin m, prev.1 t) + min (L tk).length prev.2 +
          (prev.2 - min (L tk).length prev.2) = K
      omega
    · rw [hfilt_eq, Finset.sum_insert htk_not_mem]
      have hih_rem :
          (waterFillAux L k (by omega) K).2 =
            K - ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val < k), (L t).length :=
        ih.2.2.2
      change (waterFillAux L k (by omega) K).2 -
          min (L ⟨k, hk⟩).length (waterFillAux L k (by omega) K).2 =
        K - ((L ⟨k, hk⟩).length +
          ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val < k), (L t).length)
      omega

/-- Water-fill initialization yields a feasible cut vector summing to `K` whenever
`K ≤ totalLen L` (`main.tex:195-200`). -/
public theorem waterFill_isFeasible (L : Fin m → List α) {K : ℕ} (hK : K ≤ totalLen L) :
    IsFeasible L K (waterFill L K) := by
  have h := waterFillAux_spec L K m le_rfl
  have huniv : Finset.univ.filter (fun t : Fin m ↦ t.val < m) = Finset.univ := by
    ext t; simp
  have hrem : (waterFillAux L m le_rfl K).2 = 0 := by
    rw [h.2.2.2, huniv]
    change K - totalLen L = 0
    omega
  refine ⟨fun t ↦ h.1 t t.isLt, ?_⟩
  have hsum := h.2.2.1
  rw [hrem, add_zero] at hsum
  exact hsum

/-- Exact closed form of `waterFill`: when `K` equals the sum of the first `k` sequence lengths,
`waterFill L K` fills the first `k` sequences completely and leaves the remaining ones at `0`. -/
public theorem waterFill_eq_prefix (L : Fin m → List α) {k : ℕ}
    {K : ℕ} (hK : K = ∑ t ∈ Finset.univ.filter (fun t : Fin m ↦ t.val < k), (L t).length) :
    ∀ t : Fin m, waterFill L K t = if t.val < k then (L t).length else 0 := by
  have haux : ∀ (j : ℕ) (hj : j ≤ m),
      ∀ t : Fin m, t.val < j →
        (waterFillAux L j hj K).1 t = if t.val < k then (L t).length else 0 := by
    intro j
    induction j with
    | zero => intro _ t ht; omega
    | succ j ih =>
      intro hj t ht
      have hspec_j := waterFillAux_spec L K j (by omega)
      dsimp only [waterFillAux]
      let tj : Fin m := ⟨j, hj⟩
      by_cases htj : t = tj
      · subst htj
        rw [Function.update_self]
        by_cases hjk : j < k
        · simp only [tj, hjk, ↓reduceIte]
          have hsub :
              insert tj (Finset.univ.filter (fun x : Fin m ↦ x.val < j)) ⊆
                Finset.univ.filter (fun x : Fin m ↦ x.val < k) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rcases hx with rfl | hx
            · exact hjk
            · omega
          have htj_not : tj ∉ Finset.univ.filter (fun x : Fin m ↦ x.val < j) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, tj, lt_self_iff_false,
              not_false_eq_true]
          have hle_sum :
              (L tj).length +
                  ∑ x ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j), (L x).length ≤ K := by
            rw [hK]
            calc
              (L tj).length +
                  ∑ x ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j), (L x).length
                = ∑ x ∈ insert tj (Finset.univ.filter (fun x : Fin m ↦ x.val < j)),
                    (L x).length :=
                    (Finset.sum_insert (f := fun x : Fin m ↦ (L x).length) htj_not).symm
              _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < k), (L x).length :=
                    Finset.sum_le_sum_of_subset hsub
          have hrem := hspec_j.2.2.2
          dsimp only [tj] at hle_sum
          omega
        · simp only [tj, hjk, ↓reduceIte]
          have hsub :
              Finset.univ.filter (fun x : Fin m ↦ x.val < k) ⊆
                Finset.univ.filter (fun x : Fin m ↦ x.val < j) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            omega
          have hle_sum :
              K ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < j), (L x).length := by
            rw [hK]
            exact Finset.sum_le_sum_of_subset hsub
          have hrem := hspec_j.2.2.2
          omega
      · rw [Function.update_of_ne htj]
        have ht_lt : t.val < j := by
          have : t.val ≠ j := fun hEq ↦ htj (Fin.ext hEq)
          omega
        exact ih (by omega) t ht_lt
  intro t
  exact haux m le_rfl t t.isLt

end WaterFill

section CoRankAlgorithm

variable {α : Type*} {m : ℕ}

/-- Full state of Algorithm 2 (`alg:mwcorank`, `main.tex:187-238`), storing per-sequence bounds
`lb`, `ub`, cut indices `idx`, and the two indexed heaps `hl` (max-heap on `(ℓ_t, t)`) and
`hr` (min-heap on `(r_t, t)`). -/
@[ext] public structure CoRankState (m : ℕ) (α : Type*) where
  /-- Explicit lower bounds `Lb[t]`. -/
  lb : Fin m → ℕ
  /-- Explicit upper bounds `Ub[t]`. -/
  ub : Fin m → ℕ
  /-- Current cut-index vector `i = (i_0, ..., i_{m-1})`. -/
  idx : Fin m → ℕ
  /-- Indexed max-heap `HL` keyed by `(ℓ_t, t)` via `OrderDual`. -/
  hl : IndexedMinHeap m (BoundaryKey α m)ᵒᵈ
  /-- Indexed min-heap `HR` keyed by `(r_t, t)`. -/
  hr : IndexedMinHeap m (BoundaryKey α m)

/-- Linear `O(m)` memory footprint (in words) of `CoRankState`: 3 index/bound arrays of length
`m` plus two indexed heaps of capacity `m` (`main.tex:170, 325, 332`). -/
@[expose] public def CoRankState.spaceWords (m : ℕ) : ℕ :=
  3 * m + 2 * IndexedMinHeap.spaceWords m

/-- Exact linear space identity `CoRankState.spaceWords m = 9 * m + 2`. -/
public theorem CoRankState.spaceWords_eq (m : ℕ) :
    CoRankState.spaceWords m = 9 * m + 2 := by
  rw [CoRankState.spaceWords, IndexedMinHeap.spaceWords_eq]
  omega

/-- Outcome of one iteration of Algorithm 2's main loop (`main.tex:213-236`). -/
public inductive StepResult (m : ℕ) (α : Type*)
  /-- Terminated via the authoritative stop condition `x < y ∨ (x = y ∧ p ≤ q)` (`L216`). -/
  | stopped (state : CoRankState m α)
  /-- Terminated via the degenerate `Δ = 0` break branch (`L224-225`, proven unreachable). -/
  | degenerate (state : CoRankState m α)
  /-- Executed a balanced transfer of `delta` units from `donor` to `receiver` (`L229-235`),
  recording the total number `heapSwaps` of sift swaps across the 4 `update_key` calls. -/
  | stepped (next : CoRankState m α) (donor receiver : Fin m) (delta heapSwaps : ℕ)

variable [LinearOrder α]

/-- Initialize `CoRankState` via `Lb = 0`, `Ub = n_t`, water-fill `i`, and inserting all `m`
boundary keys into `HL` and `HR` (`main.tex:195-210`), returning `(state, buildSwaps)`. -/
@[expose] public def initCoRankStateWithCost (L : Fin m → List α) (K : ℕ) :
    CoRankState m α × ℕ :=
  let idx0 := waterFill L K
  let hlRes := IndexedMinHeap.buildWithCost (fun t : Fin m ↦ OrderDual.toDual (leftKey L idx0 t))
  let hrRes := IndexedMinHeap.buildWithCost (fun t : Fin m ↦ rightKey L idx0 t)
  (⟨fun _ ↦ 0, fun t ↦ (L t).length, idx0, hlRes.1, hrRes.1⟩, hlRes.2 + hrRes.2)

/-- Single round of Algorithm 2 (`main.tex:213-236`): peek `(x, p)` from `HL` and `(y, q)` from
`HR`, test the authoritative stopping condition `x < y ∨ (x = y ∧ p ≤ q)`, compute halving
magnitudes `Δ_p, Δ_q, Δ`, tighten `Ub[p]` and `Lb[q]`, transfer `Δ` units, and refresh `HL` and
`HR` at `p` and `q`. -/
@[expose] public def coRankStep (L : Fin m → List α) (s : CoRankState m α) :
    StepResult m α :=
  match s.hl.peek, s.hr.peek with
  | some (kL, p), some (kR, q) =>
    let x := (ofLex (OrderDual.ofDual kL)).1
    let y := (ofLex kR).1
    if x < y ∨ (x = y ∧ p ≤ q) then
      .stopped s
    else
      let dp := (s.idx p - s.lb p + 1) / 2
      let dq := (s.ub q - s.idx q + 1) / 2
      let delta := min dp dq
      if delta = 0 then
        .degenerate s
      else
        let ub' := Function.update s.ub p (s.idx p)
        let lb' := Function.update s.lb q (s.idx q)
        let idx' :=
          Function.update (Function.update s.idx p (s.idx p - delta)) q (s.idx q + delta)
        let hl1 := s.hl.updateKeyWithCost p (OrderDual.toDual (leftKey L idx' p))
        let hr1 := s.hr.updateKeyWithCost p (rightKey L idx' p)
        let hl2 := hl1.1.updateKeyWithCost q (OrderDual.toDual (leftKey L idx' q))
        let hr2 := hr1.1.updateKeyWithCost q (rightKey L idx' q)
        let swaps := hl1.2 + hr1.2 + hl2.2 + hr2.2
        .stepped ⟨lb', ub', idx', hl2.1, hr2.1⟩ p q delta swaps
  | _, _ => .stopped s

/-- Per-list halving potential counting the remaining worst-case limiting rounds for sequence `t`.
Equals `0` once `s.idx t = idxStar t`, and `1 + Nat.clog 2 (max (i_t - Lb[t]) (Ub[t] - i_t))`
otherwise. -/
@[expose] public def listPotential (idxStar : Fin m → ℕ) (s : CoRankState m α) (t : Fin m) : ℕ :=
  if s.idx t = idxStar t then
    0
  else
    1 + Nat.clog 2 (max (s.idx t - s.lb t) (s.ub t - s.idx t))

/-- Global halving termination potential `∑ t, listPotential idxStar s t`. -/
@[expose] public def halvingPotential (idxStar : Fin m → ℕ) (s : CoRankState m α) : ℕ :=
  ∑ t : Fin m, listPotential idxStar s t

/-- Explicit round budget `∑_{t : n_t > 0} (1 + ⌈log_2 n_t⌉)` upper-bounding the total rounds
of Algorithm 2. -/
@[expose] public def roundBudget (L : Fin m → List α) : ℕ :=
  ∑ t : Fin m, if (L t).length = 0 then 0 else 1 + Nat.clog 2 (L t).length

/-- Complete loop invariant for Algorithm 2 relative to the canonical co-rank vector `idxStar`. -/
public structure CoRankInvariant (L : Fin m → List α) (K : ℕ) (idxStar : Fin m → ℕ)
    (s : CoRankState m α) : Prop where
  /-- Explicit bounds bracket `idx` within `[0, |L_t|]`. -/
  bounds : ∀ t : Fin m, s.lb t ≤ s.idx t ∧ s.idx t ≤ s.ub t ∧ s.ub t ≤ (L t).length
  /-- Explicit bounds always enclose the canonical co-rank vector `idxStar`. -/
  contains_star : ∀ t : Fin m, s.lb t ≤ idxStar t ∧ idxStar t ≤ s.ub t
  /-- Total prefix mass invariant `∑ t, idx t = K`. -/
  sum_eq : ∑ t : Fin m, s.idx t = K
  /-- Max-heap `HL` satisfies the binary heap invariant. -/
  hl_wf : s.hl.WellFormed
  /-- Max-heap `HL` contains all `m` sequence IDs. -/
  hl_size : s.hl.size = m
  /-- Max-heap `HL` keys match `OrderDual.toDual (leftKey L s.idx t)`. -/
  hl_sync : ∀ t : Fin m, s.hl.key t = some (OrderDual.toDual (leftKey L s.idx t))
  /-- Min-heap `HR` satisfies the binary heap invariant. -/
  hr_wf : s.hr.WellFormed
  /-- Min-heap `HR` contains all `m` sequence IDs. -/
  hr_size : s.hr.size = m
  /-- Min-heap `HR` keys match `rightKey L s.idx t`. -/
  hr_sync : ∀ t : Fin m, s.hr.key t = some (rightKey L s.idx t)

/-- `CoRankInvariant` implies `IsFeasible`. -/
public theorem CoRankInvariant.isFeasible {L : Fin m → List α} {K : ℕ}
    {idxStar : Fin m → ℕ} {s : CoRankState m α} (hinv : CoRankInvariant L K idxStar s) :
    IsFeasible L K s.idx :=
  ⟨fun t ↦ le_trans (hinv.bounds t).2.1 (hinv.bounds t).2.2, hinv.sum_eq⟩

/-- Initial lower bounds of `initCoRankStateWithCost` are identically `0`. -/
public theorem initCoRankStateWithCost_lb (L : Fin m → List α) (K : ℕ) (t : Fin m) :
    (initCoRankStateWithCost L K).1.lb t = 0 :=
  rfl

/-- Initial upper bounds of `initCoRankStateWithCost` equal sequence lengths. -/
public theorem initCoRankStateWithCost_ub (L : Fin m → List α) (K : ℕ) (t : Fin m) :
    (initCoRankStateWithCost L K).1.ub t = (L t).length :=
  rfl

/-- Initial cut indices of `initCoRankStateWithCost` equal `waterFill L K`. -/
public theorem initCoRankStateWithCost_idx (L : Fin m → List α) (K : ℕ) :
    (initCoRankStateWithCost L K).1.idx = waterFill L K :=
  rfl

/-- Per-list halving potential bound on any `CoRankInvariant` state (`main.tex:313-315`). -/
public theorem listPotential_le_of_invariant {L : Fin m → List α} {K : ℕ}
    {idxStar : Fin m → ℕ} {s : CoRankState m α} (hinv : CoRankInvariant L K idxStar s)
    (t : Fin m) :
    listPotential idxStar s t ≤
      if (L t).length = 0 then 0 else 1 + Nat.clog 2 (L t).length := by
  unfold listPotential
  by_cases hlen : (L t).length = 0
  · have h1 := hinv.bounds t
    have h2 := hinv.contains_star t
    have heq : s.idx t = idxStar t := by omega
    simp [heq, hlen]
  · simp only [hlen, ↓reduceIte]
    split_ifs
    · exact Nat.zero_le _
    · have hb := hinv.bounds t
      have hmax : max (s.idx t - s.lb t) (s.ub t - s.idx t) ≤ (L t).length := by omega
      exact Nat.add_le_add_left (Nat.clog_mono_right 2 hmax) 1

omit [LinearOrder α] in
/-- Coarse `m`-factor bound on `roundBudget L`: at most `m * (1 + ⌈log_2 (totalLen L)⌉)`. -/
public theorem roundBudget_le_m_mul_clog (L : Fin m → List α) :
    roundBudget L ≤ m * (1 + Nat.clog 2 (totalLen L)) := by
  unfold roundBudget
  calc
    ∑ t : Fin m, (if (L t).length = 0 then 0 else 1 + Nat.clog 2 (L t).length)
      ≤ ∑ _t : Fin m, (1 + Nat.clog 2 (totalLen L)) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        split_ifs
        · exact Nat.zero_le _
        · have hle : (L t).length ≤ totalLen L :=
            Finset.single_le_sum (f := fun s : Fin m ↦ (L s).length)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
          exact Nat.add_le_add_left (Nat.clog_mono_right 2 hle) 1
    _ = m * (1 + Nat.clog 2 (totalLen L)) := by
        simp

/-- `halvingPotential` is always bounded above by `roundBudget L` on any invariant state. -/
public theorem halvingPotential_le_roundBudget {L : Fin m → List α} {K : ℕ}
    {idxStar : Fin m → ℕ} {s : CoRankState m α} (hinv : CoRankInvariant L K idxStar s) :
    halvingPotential idxStar s ≤ roundBudget L := by
  unfold halvingPotential roundBudget
  exact Finset.sum_le_sum fun t _ ↦ listPotential_le_of_invariant hinv t

/-- Initialization satisfies `CoRankInvariant` and builds both heaps in `≤ 2 * m * Nat.log 2 m`
sift swaps. -/
public theorem initCoRankStateWithCost_spec (L : Fin m → List α) {K : ℕ}
    (hK : K ≤ totalLen L) {idxStar : Fin m → ℕ} (hstar : IsCanonicalCoRank L K idxStar) :
    let res := initCoRankStateWithCost L K
    CoRankInvariant L K idxStar res.1 ∧ res.2 ≤ 2 * m * Nat.log 2 m := by
  unfold initCoRankStateWithCost
  dsimp only
  have hwf_wf := waterFill_isFeasible L hK
  have hhl := IndexedMinHeap.buildWithCost_spec
    (fun t : Fin m ↦ OrderDual.toDual (leftKey L (waterFill L K) t))
  have hhr := IndexedMinHeap.buildWithCost_spec (fun t : Fin m ↦ rightKey L (waterFill L K) t)
  refine ⟨⟨fun t ↦ ⟨Nat.zero_le _, hwf_wf.1 t, le_rfl⟩,
    fun t ↦ ⟨Nat.zero_le _, hstar.1.1 t⟩, hwf_wf.2,
    hhl.1, hhl.2.1, hhl.2.2.1, hhr.1, hhr.2.1, hhr.2.2.1⟩, ?_⟩
  have h1 := hhl.2.2.2
  have h2 := hhr.2.2.2
  have hmul : 2 * m * Nat.log 2 m = m * Nat.log 2 m + m * Nat.log 2 m := by
    rw [Nat.two_mul, Nat.add_mul]
  omega

/-- When `s.idx = idxStar`, `coRankStep` terminates immediately via `.stopped s`. -/
public theorem coRankStep_eq_stopped_of_eq {L : Fin m → List α} {K : ℕ}
    {idxStar : Fin m → ℕ} {s : CoRankState m α} (hm : 0 < m)
    (hinv : CoRankInvariant L K idxStar s) (hstar : IsCanonicalCoRank L K idxStar)
    (heq : s.idx = idxStar) :
    coRankStep L s = .stopped s := by
  obtain ⟨p, hpeekL, _⟩ := hinv.hl_wf.peek_full_dual_eq_sup' hm hinv.hl_sync hinv.hl_size
  obtain ⟨q, hpeekR, _⟩ := hinv.hr_wf.peek_full_eq_inf' hm hinv.hr_sync hinv.hr_size
  unfold coRankStep
  rw [hpeekL, hpeekR]
  simp only [OrderDual.ofDual_toDual, ofLex_leftKey, ofLex_rightKey]
  have hle : leftVal L s.idx p < rightVal L s.idx q ∨
      leftVal L s.idx p = rightVal L s.idx q ∧ p ≤ q := by
    have hk : leftKey L s.idx p ≤ rightKey L s.idx q := by
      rw [heq]
      exact hstar.2 p q
    exact (leftKey_le_rightKey_iff L s.idx p q).mp hk
  simp [hle]

/-- Helper: key synchronization after updating `p` and `q` (`p ≠ q`). -/
private theorem update_pair_sync {β : Type*} {f g : Fin m → β} {p q : Fin m}
    (hother : ∀ t : Fin m, t ≠ p → t ≠ q → f t = g t) :
    Function.update (Function.update (fun t ↦ some (f t)) p (some (g p))) q (some (g q)) =
      fun t ↦ some (g t) := by
  funext t
  by_cases htq : t = q
  · subst htq; simp
  · rw [Function.update_of_ne htq]
    by_cases htp : t = p
    · subst htp; simp
    · rw [Function.update_of_ne htp, hother t htp htq]

/-- Helper: sum preservation after transferring `delta` from `p` to `q` (`p ≠ q`, `delta ≤ i p`). -/
private theorem sum_transfer_eq {idx : Fin m → ℕ} {p q : Fin m} (hpq : p ≠ q)
    {delta : ℕ} (hle : delta ≤ idx p) :
    ∑ t : Fin m, Function.update (Function.update idx p (idx p - delta)) q (idx q + delta) t =
      ∑ t : Fin m, idx t := by
  let idx1 := Function.update idx p (idx p - delta)
  have h1 : (∑ t : Fin m, idx1 t) + delta = ∑ t : Fin m, idx t := by
    rw [← Finset.add_sum_erase _ idx1 (Finset.mem_univ p),
      ← Finset.add_sum_erase _ idx (Finset.mem_univ p)]
    have hcongr : ∑ t ∈ Finset.univ.erase p, idx1 t = ∑ t ∈ Finset.univ.erase p, idx t :=
      Finset.sum_congr rfl fun t ht ↦ Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
    simp only [idx1, Function.update_self, hcongr]
    omega
  have h2 :
      ∑ t : Fin m, Function.update idx1 q (idx q + delta) t =
        (∑ t : Fin m, idx1 t) + delta := by
    rw [← Finset.add_sum_erase _ (Function.update idx1 q (idx q + delta)) (Finset.mem_univ q),
      ← Finset.add_sum_erase _ idx1 (Finset.mem_univ q)]
    have hcongr :
        ∑ t ∈ Finset.univ.erase q, Function.update idx1 q (idx q + delta) t =
          ∑ t ∈ Finset.univ.erase q, idx1 t :=
      Finset.sum_congr rfl fun t ht ↦ Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _
    have hidx1_q : idx1 q = idx q := Function.update_of_ne hpq.symm _ _
    rw [Function.update_self, hcongr, hidx1_q]
    omega
  rw [h2, h1]

/-- Key one-step theorem for Algorithm 2 (`main.tex:213-236`): whenever `s` satisfies
`CoRankInvariant` and `s.idx ≠ idxStar`, `coRankStep L s` takes a `.stepped` transition (never
hitting the degenerate `Δ = 0` break), preserves `CoRankInvariant`, strictly decreases
`halvingPotential`, and incurs at most `4 * Nat.log 2 m` heap sift swaps. -/
public theorem coRankStep_spec_of_ne {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idxStar : Fin m → ℕ} {s : CoRankState m α} (hm : 0 < m)
    (hinv : CoRankInvariant L K idxStar s) (hstar : IsCanonicalCoRank L K idxStar)
    (hne : s.idx ≠ idxStar) :
    ∃ (s' : CoRankState m α) (p q : Fin m) (delta swaps : ℕ),
      coRankStep L s = .stepped s' p q delta swaps ∧
      idxStar p < s.idx p ∧ s.idx q < idxStar q ∧ p ≠ q ∧
      delta = min ((s.idx p - s.lb p + 1) / 2) ((s.ub q - s.idx q + 1) / 2) ∧
      0 < delta ∧
      s'.lb = Function.update s.lb q (s.idx q) ∧
      s'.ub = Function.update s.ub p (s.idx p) ∧
      s'.idx = Function.update (Function.update s.idx p (s.idx p - delta)) q (s.idx q + delta) ∧
      CoRankInvariant L K idxStar s' ∧
      halvingPotential idxStar s' < halvingPotential idxStar s ∧
      swaps ≤ 4 * Nat.log 2 m := by
  obtain ⟨p, hpeekL, hp_max⟩ := hinv.hl_wf.peek_full_dual_eq_sup' hm hinv.hl_sync hinv.hl_size
  obtain ⟨q, hpeekR, hq_min⟩ := hinv.hr_wf.peek_full_eq_inf' hm hinv.hr_sync hinv.hr_size
  have hsep := canonical_separation hL hm hinv.isFeasible hstar hne hp_max hq_min
  obtain ⟨hp_gt, hq_lt, hpq, hkey_lt⟩ := hsep
  have hnot_stop : ¬(leftVal L s.idx p < rightVal L s.idx q ∨
      leftVal L s.idx p = rightVal L s.idx q ∧ p ≤ q) := by
    intro hstop
    exact not_lt_of_ge (Prod.Lex.toLex_le_toLex.mpr hstop) hkey_lt
  have hbp := hinv.bounds p
  have hbq := hinv.bounds q
  have hsp := hinv.contains_star p
  have hsq := hinv.contains_star q
  let ap := s.idx p - s.lb p
  let bq := s.ub q - s.idx q
  let dp := (ap + 1) / 2
  let dq := (bq + 1) / 2
  let delta := min dp dq
  have hap_pos : 1 ≤ ap := by omega
  have hbq_pos : 1 ≤ bq := by omega
  have hdelta_pos : 0 < delta := by omega
  have hdelta_ne : delta ≠ 0 := by omega
  have hdelta_le_ap : delta ≤ ap := by omega
  have hdelta_le_bq : delta ≤ bq := by omega
  -- Construct next state matching `coRankStep`.
  let ub' := Function.update s.ub p (s.idx p)
  let lb' := Function.update s.lb q (s.idx q)
  let idx' := Function.update (Function.update s.idx p (s.idx p - delta)) q (s.idx q + delta)
  let hl1 := s.hl.updateKeyWithCost p (OrderDual.toDual (leftKey L idx' p))
  let hr1 := s.hr.updateKeyWithCost p (rightKey L idx' p)
  let hl2 := hl1.1.updateKeyWithCost q (OrderDual.toDual (leftKey L idx' q))
  let hr2 := hr1.1.updateKeyWithCost q (rightKey L idx' q)
  let swaps := hl1.2 + hr1.2 + hl2.2 + hr2.2
  let s' : CoRankState m α := ⟨lb', ub', idx', hl2.1, hr2.1⟩
  have hstep_eq : coRankStep L s = .stepped s' p q delta swaps := by
    unfold coRankStep
    rw [hpeekL, hpeekR]
    simp only [OrderDual.ofDual_toDual, ofLex_leftKey, ofLex_rightKey, hnot_stop, ↓reduceIte]
    change (if delta = 0 then _ else _) = _
    simp only [hdelta_ne, ↓reduceIte]
    rfl
  -- Prove heap invariants and key sync for s'.
  have hhl1 := IndexedMinHeap.updateKeyWithCost_spec hinv.hl_wf (hinv.hl_sync p)
    (OrderDual.toDual (leftKey L idx' p))
  have hhr1 := IndexedMinHeap.updateKeyWithCost_spec hinv.hr_wf (hinv.hr_sync p)
    (rightKey L idx' p)
  have hhl1_q : hl1.1.key q = some (OrderDual.toDual (leftKey L s.idx q)) := by
    change (s.hl.updateKeyWithCost p _).1.key q = _
    rw [hhl1.2.2.1, Function.update_of_ne hpq.symm, hinv.hl_sync q]
  have hhr1_q : hr1.1.key q = some (rightKey L s.idx q) := by
    change (s.hr.updateKeyWithCost p _).1.key q = _
    rw [hhr1.2.2.1, Function.update_of_ne hpq.symm, hinv.hr_sync q]
  have hhl2 := IndexedMinHeap.updateKeyWithCost_spec hhl1.1 hhl1_q
    (OrderDual.toDual (leftKey L idx' q))
  have hhr2 := IndexedMinHeap.updateKeyWithCost_spec hhr1.1 hhr1_q (rightKey L idx' q)
  have hidx'_p : idx' p = s.idx p - delta := by
    simp [idx', Function.update_of_ne hpq]
  have hidx'_q : idx' q = s.idx q + delta := by
    simp [idx']
  have hidx'_other : ∀ t : Fin m, t ≠ p → t ≠ q → idx' t = s.idx t := by
    intro t htp htq
    simp [idx', Function.update_of_ne htq, Function.update_of_ne htp]
  have hhl2_sync : ∀ t : Fin m, hl2.1.key t = some (OrderDual.toDual (leftKey L idx' t)) := by
    have hkey_fun : s.hl.key = fun t ↦ some (OrderDual.toDual (leftKey L s.idx t)) :=
      funext hinv.hl_sync
    have heq_fn : hl2.1.key = fun t ↦ some (OrderDual.toDual (leftKey L idx' t)) := by
      change (hl1.1.updateKeyWithCost q _).1.key = _
      rw [hhl2.2.2.1]
      change Function.update (s.hl.updateKeyWithCost p _).1.key q _ = _
      rw [hhl1.2.2.1, hkey_fun]
      exact update_pair_sync fun t htp htq ↦
        congrArg OrderDual.toDual (leftKey_congr (hidx'_other t htp htq).symm)
    intro t
    exact congrFun heq_fn t
  have hhr2_sync : ∀ t : Fin m, hr2.1.key t = some (rightKey L idx' t) := by
    have hkey_fun : s.hr.key = fun t ↦ some (rightKey L s.idx t) := funext hinv.hr_sync
    have heq_fn : hr2.1.key = fun t ↦ some (rightKey L idx' t) := by
      change (hr1.1.updateKeyWithCost q _).1.key = _
      rw [hhr2.2.2.1]
      change Function.update (s.hr.updateKeyWithCost p _).1.key q _ = _
      rw [hhr1.2.2.1, hkey_fun]
      exact update_pair_sync fun t htp htq ↦ rightKey_congr (hidx'_other t htp htq).symm
    intro t
    exact congrFun heq_fn t
  -- Prove CoRankInvariant for s'.
  have hinv' : CoRankInvariant L K idxStar s' := by
    refine ⟨?_, ?_, ?_, hhl2.1, by rw [hhl2.2.1, hhl1.2.1, hinv.hl_size], hhl2_sync,
      hhr2.1, by rw [hhr2.2.1, hhr1.2.1, hinv.hr_size], hhr2_sync⟩
    · intro t
      dsimp only [s']
      by_cases htp : t = p
      · subst htp
        simp only [lb', ub', Function.update_of_ne hpq, Function.update_self, hidx'_p]
        omega
      · by_cases htq : t = q
        · subst htq
          simp only [lb', ub', Function.update_self, Function.update_of_ne hpq.symm, hidx'_q]
          omega
        · simp only [lb', ub', Function.update_of_ne htq, Function.update_of_ne htp,
            hidx'_other t htp htq]
          exact hinv.bounds t
    · intro t
      dsimp only [s']
      by_cases htp : t = p
      · subst htp
        simp only [lb', ub', Function.update_of_ne hpq, Function.update_self]
        omega
      · by_cases htq : t = q
        · subst htq
          simp only [lb', ub', Function.update_self, Function.update_of_ne hpq.symm]
          omega
        · simp only [lb', ub', Function.update_of_ne htq, Function.update_of_ne htp]
          exact hinv.contains_star t
    · dsimp only [s', idx']
      rw [sum_transfer_eq hpq (by omega), hinv.sum_eq]
  -- Prove strict decrease of halvingPotential!
  have hpot_p_le : listPotential idxStar s' p ≤ listPotential idxStar s p := by
    unfold listPotential
    have hp_ne : s.idx p ≠ idxStar p := by omega
    simp only [hp_ne, ↓reduceIte]
    split_ifs with heq'
    · exact Nat.zero_le _
    · have hap2 : 2 ≤ ap := by
        by_contra hlt
        have hap1 : ap = 1 := by omega
        have hd1 : delta = 1 := by omega
        have : s'.idx p = idxStar p := by
          dsimp only [s']; rw [hidx'_p]; omega
        exact heq' this
      have hmax_le :
          max (s'.idx p - s'.lb p) (s'.ub p - s'.idx p) ≤
            max (s.idx p - s.lb p) (s.ub p - s.idx p) := by
        dsimp only [s', lb', ub']
        rw [Function.update_of_ne hpq, Function.update_self, hidx'_p]
        omega
      exact Nat.add_le_add_left (Nat.clog_mono_right 2 hmax_le) 1
  have hpot_q_le : listPotential idxStar s' q ≤ listPotential idxStar s q := by
    unfold listPotential
    have hq_ne : s.idx q ≠ idxStar q := by omega
    simp only [hq_ne, ↓reduceIte]
    split_ifs with heq'
    · exact Nat.zero_le _
    · have hbq2 : 2 ≤ bq := by
        by_contra hlt
        have hbq1 : bq = 1 := by omega
        have hd1 : delta = 1 := by omega
        have : s'.idx q = idxStar q := by
          dsimp only [s']; rw [hidx'_q]; omega
        exact heq' this
      have hmax_le :
          max (s'.idx q - s'.lb q) (s'.ub q - s'.idx q) ≤
            max (s.idx q - s.lb q) (s.ub q - s.idx q) := by
        dsimp only [s', lb', ub']
        rw [Function.update_self, Function.update_of_ne hpq.symm, hidx'_q]
        omega
      exact Nat.add_le_add_left (Nat.clog_mono_right 2 hmax_le) 1
  have hpot_other : ∀ t : Fin m, t ≠ p → t ≠ q →
      listPotential idxStar s' t = listPotential idxStar s t := by
    intro t htp htq
    unfold listPotential
    dsimp only [s', lb', ub']
    simp only [Function.update_of_ne htq, Function.update_of_ne htp, hidx'_other t htp htq]
  have hpot_strict :
      listPotential idxStar s' p < listPotential idxStar s p ∨
        listPotential idxStar s' q < listPotential idxStar s q := by
    by_cases hlim : dp ≤ dq
    · left
      have hdelta_eq : delta = dp := min_eq_left hlim
      unfold listPotential
      have hp_ne : s.idx p ≠ idxStar p := by omega
      simp only [hp_ne, ↓reduceIte]
      split_ifs with heq'
      · omega
      · have hap2 : 2 ≤ ap := by
          by_contra hlt
          have hap1 : ap = 1 := by omega
          have hd1 : delta = 1 := by omega
          have : s'.idx p = idxStar p := by
            dsimp only [s']; rw [hidx'_p]; omega
          exact heq' this
        have hmax_eq : max (s'.idx p - s'.lb p) (s'.ub p - s'.idx p) = (ap + 1) / 2 := by
          dsimp only [s', lb', ub']
          rw [Function.update_of_ne hpq, Function.update_self, hidx'_p]
          omega
        rw [hmax_eq]
        have hclog_step : Nat.clog 2 ap = Nat.clog 2 ((ap + 1) / 2) + 1 := by
          simpa using Nat.clog_of_one_lt (b := 2) (n := ap) (by decide) (by omega)
        have hclog_le : Nat.clog 2 ap ≤ Nat.clog 2 (max (s.idx p - s.lb p) (s.ub p - s.idx p)) :=
          Nat.clog_mono_right 2 (le_max_left _ _)
        omega
    · right
      have hdelta_eq : delta = dq := min_eq_right (le_of_lt (not_le.mp hlim))
      unfold listPotential
      have hq_ne : s.idx q ≠ idxStar q := by omega
      simp only [hq_ne, ↓reduceIte]
      split_ifs with heq'
      · omega
      · have hbq2 : 2 ≤ bq := by
          by_contra hlt
          have hbq1 : bq = 1 := by omega
          have hd1 : delta = 1 := by omega
          have : s'.idx q = idxStar q := by
            dsimp only [s']; rw [hidx'_q]; omega
          exact heq' this
        have hmax_eq : max (s'.idx q - s'.lb q) (s'.ub q - s'.idx q) = (bq + 1) / 2 := by
          dsimp only [s', lb', ub']
          rw [Function.update_self, Function.update_of_ne hpq.symm, hidx'_q]
          omega
        rw [hmax_eq]
        have hclog_step : Nat.clog 2 bq = Nat.clog 2 ((bq + 1) / 2) + 1 := by
          simpa using Nat.clog_of_one_lt (b := 2) (n := bq) (by decide) (by omega)
        have hclog_le : Nat.clog 2 bq ≤ Nat.clog 2 (max (s.idx q - s.lb q) (s.ub q - s.idx q)) :=
          Nat.clog_mono_right 2 (le_max_right _ _)
        omega
  have hpot_lt : halvingPotential idxStar s' < halvingPotential idxStar s := by
    unfold halvingPotential
    refine Finset.sum_lt_sum (fun t _ ↦ ?_) ?_
    · by_cases htp : t = p
      · subst htp; exact hpot_p_le
      · by_cases htq : t = q
        · subst htq; exact hpot_q_le
        · exact le_of_eq (hpot_other t htp htq)
    · rcases hpot_strict with hp_lt | hq_lt
      · exact ⟨p, Finset.mem_univ p, hp_lt⟩
      · exact ⟨q, Finset.mem_univ q, hq_lt⟩
  have hswaps_le : swaps ≤ 4 * Nat.log 2 m := by
    have h1 := hhl1.2.2.2
    have h2 := hhr1.2.2.2
    have h3 := hhl2.2.2.2
    have h4 := hhr2.2.2.2
    dsimp only [swaps, hl1, hr1, hl2, hr2]
    omega
  exact ⟨s', p, q, delta, swaps, hstep_eq, hp_gt, hq_lt, hpq, rfl, hdelta_pos, rfl, rfl, rfl,
    hinv', hpot_lt, hswaps_le⟩

/-- Bounded-fuel execution of Algorithm 2's main loop, returning
`(finalState, roundsExecuted, totalHeapSwaps, stoppedCleanly)`. -/
@[expose] public def runCoRankFuel (L : Fin m → List α) :
    ℕ → CoRankState m α → CoRankState m α × ℕ × ℕ × Bool
  | 0, s => (s, 0, 0, false)
  | fuel + 1, s =>
    match coRankStep L s with
    | .stopped s' => (s', 0, 0, true)
    | .degenerate s' => (s', 0, 0, false)
    | .stepped s' _ _ _ swaps =>
      let res := runCoRankFuel L fuel s'
      (res.1, res.2.1 + 1, swaps + res.2.2.1, res.2.2.2)

/-- Complete loop execution specification: whenever `halvingPotential idxStar s < fuel`,
`runCoRankFuel` terminates cleanly at `idxStar` in `≤ halvingPotential idxStar s` rounds, with
`≤ rounds * (4 * Nat.log 2 m)` heap sift swaps, and the result is independent of `fuel`. -/
public theorem runCoRankFuel_spec {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idxStar : Fin m → ℕ} (hm : 0 < m)
    (hstar : IsCanonicalCoRank L K idxStar) :
    ∀ (fuel : ℕ) (s : CoRankState m α),
      CoRankInvariant L K idxStar s →
      halvingPotential idxStar s < fuel →
      let res := runCoRankFuel L fuel s
      res.2.2.2 = true ∧
      res.1.idx = idxStar ∧
      res.2.1 ≤ halvingPotential idxStar s ∧
      res.2.2.1 ≤ res.2.1 * (4 * Nat.log 2 m) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; omega
  | succ fuel ih =>
    intro s hinv hlt
    by_cases heq : s.idx = idxStar
    · have hstop := coRankStep_eq_stopped_of_eq hm hinv hstar heq
      simp [runCoRankFuel, hstop, heq]
    · obtain ⟨s', p, q, delta, swaps, hstep, _, _, _, _, _, _, _, _, hinv', hpot_lt, hswaps⟩ :=
        coRankStep_spec_of_ne hL hm hinv hstar heq
      have hrec := ih s' hinv' (by omega)
      dsimp only [runCoRankFuel]
      rw [hstep]
      dsimp only
      refine ⟨hrec.1, hrec.2.1, by omega, ?_⟩
      have hmul :
          ((runCoRankFuel L fuel s').2.1 + 1) * (4 * Nat.log 2 m) =
            (runCoRankFuel L fuel s').2.1 * (4 * Nat.log 2 m) + 4 * Nat.log 2 m := by
        rw [Nat.add_mul, Nat.one_mul]
      have hr := hrec.2.2.2
      omega

/-- Fuel independence: any two fuels strictly exceeding `halvingPotential idxStar s` produce
the exact same execution trace and output. -/
public theorem runCoRankFuel_eq_of_gt {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} {idxStar : Fin m → ℕ} (hm : 0 < m)
    (hstar : IsCanonicalCoRank L K idxStar) :
    ∀ (f₁ f₂ : ℕ) (s : CoRankState m α),
      CoRankInvariant L K idxStar s →
      halvingPotential idxStar s < f₁ →
      halvingPotential idxStar s < f₂ →
      runCoRankFuel L f₁ s = runCoRankFuel L f₂ s := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ h1; omega
  | succ f₁ ih =>
    intro f₂ s hinv h1 h2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      by_cases heq : s.idx = idxStar
      · have hstop := coRankStep_eq_stopped_of_eq hm hinv hstar heq
        simp [runCoRankFuel, hstop]
      · obtain ⟨s', p, q, delta, swaps, hstep, _, _, _, _, _, _, _, _, hinv', hpot_lt, _⟩ :=
          coRankStep_spec_of_ne hL hm hinv hstar heq
        dsimp only [runCoRankFuel]
        rw [hstep]
        dsimp only
        rw [ih f₂ s' hinv' (by omega) (by omega)]

/-- Full executable Algorithm 2 (`alg:mwcorank`, `main.tex:187-238`), returning
`(cutVector, roundsExecuted, totalHeapSwaps, stoppedCleanly)`. -/
@[expose] public def multiWayCoRankExec (L : Fin m → List α) (K : ℕ) :
    (Fin m → ℕ) × ℕ × ℕ × Bool :=
  let init := initCoRankStateWithCost L K
  let run := runCoRankFuel L (roundBudget L + 1) init.1
  (run.1.idx, run.2.1, init.2 + run.2.2.1, run.2.2.2)

/-- Cut-index vector `(i_0, ..., i_{m-1})` returned by Algorithm 2 (`alg:mwcorank`). -/
@[expose] public def multiWayCoRank (L : Fin m → List α) (K : ℕ) : Fin m → ℕ :=
  (multiWayCoRankExec L K).1

/-- Exact number of halving rounds executed by Algorithm 2 (`alg:mwcorank`) before stopping. -/
@[expose] public def coRankRounds (L : Fin m → List α) (K : ℕ) : ℕ :=
  (multiWayCoRankExec L K).2.1

/-- Total number of indexed-heap sift swaps across heap initialization and all rounds of
Algorithm 2 (`alg:mwcorank`). -/
@[expose] public def coRankHeapSwaps (L : Fin m → List α) (K : ℕ) : ℕ :=
  (multiWayCoRankExec L K).2.2.1

/-- One-step round-count recursion of `runCoRankFuel` on a `.stepped` transition. -/
public theorem runCoRankFuel_succ_stepped_rounds {L : Fin m → List α} {fuel : ℕ}
    {s s' : CoRankState m α} {p q : Fin m} {delta swaps : ℕ}
    (hstep : coRankStep L s = .stepped s' p q delta swaps) :
    (runCoRankFuel L (fuel + 1) s).2.1 = (runCoRankFuel L fuel s').2.1 + 1 := by
  simp [runCoRankFuel, hstep]

/-- Total indexed-heap sift swaps expressed in terms of executed rounds (`main.tex:322-323`):
at most `2 * m * ⌊log_2 m⌋` swaps during heap construction plus `4 * ⌊log_2 m⌋` swaps per round. -/
public theorem coRankHeapSwaps_le_init_add_rounds {L : Fin m → List α} (hL : ∀ t, (L t).SortedLE)
    {K : ℕ} (hm : 0 < m) (hK : K ≤ totalLen L) :
    coRankHeapSwaps L K ≤ 2 * m * Nat.log 2 m + coRankRounds L K * (4 * Nat.log 2 m) := by
  have hstar := canonicalCoRank_isCanonical hL hK
  have hinit := initCoRankStateWithCost_spec L hK hstar
  have hpot_le := halvingPotential_le_roundBudget hinit.1
  have hrun := runCoRankFuel_spec hL hm hstar (roundBudget L + 1)
    (initCoRankStateWithCost L K).1 hinit.1 (by omega)
  unfold coRankHeapSwaps coRankRounds multiWayCoRankExec
  dsimp only
  have h1 := hinit.2
  have h2 := hrun.2.2.2
  omega

/-- **Theorem 1 (Convergence and validity)** (`main.tex:279-282`):
For any `m > 0`, non-decreasing sorted sequences `L_0, ..., L_{m-1}`, and target rank
`K ≤ ∑ t, |L_t|`, Algorithm 2 (`alg:mwcorank`) terminates cleanly via its authoritative stop
condition (never hitting the degenerate `Δ = 0` branch) in at most `roundBudget L` rounds,
returning the unique canonical co-rank vector `i = canonicalCoRank L K` satisfying
`∑ t, i_t = K` and `max_t ℓ_t ≤ min_t r_t`. -/
public theorem theorem_convergence_and_validity {L : Fin m → List α}
    (hL : ∀ t, (L t).SortedLE) {K : ℕ} (hm : 0 < m) (hK : K ≤ totalLen L) :
    (multiWayCoRankExec L K).2.2.2 = true ∧
    coRankRounds L K ≤ roundBudget L ∧
    IsCanonicalCoRank L K (multiWayCoRank L K) ∧
    IsValidCoRank L K (multiWayCoRank L K) ∧
    multiWayCoRank L K = canonicalCoRank L K := by
  have hstar := canonicalCoRank_isCanonical hL hK
  have hinit := initCoRankStateWithCost_spec L hK hstar
  have hpot_le := halvingPotential_le_roundBudget hinit.1
  have hrun := runCoRankFuel_spec hL hm hstar (roundBudget L + 1)
    (initCoRankStateWithCost L K).1 hinit.1 (by omega)
  have hidx_eq : multiWayCoRank L K = canonicalCoRank L K := hrun.2.1
  refine ⟨hrun.1, le_trans hrun.2.2.1 hpot_le, hidx_eq ▸ hstar,
    (hidx_eq ▸ hstar).isValidCoRank, hidx_eq⟩

/-- Direct frontier formulation of Theorem 1 matching `main.tex:280-281`: Algorithm 2 returns
indices `i` with `∀ t, i t ≤ |L_t|`, `∑ t, i t = K`, and `max_t ℓ_t ≤ min_t r_t`. -/
public theorem multiWayCoRank_valid_frontier {L : Fin m → List α}
    (hL : ∀ t, (L t).SortedLE) {K : ℕ} (hm : 0 < m) (hK : K ≤ totalLen L) :
    (∀ t : Fin m, multiWayCoRank L K t ≤ (L t).length) ∧
    (∑ t : Fin m, multiWayCoRank L K t = K) ∧
    maxLeftVal L (multiWayCoRank L K) hm ≤ minRightVal L (multiWayCoRank L K) hm := by
  have hvalid := (theorem_convergence_and_validity hL hm hK).2.2.2.1
  have ⟨hfeas, hmax⟩ := (isValidCoRank_iff_max_le_min hm).mp hvalid
  exact ⟨hfeas.1, hfeas.2, hmax⟩

end CoRankAlgorithm

end Papers.arxiv_2510_22882
