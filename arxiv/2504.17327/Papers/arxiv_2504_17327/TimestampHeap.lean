module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17327.BucketDefs
import Mathlib.Data.Nat.Log

/-!
# Timestamp-Optimal Operations on `BucketHeap` (`main.tex:350-391`)

Formalizes the three operations `Push`, `DecreaseKey`, and `Pop` of Section 3 (`main.tex:350-391`)
on `BucketHeap` and proves the Timestamp-Optimal Heap Theorem (`main.tex:350-352`):

* `BucketHeap.push` (`main.tex:357-370`): amortized `O(1)` time (`≤ 28`) and comparisons (`≤ 28`).
* `BucketHeap.decreaseKey` (`main.tex:372-382`): amortized `O(1)` time (`≤ 20`) and comparisons
  (`≤ 14`).
* `BucketHeap.pop` (`main.tex:384-391`): amortized `O(1 + Nat.log 2 (b_i - a_i))` time
  (`≤ 10 * log₂(b_i - a_i) + 12`) and comparisons (`≤ 8 * log₂(b_i - a_i) + 9`).

## Main definitions

* `Papers.arxiv_2504_17327.BucketHeap.pushCascade`
* `Papers.arxiv_2504_17327.BucketHeap.push`
* `Papers.arxiv_2504_17327.BucketHeap.decreaseKey`
* `Papers.arxiv_2504_17327.BucketHeap.pop`

## Main results

* `Papers.arxiv_2504_17327.BucketHeap.push_spec`
* `Papers.arxiv_2504_17327.BucketHeap.decreaseKey_spec`
* `Papers.arxiv_2504_17327.BucketHeap.pop_spec`
* `Papers.arxiv_2504_17327.BucketHeap.timestamp_optimal_summary`: Theorem (`main.tex:350-352`).
-/

public section

namespace Papers.arxiv_2504_17327

universe u v

namespace BucketHeap

variable {α : Type u} {K : Type v}

/-! ## `Push` operation and amortized `O(1)` proof (`main.tex:357-370`) -/

/-- Suffix-minimum update when appending a brand-new highest bucket `B[k] = [F']` after splitting
`B[k-1] = [F_1, F_2, F_3]` into `[F_3]` and `[F']` (`main.tex:368-369`). -/
private theorem suffixMinInv_append_top_bucket [LinearOrder K]
    {M M' : List (WithTop K)} {S : List Bool} {j : ℕ}
    (hinv : SuffixMinInv M S) (hj_last : j + 1 = M.length)
    (hlen' : M'.length = M.length + 1)
    (hout : ∀ i (hi : i < j), M'[i]'(by omega) = M[i]'(by omega))
    (hmin : min (M'[j]'(by omega)) (M'[j + 1]'(by omega)) = M[j]'(by omega)) :
    let r := updateBitAt M' (S ++ [true]) j
    r.1.length = M'.length ∧
    r.2 ≤ 1 ∧
    trueBits r.1 ≤ trueBits S + 2 ∧
    SuffixMinInv M' r.1 := by
  have hS_len : (S ++ [true]).length = M'.length := by simp [hinv.length_eq, hlen']
  have hdrop : SuffixMinInv (M'.drop (j + 1)) ((S ++ [true]).drop (j + 1)) := by
    refine ⟨by simp [hinv.length_eq, hlen'], fun d hd ↦ ?_⟩
    simp only [List.length_drop] at hd
    have hd0 : d = 0 := by omega
    subst hd0
    have hget : (S ++ [true])[j + 1]'(by simp [hinv.length_eq]; omega) = true := by
      rw [List.getElem_append_right (by rw [hinv.length_eq]; omega)]
      simp [hinv.length_eq, hj_last]
    simp only [List.getElem_drop, Nat.add_zero, hget, true_iff]
    intro k hk hlt
    simp only [List.length_drop] at hk
    omega
  obtain ⟨hl, hc, htb, houtS, hdrop0⟩ := updateBitAt_spec hS_len (by omega) hdrop
  have htb_app : trueBits (S ++ [true]) = trueBits S + 1 := by
    rw [trueBits_append, trueBits_singleton_true]
  dsimp only
  refine ⟨hl, hc, by omega, hl, fun i hi ↦ ?_⟩
  by_cases hij : i < j
  · have hS_eq : (updateBitAt M' (S ++ [true]) j).1[i]'(by omega) =
        S[i]'(by rw [hinv.length_eq]; omega) := by
      rw [houtS i hi (by omega), List.getElem_append_left (by rw [hinv.length_eq]; omega)]
    have hM_eq : M'[i] = M[i]'(by omega) := hout i hij
    rw [hS_eq, hM_eq, hinv.iff_min i (by omega)]
    constructor
    · intro hall k hk hik
      by_cases hkj : k = j
      · simp only [hkj]
        have h1 : M[i]'(by omega) ≤ M[j]'(by omega) := hall j (by omega) hij
        rw [← hmin] at h1
        exact h1.trans (min_le_left _ _)
      · by_cases hkj1 : k = j + 1
        · simp only [hkj1]
          have h1 : M[i]'(by omega) ≤ M[j]'(by omega) := hall j (by omega) hij
          rw [← hmin] at h1
          exact h1.trans (min_le_right _ _)
        · have hklt : k < j := by omega
          rw [hout k hklt]
          exact hall k (by omega) hik
    · intro hall k hk hik
      by_cases hkj : k = j
      · simp only [hkj, ← hmin]
        exact le_min (hall j (by omega) hij) (hall (j + 1) (by omega) (by omega))
      · have hklt : k < j := by omega
        rw [← hout k hklt]
        exact hall k (by omega) hik
  · have h1 := hdrop0.iff_min (i - j) (by simp; omega)
    have heq : j + (i - j) = i := by omega
    simp only [List.getElem_drop, heq] at h1
    rw [h1]
    constructor
    · intro hall k hk hik
      have h2 := hall (k - j) (by simp; omega) (by omega)
      have heq2 : j + (k - j) = k := by omega
      simpa [List.getElem_drop, heq2] using h2
    · intro hall k hk hik
      simp only [List.length_drop] at hk
      have h2 := hall (j + k) (by omega) (by omega)
      simpa [List.getElem_drop] using h2

/-- Validity of melding two adjacent valid entries `e₁, e₂` at level `j` into a level `j + 1`
entry `e'`. -/
private theorem meld_bucketEntry_valid [LinearOrder K] {j : ℕ} {e₁ e₂ : BucketEntry α K}
    (hv₁ : e₁.ValidAt j) (hv₂ : e₂.ValidAt j) (hadj : e₁.hi = e₂.lo) :
    let m := FibHeap.meld e₁.heap e₂.heap
    let e' : BucketEntry α K := ⟨m.1, e₁.lo, e₂.hi⟩
    e'.ValidAt (j + 1) ∧
    e'.heap.entries = e₁.heap.entries ++ e₂.heap.entries ∧
    e'.heap.size = e₁.heap.size + e₂.heap.size ∧
    e'.heap.potential = e₁.heap.potential + e₂.heap.potential ∧
    e'.minKey = min e₁.minKey e₂.minKey ∧
    m.2.1 = 1 ∧ m.2.2 ≤ 1 := by
  have hdisj_pair : ∀ a ∈ e₁.heap.entries.map Prod.fst, a ∉ e₂.heap.entries.map Prod.fst := by
    intro a ha₁ ha₂
    obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp ha₁
    obtain ⟨p₂, hp₂, hp2eq⟩ := List.mem_map.mp ha₂
    have h1 := hv₁.timestamps_in p₁ hp₁
    have h2 := hv₂.timestamps_in p₂ hp₂
    have heq2 : p₂.1.2 = p₁.1.2 := congrArg Prod.snd hp2eq
    omega
  obtain ⟨hfv, hent, hsz, hpot, ht, hc⟩ :=
    FibHeap.meld_spec hv₁.heap_valid hv₂.heap_valid hdisj_pair
  have hmin : (BucketEntry.mk (FibHeap.meld e₁.heap e₂.heap).1 e₁.lo e₂.hi).minKey =
      min e₁.minKey e₂.minKey := by
    apply le_antisymm
    · apply le_min
      · cases hm₁ : e₁.heap.minRoot with
        | none => simp [BucketEntry.minKey_eq_none_iff.mpr hm₁]
        | some p₁ =>
          have hp₁ : p₁ ∈ (FibHeap.meld e₁.heap e₂.heap).1.entries := by
            rw [hent]; exact List.mem_append_left _ (hv₁.heap_valid.minRoot_mem_entries hm₁)
          rw [BucketEntry.minKey_eq_some hm₁]
          exact BucketEntry.minKey_le_of_mem (e := ⟨_, e₁.lo, e₂.hi⟩) hfv hp₁
      · cases hm₂ : e₂.heap.minRoot with
        | none => simp [BucketEntry.minKey_eq_none_iff.mpr hm₂]
        | some p₂ =>
          have hp₂ : p₂ ∈ (FibHeap.meld e₁.heap e₂.heap).1.entries := by
            rw [hent]; exact List.mem_append_right _ (hv₂.heap_valid.minRoot_mem_entries hm₂)
          rw [BucketEntry.minKey_eq_some hm₂]
          exact BucketEntry.minKey_le_of_mem (e := ⟨_, e₁.lo, e₂.hi⟩) hfv hp₂
    · cases hm : (FibHeap.meld e₁.heap e₂.heap).1.minRoot with
      | none =>
        have h0 := hfv.minRoot_eq_none_iff.mp hm
        have h1 : e₁.heap.minRoot = none := hv₁.heap_valid.minRoot_eq_none_iff.mpr (by omega)
        have h2 : e₂.heap.minRoot = none := hv₂.heap_valid.minRoot_eq_none_iff.mpr (by omega)
        rw [BucketEntry.minKey_eq_none_iff (e := ⟨_, e₁.lo, e₂.hi⟩) |>.mpr hm,
          BucketEntry.minKey_eq_none_iff.mpr h1, BucketEntry.minKey_eq_none_iff.mpr h2]
        simp
      | some p =>
        have hp : p ∈ e₁.heap.entries ++ e₂.heap.entries := hent ▸ hfv.minRoot_mem_entries hm
        rw [BucketEntry.minKey_eq_some (e := ⟨_, e₁.lo, e₂.hi⟩) hm]
        rcases List.mem_append.mp hp with hp | hp
        · exact (min_le_left _ _).trans (BucketEntry.minKey_le_of_mem hv₁.heap_valid hp)
        · exact (min_le_right _ _).trans (BucketEntry.minKey_le_of_mem hv₂.heap_valid hp)
  have hvalid : (BucketEntry.mk (FibHeap.meld e₁.heap e₂.heap).1 e₁.lo e₂.hi).ValidAt (j + 1) := by
    refine ⟨hfv, ?_, ?_, ?_⟩
    · have h1 := hv₁.interval_len; have h2 := hv₂.interval_len
      dsimp only; rw [Nat.pow_succ]; omega
    · intro p hp
      rw [hent] at hp
      dsimp only
      rcases List.mem_append.mp hp with hp | hp
      · have h1 := hv₁.timestamps_in p hp; have h2 := hv₂.interval_len
        have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
        omega
      · have h2 := hv₂.timestamps_in p hp; have h1 := hv₁.interval_len
        have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
        omega
    · rw [hent, List.map_append]
      refine List.nodup_append.mpr ⟨hv₁.timestamps_nodup, hv₂.timestamps_nodup, ?_⟩
      intro a ha₁ b hb₂ hab
      obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp ha₁
      obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hb₂
      have h1 := hv₁.timestamps_in p₁ hp₁
      have h2 := hv₂.timestamps_in p₂ hp₂
      omega
  exact ⟨hvalid, hent, hsz, hpot, hmin, ht, hc⟩

/-- Carry-cascade loop for `Push` (`main.tex:359-369`): starting at bucket `j`, while `B[j]` has 3
heaps `[F₁, F₂, F₃]`, meld the oldest two `F₁, F₂` into `F'`, keep `[F₃]` in `B[j]`, move `F'` to
`B[j+1]`, update `S_M`, and continue at `j + 1`. Returns `(updatedHeap, timeCost, compCost)`. -/
def pushCascade [LinearOrder K] (H : BucketHeap α K) (j : ℕ) :
    BucketHeap α K × ℕ × ℕ :=
  match H.buckets[j]? with
  | some [e₁, e₂, e₃] =>
    let (h', tMeld, cMeld) := FibHeap.meld e₁.heap e₂.heap
    let e' : BucketEntry α K := ⟨h', e₁.lo, e₂.hi⟩
    let b_j_new : List (BucketEntry α K) := [e₃]
    if hj1 : j + 1 < H.buckets.length then
      let b_next := H.buckets[j + 1] ++ [e']
      let buckets' := (H.buckets.set j b_j_new).set (j + 1) b_next
      let M' := buckets'.map bucketMin
      let r₁ := updateBitAt M' H.suffixBits (j + 1)
      let r₂ := updateBitAt M' r₁.1 j
      let H' : BucketHeap α K := ⟨buckets', H.time, r₂.1⟩
      let stepTime := tMeld + 4 + r₁.2 + r₂.2
      let stepComp := cMeld + 3 + r₁.2 + r₂.2
      let rest := pushCascade H' (j + 1)
      (rest.1, stepTime + rest.2.1, stepComp + rest.2.2)
    else
      let buckets' := H.buckets.set j b_j_new ++ [[e']]
      let M' := buckets'.map bucketMin
      let r := updateBitAt M' (H.suffixBits ++ [true]) j
      let H' : BucketHeap α K := ⟨buckets', H.time, r.1⟩
      let stepTime := tMeld + 4 + r.2
      let stepComp := cMeld + 3 + r.2
      (H', stepTime, stepComp)
  | _ => (H, 0, 0)
termination_by H.buckets.length - j
decreasing_by
  simp only [List.length_set]
  omega

/-- Correctness and zero-amortized-cost bound of `pushCascade`: every carry step drops
`20 * numHeaps` by `20`, paying for its own time, comparisons, and `≤ 2` new `trueBits`. -/
theorem pushCascade_spec [LinearOrder K] (H : BucketHeap α K) (j : ℕ)
    (hinv : CarryInv (some j) H) :
    let res := pushCascade H j
    res.1.BucketInv ∧
    res.1.time = H.time ∧
    res.1.size = H.size ∧
    res.1.entries.Perm H.entries ∧
    res.2.1 + res.1.potential ≤ H.potential ∧
    res.2.2 + res.1.potential ≤ H.potential := by
  induction hn : H.buckets.length - j using Nat.strong_induction_on generalizing H j with
  | _ n ih =>
    dsimp only
    rw [pushCascade]
    cases hget : H.buckets[j]? with
    | none =>
      have hj_ge : H.buckets.length ≤ j := by
        by_contra hlt
        rw [List.getElem?_eq_getElem (by omega)] at hget
        cases hget
      have hbinv : H.BucketInv :=
        ⟨fun i hi ↦ by
          have := hinv.bucket_card i hi
          have hne : (some j = some i) ↔ False := by simp; omega
          simpa [hne] using this,
         hinv.heaps_valid, hinv.partition, hinv.elem_nodup, hinv.suffix_inv⟩
      exact ⟨hbinv, rfl, rfl, List.Perm.refl _, by dsimp only; omega, by dsimp only; omega⟩
    | some bj =>
      have hj : j < H.buckets.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        cases hget
      have hbj_eq : bj = H.buckets[j] :=
        Option.some.inj (hget.symm.trans (List.getElem?_eq_getElem hj))
      subst hbj_eq
      cases hbj_pat : H.buckets[j] with
      | nil =>
        have hcard := hinv.bucket_card j hj
        rw [hbj_pat] at hcard; simp at hcard
      | cons e₁ r₁ =>
        cases r₁ with
        | nil =>
          have hbinv : H.BucketInv :=
            ⟨fun i hi ↦ by
              have hc := hinv.bucket_card i hi
              by_cases hij : j = i
              · subst hij; rw [hbj_pat]; simp
              · simpa [hij] using hc,
             hinv.heaps_valid, hinv.partition, hinv.elem_nodup, hinv.suffix_inv⟩
          exact ⟨hbinv, rfl, rfl, List.Perm.refl _, by dsimp only; omega, by dsimp only; omega⟩
        | cons e₂ r₂ =>
          cases r₂ with
          | nil =>
            have hbinv : H.BucketInv :=
              ⟨fun i hi ↦ by
                have hc := hinv.bucket_card i hi
                by_cases hij : j = i
                · subst hij; rw [hbj_pat]; simp
                · simpa [hij] using hc,
               hinv.heaps_valid, hinv.partition, hinv.elem_nodup, hinv.suffix_inv⟩
            exact ⟨hbinv, rfl, rfl, List.Perm.refl _, by dsimp only; omega, by dsimp only; omega⟩
          | cons e₃ r₃ =>
            cases r₃ with
            | cons _ _ =>
              have hcard := hinv.bucket_card j hj
              rw [hbj_pat] at hcard; simp at hcard
            | nil =>
              have hv₁ : e₁.ValidAt j := hinv.heaps_valid j hj e₁ (by rw [hbj_pat]; simp)
              have hv₂ : e₂.ValidAt j := hinv.heaps_valid j hj e₂ (by rw [hbj_pat]; simp)
              have hv₃ : e₃.ValidAt j := hinv.heaps_valid j hj e₃ (by rw [hbj_pat]; simp)
              have hall_eq := allHeaps_split_at H.buckets j hj
              rw [hbj_pat] at hall_eq
              have hadj : e₁.hi = e₂.lo := by
                have hpart := hinv.partition
                rw [allHeaps_eq, hall_eq] at hpart
                obtain ⟨m₁, hleft, _⟩ := IsContiguousPartition.append_iff.mp hpart
                obtain ⟨m₂, _, hbj_p⟩ := IsContiguousPartition.append_iff.mp hleft
                have h1 := (isContiguousPartition_cons _ _ e₁ [e₂, e₃]).mp hbj_p
                have h2 := (isContiguousPartition_cons _ _ e₂ [e₃]).mp h1.2.2
                exact h2.1.symm
              obtain ⟨hve', he'ent, he'sz, he'pot, he'min, htMeld, hcMeld⟩ :=
                meld_bucketEntry_valid hv₁ hv₂ hadj
              rcases hmeld : FibHeap.meld e₁.heap e₂.heap with ⟨h', tMeld, cMeld⟩
              simp only [hmeld] at hve' he'ent he'sz he'pot he'min htMeld hcMeld
              let e' : BucketEntry α K := ⟨h', e₁.lo, e₂.hi⟩
              dsimp only
              rw [hmeld]
              dsimp only
              by_cases hj1 : j + 1 < H.buckets.length
              · -- Case A: `j + 1 < H.buckets.length`
                simp only [hj1, ↓reduceDIte]
                let buckets' := (H.buckets.set j [e₃]).set (j + 1) (H.buckets[j + 1] ++ [e'])
                let M' := buckets'.map bucketMin
                have hM'_len : M'.length = H.bucketMins.length := by
                  simp [M', buckets', bucketMins_eq]
                have hM'_out : ∀ i (hi : i < H.bucketMins.length), i ≠ j → i ≠ j + 1 →
                    M'[i]'(by omega) = H.bucketMins[i] := by
                  intro i hi h1 h2
                  simp only [M', bucketMins_eq, List.getElem_map]
                  congr 1
                  simp only [buckets']
                  rw [List.getElem_set_ne (Ne.symm h2), List.getElem_set_ne (Ne.symm h1)]
                have hM'_min : min (M'[j]'(by simp [M', buckets']; omega))
                    (M'[j + 1]'(by simp [M', buckets']; omega)) =
                    min (H.bucketMins[j]'(by simp [bucketMins_eq]; omega))
                    (H.bucketMins[j + 1]'(by simp [bucketMins_eq]; omega)) := by
                  simp only [M', bucketMins_eq, List.getElem_map]
                  have hb'j : buckets'[j]'(by simp [buckets']; omega) = [e₃] := by
                    simp only [buckets']
                    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
                  have hb'j1 : buckets'[j + 1]'(by simp [buckets']; omega) =
                      H.buckets[j + 1] ++ [e'] := by
                    simp [buckets']
                  rw [hb'j, hb'j1, hbj_pat, bucketMin_append]
                  simp only [bucketMin_cons, bucketMin_nil, min_top_right, e', he'min]
                  ac_rfl
                obtain ⟨hS_len, hS_comp, hS_tb, hS_inv⟩ :=
                  suffixMinInv_meld_update hinv.suffix_inv hM'_len
                    (by simp [bucketMins_eq]; omega) hM'_out hM'_min
                rcases hr₁ : updateBitAt M' H.suffixBits (j + 1) with ⟨S₁, c₁⟩
                rcases hr₂ : updateBitAt M' S₁ j with ⟨S₂, c₂⟩
                simp only [hr₁, hr₂] at hS_len hS_comp hS_tb hS_inv
                let H' : BucketHeap α K := ⟨buckets', H.time, S₂⟩
                have hall_H' : H'.allHeaps =
                    (H.buckets.drop (j + 2)).reverse.flatten ++
                    (H.buckets[j + 1] ++ [e']) ++ [e₃] ++ (H.buckets.take j).reverse.flatten := by
                  rw [allHeaps_eq]
                  exact allHeaps_set_two H.buckets j [e₃] (H.buckets[j + 1] ++ [e']) hj1
                have hall_H : H.allHeaps =
                    (H.buckets.drop (j + 2)).reverse.flatten ++
                    H.buckets[j + 1] ++ [e₁, e₂, e₃] ++ (H.buckets.take j).reverse.flatten := by
                  rw [allHeaps_eq]
                  have h := allHeaps_split_two H.buckets j hj1
                  rw [hbj_pat] at h
                  exact h
                have hpart' : IsContiguousPartition 0 H.time H'.allHeaps := by
                  have hp0 := hinv.partition
                  rw [hall_H] at hp0
                  have h1 : (H.buckets.drop (j + 2)).reverse.flatten ++ H.buckets[j + 1] ++
                      [e₁, e₂, e₃] ++ (H.buckets.take j).reverse.flatten =
                      ((H.buckets.drop (j + 2)).reverse.flatten ++ H.buckets[j + 1]) ++
                      e₁ :: e₂ :: (e₃ :: (H.buckets.take j).reverse.flatten) := by
                    simp [List.append_assoc]
                  have h2 : H'.allHeaps =
                      ((H.buckets.drop (j + 2)).reverse.flatten ++ H.buckets[j + 1]) ++
                      e' :: (e₃ :: (H.buckets.take j).reverse.flatten) := by
                    rw [hall_H']; simp [List.append_assoc]
                  rw [h1] at hp0
                  rw [h2]
                  exact hp0.merge_pair rfl rfl
                have hent_eq : H'.entries = H.entries := by
                  rw [entries_eq, entries_eq, hall_H', hall_H]
                  simp only [List.map_append, List.flatten_append, List.map_cons,
                    List.flatten_cons, List.map_nil, List.flatten_nil, List.append_nil,
                    List.append_assoc, e', he'ent]
                have hnd' : (H'.entries.map fun p ↦ p.1.1).Nodup := hent_eq ▸ hinv.elem_nodup
                have hinv' : CarryInv (some (j + 1)) H' := by
                  refine ⟨?_, ?_, hpart', hnd', by simpa [H', bucketMins_eq, M'] using hS_inv⟩
                  · intro i hi
                    have hi' : i < H.buckets.length := by simpa [H', buckets'] using hi
                    by_cases hij1 : i = j + 1
                    · subst i
                      have hc := hinv.bucket_card (j + 1) hi'
                      have hne : some j ≠ some (j + 1) := by simp
                      simp only [hne, ↓reduceIte] at hc
                      have hget' : buckets'[j + 1]'(by simp [buckets']; omega) =
                          H.buckets[j + 1] ++ [e'] := by simp [buckets']
                      simp only [H', hget', List.length_append, List.length_singleton, ↓reduceIte]
                      omega
                    · by_cases hij : i = j
                      · subst i
                        have hget' : buckets'[j]'(by simp [buckets']; omega) = [e₃] := by
                          simp only [buckets']
                          rw [List.getElem_set_ne (by omega), List.getElem_set_self]
                        have hne : some (j + 1) ≠ some j := by simp
                        simp [H', hget', hne]
                      · have hc := hinv.bucket_card i hi'
                        have hget' : buckets'[i]'(by simp [buckets']; omega) = H.buckets[i] := by
                          simp only [buckets']
                          rw [List.getElem_set_ne (Ne.symm hij1), List.getElem_set_ne (Ne.symm hij)]
                        have hne1 : some j ≠ some i := by simp; omega
                        have hne2 : some (j + 1) ≠ some i := by simp; omega
                        simp only [hne1, ↓reduceIte] at hc
                        simpa [H', hget', hne2] using hc
                  · intro i hi u hu
                    have hi' : i < H.buckets.length := by simpa [H', buckets'] using hi
                    by_cases hij1 : i = j + 1
                    · subst i
                      have hget' : buckets'[j + 1]'(by simp [buckets']; omega) =
                          H.buckets[j + 1] ++ [e'] := by simp [buckets']
                      simp only [H', hget', List.mem_append, List.mem_singleton] at hu
                      rcases hu with hu | rfl
                      · exact hinv.heaps_valid (j + 1) hi' u hu
                      · exact hve'
                    · by_cases hij : i = j
                      · subst i
                        have hget' : buckets'[j]'(by simp [buckets']; omega) = [e₃] := by
                          simp only [buckets']
                          rw [List.getElem_set_ne (by omega), List.getElem_set_self]
                        rw [show H'.buckets[j] = [e₃] from hget'] at hu
                        simp only [List.mem_singleton] at hu
                        exact hu ▸ hv₃
                      · have hget' : buckets'[i]'(by simp [buckets']; omega) = H.buckets[i] := by
                          simp only [buckets']
                          rw [List.getElem_set_ne (Ne.symm hij1), List.getElem_set_ne (Ne.symm hij)]
                        rw [show H'.buckets[i] = H.buckets[i] from hget'] at hu
                        exact hinv.heaps_valid i hi' u hu
                have hnum' : H'.numHeaps + 1 = H.numHeaps := by
                  rw [numHeaps_eq, numHeaps_eq]
                  have h1 := map_sum_set_eq List.length H.buckets j [e₃] hj
                  have h2 := map_sum_set_eq List.length (H.buckets.set j [e₃]) (j + 1)
                    (H.buckets[j + 1] ++ [e']) (by simp [hj1])
                  rw [List.getElem_set_ne (by omega)] at h2
                  rw [hbj_pat] at h1
                  simp only [H', buckets', List.length_cons, List.length_nil,
                    List.length_append] at h1 h2 ⊢
                  omega
                have hfib' : H'.fibPotential = H.fibPotential := by
                  rw [fibPotential_eq, fibPotential_eq]
                  let f : List (BucketEntry α K) → ℕ :=
                    fun b ↦ (b.map fun e ↦ e.heap.potential).sum
                  have h1 := map_sum_set_eq f H.buckets j [e₃] hj
                  have h2 := map_sum_set_eq f (H.buckets.set j [e₃]) (j + 1)
                    (H.buckets[j + 1] ++ [e']) (by simp [hj1])
                  rw [List.getElem_set_ne (by omega)] at h2
                  rw [hbj_pat] at h1
                  simp only [H', buckets', f, List.map_cons, List.map_nil, List.sum_cons,
                    List.sum_nil, List.map_append, List.sum_append, e'] at h1 h2 ⊢
                  omega
                have hsz' : H'.size = H.size := by
                  rw [size_eq, size_eq]
                  let f : List (BucketEntry α K) → ℕ :=
                    fun b ↦ (b.map fun e ↦ e.heap.size).sum
                  have h1 := map_sum_set_eq f H.buckets j [e₃] hj
                  have h2 := map_sum_set_eq f (H.buckets.set j [e₃]) (j + 1)
                    (H.buckets[j + 1] ++ [e']) (by simp [hj1])
                  rw [List.getElem_set_ne (by omega)] at h2
                  rw [hbj_pat] at h1
                  simp only [H', buckets', f, List.map_cons, List.map_nil, List.sum_cons,
                    List.sum_nil, List.map_append, List.sum_append, e'] at h1 h2 ⊢
                  omega
                have hih := ih (H'.buckets.length - (j + 1)) (by simp [H', buckets']; omega)
                  H' (j + 1) hinv' rfl
                have hpot_step_t : (tMeld + 4 + c₁ + c₂) + H'.potential ≤ H.potential := by
                  rw [potential_eq, potential_eq]
                  dsimp only [H'] at hnum' hfib' ⊢
                  omega
                have hpot_step_c : (cMeld + 3 + c₁ + c₂) + H'.potential ≤ H.potential := by
                  rw [potential_eq, potential_eq]
                  dsimp only [H'] at hnum' hfib' ⊢
                  omega
                dsimp only [H', buckets', e'] at hih hpot_step_t hpot_step_c hsz' hent_eq ⊢
                refine ⟨hih.1, hih.2.1, hih.2.2.1.trans hsz',
                  hih.2.2.2.1.trans (hent_eq ▸ List.Perm.refl _), by omega, by omega⟩
              · -- Case B: `j + 1 = H.buckets.length`
                simp only [hj1, ↓reduceDIte]
                have hj_last : j + 1 = H.buckets.length := by omega
                let buckets' := H.buckets.set j [e₃] ++ [[e']]
                let M' := buckets'.map bucketMin
                have hM'_len : M'.length = H.bucketMins.length + 1 := by
                  simp [M', buckets', bucketMins_eq]
                have hM'_out : ∀ i (hi : i < j),
                    M'[i]'(by simp [M', buckets']; omega) =
                      H.bucketMins[i]'(by simp [bucketMins_eq]; omega) := by
                  intro i hi
                  simp only [M', buckets', bucketMins_eq, List.getElem_map]
                  congr 1
                  rw [List.getElem_append_left (by simp; omega), List.getElem_set_ne (by omega)]
                have hM'_min : min (M'[j]'(by simp [M', buckets']; omega))
                    (M'[j + 1]'(by simp [M', buckets']; omega)) =
                    H.bucketMins[j]'(by simp [bucketMins_eq]; omega) := by
                  simp only [M', buckets', bucketMins_eq, List.getElem_map]
                  rw [List.getElem_append_left (by simp; omega), List.getElem_set_self,
                    List.getElem_append_right (by simp; omega)]
                  have hsub : j + 1 - (H.buckets.set j [e₃]).length = 0 := by simp; omega
                  simp only [hsub, List.getElem_cons_zero, hbj_pat, bucketMin_cons, bucketMin_nil,
                    min_top_right, e', he'min]
                  ac_rfl
                obtain ⟨hS_len, hS_comp, hS_tb, hS_inv⟩ :=
                  suffixMinInv_append_top_bucket hinv.suffix_inv (by simp [bucketMins_eq]; omega)
                    hM'_len hM'_out hM'_min
                rcases hr : updateBitAt M' (H.suffixBits ++ [true]) j with ⟨S', c'⟩
                simp only [hr] at hS_len hS_comp hS_tb hS_inv
                let H' : BucketHeap α K := ⟨buckets', H.time, S'⟩
                have hdrop_nil : H.buckets.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
                have hall_H : H.allHeaps = [e₁, e₂, e₃] ++ (H.buckets.take j).reverse.flatten := by
                  have h := allHeaps_split_at H.buckets j hj
                  rw [hdrop_nil, hbj_pat] at h
                  simpa [allHeaps_eq] using h
                have hall_H' : H'.allHeaps = [e', e₃] ++ (H.buckets.take j).reverse.flatten := by
                  rw [allHeaps_eq]
                  simp only [H', buckets', List.reverse_append, List.reverse_singleton,
                    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
                  rw [allHeaps_set_eq H.buckets j [e₃] hj, hdrop_nil]
                  simp
                have hpart' : IsContiguousPartition 0 H.time H'.allHeaps := by
                  have hp0 := hinv.partition
                  rw [hall_H] at hp0
                  rw [hall_H']
                  have hp1 := hp0.merge_pair (l₁ := []) (e' := e') rfl rfl
                  simpa using hp1
                have hent_eq : H'.entries = H.entries := by
                  rw [entries_eq, entries_eq, hall_H', hall_H]
                  simp only [List.map_append, List.flatten_append, List.map_cons,
                    List.flatten_cons, List.map_nil, List.flatten_nil, List.append_nil,
                    List.append_assoc, e', he'ent]
                have hnd' : (H'.entries.map fun p ↦ p.1.1).Nodup := hent_eq ▸ hinv.elem_nodup
                have hbinv' : H'.BucketInv := by
                  refine ⟨?_, ?_, hpart', hnd', by simpa [H', bucketMins_eq, M'] using hS_inv⟩
                  · intro i hi
                    simp only [H', buckets', List.length_append, List.length_set,
                      List.length_singleton] at hi
                    by_cases hilast : i = j + 1
                    · subst i
                      have hget' : buckets'[j + 1]'(by simp [buckets']; omega) = [e'] := by
                        simp only [buckets']
                        rw [List.getElem_append_right (by simp; omega)]
                        have hsub : j + 1 - (H.buckets.set j [e₃]).length = 0 := by simp; omega
                        simp only [hsub, List.getElem_cons_zero]
                      simp [H', hget']
                    · by_cases hij : i = j
                      · subst i
                        have hget' : buckets'[j]'(by simp [buckets']; omega) = [e₃] := by
                          simp only [buckets']
                          rw [List.getElem_append_left (by simp; omega), List.getElem_set_self]
                        simp [H', hget']
                      · have hi' : i < H.buckets.length := by omega
                        have hc := hinv.bucket_card i hi'
                        have hne : some j ≠ some i := by simp; omega
                        simp only [hne, ↓reduceIte] at hc
                        have hget' : buckets'[i]'(by simp [buckets']; omega) = H.buckets[i] := by
                          simp only [buckets']
                          rw [List.getElem_append_left (by simp; omega),
                            List.getElem_set_ne (Ne.symm hij)]
                        simpa [H', hget'] using hc
                  · intro i hi u hu
                    simp only [H', buckets', List.length_append, List.length_set,
                      List.length_singleton] at hi
                    by_cases hilast : i = j + 1
                    · subst i
                      have hget' : buckets'[j + 1]'(by simp [buckets']; omega) = [e'] := by
                        simp only [buckets']
                        rw [List.getElem_append_right (by simp; omega)]
                        have hsub : j + 1 - (H.buckets.set j [e₃]).length = 0 := by simp; omega
                        simp only [hsub, List.getElem_cons_zero]
                      rw [show H'.buckets[j + 1] = [e'] from hget'] at hu
                      simp only [List.mem_singleton] at hu
                      exact hu ▸ hve'
                    · by_cases hij : i = j
                      · subst i
                        have hget' : buckets'[j]'(by simp [buckets']; omega) = [e₃] := by
                          simp only [buckets']
                          rw [List.getElem_append_left (by simp; omega), List.getElem_set_self]
                        rw [show H'.buckets[j] = [e₃] from hget'] at hu
                        simp only [List.mem_singleton] at hu
                        exact hu ▸ hv₃
                      · have hi' : i < H.buckets.length := by omega
                        have hget' : buckets'[i]'(by simp [buckets']; omega) = H.buckets[i] := by
                          simp only [buckets']
                          rw [List.getElem_append_left (by simp; omega),
                            List.getElem_set_ne (Ne.symm hij)]
                        rw [show H'.buckets[i] = H.buckets[i] from hget'] at hu
                        exact hinv.heaps_valid i hi' u hu
                have hnum' : H'.numHeaps + 1 = H.numHeaps := by
                  rw [numHeaps_eq, numHeaps_eq]
                  have h1 := map_sum_set_eq List.length H.buckets j [e₃] hj
                  rw [hbj_pat] at h1
                  simp only [H', buckets', List.map_append, List.sum_append, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
                    List.length_nil] at h1 ⊢
                  omega
                have hfib' : H'.fibPotential = H.fibPotential := by
                  rw [fibPotential_eq, fibPotential_eq]
                  let f : List (BucketEntry α K) → ℕ :=
                    fun b ↦ (b.map fun e ↦ e.heap.potential).sum
                  have h1 := map_sum_set_eq f H.buckets j [e₃] hj
                  rw [hbj_pat] at h1
                  simp only [H', buckets', f, List.map_append, List.sum_append, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil, e'] at h1 ⊢
                  omega
                have hsz' : H'.size = H.size := by
                  rw [size_eq, size_eq]
                  let f : List (BucketEntry α K) → ℕ :=
                    fun b ↦ (b.map fun e ↦ e.heap.size).sum
                  have h1 := map_sum_set_eq f H.buckets j [e₃] hj
                  rw [hbj_pat] at h1
                  simp only [H', buckets', f, List.map_append, List.sum_append, List.map_cons,
                    List.map_nil, List.sum_cons, List.sum_nil, e'] at h1 ⊢
                  omega
                dsimp only [H', buckets', e'] at hbinv' hnum' hfib' hsz' hent_eq ⊢
                refine ⟨hbinv', trivial, hsz', hent_eq ▸ List.Perm.refl _, ?_, ?_⟩
                · rw [potential_eq, potential_eq]
                  dsimp only
                  omega
                · rw [potential_eq, potential_eq]
                  dsimp only
                  omega

/-- `Push(x, k)` (`main.tex:357-370`): assigns timestamp `a = H.time`, increments `time`, inserts
a singleton Fibonacci heap into `B[0]`, updates `S_M[0]`, and runs `pushCascade`.
Returns `(updatedHeap, timeCost, compCost)`. -/
def push [LinearOrder K] (H : BucketHeap α K) (x : α) (k : K) :
    BucketHeap α K × ℕ × ℕ :=
  let eNew : BucketEntry α K := ⟨FibHeap.singleton (x, H.time) k, H.time, H.time + 1⟩
  match H.buckets with
  | [] =>
    (⟨[[eNew]], H.time + 1, [true]⟩, 1, 0)
  | b₀ :: rest =>
    let buckets₀ := (b₀ ++ [eNew]) :: rest
    let M₀ := buckets₀.map bucketMin
    let r₀ := updateBitAt M₀ H.suffixBits 0
    let H₀ : BucketHeap α K := ⟨buckets₀, H.time + 1, r₀.1⟩
    let res := pushCascade H₀ 0
    (res.1, 2 + r₀.2 + res.2.1, 2 + r₀.2 + res.2.2)

/-- Full correctness and amortized `O(1)` time & comparison bounds for `BucketHeap.push`
(`main.tex:357-370`). -/
theorem push_spec [LinearOrder K] {H : BucketHeap α K} (hinv : H.BucketInv) {x : α} {k : K}
    (hfresh : x ∉ H.entries.map fun p ↦ p.1.1) :
    let res := push H x k
    res.1.BucketInv ∧
    res.1.time = H.time + 1 ∧
    res.1.size = H.size + 1 ∧
    res.1.entries.Perm (((x, H.time), k) :: H.entries) ∧
    res.2.1 + res.1.potential ≤ H.potential + 28 ∧
    res.2.2 + res.1.potential ≤ H.potential + 28 := by
  let eNew : BucketEntry α K := ⟨FibHeap.singleton (x, H.time) k, H.time, H.time + 1⟩
  have hveNew : eNew.ValidAt 0 := by
    refine ⟨FibHeap.singleton_valid (x, H.time) k, by simp [eNew], ?_, ?_⟩
    · intro p hp
      simp only [eNew, FibHeap.entries_singleton, List.mem_singleton] at hp
      subst hp; dsimp only [eNew]; omega
    · simp [eNew, FibHeap.entries_singleton]
  unfold push
  cases hb : H.buckets with
  | nil =>
    have htime0 : H.time = 0 := by
      have hp := hinv.partition
      rw [allHeaps_eq, hb, List.reverse_nil, List.flatten_nil] at hp
      exact ((isContiguousPartition_nil 0 H.time).mp hp).symm
    have hS0 : H.suffixBits = [] := by
      have hl := hinv.suffix_inv.length_eq
      rw [bucketMins_eq, hb] at hl
      exact List.eq_nil_of_length_eq_zero (by simpa using hl)
    dsimp only
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro j hj; simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj; simp
      · intro j hj u hu
        simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj
        simp only [List.getElem_cons_zero, List.mem_singleton] at hu
        exact hu ▸ hveNew
      · rw [allHeaps_eq, List.reverse_singleton, List.flatten_cons, List.flatten_nil,
          List.append_nil, isContiguousPartition_cons, isContiguousPartition_nil]
        exact ⟨htime0, by dsimp only [eNew]; omega, rfl⟩
      · simp [entries_eq, allHeaps_eq, FibHeap.entries_singleton]
      · refine ⟨by simp [bucketMins_eq], fun j hj ↦ ?_⟩
        simp only [bucketMins_eq, List.length_map, List.length_singleton, Nat.lt_one_iff] at hj
        subst hj
        simp only [List.getElem_cons_zero, true_iff]
        intro r hr hlt
        simp only [bucketMins_eq, List.length_map, List.length_singleton] at hr
        omega
    · simp [size_eq, hb, FibHeap.size_singleton]
    · simp [entries_eq, allHeaps_eq, hb, FibHeap.entries_singleton]
    · simp [potential_eq, numHeaps_eq, fibPotential_eq, hb, hS0, FibHeap.potential_singleton]
    · simp [potential_eq, numHeaps_eq, fibPotential_eq, hb, hS0, FibHeap.potential_singleton]
  | cons b₀ rest =>
    let buckets₀ := (b₀ ++ [eNew]) :: rest
    let M₀ := buckets₀.map bucketMin
    have hS_len : H.suffixBits.length = M₀.length := by
      rw [hinv.suffix_inv.length_eq]; simp [bucketMins_eq, hb, M₀, buckets₀]
    have hdrop1 : SuffixMinInv (M₀.drop 1) (H.suffixBits.drop 1) := by
      have hMeq : M₀.drop 1 = H.bucketMins.drop 1 := by
        simp [M₀, buckets₀, bucketMins_eq, hb]
      rw [hMeq]
      exact hinv.suffix_inv.drop 1
    obtain ⟨hr0_len, hr0_comp, hr0_tb, _, hr0_inv⟩ :=
      updateBitAt_spec hS_len (by simp [M₀, buckets₀]) hdrop1
    rcases hr₀ : updateBitAt M₀ H.suffixBits 0 with ⟨S₀, c₀⟩
    simp only [hr₀] at hr0_len hr0_comp hr0_tb hr0_inv
    let H₀ : BucketHeap α K := ⟨buckets₀, H.time + 1, S₀⟩
    have hpart₀ : IsContiguousPartition 0 (H.time + 1) H₀.allHeaps := by
      have hp := hinv.partition
      have hall_H : H.allHeaps = rest.reverse.flatten ++ b₀ := by
        simp [allHeaps_eq, hb]
      have hall_H0 : H₀.allHeaps = (rest.reverse.flatten ++ b₀) ++ [eNew] := by
        simp [allHeaps_eq, H₀, buckets₀, List.append_assoc]
      rw [hall_H] at hp
      rw [hall_H0]
      exact IsContiguousPartition.append_iff.mpr
        ⟨H.time, hp, (isContiguousPartition_cons _ _ _ _).mpr
          ⟨rfl, by simp [eNew], (isContiguousPartition_nil _ _).mpr rfl⟩⟩
    have hent₀ : H₀.entries = H.entries ++ [((x, H.time), k)] := by
      have hall_H : H.allHeaps = rest.reverse.flatten ++ b₀ := by
        simp [allHeaps_eq, hb]
      have hall_H0 : H₀.allHeaps = (rest.reverse.flatten ++ b₀) ++ [eNew] := by
        simp [allHeaps_eq, H₀, buckets₀, List.append_assoc]
      simp [entries_eq, hall_H, hall_H0, eNew, FibHeap.entries_singleton]
    have hnd₀ : (H₀.entries.map fun p ↦ p.1.1).Nodup := by
      rw [hent₀, List.map_append]
      exact List.nodup_append.mpr ⟨hinv.elem_nodup, by simp, fun a ha b hb' hab ↦ by
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb'
        subst hb'; subst hab; exact hfresh ha⟩
    have hinv₀ : CarryInv (some 0) H₀ := by
      refine ⟨?_, ?_, hpart₀, hnd₀, by simpa [H₀, bucketMins_eq, M₀] using hr0_inv⟩
      · intro j hj
        cases j with
        | zero =>
          have hc := hinv.bucket_card 0 (by simp [hb])
          simp only [hb, List.getElem_cons_zero, reduceCtorEq, ↓reduceIte] at hc
          simp only [H₀, buckets₀, List.getElem_cons_zero, List.length_append,
            List.length_singleton, ↓reduceIte]
          omega
        | succ j' =>
          have hj' : j' + 1 < H.buckets.length := by simpa [H₀, buckets₀, hb] using hj
          have hc := hinv.bucket_card (j' + 1) hj'
          simpa [H₀, buckets₀, hb] using hc
      · intro j hj u hu
        cases j with
        | zero =>
          simp only [H₀, buckets₀, List.getElem_cons_zero, List.mem_append,
            List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact hinv.heaps_valid 0 (by simp [hb]) u (by simpa [hb] using hu)
          · exact hveNew
        | succ j' =>
          have hj' : j' + 1 < H.buckets.length := by simpa [H₀, buckets₀, hb] using hj
          exact hinv.heaps_valid (j' + 1) hj' u (by simpa [H₀, buckets₀, hb] using hu)
    have hnum₀ : H₀.numHeaps = H.numHeaps + 1 := by
      simp [numHeaps_eq, H₀, buckets₀, hb]; omega
    have hfib₀ : H₀.fibPotential = H.fibPotential + 1 := by
      simp [fibPotential_eq, H₀, buckets₀, hb, eNew, FibHeap.potential_singleton]; omega
    have hsz₀ : H₀.size = H.size + 1 := by
      simp [size_eq, H₀, buckets₀, hb, eNew, FibHeap.size_singleton]; omega
    obtain ⟨hbinv, htime, hsz, hent_c, hpt, hpc⟩ := pushCascade_spec H₀ 0 hinv₀
    have hpot₀ : H₀.potential ≤ H.potential + 24 := by
      rw [potential_eq, potential_eq]
      simp only [H₀] at hnum₀ hfib₀ ⊢
      omega
    dsimp only [H₀, buckets₀, eNew] at hbinv htime hsz hent_c hpt hpc hpot₀ hsz₀ hent₀ ⊢
    rw [show updateBitAt M₀ H.suffixBits 0 = (S₀, c₀) from hr₀]
    dsimp only
    refine ⟨hbinv, htime, hsz.trans hsz₀, ?_, by omega, by omega⟩
    · refine hent_c.trans ?_
      rw [hent₀]
      exact List.perm_append_singleton ((x, H.time), k) H.entries

/-! ## `DecreaseKey` operation and amortized `O(1)` proof (`main.tex:372-382`) -/

/-- Membership transfer for `updateEntries`: updating `(x, oldKey)` yields `(x, newKey)`, and any
pair with first component `≠ x` is preserved. -/
private theorem mem_updateEntries_of_mem_eq {β : Type u} [DecidableEq β]
    {x : β} {oldKey newKey : K} {l : List (β × K)} (h : (x, oldKey) ∈ l) :
    (x, newKey) ∈ updateEntries x newKey l := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | h
    · have hfst := map_fst_updateEntries x newKey ((x, oldKey) :: ps)
      have hx_in : x ∈ (updateEntries x newKey ((x, oldKey) :: ps)).map Prod.fst := by
        rw [hfst]; simp
      obtain ⟨q, hq, hq1⟩ := List.mem_map.mp hx_in
      obtain ⟨r, _, ⟨_, rfl⟩ | ⟨hrne, rfl⟩⟩ := mem_updateEntries_elim hq
      · exact hq
      · exact (hrne hq1).elim
    · have h2 : updateEntries x newKey (p :: ps) =
          updateEntries x newKey [p] ++ updateEntries x newKey ps :=
        updateEntries_append x newKey [p] ps
      rw [h2]
      exact List.mem_append_right _ (ih h)

private theorem mem_updateEntries_of_mem_ne {β : Type u} [DecidableEq β]
    {x : β} {newKey : K} {l : List (β × K)} {p : β × K} (hp : p ∈ l) (hne : p.1 ≠ x) :
    p ∈ updateEntries x newKey l := by
  induction l with
  | nil => cases hp
  | cons q qs ih =>
    have hsplit : updateEntries x newKey (q :: qs) =
        updateEntries x newKey [q] ++ updateEntries x newKey qs :=
      updateEntries_append x newKey [q] qs
    rw [hsplit]
    rcases List.mem_cons.mp hp with rfl | hp
    · have hnot : x ∉ [p].map Prod.fst := by simp [Ne.symm hne]
      rw [updateEntries_eq_of_not_mem hnot]
      simp
    · exact List.mem_append_right _ (ih hp)

/-- Decreasing a key in a `FibHeap` cannot increase `BucketEntry.minKey`. -/
private theorem minKey_decreaseKey_le' [DecidableEq α] [LinearOrder K]
    {e : BucketEntry α K} (hv : e.heap.Valid) {x : α} {a : ℕ} {oldKey newKey : K}
    (hx : ((x, a), oldKey) ∈ e.heap.entries) (hle : newKey ≤ oldKey) :
    let h' := (e.heap.decreaseKey (x, a) newKey).1
    (BucketEntry.mk h' e.lo e.hi).minKey ≤ e.minKey := by
  obtain ⟨hv', hent', _, _, _⟩ := FibHeap.decreaseKey_spec hv hx hle
  cases hm : e.heap.minRoot with
  | none => simp [BucketEntry.minKey_eq_none_iff.mpr hm]
  | some p =>
    have hp_mem : p ∈ e.heap.entries := hv.minRoot_mem_entries hm
    rw [BucketEntry.minKey_eq_some hm]
    by_cases hpeq : p.1 = (x, a)
    · have hnew_mem : ((x, a), newKey) ∈ (e.heap.decreaseKey (x, a) newKey).1.entries :=
        hent'.symm.subset (mem_updateEntries_of_mem_eq hx)
      have heq_k : p.2 = oldKey := by
        have hnd := hv.nodup_fst
        rcases p with ⟨pa, pk⟩
        dsimp only at hpeq ⊢
        subst hpeq
        have haux : ∀ (l : List ((α × ℕ) × K)), (l.map Prod.fst).Nodup →
            ∀ (k₁ k₂ : K), ((x, a), k₁) ∈ l → ((x, a), k₂) ∈ l → k₁ = k₂ := by
          intro l hnd'
          induction l with
          | nil => intro _ _ h; cases h
          | cons q qs ih =>
            simp only [List.map_cons, List.nodup_cons] at hnd'
            intro k₁ k₂ h1 h2
            rcases List.mem_cons.mp h1 with h1 | h1
            · rcases List.mem_cons.mp h2 with h2 | h2
              · exact (Prod.mk.inj (h1.trans h2.symm)).2
              · exact (hnd'.1 (h1 ▸ List.mem_map.mpr ⟨((x, a), k₂), h2, rfl⟩)).elim
            · rcases List.mem_cons.mp h2 with h2 | h2
              · exact (hnd'.1 (h2 ▸ List.mem_map.mpr ⟨((x, a), k₁), h1, rfl⟩)).elim
              · exact ih hnd'.2 k₁ k₂ h1 h2
        exact haux e.heap.entries hnd pk oldKey hp_mem hx
      exact (BucketEntry.minKey_le_of_mem (e := ⟨_, e.lo, e.hi⟩) hv' hnew_mem).trans
        (WithTop.coe_le_coe.mpr (heq_k ▸ hle))
    · have hp_in' : p ∈ (e.heap.decreaseKey (x, a) newKey).1.entries :=
        hent'.symm.subset (mem_updateEntries_of_mem_ne hp_mem hpeq)
      exact BucketEntry.minKey_le_of_mem (e := ⟨_, e.lo, e.hi⟩) hv' hp_in'

/-- `DecreaseKey(x, a, newKey)` (`main.tex:372-382`): locates `(j, s)` via `findBucket` in `O(1)`
time, calls `F.decreaseKey (x, a) newKey`, updates `S_M[j]`, and if `S_M[j] = true` clears
superseded `1`-bits to the left via `clearPrevOnes`. Returns `(updatedHeap, timeCost, compCost)`. -/
def decreaseKey [DecidableEq α] [LinearOrder K] (H : BucketHeap α K)
    (x : α) (a : ℕ) (newKey : K) : BucketHeap α K × ℕ × ℕ :=
  let (loc?, findCost) := findBucket H a
  match loc? with
  | none => (H, findCost, 0)
  | some (j, s) =>
    match H.buckets[j]? with
    | none => (H, findCost, 0)
    | some bj =>
      match bj[s]? with
      | none => (H, findCost, 0)
      | some e =>
        let (h', tDec, cDec) := e.heap.decreaseKey (x, a) newKey
        let e' : BucketEntry α K := ⟨h', e.lo, e.hi⟩
        let buckets' := H.buckets.set j (bj.set s e')
        let M' := buckets'.map bucketMin
        let r₁ := updateBitAt M' H.suffixBits j
        if r₁.1.getD j false then
          let r₂ := clearPrevOnes M' r₁.1 (M'.getD j ⊤) j
          (⟨buckets', H.time, r₂.1⟩,
            findCost + tDec + 3 + r₁.2 + (r₂.2 + 1),
            cDec + 1 + r₁.2 + (r₂.2 + 1))
        else
          (⟨buckets', H.time, r₁.1⟩,
            findCost + tDec + 3 + r₁.2,
            cDec + 1 + r₁.2)

/-- Full correctness and amortized `O(1)` time & comparison bounds for `BucketHeap.decreaseKey`
(`main.tex:372-382`). -/
theorem decreaseKey_spec [DecidableEq α] [LinearOrder K] {H : BucketHeap α K}
    (hinv : H.BucketInv) {x : α} {a : ℕ} {oldKey newKey : K}
    (hx : ((x, a), oldKey) ∈ H.entries) (hle : newKey ≤ oldKey) :
    let res := decreaseKey H x a newKey
    res.1.BucketInv ∧
    res.1.time = H.time ∧
    res.1.size = H.size ∧
    res.1.entries.Perm (updateEntries (x, a) newKey H.entries) ∧
    res.2.1 + res.1.potential ≤ H.potential + 20 ∧
    res.2.2 + res.1.potential ≤ H.potential + 14 := by
  have hloc : ∃ (j s : ℕ) (hj : j < H.buckets.length) (hs : s < H.buckets[j].length),
      ((x, a), oldKey) ∈ H.buckets[j][s].heap.entries := by
    have hp := (entries_perm_flatten_buckets H).subset hx
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    rw [bucketEntries_eq] at hxl
    obtain ⟨l₂, hl₂, hxl₂⟩ := List.mem_flatten.mp hxl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl₂
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨j, s, hj, hs, hxl₂⟩
  obtain ⟨j, s, hj, hs, hxe⟩ := hloc
  set e := H.buckets[j][s]
  have hve : e.ValidAt j := hinv.heaps_valid j hj e (List.getElem_mem hs)
  have ha : e.lo ≤ a ∧ a < e.hi := hve.timestamps_in ((x, a), oldKey) hxe
  obtain ⟨hfind_eq, hfind_cost⟩ := findBucket_spec hinv hj hs ha
  rcases hfind : findBucket H a with ⟨loc?, findCost⟩
  simp only [hfind] at hfind_eq hfind_cost
  subst hfind_eq
  obtain ⟨hdec_v, hdec_ent, hdec_sz, hdec_pot, hdec_comp⟩ :=
    FibHeap.decreaseKey_spec hve.heap_valid hxe hle
  have hmin_le := minKey_decreaseKey_le' hve.heap_valid hxe hle
  rcases hdec : e.heap.decreaseKey (x, a) newKey with ⟨h', tDec, cDec⟩
  simp only [hdec] at hdec_v hdec_ent hdec_sz hdec_pot hdec_comp hmin_le
  let e' : BucketEntry α K := ⟨h', e.lo, e.hi⟩
  have hve' : e'.ValidAt j := by
    refine ⟨hdec_v, hve.interval_len, ?_, ?_⟩
    · intro p hp
      obtain ⟨q, hq, ⟨_, hpq⟩ | ⟨_, hpq⟩⟩ := mem_updateEntries_elim (hdec_ent.subset hp)
      · rw [hpq]; exact ha
      · rw [hpq]; exact hve.timestamps_in q hq
    · have hpf : (e'.heap.entries.map Prod.fst).Perm (e.heap.entries.map Prod.fst) := by
        simpa [map_fst_updateEntries] using hdec_ent.map Prod.fst
      have hnd_s : (e.heap.entries.map Prod.fst |>.map Prod.snd).Nodup := by
        simpa [List.map_map, Function.comp_def] using hve.timestamps_nodup
      have hnd_s' := (hpf.map Prod.snd).nodup_iff.mpr hnd_s
      simpa [List.map_map, Function.comp_def] using hnd_s'
  let bj' := H.buckets[j].set s e'
  let buckets' := H.buckets.set j bj'
  let M' := buckets'.map bucketMin
  obtain ⟨hbucket_card', hheaps_valid', hpart', hnum', L, R, hH_all, hH'_all⟩ :=
    replace_entry_structure hinv hj hs hve' rfl rfl
  have hent' : ((buckets'.reverse.flatten).map fun u ↦ u.heap.entries).flatten.Perm
      (updateEntries (x, a) newKey H.entries) := by
    have hx_in_e : (x, a) ∈ e.heap.entries.map Prod.fst :=
      List.mem_map.mpr ⟨((x, a), oldKey), hxe, rfl⟩
    have hnd_e : (H.entries.map Prod.fst).Nodup := by
      have h := hinv.elem_nodup
      have hcomp : (H.entries.map fun p ↦ p.1.1) = (H.entries.map Prod.fst).map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [hcomp] at h
      exact List.Nodup.of_map Prod.fst h
    rw [entries_eq, hH_all] at hnd_e
    simp only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
      List.nodup_append] at hnd_e
    have hx_not_L : (x, a) ∉ ((L.map fun u ↦ u.heap.entries).flatten).map Prod.fst := fun hL ↦
      hnd_e.2.2 (x, a) hL (x, a) (List.mem_append_left _ hx_in_e) rfl
    have hx_not_R : (x, a) ∉ ((R.map fun u ↦ u.heap.entries).flatten).map Prod.fst := fun hR ↦
      hnd_e.2.1.2.2 (x, a) hx_in_e (x, a) hR rfl
    rw [hH'_all, entries_eq, hH_all]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
      updateEntries_append, updateEntries_eq_of_not_mem hx_not_L,
      updateEntries_eq_of_not_mem hx_not_R]
    exact List.Perm.append_left _ (List.Perm.append_right _ hdec_ent)
  have hnd' : ((((buckets'.reverse.flatten).map fun u ↦ u.heap.entries).flatten).map
      fun p ↦ p.1.1).Nodup := by
    have h1 := hent'.map Prod.fst
    rw [map_fst_updateEntries] at h1
    have h2 := h1.map Prod.fst
    have hnd0 : ((H.entries.map Prod.fst).map Prod.fst).Nodup := by
      simpa [List.map_map, Function.comp_def] using hinv.elem_nodup
    simpa [List.map_map, Function.comp_def] using h2.nodup_iff.mpr hnd0
  have hM'_len : M'.length = H.bucketMins.length := by simp [M', buckets', bucketMins_eq]
  have hM'_ne : ∀ i (hi : i < H.bucketMins.length), i ≠ j →
      M'[i]'(by omega) = H.bucketMins[i] := by
    intro i hi hne
    simp only [M', buckets', bucketMins_eq, List.getElem_map]
    rw [List.getElem_set_ne (Ne.symm hne)]
  have hM'_j_le : M'[j]'(by simp [M', buckets']; omega) ≤
      H.bucketMins[j]'(by simp [bucketMins_eq]; omega) := by
    simp only [M', buckets', bucketMins_eq, List.getElem_map, List.getElem_set_self]
    exact bucketMin_set_le H.buckets[j] s hs e' hmin_le
  have hS_len : H.suffixBits.length = M'.length := by rw [hinv.suffix_inv.length_eq, hM'_len]
  have hdrop1 : SuffixMinInv (M'.drop (j + 1)) (H.suffixBits.drop (j + 1)) := by
    have hMeq : M'.drop (j + 1) = H.bucketMins.drop (j + 1) := by
      apply List.ext_getElem (by simp [hM'_len])
      intro i hi1 hi2
      simp only [List.length_drop] at hi1 hi2
      simp only [List.getElem_drop]
      exact hM'_ne (j + 1 + i) (by omega) (by omega)
    rw [hMeq]
    exact hinv.suffix_inv.drop (j + 1)
  obtain ⟨hr1_len, hr1_comp, hr1_tb, hr1_out, hr1_drop⟩ :=
    updateBitAt_spec hS_len (by simp [M', buckets']; omega) hdrop1
  rcases hr₁ : updateBitAt M' H.suffixBits j with ⟨S₁, c₁⟩
  simp only [hr₁] at hr1_len hr1_comp hr1_tb hr1_out hr1_drop
  have hM'_len' : M'.length = H.buckets.length := by simp [M', buckets']
  have hS1_len : S₁.length = H.buckets.length := by omega
  have hsz' : (buckets'.map fun b ↦ (b.map fun u ↦ u.heap.size).sum).sum = H.size := by
    rw [size_eq]
    let f : List (BucketEntry α K) → ℕ := fun b ↦ (b.map fun u ↦ u.heap.size).sum
    have h1 := map_sum_set_eq f H.buckets j bj' hj
    have h2 := map_sum_set_eq (fun u : BucketEntry α K ↦ u.heap.size) H.buckets[j] s e' hs
    simp only [f, buckets', bj', e', e] at h1 h2 hdec_sz ⊢
    omega
  have hfib' : tDec + (buckets'.map fun b ↦ (b.map fun u ↦ u.heap.potential).sum).sum ≤
      H.fibPotential + 6 := by
    rw [fibPotential_eq]
    let f : List (BucketEntry α K) → ℕ := fun b ↦ (b.map fun u ↦ u.heap.potential).sum
    have h1 := map_sum_set_eq f H.buckets j bj' hj
    have h2 := map_sum_set_eq (fun u : BucketEntry α K ↦ u.heap.potential) H.buckets[j] s e' hs
    simp only [f, buckets', bj', e', e] at h1 h2 hdec_pot ⊢
    omega
  have hgetD_r1 : S₁.getD j false = S₁[j]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show j < S₁.length by omega]
  have hgetD_M' : M'.getD j ⊤ = M'[j]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show j < M'.length by omega]
  unfold decreaseKey
  dsimp only
  rw [hfind]
  dsimp only
  rw [List.getElem?_eq_getElem hj]
  dsimp only
  rw [List.getElem?_eq_getElem hs]
  dsimp only
  rw [show e.heap.decreaseKey (x, a) newKey = (h', tDec, cDec) from hdec]
  dsimp only
  rw [show updateBitAt M' H.suffixBits j = (S₁, c₁) from hr₁]
  dsimp only
  cases hbit : S₁.getD j false with
  | true =>
    simp only [↓reduceIte]
    have hS_j : S₁[j]'(by omega) = true := hgetD_r1 ▸ hbit
    have hprev_ok : ∀ i (hi : i < j), S₁[i]'(by omega) = true →
        ∀ r (hr : r < M'.length), i < r → r ≠ j → M'[i]'(by omega) ≤ M'[r] := by
      intro i hi htrue r hr hir hrj
      rw [hr1_out i (by omega) (by omega)] at htrue
      rw [hM'_ne i (by omega) (by omega), hM'_ne r (by omega) hrj]
      exact (hinv.suffix_inv.iff_min i (by omega)).mp htrue r (by omega) hir
    have hprev_false : ∀ i (hi : i < j), S₁[i]'(by omega) = false →
        ∃ r, ∃ (hr : r < M'.length), i < r ∧ M'[r] < M'[i]'(by omega) := by
      intro i hi hfalse
      rw [hr1_out i (by omega) (by omega)] at hfalse
      have hnot : ¬(∀ r (hr : r < H.bucketMins.length), i < r →
          H.bucketMins[i]'(by omega) ≤ H.bucketMins[r]) := by
        intro hall
        have := (hinv.suffix_inv.iff_min i (by omega)).mpr hall
        rw [hfalse] at this; cases this
      push Not at hnot
      obtain ⟨r, hr, hir, hlt⟩ := hnot
      refine ⟨r, by omega, hir, ?_⟩
      rw [hM'_ne i (by omega) (by omega)]
      by_cases hrj : r = j
      · subst hrj; exact lt_of_le_of_lt hM'_j_le hlt
      · rw [hM'_ne r hr hrj]; exact hlt
    have hmid_ok : ∀ i (hi : i < j), j ≤ i →
        (S₁[i]'(by omega) = true ↔ ∀ r (hr : r < M'.length), i < r → M'[i]'(by omega) ≤ M'[r]) :=
      fun i hi hji ↦ by omega
    obtain ⟨hcp_len, hcp_tb, hcp_inv⟩ :=
      clearPrevOnes_spec hr1_len (by omega) le_rfl hr1_drop hS_j
        hprev_ok hprev_false hmid_ok
    rw [show M'.getD j ⊤ = M'[j]'(by omega) from hgetD_M']
    rcases hcp : clearPrevOnes M' S₁ (M'[j]'(by omega)) j with ⟨S₂, c₂⟩
    simp only [hcp] at hcp_len hcp_tb hcp_inv
    refine ⟨⟨hbucket_card', hheaps_valid', by rw [allHeaps_eq]; exact hpart',
        by rw [entries_eq, allHeaps_eq]; exact hnd',
        by rw [bucketMins_eq]; exact hcp_inv⟩,
      trivial, by rw [size_eq]; exact hsz', by rw [entries_eq, allHeaps_eq]; exact hent', ?_, ?_⟩
    · rw [potential_eq, potential_eq, numHeaps_eq, fibPotential_eq]
      dsimp only [buckets', bj', e', e] at hnum' hfib' ⊢
      omega
    · rw [potential_eq, potential_eq, numHeaps_eq, fibPotential_eq]
      dsimp only [buckets', bj', e', e] at hnum' hfib' ⊢
      omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hS_j_false : S₁[j]'(by omega) = false := hgetD_r1 ▸ hbit
    have hex_lt : ∃ r, ∃ (hr : r < M'.length), j < r ∧ M'[r] < M'[j]'(by omega) := by
      have h0 := hr1_drop.iff_min 0 (by simp; omega)
      simp only [List.getElem_drop, Nat.add_zero, hS_j_false, Bool.false_eq_true, false_iff] at h0
      push Not at h0
      obtain ⟨d, hd, hdpos, hlt⟩ := h0
      simp only [List.length_drop] at hd
      exact ⟨j + d, by omega, by omega, hlt⟩
    obtain ⟨r₀, hr₀, hjr₀, hlt₀⟩ := hex_lt
    have hsuf_full : SuffixMinInv M' S₁ := by
      refine ⟨hr1_len, fun i hi ↦ ?_⟩
      by_cases hij : i < j
      · rw [hr1_out i hi (by omega), hM'_ne i (by omega) (by omega),
          hinv.suffix_inv.iff_min i (by omega)]
        constructor
        · intro hall k hk hik
          by_cases hkj : k = j
          · simp only [hkj]
            have hle_r0 : H.bucketMins[i]'(by omega) ≤ H.bucketMins[r₀]'(by omega) :=
              hall r₀ (by omega) (by omega)
            rw [← hM'_ne r₀ (by omega) (by omega)] at hle_r0
            exact le_trans hle_r0 (le_of_lt hlt₀)
          · rw [hM'_ne k (by omega) hkj]
            exact hall k (by omega) hik
        · intro hall k hk hik
          by_cases hkj : k = j
          · simp only [hkj]
            exact le_trans (hall r₀ hr₀ (by omega))
              (le_trans (le_of_lt hlt₀) hM'_j_le)
          · rw [← hM'_ne k hk hkj]
            exact hall k (by omega) hik
      · have h1 := hr1_drop.iff_min (i - j) (by simp; omega)
        have heq : j + (i - j) = i := by omega
        simp only [List.getElem_drop, heq] at h1
        rw [h1]
        constructor
        · intro hall k hk hik
          have h2 := hall (k - j) (by simp; omega) (by omega)
          have heq2 : j + (k - j) = k := by omega
          simpa [List.getElem_drop, heq2] using h2
        · intro hall k hk hik
          simp only [List.length_drop] at hk
          have h2 := hall (j + k) (by omega) (by omega)
          simpa [List.getElem_drop] using h2
    refine ⟨⟨hbucket_card', hheaps_valid', by rw [allHeaps_eq]; exact hpart',
        by rw [entries_eq, allHeaps_eq]; exact hnd',
        by rw [bucketMins_eq]; exact hsuf_full⟩,
      trivial, by rw [size_eq]; exact hsz', by rw [entries_eq, allHeaps_eq]; exact hent', ?_, ?_⟩
    · rw [potential_eq, potential_eq, numHeaps_eq, fibPotential_eq]
      dsimp only [buckets', bj', e', e] at hnum' hfib' ⊢
      omega
    · rw [potential_eq, potential_eq, numHeaps_eq, fibPotential_eq]
      dsimp only [buckets', bj', e', e] at hnum' hfib' ⊢
      omega

/-! ## `Pop` operation and amortized `O(1 + log (b_i - a_i))` proof (`main.tex:384-391`) -/

private def minSlotInBucket [LinearOrder K] : List (BucketEntry α K) → Option ℕ × ℕ
  | [] => (none, 0)
  | [_] => (some 0, 0)
  | e₀ :: e₁ :: _ =>
    if e₀.minKey ≤ e₁.minKey then (some 0, 1) else (some 1, 1)

private theorem minSlotInBucket_spec [LinearOrder K] {b : List (BucketEntry α K)}
    (hlen1 : 1 ≤ b.length) (hlen2 : b.length ≤ 2) :
    let res := minSlotInBucket b
    res.2 ≤ 1 ∧
    ∃ (s : ℕ) (hs : s < b.length), res.1 = some s ∧ b[s].minKey = bucketMin b := by
  cases b with
  | nil => simp at hlen1
  | cons e₀ rest =>
    cases rest with
    | nil =>
      exact ⟨Nat.zero_le 1, 0, by simp, rfl, by simp [bucketMin_cons, bucketMin_nil]⟩
    | cons e₁ rest' =>
      cases rest' with
      | nil =>
        simp only [minSlotInBucket]
        by_cases hle : e₀.minKey ≤ e₁.minKey
        · simp only [hle, ↓reduceIte]
          exact ⟨le_rfl, 0, by simp, rfl, by
            simp only [List.getElem_cons_zero, bucketMin_cons, bucketMin_nil, min_top_right,
              min_eq_left hle]⟩
        · simp only [hle, ↓reduceIte]
          have hle' : e₁.minKey ≤ e₀.minKey := le_of_not_ge hle
          exact ⟨le_rfl, 1, by simp, rfl, by
            simp only [List.getElem_cons_succ, List.getElem_cons_zero, bucketMin_cons,
              bucketMin_nil, min_top_right, min_eq_right hle']⟩
      | cons _ _ => simp at hlen2

/-- `Pop()` (`main.tex:384-391`): uses `leftmostOne` on `S_M` to find the minimum bucket `j`,
peeks the `≤ 2` heaps in `B[j]`, pops from the minimum Fibonacci heap `F`, and refreshes `S_M[j..0]`
top-down via `refreshSuffixDownFrom`.
Returns `(poppedTriple?, updatedHeap, timeCost, compCost)` where `poppedTriple` is
`((x_i, a_i), k_i)`. -/
def pop [LinearOrder K] (H : BucketHeap α K) :
    Option ((α × ℕ) × K) × BucketHeap α K × ℕ × ℕ :=
  match leftmostOne H.suffixBits with
  | none => (none, H, 1, 0)
  | some j =>
    match H.buckets[j]? with
    | none => (none, H, 1, 0)
    | some bj =>
      let (s?, cPick) := minSlotInBucket bj
      match s? with
      | none => (none, H, 1, 0)
      | some s =>
        match bj[s]? with
        | none => (none, H, 1, 0)
        | some e =>
          let (p?, h', tPop, cPop) := e.heap.pop
          match p? with
          | none => (none, H, 1, 0)
          | some p =>
            let e' : BucketEntry α K := ⟨h', e.lo, e.hi⟩
            let buckets' := H.buckets.set j (bj.set s e')
            let M' := buckets'.map bucketMin
            let r := refreshSuffixDownFrom M' H.suffixBits j
            (some p, ⟨buckets', H.time, r.1⟩,
              4 + tPop + r.2,
              cPick + 1 + cPop + r.2)

/-- Full correctness and amortized `O(1 + Nat.log 2 (b_i - a_i))` time & comparison bounds for
`BucketHeap.pop` (where `b_i = H.time`, `main.tex:384-391`). -/
theorem pop_spec [LinearOrder K] {H : BucketHeap α K} (hinv : H.BucketInv) (hne : 0 < H.size) :
    let res := pop H
    ∃ (x : α) (a : ℕ) (k : K),
      res.1 = some ((x, a), k) ∧
      ((x, a), k) ∈ H.entries ∧
      (∀ q ∈ H.entries, k ≤ q.2) ∧
      a < H.time ∧
      res.2.1.BucketInv ∧
      res.2.1.time = H.time ∧
      res.2.1.size + 1 = H.size ∧
      H.entries.Perm (((x, a), k) :: res.2.1.entries) ∧
      res.2.2.1 + res.2.1.potential ≤ H.potential + 10 * Nat.log 2 (H.time - a) + 12 ∧
      res.2.2.2 + res.2.1.potential ≤ H.potential + 8 * Nat.log 2 (H.time - a) + 9 := by
  have hb_pos : 0 < H.buckets.length := by
    by_contra h0
    have hnil := List.eq_nil_of_length_eq_zero (by omega : H.buckets.length = 0)
    simp [size_eq, hnil] at hne
  have hM_pos : 0 < H.bucketMins.length := by simpa [bucketMins_eq] using hb_pos
  obtain ⟨j, hjM, hlm, hj_min⟩ := leftmostOne_global_min hinv.suffix_inv hM_pos
  have hj : j < H.buckets.length := by simpa [bucketMins_eq] using hjM
  have hcard_j := hinv.bucket_card j hj
  simp only [reduceCtorEq, ↓reduceIte] at hcard_j
  obtain ⟨hcPick, s, hs, hs_eq, hs_min⟩ := minSlotInBucket_spec hcard_j.1 hcard_j.2
  rcases hmslot : minSlotInBucket H.buckets[j] with ⟨s?, cPick⟩
  simp only [hmslot] at hcPick hs_eq
  subst hs_eq
  set e := H.buckets[j][s]
  have hve : e.ValidAt j := hinv.heaps_valid j hj e (List.getElem_mem hs)
  have he_pos : 0 < e.heap.size := by
    by_contra h0
    have hez : e.heap.size = 0 := by omega
    have hmr : e.heap.minRoot = none := hve.heap_valid.minRoot_eq_none_iff.mpr hez
    have he_top : e.minKey = ⊤ := BucketEntry.minKey_eq_none_iff.mpr hmr
    have hall_zero : H.size = 0 := by
      have hsum0 : ∀ l : List ℕ, (∀ m ∈ l, m = 0) → l.sum = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons v vs ih =>
          simp [hl v List.mem_cons_self, ih fun m hm ↦ hl m (List.mem_cons_of_mem v hm)]
      rw [size_eq]
      refine hsum0 _ fun n hn ↦ ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hn
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      refine hsum0 _ fun m hm ↦ ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      have hvu := hinv.heaps_valid i hi u hu
      have htop_le : (⊤ : WithTop K) ≤ u.minKey := by
        calc (⊤ : WithTop K) = e.minKey := he_top.symm
          _ = H.bucketMins[j]'(by simp [bucketMins_eq]; omega) := by
            simp [bucketMins_eq, hs_min]
          _ ≤ H.bucketMins[i]'(by simp [bucketMins_eq]; omega) :=
            hj_min i (by simp [bucketMins_eq]; omega)
          _ ≤ u.minKey := by
            simpa [bucketMins_eq] using bucketMin_le_minKey hu
      have hu_top : u.minKey = ⊤ := top_le_iff.mp htop_le
      exact hvu.heap_valid.minRoot_eq_none_iff.mp (BucketEntry.minKey_eq_none_iff.mp hu_top)
    omega
  obtain ⟨⟨⟨x, a⟩, k⟩, hp_eq, hp_mem, hp_le, hpop_v, hpop_ent, hpop_sz, hpop_t, hpop_c⟩ :=
    FibHeap.pop_spec hve.heap_valid he_pos
  rcases hpop : e.heap.pop with ⟨p?, h', tPop, cPop⟩
  simp only [hpop] at hp_eq hpop_v hpop_ent hpop_sz hpop_t hpop_c
  subst hp_eq
  have ha : e.lo ≤ a ∧ a < e.hi := hve.timestamps_in ((x, a), k) hp_mem
  have hj_le_log : j ≤ Nat.log 2 (H.time - a) :=
    (hinv.bucketIdx_bounds hj (List.getElem_mem hs) ha).2
  have ha_lt_time : a < H.time := by
    have hbds := hinv.timestampDiff_bounds hj (List.getElem_mem hs) ha
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    omega
  have hlog_e_le : Nat.log 2 e.heap.size ≤ j :=
    (Nat.log_mono_right hve.size_le_pow).trans (by rw [Nat.log_pow (by omega)])
  let e' : BucketEntry α K := ⟨h', e.lo, e.hi⟩
  have hve' : e'.ValidAt j := by
    refine ⟨hpop_v, hve.interval_len, ?_, ?_⟩
    · intro q hq
      exact hve.timestamps_in q (hpop_ent.symm.subset (List.mem_cons_of_mem _ hq))
    · have hpf : (e.heap.entries.map fun p ↦ p.1.2).Perm
          (a :: (e'.heap.entries.map fun p ↦ p.1.2)) := by
        simpa using hpop_ent.map (fun p ↦ p.1.2)
      exact (List.nodup_cons.mp (hpf.nodup_iff.mp hve.timestamps_nodup)).2
  let bj' := H.buckets[j].set s e'
  let buckets' := H.buckets.set j bj'
  let M' := buckets'.map bucketMin
  obtain ⟨hbucket_card', hheaps_valid', hpart', hnum', L, R, hH_all, hH'_all⟩ :=
    replace_entry_structure hinv hj hs hve' rfl rfl
  have hent' : H.entries.Perm
      (((x, a), k) :: ((buckets'.reverse.flatten).map fun u ↦ u.heap.entries).flatten) := by
    rw [entries_eq, hH_all, hH'_all]
    simp only [List.map_append, List.flatten_append, List.map_cons, List.flatten_cons]
    refine (List.Perm.append_left _ (List.Perm.append_right _ hpop_ent)).trans ?_
    rw [List.cons_append]
    exact List.perm_middle
  have hnd' : ((((buckets'.reverse.flatten).map fun u ↦ u.heap.entries).flatten).map
      fun p ↦ p.1.1).Nodup := by
    have h1 : (H.entries.map fun p ↦ p.1.1).Perm
        (x :: (((buckets'.reverse.flatten).map fun u ↦ u.heap.entries).flatten).map
          fun p ↦ p.1.1) := by
      simpa using hent'.map (fun p ↦ p.1.1)
    exact (List.nodup_cons.mp (h1.nodup_iff.mp hinv.elem_nodup)).2
  have hk_global_min : ∀ q ∈ H.entries, k ≤ q.2 := by
    intro q hq
    have hp := (entries_perm_flatten_buckets H).subset hq
    obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    rw [bucketEntries_eq] at hql
    obtain ⟨l₂, hl₂, hql₂⟩ := List.mem_flatten.mp hql
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl₂
    have hvu := hinv.heaps_valid i hi u hu
    have hk_eq_e : (k : WithTop K) = e.minKey := by
      apply le_antisymm
      · cases hm : e.heap.minRoot with
        | none =>
          have h0 := hve.heap_valid.minRoot_eq_none_iff.mp hm; omega
        | some p =>
          rw [BucketEntry.minKey_eq_some hm]
          exact WithTop.coe_le_coe.mpr (hp_le p (hve.heap_valid.minRoot_mem_entries hm))
      · exact BucketEntry.minKey_le_of_mem hve.heap_valid hp_mem
    have hle_wt : (k : WithTop K) ≤ (q.2 : WithTop K) := by
      calc (k : WithTop K) = e.minKey := hk_eq_e
        _ = H.bucketMins[j]'(by simp [bucketMins_eq]; omega) := by simp [bucketMins_eq, hs_min]
        _ ≤ H.bucketMins[i]'(by simp [bucketMins_eq]; omega) :=
          hj_min i (by simp [bucketMins_eq]; omega)
        _ ≤ u.minKey := by simpa [bucketMins_eq] using bucketMin_le_minKey hu
        _ ≤ (q.2 : WithTop K) := BucketEntry.minKey_le_of_mem hvu.heap_valid hql₂
    exact WithTop.coe_le_coe.mp hle_wt
  have hS_len : H.suffixBits.length = M'.length := by
    rw [hinv.suffix_inv.length_eq]; simp [M', buckets', bucketMins_eq]
  have hdrop1 : SuffixMinInv (M'.drop (j + 1)) (H.suffixBits.drop (j + 1)) := by
    have hMeq : M'.drop (j + 1) = H.bucketMins.drop (j + 1) := by
      apply List.ext_getElem (by simp [M', buckets', bucketMins_eq])
      intro i hi1 hi2
      simp only [List.length_drop] at hi1 hi2
      simp only [List.getElem_drop, M', buckets', bucketMins_eq, List.getElem_map]
      rw [List.getElem_set_ne (by omega)]
    rw [hMeq]
    exact hinv.suffix_inv.drop (j + 1)
  obtain ⟨hr_len, hr_comp, hr_tb, hr_inv⟩ :=
    refreshSuffixDownFrom_spec hS_len (by simp [M', buckets']; omega) hdrop1
  rcases href : refreshSuffixDownFrom M' H.suffixBits j with ⟨S', cRef⟩
  simp only [href] at hr_len hr_comp hr_tb hr_inv
  have hsz' : (buckets'.map fun b ↦ (b.map fun u ↦ u.heap.size).sum).sum + 1 = H.size := by
    rw [size_eq]
    let f : List (BucketEntry α K) → ℕ := fun b ↦ (b.map fun u ↦ u.heap.size).sum
    have h1 := map_sum_set_eq f H.buckets j bj' hj
    have h2 := map_sum_set_eq (fun u : BucketEntry α K ↦ u.heap.size) H.buckets[j] s e' hs
    simp only [f, buckets', bj', e', e] at h1 h2 hpop_sz ⊢
    omega
  have hfib_t : tPop +
      (buckets'.map fun b ↦ (b.map fun u ↦ u.heap.potential).sum).sum ≤
      H.fibPotential + 6 * Nat.log 2 e.heap.size + 4 := by
    rw [fibPotential_eq]
    let f : List (BucketEntry α K) → ℕ := fun b ↦ (b.map fun u ↦ u.heap.potential).sum
    have h1 := map_sum_set_eq f H.buckets j bj' hj
    have h2 := map_sum_set_eq (fun u : BucketEntry α K ↦ u.heap.potential) H.buckets[j] s e' hs
    simp only [f, buckets', bj', e', e] at h1 h2 hpop_t ⊢
    omega
  have hfib_c : cPop +
      (buckets'.map fun b ↦ (b.map fun u ↦ u.heap.potential).sum).sum ≤
      H.fibPotential + 4 * Nat.log 2 e.heap.size + 3 := by
    rw [fibPotential_eq]
    let f : List (BucketEntry α K) → ℕ := fun b ↦ (b.map fun u ↦ u.heap.potential).sum
    have h1 := map_sum_set_eq f H.buckets j bj' hj
    have h2 := map_sum_set_eq (fun u : BucketEntry α K ↦ u.heap.potential) H.buckets[j] s e' hs
    simp only [f, buckets', bj', e', e] at h1 h2 hpop_c ⊢
    omega
  unfold pop
  dsimp only
  rw [hlm]
  dsimp only
  rw [List.getElem?_eq_getElem hj]
  dsimp only
  rw [hmslot]
  dsimp only
  rw [List.getElem?_eq_getElem hs]
  dsimp only
  rw [show e.heap.pop = (some ((x, a), k), h', tPop, cPop) from hpop]
  dsimp only
  rw [show refreshSuffixDownFrom M' H.suffixBits j = (S', cRef) from href]
  dsimp only
  refine ⟨x, a, k, rfl, hent'.symm.subset List.mem_cons_self, hk_global_min, ha_lt_time,
    ⟨hbucket_card', hheaps_valid', by rw [allHeaps_eq]; exact hpart',
      by rw [entries_eq, allHeaps_eq]; exact hnd', by rw [bucketMins_eq]; exact hr_inv⟩,
    rfl, by rw [size_eq]; exact hsz', by
      conv_rhs => rw [entries_eq, allHeaps_eq]
      exact hent', ?_, ?_⟩
  · rw [potential_eq, potential_eq, numHeaps_eq, fibPotential_eq]
    dsimp only [buckets', bj', e', e] at hnum' hfib_t hlog_e_le ⊢
    omega
  · rw [potential_eq, potential_eq, numHeaps_eq, fibPotential_eq]
    dsimp only [buckets', bj', e', e] at hnum' hfib_c hlog_e_le ⊢
    omega

/-! ## Theorem (`main.tex:350-352`): Timestamp Optimality Summary -/

/-- Theorem (`main.tex:350-352`): `BucketHeap` is a timestamp-optimal heap supporting `Push` and
`DecreaseKey` in amortized `O(1)` time and comparisons, and `Pop` (outputting `x_i` pushed at `a_i`
and popped at `b_i = H.time`) in amortized `O(1 + Nat.log 2 (b_i - a_i))` time and comparisons. -/
theorem timestamp_optimal_summary [DecidableEq α] [LinearOrder K] :
    (∀ (H : BucketHeap α K) (_hinv : H.BucketInv) (x : α) (k : K),
      x ∉ H.entries.map (fun p ↦ p.1.1) →
      (H.push x k).2.1 + (H.push x k).1.potential ≤ H.potential + 28 ∧
      (H.push x k).2.2 + (H.push x k).1.potential ≤ H.potential + 28) ∧
    (∀ (H : BucketHeap α K) (_hinv : H.BucketInv) (x : α) (a : ℕ) (oldKey newKey : K),
      ((x, a), oldKey) ∈ H.entries → newKey ≤ oldKey →
      (H.decreaseKey x a newKey).2.1 + (H.decreaseKey x a newKey).1.potential ≤ H.potential + 20 ∧
      (H.decreaseKey x a newKey).2.2 + (H.decreaseKey x a newKey).1.potential ≤ H.potential + 14) ∧
    (∀ (H : BucketHeap α K) (_hinv : H.BucketInv), 0 < H.size →
      ∃ x a k, (H.pop).1 = some ((x, a), k) ∧ a < H.time ∧
        (H.pop).2.2.1 + (H.pop).2.1.potential ≤ H.potential + 10 * Nat.log 2 (H.time - a) + 12 ∧
        (H.pop).2.2.2 + (H.pop).2.1.potential ≤ H.potential + 8 * Nat.log 2 (H.time - a) + 9) := by
  refine ⟨fun H hinv x k hf ↦ ?_, fun H hinv x a ok nk hx hle ↦ ?_, fun H hinv hne ↦ ?_⟩
  · have h := push_spec (k := k) hinv hf; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · have h := decreaseKey_spec hinv hx hle; exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · obtain ⟨x, a, k, h1, _, _, hlt, _, _, _, _, ht, hc⟩ := pop_spec hinv hne
    exact ⟨x, a, k, h1, hlt, ht, hc⟩

end BucketHeap

end Papers.arxiv_2504_17327
