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

public import Papers.arxiv_2504_17327.IntervalBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log

/-!
# Heap Peek, Exponential Search, and Unweighted Bottleneck Chains (Section 6)

Auxiliary zero- or low-comparison primitives for repaired Bottleneck-Compressed Dijkstra:

* `BucketHeap.peekMin`: `O(1)`-time, `≤ 1`-comparison global-minimum lookup (`0` when empty).
* `expSearch`: exponential + binary search finding the maximal `j < p` with `f j < thresh` in
  `≤ 2 * Nat.log 2 (j + 1) + 3` comparisons.
* `bottleneckChainFrom`, `chainDist`, `chainDistExt`, and `findChainStop`: unweighted BFS
  extraction of maximal bottleneck chains and their stop indices (`0` edge-weight comparisons).
-/

public section

namespace Papers.arxiv_2504_17327

universe u
section PeekMin

variable {α : Type u} {K : Type*}

/-- Non-mutating global-minimum lookup on `BucketHeap` using `leftmostOne` on `suffixBits`:
returns `(minPair?, compCost)` with `0` comparisons if empty and `≤ 1` comparison if nonempty. -/
def BucketHeap.peekMin [LinearOrder K] (H : BucketHeap α K) : Option ((α × ℕ) × K) × ℕ :=
  match leftmostOne H.suffixBits with
  | none => (none, 0)
  | some j =>
    match H.buckets[j]? with
    | none => (none, 0)
    | some [] => (none, 0)
    | some [e₀] => (e₀.heap.minRoot, 0)
    | some (e₀ :: e₁ :: _) =>
      match e₀.heap.minRoot, e₁.heap.minRoot with
      | none, none => (none, 0)
      | some p₀, none => (some p₀, 0)
      | none, some p₁ => (some p₁, 0)
      | some p₀, some p₁ =>
        if p₀.2 ≤ p₁.2 then (some p₀, 1) else (some p₁, 1)

/-- Correctness and `≤ 1` comparison bound of `BucketHeap.peekMin`. -/
theorem BucketHeap.peekMin_spec [LinearOrder K] {H : BucketHeap α K}
    (hinv : H.BucketInv) :
    (H.size = 0 → (H.peekMin).1 = none ∧ (H.peekMin).2 = 0) ∧
    (0 < H.size →
      ∃ x a k, (H.peekMin).1 = some ((x, a), k) ∧ (H.peekMin).2 ≤ 1 ∧
        ((x, a), k) ∈ H.entries ∧ ∀ q ∈ H.entries, k ≤ q.2) := by
  have hS_len : H.suffixBits.length = H.buckets.length := by
    rw [hinv.suffix_inv.length_eq, BucketHeap.bucketMins_eq, List.length_map]
  constructor
  · intro hsz0
    unfold BucketHeap.peekMin
    cases hlm : leftmostOne H.suffixBits with
    | none => exact ⟨rfl, rfl⟩
    | some j =>
      obtain ⟨hjS, _, _⟩ := leftmostOne_eq_some hlm
      have hj : j < H.buckets.length := by omega
      dsimp only
      rw [List.getElem?_eq_getElem hj]
      have hall_none : ∀ e ∈ H.buckets[j], e.heap.minRoot = none := by
        intro e he
        have hve := hinv.heaps_valid j hj e he
        have hge1 : e.heap.size ≤ (H.buckets[j].map fun u ↦ u.heap.size).sum :=
          FibTree.nat_mem_le_sum (List.mem_map.mpr ⟨e, he, rfl⟩)
        have hge2 : (H.buckets[j].map fun u ↦ u.heap.size).sum ≤ H.size := by
          rw [BucketHeap.size_eq]
          exact FibTree.nat_mem_le_sum (List.mem_map.mpr ⟨H.buckets[j], List.getElem_mem hj, rfl⟩)
        exact hve.heap_valid.minRoot_eq_none_iff.mpr (by omega)
      cases hbj : H.buckets[j] with
      | nil => exact ⟨rfl, rfl⟩
      | cons e₀ rest =>
        have h0 : e₀.heap.minRoot = none := hall_none e₀ (by rw [hbj]; simp)
        cases rest with
        | nil => exact ⟨h0, rfl⟩
        | cons e₁ rest' =>
          have h1 : e₁.heap.minRoot = none := hall_none e₁ (by rw [hbj]; simp)
          simp [h0, h1]
  · intro hpos
    have hex_ne_top : ∃ i, ∃ hi : i < H.bucketMins.length, H.bucketMins[i]'hi < ⊤ := by
      have hex_ent : H.entries ≠ [] := by
        intro hemp
        have hsum : H.size = 0 := by
          rw [BucketHeap.size_eq]
          apply List.sum_eq_zero
          intro x hx
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          apply List.sum_eq_zero
          intro y hy
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
          have hvu := hinv.heaps_valid i hi u hu
          rw [← hvu.heap_valid.length_entries]
          by_contra hlen
          obtain ⟨q, hq⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < u.heap.entries.length)
          have hq_b : q ∈ BucketHeap.bucketEntries H.buckets[i] := by
            rw [BucketHeap.bucketEntries_eq]
            exact List.mem_flatten.mpr ⟨u.heap.entries, List.mem_map.mpr ⟨u, hu, rfl⟩, hq⟩
          have hq_all : q ∈ H.entries :=
            (BucketHeap.entries_perm_flatten_buckets H).symm.subset
              (List.mem_flatten.mpr ⟨BucketHeap.bucketEntries H.buckets[i],
                List.mem_map.mpr ⟨H.buckets[i], hb, rfl⟩, hq_b⟩)
          rw [hemp] at hq_all; cases hq_all
        omega
      obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil H.entries hex_ent
      have h1 := (BucketHeap.entries_perm_flatten_buckets H).subset hq
      obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp h1
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      rw [BucketHeap.bucketEntries_eq] at hql
      obtain ⟨l₂, hl₂, hql₂⟩ := List.mem_flatten.mp hql
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl₂
      have hvu := hinv.heaps_valid i hi u hu
      have hle_wt : u.minKey ≤ (q.2 : WithTop K) := BucketEntry.minKey_le_of_mem hvu.heap_valid hql₂
      have hbm_le : H.bucketMins[i]'(by rw [BucketHeap.bucketMins_eq, List.length_map]; exact hi) ≤
          u.minKey := by simpa [BucketHeap.bucketMins_eq] using bucketMin_le_minKey hu
      exact ⟨i, by rw [BucketHeap.bucketMins_eq, List.length_map]; exact hi,
        lt_of_le_of_lt (hbm_le.trans hle_wt) (WithTop.coe_lt_top _)⟩
    obtain ⟨i₀, hi₀, hi₀_lt⟩ := hex_ne_top
    obtain ⟨j, hj, hlm, hj_min⟩ := leftmostOne_global_min hinv.suffix_inv (by omega)
    have hj_lt_top : H.bucketMins[j]'hj < ⊤ := lt_of_le_of_lt (hj_min i₀ hi₀) hi₀_lt
    have hj_b : j < H.buckets.length := by
      have := hj; rw [BucketHeap.bucketMins_eq, List.length_map] at this; exact this
    have hcard_b : H.buckets[j].length ≤ 2 := by simpa using (hinv.bucket_card j hj_b).2
    have finish_e : ∀ (e : BucketEntry α K), e ∈ H.buckets[j] →
        e.minKey = bucketMin H.buckets[j] →
        ∃ x a k, e.heap.minRoot = some ((x, a), k) ∧ ((x, a), k) ∈ H.entries ∧
          ∀ q ∈ H.entries, k ≤ q.2 := by
      intro e he he_min
      have hve := hinv.heaps_valid j hj_b e he
      have he_lt : e.minKey < ⊤ := by
        rw [he_min]
        simpa [BucketHeap.bucketMins_eq] using hj_lt_top
      cases hm : e.heap.minRoot with
      | none =>
        have : e.minKey = ⊤ := BucketEntry.minKey_eq_none_iff.mpr hm
        exact (ne_of_lt he_lt this).elim
      | some p =>
        rcases p with ⟨⟨x, a⟩, k⟩
        have hp_mem_e : ((x, a), k) ∈ e.heap.entries := hve.heap_valid.minRoot_mem_entries hm
        have hp_mem_H : ((x, a), k) ∈ H.entries := by
          have hqb : ((x, a), k) ∈ BucketHeap.bucketEntries H.buckets[j] := by
            rw [BucketHeap.bucketEntries_eq]
            exact List.mem_flatten.mpr ⟨e.heap.entries, List.mem_map.mpr ⟨e, he, rfl⟩, hp_mem_e⟩
          exact (BucketHeap.entries_perm_flatten_buckets H).symm.subset
            (List.mem_flatten.mpr ⟨BucketHeap.bucketEntries H.buckets[j],
              List.mem_map.mpr ⟨H.buckets[j], List.getElem_mem hj_b, rfl⟩, hqb⟩)
        refine ⟨x, a, k, rfl, hp_mem_H, fun q hq ↦ ?_⟩
        have h1 := (BucketHeap.entries_perm_flatten_buckets H).subset hq
        obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp h1
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
        rw [BucketHeap.bucketEntries_eq] at hql
        obtain ⟨l₂, hl₂, hql₂⟩ := List.mem_flatten.mp hql
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl₂
        have hvu := hinv.heaps_valid i hi u hu
        have hk_eq : (k : WithTop K) = e.minKey := (BucketEntry.minKey_eq_some hm).symm
        have hle_wt : (k : WithTop K) ≤ (q.2 : WithTop K) :=
          calc (k : WithTop K) = e.minKey := hk_eq
            _ = H.bucketMins[j]'hj := by simp [BucketHeap.bucketMins_eq, he_min]
            _ ≤ H.bucketMins[i]'(by rw [BucketHeap.bucketMins_eq, List.length_map]; exact hi) :=
              hj_min i (by rw [BucketHeap.bucketMins_eq, List.length_map]; exact hi)
            _ ≤ u.minKey := by simpa [BucketHeap.bucketMins_eq] using bucketMin_le_minKey hu
            _ ≤ (q.2 : WithTop K) := BucketEntry.minKey_le_of_mem hvu.heap_valid hql₂
        exact WithTop.coe_le_coe.mp hle_wt
    have hpeek_eq : H.peekMin =
        match H.buckets[j] with
        | [] => (none, 0)
        | [e₀] => (e₀.heap.minRoot, 0)
        | e₀ :: e₁ :: _ =>
          match e₀.heap.minRoot, e₁.heap.minRoot with
          | none, none => (none, 0)
          | some p₀, none => (some p₀, 0)
          | none, some p₁ => (some p₁, 0)
          | some p₀, some p₁ =>
            if p₀.2 ≤ p₁.2 then (some p₀, 1) else (some p₁, 1) := by
      unfold BucketHeap.peekMin
      rw [hlm]
      dsimp only
      rw [List.getElem?_eq_getElem hj_b]
      cases H.buckets[j] with
      | nil => rfl
      | cons e₀ rest => cases rest <;> rfl
    rw [hpeek_eq]
    cases hbj : H.buckets[j] with
    | nil =>
      have : H.bucketMins[j]'hj = ⊤ := by simp [BucketHeap.bucketMins_eq, hbj, bucketMin_nil]
      exact (ne_of_lt hj_lt_top this).elim
    | cons e₀ rest =>
      cases rest with
      | nil =>
        have he₀_min : e₀.minKey = bucketMin H.buckets[j] := by
          rw [hbj, bucketMin_cons, bucketMin_nil, min_top_right]
        obtain ⟨x, a, k, hmr, hmem, hmin⟩ := finish_e e₀ (by rw [hbj]; simp) he₀_min
        exact ⟨x, a, k, hmr, Nat.zero_le 1, hmem, hmin⟩
      | cons e₁ rest' =>
        cases rest' with
        | nil =>
          dsimp only
          cases hm₀ : e₀.heap.minRoot with
          | none =>
            have hk₀ : e₀.minKey = ⊤ := BucketEntry.minKey_eq_none_iff.mpr hm₀
            cases hm₁ : e₁.heap.minRoot with
            | none =>
              have hk₁ : e₁.minKey = ⊤ := BucketEntry.minKey_eq_none_iff.mpr hm₁
              have : H.bucketMins[j]'hj = ⊤ := by
                simp [BucketHeap.bucketMins_eq, hbj, bucketMin_cons, bucketMin_nil, hk₀, hk₁]
              exact (ne_of_lt hj_lt_top this).elim
            | some p₁ =>
              have he₁_min : e₁.minKey = bucketMin H.buckets[j] := by
                rw [hbj, bucketMin_cons, bucketMin_cons, bucketMin_nil, min_top_right, hk₀,
                  min_top_left]
              obtain ⟨x, a, k, hmr, hmem, hmin⟩ := finish_e e₁ (by rw [hbj]; simp) he₁_min
              rw [hm₁] at hmr
              exact ⟨x, a, k, hmr, Nat.zero_le 1, hmem, hmin⟩
          | some p₀ =>
            cases hm₁ : e₁.heap.minRoot with
            | none =>
              have hk₁ : e₁.minKey = ⊤ := BucketEntry.minKey_eq_none_iff.mpr hm₁
              have he₀_min : e₀.minKey = bucketMin H.buckets[j] := by
                rw [hbj, bucketMin_cons, bucketMin_cons, bucketMin_nil, min_top_right, hk₁,
                  min_top_right]
              obtain ⟨x, a, k, hmr, hmem, hmin⟩ := finish_e e₀ (by rw [hbj]; simp) he₀_min
              rw [hm₀] at hmr
              exact ⟨x, a, k, hmr, Nat.zero_le 1, hmem, hmin⟩
            | some p₁ =>
              have hk₀ : e₀.minKey = (p₀.2 : WithTop K) := BucketEntry.minKey_eq_some hm₀
              have hk₁ : e₁.minKey = (p₁.2 : WithTop K) := BucketEntry.minKey_eq_some hm₁
              by_cases hcmp : p₀.2 ≤ p₁.2
              · simp only [hcmp, ↓reduceIte]
                have hle : e₀.minKey ≤ e₁.minKey := by
                  rw [hk₀, hk₁]; exact WithTop.coe_le_coe.mpr hcmp
                have he₀_min : e₀.minKey = bucketMin H.buckets[j] := by
                  rw [hbj, bucketMin_cons, bucketMin_cons, bucketMin_nil, min_top_right,
                    min_eq_left hle]
                obtain ⟨x, a, k, hmr, hmem, hmin⟩ := finish_e e₀ (by rw [hbj]; simp) he₀_min
                rw [hm₀] at hmr
                exact ⟨x, a, k, hmr, le_rfl, hmem, hmin⟩
              · simp only [hcmp, ↓reduceIte]
                have hle : e₁.minKey ≤ e₀.minKey := by
                  rw [hk₀, hk₁]; exact WithTop.coe_le_coe.mpr (le_of_not_ge hcmp)
                have he₁_min : e₁.minKey = bucketMin H.buckets[j] := by
                  rw [hbj, bucketMin_cons, bucketMin_cons, bucketMin_nil, min_top_right,
                    min_eq_right hle]
                obtain ⟨x, a, k, hmr, hmem, hmin⟩ := finish_e e₁ (by rw [hbj]; simp) he₁_min
                rw [hm₁] at hmr
                exact ⟨x, a, k, hmr, le_rfl, hmem, hmin⟩
        | cons _ _ =>
          rw [hbj] at hcard_b; simp at hcard_b

end PeekMin

/-! ## Exponential search (`≤ 2 * Nat.log 2 (j + 1) + 4` comparisons) -/

section ExpSearch

/-- Binary search on `[lo, hi]` with invariant `lo < hi`, `f lo < thresh ≤ f hi`.
Returns `(j, comps)` with `lo ≤ j < hi`, `f j < thresh ≤ f (j + 1)`. -/
noncomputable def binSearchLoop (f : ℕ → ℝ) (thresh : ℝ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if f mid < thresh then
        let (j, c) := binSearchLoop f thresh fuel mid hi
        (j, c + 1)
      else
        let (j, c) := binSearchLoop f thresh fuel lo mid
        (j, c + 1)
    else (lo, 0)

private theorem binSearchLoop_spec {f : ℕ → ℝ} {thresh : ℝ} :
    ∀ (fuel lo hi : ℕ), lo < hi → hi - lo ≤ 2 ^ fuel →
      f lo < thresh → thresh ≤ f hi →
      let (j, c) := binSearchLoop f thresh fuel lo hi
      lo ≤ j ∧ j < hi ∧ f j < thresh ∧ thresh ≤ f (j + 1) ∧ c ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hlt hlen hlo hhi
    have hhi_eq : hi = lo + 1 := by simp at hlen; omega
    subst hhi_eq
    exact ⟨le_rfl, by omega, hlo, hhi, le_rfl⟩
  | succ fuel ih =>
    intro lo hi hlt hlen hlo hhi
    unfold binSearchLoop
    by_cases hgap : lo + 1 < hi
    · simp only [hgap, ↓reduceIte]
      set mid := (lo + hi) / 2
      have hlo_mid : lo < mid := by omega
      have hmid_hi : mid < hi := by omega
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
      by_cases hcmp : f mid < thresh
      · simp only [hcmp, ↓reduceIte]
        have hlen' : hi - mid ≤ 2 ^ fuel := by omega
        have hrec := ih mid hi hmid_hi hlen' hcmp hhi
        rcases h : binSearchLoop f thresh fuel mid hi with ⟨j, c⟩
        rw [h] at hrec
        exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
      · simp only [hcmp, ↓reduceIte]
        have hlen' : mid - lo ≤ 2 ^ fuel := by omega
        have hrec := ih lo mid hlo_mid hlen' hlo (le_of_not_gt hcmp)
        rcases h : binSearchLoop f thresh fuel lo mid with ⟨j, c⟩
        rw [h] at hrec
        exact ⟨hrec.1, by omega, hrec.2.2.1, hrec.2.2.2.1, by omega⟩
    · simp only [hgap, ↓reduceIte]
      have hhi_eq : hi = lo + 1 := by omega
      subst hhi_eq
      exact ⟨le_rfl, by omega, hlo, hhi, Nat.zero_le _⟩

/-- Doubling loop for exponential search: starting at `t = 0` (`step = 2^t`), finds the smallest
`t` with `min (2^t) p ≥ hi` such that `thresh ≤ f (min (2^t) p)`. -/
noncomputable def expDoubleLoop (f : ℕ → ℝ) (p : ℕ) (thresh : ℝ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, t => (t, min (2 ^ t) p, 0)
  | fuel + 1, t =>
    let probe := min (2 ^ t) p
    if probe < p then
      if f probe < thresh then
        let (t', hi', c) := expDoubleLoop f p thresh fuel (t + 1)
        (t', hi', c + 1)
      else (t, probe, 1)
    else (t, p, 0)

private theorem expDoubleLoop_spec {f : ℕ → ℝ} {p : ℕ} {thresh : ℝ}
    (hhi_p : thresh ≤ f p) :
    ∀ (fuel t : ℕ), p ≤ 2 ^ (t + fuel) →
      (t = 0 ∨ (2 ^ (t - 1) < p ∧ f (2 ^ (t - 1)) < thresh)) →
      let (t', hi', c) := expDoubleLoop f p thresh fuel t
      t ≤ t' ∧ hi' = min (2 ^ t') p ∧ thresh ≤ f hi' ∧
      (t' = 0 ∨ (2 ^ (t' - 1) < p ∧ f (2 ^ (t' - 1)) < thresh)) ∧
      c ≤ (t' - t) + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro t hpow hprev
    have hmin : min (2 ^ t) p = p := min_eq_right (by simpa using hpow)
    unfold expDoubleLoop
    exact ⟨le_rfl, rfl, by rw [hmin]; exact hhi_p, hprev, by omega⟩
  | succ fuel ih =>
    intro t hpow hprev
    unfold expDoubleLoop
    dsimp only
    by_cases hlt : min (2 ^ t) p < p
    · simp only [hlt, ↓reduceIte]
      have h2t_lt : 2 ^ t < p := by omega
      have hmin_eq : min (2 ^ t) p = 2 ^ t := min_eq_left h2t_lt.le
      by_cases hcmp : f (min (2 ^ t) p) < thresh
      · simp only [hcmp, ↓reduceIte]
        have hpow' : p ≤ 2 ^ ((t + 1) + fuel) := by
          have : (t + 1) + fuel = t + (fuel + 1) := by omega
          rwa [this]
        have hrec := ih (t + 1) hpow' (Or.inr ⟨h2t_lt, hmin_eq ▸ hcmp⟩)
        rcases h : expDoubleLoop f p thresh fuel (t + 1) with ⟨t', hi', c⟩
        rw [h] at hrec
        dsimp only at hrec ⊢
        obtain ⟨ht', hhi', hf', hprev', hc'⟩ := hrec
        exact ⟨by omega, hhi', hf', hprev', by omega⟩
      · simp only [hcmp, ↓reduceIte]
        exact ⟨le_rfl, trivial, le_of_not_gt hcmp, hprev, by omega⟩
    · simp only [hlt, ↓reduceIte]
      have hmin_eq : min (2 ^ t) p = p := by omega
      exact ⟨le_rfl, hmin_eq.symm, hhi_p, hprev, by omega⟩

/-- Exponential search on `f : ℕ → ℝ` over `[0, p]` (`1 ≤ p`, `f 0 < thresh ≤ f p`):
returns `(j, comps)` with `j < p`, `f j < thresh ≤ f (j + 1)`, and
`comps ≤ 2 * Nat.log 2 (j + 1) + 3`. -/
noncomputable def expSearch (f : ℕ → ℝ) (p : ℕ) (thresh : ℝ) : ℕ × ℕ :=
  let (t', hi', c₁) := expDoubleLoop f p thresh (Nat.log 2 p + 1) 0
  let lo' := if t' = 0 then 0 else 2 ^ (t' - 1)
  let (j, c₂) := binSearchLoop f thresh t' lo' hi'
  (j, c₁ + c₂)

/-- Correctness and `≤ 2 * Nat.log 2 (j + 1) + 3` comparison bound of `expSearch`. -/
theorem expSearch_spec {f : ℕ → ℝ} (hf : StrictMono f) {p : ℕ} {thresh : ℝ}
    (hp : 1 ≤ p) (hlo0 : f 0 < thresh) (hhi_p : thresh ≤ f p) :
    let (j, comps) := expSearch f p thresh
    j < p ∧ f j < thresh ∧ thresh ≤ f (j + 1) ∧ comps ≤ 2 * Nat.log 2 (j + 1) + 3 := by
  have hpow : p ≤ 2 ^ (0 + (Nat.log 2 p + 1)) := by
    rw [zero_add]
    exact (Nat.lt_pow_succ_log_self (by omega) p).le
  have hdbl := expDoubleLoop_spec hhi_p (Nat.log 2 p + 1) 0 hpow (Or.inl rfl)
  rcases hd : expDoubleLoop f p thresh (Nat.log 2 p + 1) 0 with ⟨t', hi', c₁⟩
  rw [hd] at hdbl
  obtain ⟨_, hhi_eq, hf_hi, hprev, hc₁⟩ := hdbl
  set lo' := if t' = 0 then 0 else 2 ^ (t' - 1)
  have hlo_lt_hi : lo' < hi' := by
    by_cases ht0 : t' = 0
    · simp only [lo', ht0, ↓reduceIte, hhi_eq, pow_zero]; omega
    · rcases hprev with rfl | ⟨h2lt, _⟩
      · exact (ht0 rfl).elim
      · simp only [lo', ht0, ↓reduceIte, hhi_eq]
        have hpow_lt : 2 ^ (t' - 1) < 2 ^ t' :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
  have hgap : hi' - lo' ≤ 2 ^ t' := by
    rw [hhi_eq]; exact (Nat.sub_le _ _).trans (min_le_left _ _)
  have hf_lo : f lo' < thresh := by
    rcases hprev with rfl | ⟨_, hflt⟩
    · simp only [lo', ↓reduceIte]; exact hlo0
    · by_cases ht0 : t' = 0
      · simp only [lo', ht0, ↓reduceIte]; exact hlo0
      · simp only [lo', ht0, ↓reduceIte]; exact hflt
  have hbin := binSearchLoop_spec t' lo' hi' hlo_lt_hi hgap hf_lo hf_hi
  rcases hb : binSearchLoop f thresh t' lo' hi' with ⟨j, c₂⟩
  rw [hb] at hbin
  obtain ⟨hlo_j, hj_hi, hfj, hf_j1, hc₂⟩ := hbin
  unfold expSearch
  rw [hd]
  dsimp only
  change let (j', c') := (let (j, c₂) := binSearchLoop f thresh t' lo' hi'; (j, c₁ + c₂));
    j' < p ∧ f j' < thresh ∧ thresh ≤ f (j' + 1) ∧ c' ≤ 2 * Nat.log 2 (j' + 1) + 3
  rw [hb]
  dsimp only
  have hj_lt_p : j < p := lt_of_lt_of_le hj_hi (hhi_eq ▸ min_le_right _ _)
  have ht_le : t' ≤ Nat.log 2 (j + 1) + 1 := by
    by_cases ht0 : t' = 0
    · omega
    · have hlo_eq : lo' = 2 ^ (t' - 1) := by simp [lo', ht0]
      have hpow_le : 2 ^ (t' - 1) ≤ j + 1 := by omega
      have hlog : t' - 1 ≤ Nat.log 2 (j + 1) :=
        (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hpow_le
      omega
  have _ := hf
  exact ⟨hj_lt_p, hfj, hf_j1, by omega⟩

end ExpSearch

/-! ## Unweighted BFS bottleneck chains (`0` edge-weight comparisons) -/

section BottleneckChains

variable {V : Type u} [Fintype V]

/-- Unique vertex at BFS level `k` when `(bfsLevel G s k).card = 1`. -/
noncomputable def bottleneckAt? (G : Digraph V) (s : V) (k : ℕ) : Option V := by
  classical
  exact if h : (bfsLevel G s k).card = 1 then some (Finset.card_eq_one.mp h).choose else none

theorem bottleneckAt?_eq_some {G : Digraph V} {s u : V} {k : ℕ}
    (h : bottleneckAt? G s k = some u) :
    IsBottleneckVertex G s u ∧ hopDist G s u = k := by
  classical
  unfold bottleneckAt? at h
  split_ifs at h with hc
  injection h with hu
  set x := (Finset.card_eq_one.mp hc).choose
  have hspec : bfsLevel G s k = {x} := (Finset.card_eq_one.mp hc).choose_spec
  have hmem : u ∈ bfsLevel G s k := by rw [← hu, hspec]; simp
  have hhop : hopDist G s u = k := (mem_bfsLevel_iff G s k u).mp hmem
  exact ⟨(isBottleneckVertex_iff G s u).mpr (hhop ▸ hc), hhop⟩

theorem bottleneckAt?_of_bottleneck {G : Digraph V} {s u : V}
    (hb : IsBottleneckVertex G s u) : bottleneckAt? G s (hopDist G s u) = some u := by
  classical
  have hc : (bfsLevel G s (hopDist G s u)).card = 1 := (isBottleneckVertex_iff G s u).mp hb
  unfold bottleneckAt?
  simp only [hc, ↓reduceDIte, Option.some.injEq]
  have hspec := (Finset.card_eq_one.mp hc).choose_spec
  have hmem : u ∈ bfsLevel G s (hopDist G s u) := (mem_bfsLevel_iff G s _ u).mpr rfl
  rw [hspec, Finset.mem_singleton] at hmem
  exact hmem.symm

/-- Maximal consecutive bottleneck chain `[u_0, u_1, ..., u_k]` starting from bottleneck vertex
`u_0` at BFS level `h`, computed purely from unweighted BFS levels (`0` edge-weight comparisons). -/
noncomputable def bottleneckChainLoop (G : Digraph V) (s : V) : ℕ → ℕ → List V
  | 0, _ => []
  | fuel + 1, k =>
    match bottleneckAt? G s k with
    | none => []
    | some u => u :: bottleneckChainLoop G s fuel (k + 1)

/-- Maximal bottleneck chain starting at vertex `u` (`[u, u_1, ..., u_k]`). -/
noncomputable def bottleneckChainFrom (G : Digraph V) (s u : V) : List V :=
  bottleneckChainLoop G s (bfsDepth G s - hopDist G s u) (hopDist G s u)

private theorem bottleneckChainLoop_spec (G : Digraph V) (s : V) :
    ∀ (fuel k : ℕ),
      let ch := bottleneckChainLoop G s fuel k
      ch.length ≤ fuel ∧
      (∀ (i : ℕ) (hi : i < ch.length),
        IsBottleneckVertex G s ch[i] ∧ hopDist G s ch[i] = k + i) ∧
      (ch.length < fuel → bottleneckAt? G s (k + ch.length) = none) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k
    refine ⟨le_rfl, fun i hi ↦ by simp [bottleneckChainLoop] at hi, fun h ↦ by omega⟩
  | succ fuel ih =>
    intro k
    unfold bottleneckChainLoop
    cases hb : bottleneckAt? G s k with
    | none =>
      exact ⟨Nat.zero_le _, fun i hi ↦ by simp at hi, fun _ ↦ by simpa using hb⟩
    | some u =>
      obtain ⟨hub, huhop⟩ := bottleneckAt?_eq_some hb
      obtain ⟨hlen, hitem, hend⟩ := ih (k + 1)
      refine ⟨by simp; omega, fun i hi ↦ ?_, fun hlt ↦ ?_⟩
      · cases i with
        | zero => simpa using ⟨hub, huhop⟩
        | succ r =>
          have hr : r < (bottleneckChainLoop G s fuel (k + 1)).length := by simpa using hi
          obtain ⟨hb', hh'⟩ := hitem r hr
          exact ⟨hb', by simp; omega⟩
      · have hlt' : (bottleneckChainLoop G s fuel (k + 1)).length < fuel := by simpa using hlt
        have he := hend hlt'
        have heq : k + (u :: bottleneckChainLoop G s fuel (k + 1)).length =
            k + 1 + (bottleneckChainLoop G s fuel (k + 1)).length := by simp; omega
        rwa [heq]

/-- Full structural specification of `bottleneckChainFrom G s u` for a bottleneck vertex `u`. -/
theorem bottleneckChainFrom_spec {G : Digraph V} {s u : V} (hb : IsBottleneckVertex G s u) :
    let ch := bottleneckChainFrom G s u
    1 ≤ ch.length ∧
    (∀ h0 : 0 < ch.length, ch[0]'h0 = u) ∧
    (∀ (i : ℕ) (hi : i < ch.length),
      IsBottleneckVertex G s ch[i] ∧ hopDist G s ch[i] = hopDist G s u + i) ∧
    (hopDist G s u + ch.length < bfsDepth G s →
      (bfsLevel G s (hopDist G s u + ch.length)).card ≠ 1) := by
  classical
  have hlt_d : hopDist G s u < bfsDepth G s := hopDist_lt_bfsDepth G s u
  have hfuel : 1 ≤ bfsDepth G s - hopDist G s u := by omega
  obtain ⟨hlen, hitem, hend⟩ :=
    bottleneckChainLoop_spec G s (bfsDepth G s - hopDist G s u) (hopDist G s u)
  have h1 : 1 ≤
      (bottleneckChainLoop G s (bfsDepth G s - hopDist G s u) (hopDist G s u)).length := by
    rcases hk : bfsDepth G s - hopDist G s u with _ | fuel'
    · omega
    · simp [bottleneckChainLoop, bottleneckAt?_of_bottleneck hb]
  dsimp only [bottleneckChainFrom]
  refine ⟨h1, fun h0 ↦ ?_, hitem, fun hlt_end ↦ ?_⟩
  · have h0_spec := hitem 0 h0
    exact eq_of_isBottleneckVertex G hb (by simpa using h0_spec.2)
  · have hlt_f : (bottleneckChainLoop G s (bfsDepth G s - hopDist G s u) (hopDist G s u)).length <
        bfsDepth G s - hopDist G s u := by omega
    have hnone := hend hlt_f
    intro hc1
    unfold bottleneckAt? at hnone
    simp [hc1] at hnone

/-- Prefix distances along a bottleneck chain (`0` edge-weight comparisons, additions only). -/
noncomputable def chainDist (w : V → V → ℝ) (ch : List V) (d₀ : ℝ) : ℕ → ℝ
  | 0 => d₀
  | r + 1 =>
    match ch[r]?, ch[r + 1]? with
    | some u, some v => chainDist w ch d₀ r + w u v
    | _, _ => chainDist w ch d₀ r

/-- Along a bottleneck chain starting at `u` with `d₀ = spDist G w s u`, `chainDist` computes the
exact shortest-path distance `spDist G w s ch[r]` for every `r < ch.length`. -/
theorem chainDist_eq_spDist {G : Digraph V} {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s u : V} (hreach : AllReachable G s) (hb : IsBottleneckVertex G s u) :
    let ch := bottleneckChainFrom G s u
    ∀ (r : ℕ) (hr : r < ch.length),
      chainDist w ch (spDist G w s u) r = spDist G w s ch[r] := by
  obtain ⟨_, h0, hitem, _⟩ := bottleneckChainFrom_spec hb
  dsimp only
  intro r
  induction r with
  | zero =>
    intro hr
    simp [chainDist, h0 hr]
  | succ r ih =>
    intro hr
    have hr' : r < (bottleneckChainFrom G s u).length := by omega
    have ih' := ih hr'
    simp only [chainDist, List.getElem?_eq_getElem hr', List.getElem?_eq_getElem hr]
    rw [ih']
    obtain ⟨hb_r, hh_r⟩ := hitem r hr'
    obtain ⟨hb_s, hh_s⟩ := hitem (r + 1) hr
    exact (bottleneck_spDist_eq_add G hw hreach hb_r hb_s (by omega)).symm

/-- `chainDist` extended beyond `ch.length - 1` by adding `+ 1` per step is strictly monotone on `ℕ`
whenever `hw : IsPosWeight G w`. -/
noncomputable def chainDistExt (w : V → V → ℝ) (ch : List V) (d₀ : ℝ) (r : ℕ) : ℝ :=
  if r < ch.length then chainDist w ch d₀ r
  else chainDist w ch d₀ (ch.length - 1) + ((r + 1 - ch.length : ℕ) : ℝ)

omit [Fintype V] in
theorem chainDistExt_eq {w : V → V → ℝ} {ch : List V} {d₀ : ℝ} {r : ℕ} (hr : r < ch.length) :
    chainDistExt w ch d₀ r = chainDist w ch d₀ r := by
  simp [chainDistExt, hr]

theorem chainDistExt_strictMono {G : Digraph V} {w : V → V → ℝ} (hw : IsPosWeight G w)
    {s u : V} (hreach : AllReachable G s) (hb : IsBottleneckVertex G s u) :
    StrictMono (chainDistExt w (bottleneckChainFrom G s u) (spDist G w s u)) := by
  obtain ⟨hlen1, _, hitem, _⟩ := bottleneckChainFrom_spec hb
  set ch := bottleneckChainFrom G s u
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  by_cases hr1 : r + 1 < ch.length
  · have hr : r < ch.length := by omega
    rw [chainDistExt_eq hr, chainDistExt_eq hr1]
    simp only [chainDist, List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hr1]
    obtain ⟨hb_r, hh_r⟩ := hitem r hr
    obtain ⟨_, hh_s⟩ := hitem (r + 1) hr1
    have hadj : G.Adj ch[r] ch[r + 1] :=
      bottleneck_consecutive_adj G hreach hb_r
        (by omega : hopDist G s ch[r + 1] = hopDist G s ch[r] + 1)
    linarith [IsPosWeight.pos G hw hadj]
  · by_cases hr : r < ch.length
    · have hreq : r = ch.length - 1 := by omega
      simp only [chainDistExt, hr, hr1, ↓reduceIte]
      have h1 : ch.length - 1 + 1 + 1 - ch.length = 1 := by omega
      rw [hreq, h1]
      simp
    · simp only [chainDistExt, hr, hr1, ↓reduceIte]
      have : (r + 1 + 1 - ch.length : ℕ) = (r + 1 - ch.length) + 1 := by omega
      rw [this]; push_cast; linarith

/-- Predicate: vertex `u` has an outgoing edge `(u, v)` to an unpopped non-bottleneck vertex `v`
(`0` edge-weight comparisons!). -/
def hasUnpoppedNonBottleneckEdge (G : Digraph V) (s : V) (popped : List V) (u : V) : Prop :=
  ∃ v, G.Adj u v ∧ v ∉ popped ∧ ¬ IsBottleneckVertex G s v

theorem hasUnpoppedNonBottleneckEdge_iff (G : Digraph V) (s : V) (popped : List V) (u : V) :
    hasUnpoppedNonBottleneckEdge G s popped u ↔
      ∃ v, G.Adj u v ∧ v ∉ popped ∧ ¬ IsBottleneckVertex G s v := by rfl

/-- First index `p < ch.length` along a bottleneck chain where `p + 1 = ch.length` or
`hasUnpoppedNonBottleneckEdge G s popped ch[p]` (`0` edge-weight comparisons!). -/
noncomputable def findChainStop (G : Digraph V) (s : V) (popped : List V) (ch : List V) : ℕ := by
  classical
  let stops := (Finset.range ch.length).filter fun r ↦
    r + 1 = ch.length ∨ hasUnpoppedNonBottleneckEdge G s popped (ch.getD r s)
  exact if h : stops.Nonempty then stops.min' h else 0

theorem findChainStop_lt {G : Digraph V} {s : V} {popped ch : List V} (hch : 1 ≤ ch.length) :
    findChainStop G s popped ch < ch.length := by
  classical
  unfold findChainStop
  dsimp only
  split_ifs with h
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · omega

theorem findChainStop_spec {G : Digraph V} {s : V} {popped ch : List V} (hch : 1 ≤ ch.length) :
    let p := findChainStop G s popped ch
    p < ch.length ∧
    (p + 1 = ch.length ∨ hasUnpoppedNonBottleneckEdge G s popped (ch[p]'(findChainStop_lt hch))) ∧
    ∀ r < p, ∀ hr : r < ch.length, ¬ hasUnpoppedNonBottleneckEdge G s popped ch[r] := by
  classical
  set stops := (Finset.range ch.length).filter fun r ↦
    r + 1 = ch.length ∨ hasUnpoppedNonBottleneckEdge G s popped (ch.getD r s)
  have hne : stops.Nonempty := ⟨ch.length - 1, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Or.inl (by omega)⟩⟩
  have hp_eq : findChainStop G s popped ch = stops.min' hne := by
    unfold findChainStop
    simp only [stops, hne, ↓reduceDIte]
  have hp_mem := Finset.mem_filter.mp (Finset.min'_mem stops hne)
  have hp_lt : stops.min' hne < ch.length := Finset.mem_range.mp hp_mem.1
  refine ⟨findChainStop_lt hch, ?_, fun r hrp hr hbad ↦ ?_⟩
  · rcases hp_mem.2 with hlast | hedge
    · exact Or.inl (hp_eq ▸ hlast)
    · right
      have hget : ch.getD (stops.min' hne) s = ch[stops.min' hne]'hp_lt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt]
      rw [hget] at hedge
      simpa [hp_eq] using hedge
  · have hr_in : r ∈ stops := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, Or.inr ?_⟩
      have hget : ch.getD r s = ch[r]'hr := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      rwa [hget]
    have hle := Finset.min'_le stops r hr_in
    omega

end BottleneckChains


end Papers.arxiv_2504_17327
