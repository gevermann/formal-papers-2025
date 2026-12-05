module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawxing Kwok, "A Faster Algorithm for
   Maximum Weight Matching on Unrestricted Bipartite Graphs", arXiv:2502.20889,
   https://arxiv.org/abs/2502.20889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20889.KwokBfs

/-!
# Kwok's Algorithm: `deltas`, Potential, and Precision-Grid Tracking (`arXiv:2502.20889`)

Auxiliary syntactic invariants for the queue-draining core of Shawxing Kwok, *A Faster Algorithm
for Maximum Weight Matching on Unrestricted Bipartite Graphs* (`arXiv:2502.20889`,
`main.tex:686–720, 1071`):

## Main definitions

* `OnPrecisionGrid`: membership in the precision grid `ℤ · p` (`Section 5.1`, `main.tex:1071`).
* `KwokHLTrack`: tracks left potentials `hL` through a BFS phase so that `res.hL ≤ origHL` and
  `res.hL root = origHL root - res.deltas.sum`.
* `GridTrack`: tracks precision-grid membership across all potentials, dual increments, and
  shifted slacks of a `KwokBfsState`.

## Main results

* `kwokDrainQueue_deltas`: invariance of the stage-increment list `deltas` during queue draining.
* `kwokAdvance_hlTrack`, `kwokDrainQueue_hlTrack`: preservation of `KwokHLTrack`.
* `kwokAdvance_grid`, `kwokDrainQueue_grid`: preservation of `GridTrack`.
-/

public section

namespace Papers.arxiv_2502_20889

/-! ### Precision Grid Predicate (`Section 5.1`, `main.tex:1071`) -/

section PrecisionGridDefs

variable {α : Type*} [AddCommGroup α]

/-- Element `x` lies on the precision grid `ℤ · p` (`main.tex:1071`). -/
@[expose] def OnPrecisionGrid (p : α) (x : α) : Prop :=
  ∃ k : ℤ, x = k • p

/-- `0` lies on every precision grid `ℤ · p`. -/
theorem onPrecisionGrid_zero (p : α) : OnPrecisionGrid p 0 := ⟨0, by simp⟩

/-- Sums of grid elements stay on the precision grid `ℤ · p`. -/
theorem onPrecisionGrid_add {p x y : α} (hx : OnPrecisionGrid p x)
    (hy : OnPrecisionGrid p y) : OnPrecisionGrid p (x + y) := by
  obtain ⟨k, rfl⟩ := hx; obtain ⟨l, rfl⟩ := hy
  exact ⟨k + l, by rw [add_zsmul]⟩

/-- Differences of grid elements stay on the precision grid `ℤ · p`. -/
theorem onPrecisionGrid_sub {p x y : α} (hx : OnPrecisionGrid p x)
    (hy : OnPrecisionGrid p y) : OnPrecisionGrid p (x - y) := by
  obtain ⟨k, rfl⟩ := hx; obtain ⟨l, rfl⟩ := hy
  rw [sub_eq_add_neg]
  exact ⟨k - l, (sub_zsmul p k l).symm⟩

/-- Finite list sums of grid elements stay on `ℤ · p`. -/
theorem onPrecisionGrid_list_sum {p : α} {xs : List α}
    (h : ∀ x ∈ xs, OnPrecisionGrid p x) : OnPrecisionGrid p xs.sum := by
  induction xs with
  | nil => exact onPrecisionGrid_zero p
  | cons x xs ih =>
    simp only [List.sum_cons]
    exact onPrecisionGrid_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Every suffix sum of grid increments stays on `ℤ · p`. -/
theorem onPrecisionGrid_suffixSum {p : α} {deltas : List α}
    (h : ∀ d ∈ deltas, OnPrecisionGrid p d) (j : ℕ) : OnPrecisionGrid p (suffixSum deltas j) :=
  onPrecisionGrid_list_sum fun x hx => h x (List.mem_of_mem_drop hx)

end PrecisionGridDefs

/-! ### Syntactic Tracking of `deltas` and `hL` -/

section KwokTrackingProofs

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

omit [IsOrderedAddMonoid α] in
private theorem kwokScanAdj_cons_zero_cases {w : Fin m × Fin r → α} {u : Fin m} {v : Fin r}
    {vs : List (Fin r)} {s : KwokBfsState m r α}
    (hnd : s.done = false) (hv : (s.stageR v).isSome = false) (h3 : s.hL u + s.hR v - w (u, v) = 0)
    (P : KwokBfsState m r α → Prop)
    (hdone : P (kwokAdvance
      { s with
        cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
        parentR := Function.update s.parentR v (some u) } v))
    (hcont : P (kwokScanAdj w u vs (kwokAdvance
      { s with
        cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
        parentR := Function.update s.parentR v (some u) } v))) :
    P (kwokScanAdj w u (v :: vs) s) := by
  by_cases hd1 : (kwokAdvance
      { s with
        cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
        parentR := Function.update s.parentR v (some u) } v).done = true
  · rw [kwokScanAdj_cons_zero_done hnd hv h3 hd1]; exact hdone
  · rw [kwokScanAdj_cons_zero_cont hnd hv h3 (Bool.eq_false_iff.mpr hd1)]; exact hcont

omit [IsOrderedAddMonoid α] in
private theorem kwokScanAdj_deltas (w : Fin m × Fin r → α) (u : Fin m) (vs : List (Fin r)) :
    ∀ s : KwokBfsState m r α, (kwokScanAdj w u vs s).deltas = s.deltas := by
  induction vs with
  | nil => intro s; rw [kwokScanAdj_nil]
  | cons v vs ih =>
    intro s
    by_cases h1 : s.done = true
    · rw [kwokScanAdj_cons_done h1]
    · have hnd : s.done = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : (s.stageR v).isSome = true
      · rw [kwokScanAdj_cons_visR hnd h2]; exact ih _
      · have hv : (s.stageR v).isSome = false := Bool.eq_false_iff.mpr h2
        by_cases h3 : s.hL u + s.hR v - w (u, v) = 0
        · exact kwokScanAdj_cons_zero_cases hnd hv h3 (fun t => t.deltas = s.deltas)
            (kwokAdvance_deltas _ _) ((ih _).trans (kwokAdvance_deltas _ _))
        · by_cases h4 :
              ((s.hL u + s.hR v - w (u, v) + s.sumDelta : α) : WithTop α) < s.slack' v
          · rw [kwokScanAdj_cons_lt hnd hv h3 h4]
            refine (ih _).trans ?_
            cases s.pairR v with
            | none => rfl
            | some _ => dsimp only; split_ifs <;> rfl
          · rw [kwokScanAdj_cons_ge hnd hv h3 h4]; exact ih _

omit [IsOrderedAddMonoid α] in
private theorem kwokStepRPrime_deltas (u : Fin m) (s : KwokBfsState m r α) :
    (kwokStepRPrime u s).deltas = s.deltas := by
  by_cases hdone : s.done = true
  · rw [kwokStepRPrime_done hdone]
  · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
    by_cases hhL : s.hL u = 0
    · rw [kwokStepRPrime_zero hnd hhL]; exact kwokAdvance_deltas _ _
    · rw [kwokStepRPrime_pos hnd hhL]
      dsimp only; split_ifs <;> rfl

omit [IsOrderedAddMonoid α] in
/-- `kwokDrainQueue` never modifies the dual-increment list `deltas`. -/
theorem kwokDrainQueue_deltas (adj : Fin m → List (Fin r)) (w : Fin m × Fin r → α)
    (fuel : ℕ) : ∀ s : KwokBfsState m r α, (kwokDrainQueue adj w fuel s).deltas = s.deltas := by
  induction fuel with
  | zero => intro s; rw [kwokDrainQueue_zero]
  | succ k ih =>
    intro s
    by_cases hdone : s.done = true
    · rw [kwokDrainQueue_succ_done hdone]
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      cases hq : s.queue with
      | nil => rw [kwokDrainQueue_succ_nil hnd hq]
      | cons u qs =>
        rw [kwokDrainQueue_succ_cons hnd hq]
        split_ifs
        · exact kwokStepRPrime_deltas u s
        · exact (kwokScanAdj_deltas w u (adj u) _).trans (kwokStepRPrime_deltas u s)
        · exact (ih _).trans ((kwokScanAdj_deltas w u (adj u) _).trans (kwokStepRPrime_deltas u s))

/-- Tracks left potentials `hL` through a BFS phase to derive `res.hL ≤ origHL` and
`res.hL root = origHL root - res.deltas.sum`. -/
structure KwokHLTrack (origHL : Fin m → α) (origR : Fin r → Option (Fin m)) (root : Fin m)
    (s : KwokBfsState m r α) : Prop where
  /-- While searching, stored `hL`, `pairR`, `stageL root`, and non-negativity of `deltas` hold. -/
  active : s.done = false →
    s.hL = origHL ∧ s.pairR = origR ∧ s.stageL root = some 0 ∧ ∀ d ∈ s.deltas, 0 ≤ d
  /-- Once augmented, every `hL l` is non-increasing and `hL root` dropped by `deltas.sum`. -/
  done : s.done = true →
    (∀ l, s.hL l ≤ origHL l) ∧ s.hL root = origHL root - s.deltas.sum

/-- `kwokAdvance` preserves `KwokHLTrack`. -/
theorem kwokAdvance_hlTrack {origHL : Fin m → α} {origR : Fin r → Option (Fin m)}
    {root : Fin m} (hroot_free : ∀ v, origR v ≠ some root) {s : KwokBfsState m r α}
    (htr : KwokHLTrack origHL origR root s) (hnd : s.done = false) (v : Fin r) :
    KwokHLTrack origHL origR root (kwokAdvance s v) := by
  obtain ⟨hhL, hpR, hrt, hdel⟩ := htr.active hnd
  cases hpr : s.pairR v with
  | none =>
    have hdone : (kwokAdvance s v).done = true := kwokAdvance_done_of_pairR_none hpr
    have heq := applyDeferredH_eq_eff s
    have hhL' : ∀ l, (kwokAdvance s v).hL l = effHL s l := fun l => by
      rw [kwokAdvance_hL_of_pairR_none hpr]
      exact congrFun (congrArg Prod.fst heq) l
    refine ⟨(fun hf => by rw [hdone] at hf; cases hf), fun _ => ⟨fun l => ?_, ?_⟩⟩
    · rw [hhL' l]
      cases hst : s.stageL l with
      | none => rw [effHL_of_stage_none hst, hhL]
      | some j => rw [effHL_of_stage_some hst, hhL]; exact sub_le_self _ (suffixSum_nonneg hdel j)
    · rw [hhL' root, effHL_of_stage_some hrt, hhL, suffixSum_zero, kwokAdvance_deltas]
  | some l' =>
    have hdone : (kwokAdvance s v).done = false :=
      (kwokAdvance_done_of_pairR_some hpr).trans hnd
    have hl'_ne : l' ≠ root := by
      intro heq; subst heq; exact hroot_free v (hpR ▸ hpr)
    refine ⟨fun _ => ⟨(kwokAdvance_hL_of_pairR_some hpr).trans hhL,
        (kwokAdvance_pairR_of_pairR_some hpr).trans hpR, ?_,
        by rw [kwokAdvance_deltas]; exact hdel⟩,
      fun ht => by rw [hdone] at ht; cases ht⟩
    rw [kwokAdvance_stageL_of_pairR_some hpr, Function.update_of_ne hl'_ne.symm, hrt]

private theorem kwokScanAdj_hlTrack {origHL : Fin m → α} {origR : Fin r → Option (Fin m)}
    {root : Fin m} (hroot_free : ∀ v, origR v ≠ some root) (w : Fin m × Fin r → α)
    (u : Fin m) (vs : List (Fin r)) :
    ∀ s : KwokBfsState m r α, KwokHLTrack origHL origR root s →
      KwokHLTrack origHL origR root (kwokScanAdj w u vs s) := by
  induction vs with
  | nil => intro s htr; rw [kwokScanAdj_nil]; exact htr
  | cons v vs ih =>
    intro s htr
    by_cases h1 : s.done = true
    · rw [kwokScanAdj_cons_done h1]; exact htr
    · have hnd : s.done = false := Bool.eq_false_iff.mpr h1
      have htr0 : KwokHLTrack origHL origR root
          { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } } :=
        ⟨htr.active, htr.done⟩
      by_cases h2 : (s.stageR v).isSome = true
      · rw [kwokScanAdj_cons_visR hnd h2]; exact ih _ htr0
      · have hv : (s.stageR v).isSome = false := Bool.eq_false_iff.mpr h2
        by_cases h3 : s.hL u + s.hR v - w (u, v) = 0
        · have hadv := kwokAdvance_hlTrack hroot_free
            (⟨htr.active, htr.done⟩ : KwokHLTrack origHL origR root
              { s with
                cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
                parentR := Function.update s.parentR v (some u) }) hnd v
          exact kwokScanAdj_cons_zero_cases hnd hv h3 (KwokHLTrack origHL origR root)
            hadv (ih _ hadv)
        · by_cases h4 :
              ((s.hL u + s.hR v - w (u, v) + s.sumDelta : α) : WithTop α) < s.slack' v
          · rw [kwokScanAdj_cons_lt hnd hv h3 h4]
            apply ih
            cases s.pairR v with
            | none => exact ⟨htr.active, htr.done⟩
            | some _ => dsimp only; split_ifs <;> exact ⟨htr.active, htr.done⟩
          · rw [kwokScanAdj_cons_ge hnd hv h3 h4]; exact ih _ htr0

private theorem kwokStepRPrime_hlTrack {origHL : Fin m → α} {origR : Fin r → Option (Fin m)}
    {root : Fin m} (hroot_free : ∀ v, origR v ≠ some root) (u : Fin m)
    {s : KwokBfsState m r α} (htr : KwokHLTrack origHL origR root s) :
    KwokHLTrack origHL origR root (kwokStepRPrime u s) := by
  by_cases hdone : s.done = true
  · rw [kwokStepRPrime_done hdone]; exact htr
  · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
    by_cases hhL : s.hL u = 0
    · rw [kwokStepRPrime_zero hnd hhL]
      have htr_p : KwokHLTrack origHL origR root
          { s with
            cost := { s.cost with rPrimeChecks := s.cost.rPrimeChecks + 1 }
            parentR := Function.update s.parentR s.rPrime (some u) } :=
        ⟨htr.active, htr.done⟩
      exact kwokAdvance_hlTrack hroot_free htr_p hnd s.rPrime
    · rw [kwokStepRPrime_pos hnd hhL]
      dsimp only; split_ifs <;> exact ⟨htr.active, htr.done⟩

/-- `kwokDrainQueue` preserves `KwokHLTrack`. -/
theorem kwokDrainQueue_hlTrack {origHL : Fin m → α} {origR : Fin r → Option (Fin m)}
    {root : Fin m} (hroot_free : ∀ v, origR v ≠ some root) (adj : Fin m → List (Fin r))
    (w : Fin m × Fin r → α) (fuel : ℕ) :
    ∀ s : KwokBfsState m r α, KwokHLTrack origHL origR root s →
      KwokHLTrack origHL origR root (kwokDrainQueue adj w fuel s) := by
  induction fuel with
  | zero => intro s htr; rw [kwokDrainQueue_zero]; exact htr
  | succ k ih =>
    intro s htr
    by_cases hdone : s.done = true
    · rw [kwokDrainQueue_succ_done hdone]; exact htr
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      cases hq : s.queue with
      | nil => rw [kwokDrainQueue_succ_nil hnd hq]; exact htr
      | cons u qs =>
        rw [kwokDrainQueue_succ_cons hnd hq]
        have h1 := kwokStepRPrime_hlTrack hroot_free u htr
        split_ifs
        · exact h1
        · exact kwokScanAdj_hlTrack hroot_free w u (adj u) _ h1
        · have h2 := kwokScanAdj_hlTrack hroot_free w u (adj u) _ h1
          exact ih _ ⟨h2.active, h2.done⟩

end KwokTrackingProofs

/-! ### Precision-Grid Tracking for Queue Draining -/

section KwokGridProofs

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α]

/-- Precision-grid invariant `ℤ · p` on potentials, dual increments, and shifted slacks of a
`KwokBfsState`. -/
structure GridTrack (p : α) (s : KwokBfsState m r α) : Prop where
  /-- Every stored left potential lies on `ℤ · p`. -/
  hL : ∀ l, OnPrecisionGrid p (s.hL l)
  /-- Every stored right potential lies on `ℤ · p`. -/
  hR : ∀ v, OnPrecisionGrid p (s.hR v)
  /-- Every recorded dual increment lies on `ℤ · p`. -/
  deltas : ∀ d ∈ s.deltas, OnPrecisionGrid p d
  /-- The running sum `sumDelta` lies on `ℤ · p`. -/
  sumDelta : OnPrecisionGrid p s.sumDelta
  /-- Every finite shifted slack lies on `ℤ · p`. -/
  slack' : ∀ v (a : α), s.slack' v = (a : WithTop α) → OnPrecisionGrid p a

/-- `kwokAdvance` preserves `GridTrack`. -/
theorem kwokAdvance_grid {p : α} {s : KwokBfsState m r α} (hg : GridTrack p s) (v : Fin r) :
    GridTrack p (kwokAdvance s v) := by
  cases hpr : s.pairR v with
  | none =>
    have heq := applyDeferredH_eq_eff s
    have hhL : ∀ l, (kwokAdvance s v).hL l = effHL s l := fun l => by
      rw [kwokAdvance_hL_of_pairR_none hpr]
      exact congrFun (congrArg Prod.fst heq) l
    have hhR : ∀ x, (kwokAdvance s v).hR x = effHR s x := fun x => by
      rw [kwokAdvance_hR_of_pairR_none hpr]
      exact congrFun (congrArg Prod.snd heq) x
    refine ⟨fun l => ?_, fun x => ?_, by rw [kwokAdvance_deltas]; exact hg.deltas,
      by rw [kwokAdvance_sumDelta]; exact hg.sumDelta,
      by rw [kwokAdvance_slack']; exact hg.slack'⟩
    · rw [hhL l]
      cases hst : s.stageL l with
      | none => rw [effHL_of_stage_none hst]; exact hg.hL l
      | some j =>
        rw [effHL_of_stage_some hst]
        exact onPrecisionGrid_sub (hg.hL l) (onPrecisionGrid_suffixSum hg.deltas j)
    · rw [hhR x]
      cases hst : s.stageR x with
      | none => rw [effHR_of_stage_none hst]; exact hg.hR x
      | some j =>
        rw [effHR_of_stage_some hst]
        exact onPrecisionGrid_add (hg.hR x) (onPrecisionGrid_suffixSum hg.deltas j)
  | some _ =>
    exact ⟨by rw [kwokAdvance_hL_of_pairR_some hpr]; exact hg.hL,
      by rw [kwokAdvance_hR_of_pairR_some hpr]; exact hg.hR,
      by rw [kwokAdvance_deltas]; exact hg.deltas,
      by rw [kwokAdvance_sumDelta]; exact hg.sumDelta,
      by rw [kwokAdvance_slack']; exact hg.slack'⟩

private theorem kwokScanAdj_grid {p : α} {w : Fin m × Fin r → α}
    (hw : ∀ l v, OnPrecisionGrid p (w (l, v))) (u : Fin m) (vs : List (Fin r)) :
    ∀ s : KwokBfsState m r α, GridTrack p s → GridTrack p (kwokScanAdj w u vs s) := by
  induction vs with
  | nil => intro s hg; rw [kwokScanAdj_nil]; exact hg
  | cons v vs ih =>
    intro s hg
    by_cases h1 : s.done = true
    · rw [kwokScanAdj_cons_done h1]; exact hg
    · have hnd : s.done = false := Bool.eq_false_iff.mpr h1
      have hg0 : GridTrack p
          { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } } :=
        ⟨hg.hL, hg.hR, hg.deltas, hg.sumDelta, hg.slack'⟩
      by_cases h2 : (s.stageR v).isSome = true
      · rw [kwokScanAdj_cons_visR hnd h2]; exact ih _ hg0
      · have hv : (s.stageR v).isSome = false := Bool.eq_false_iff.mpr h2
        by_cases h3 : s.hL u + s.hR v - w (u, v) = 0
        · have hadv := kwokAdvance_grid
            (⟨hg.hL, hg.hR, hg.deltas, hg.sumDelta, hg.slack'⟩ : GridTrack p
              { s with
                cost := { s.cost with edgeScans := s.cost.edgeScans + 1 }
                parentR := Function.update s.parentR v (some u) }) v
          exact kwokScanAdj_cons_zero_cases hnd hv h3 (GridTrack p) hadv (ih _ hadv)
        · by_cases h4 :
              ((s.hL u + s.hR v - w (u, v) + s.sumDelta : α) : WithTop α) < s.slack' v
          · rw [kwokScanAdj_cons_lt hnd hv h3 h4]
            have hupd : ∀ x (a : α),
                Function.update s.slack' v
                  ((s.hL u + s.hR v - w (u, v) + s.sumDelta : α) : WithTop α) x =
                  (a : WithTop α) → OnPrecisionGrid p a := by
              intro x a hxa
              by_cases hxv : x = v
              · subst hxv
                simp only [Function.update_self, WithTop.coe_eq_coe] at hxa
                rw [← hxa]
                exact onPrecisionGrid_add
                  (onPrecisionGrid_sub (onPrecisionGrid_add (hg.hL u) (hg.hR x)) (hw u x))
                  hg.sumDelta
              · simp only [Function.update_of_ne hxv] at hxa
                exact hg.slack' x a hxa
            apply ih
            cases s.pairR v with
            | none => exact ⟨hg.hL, hg.hR, hg.deltas, hg.sumDelta, hupd⟩
            | some _ => dsimp only; split_ifs <;>
                exact ⟨hg.hL, hg.hR, hg.deltas, hg.sumDelta, hupd⟩
          · rw [kwokScanAdj_cons_ge hnd hv h3 h4]; exact ih _ hg0

private theorem kwokStepRPrime_grid {p : α} (u : Fin m) {s : KwokBfsState m r α}
    (hg : GridTrack p s) : GridTrack p (kwokStepRPrime u s) := by
  by_cases hdone : s.done = true
  · rw [kwokStepRPrime_done hdone]; exact hg
  · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
    by_cases hhL : s.hL u = 0
    · rw [kwokStepRPrime_zero hnd hhL]
      have hg_p : GridTrack p
          { s with
            cost := { s.cost with rPrimeChecks := s.cost.rPrimeChecks + 1 }
            parentR := Function.update s.parentR s.rPrime (some u) } :=
        ⟨hg.hL, hg.hR, hg.deltas, hg.sumDelta, hg.slack'⟩
      exact kwokAdvance_grid hg_p s.rPrime
    · rw [kwokStepRPrime_pos hnd hhL]
      have hupd : ∀ x (a : α),
          Function.update s.slack' s.rPrime ((s.hL u + s.sumDelta : α) : WithTop α) x =
            (a : WithTop α) → OnPrecisionGrid p a := by
        intro x a hxa
        by_cases hxr : x = s.rPrime
        · subst hxr
          simp only [Function.update_self, WithTop.coe_eq_coe] at hxa
          rw [← hxa]
          exact onPrecisionGrid_add (hg.hL u) hg.sumDelta
        · simp only [Function.update_of_ne hxr] at hxa
          exact hg.slack' x a hxa
      dsimp only
      split_ifs
      · exact ⟨hg.hL, hg.hR, hg.deltas, hg.sumDelta, hupd⟩
      · exact ⟨hg.hL, hg.hR, hg.deltas, hg.sumDelta, hupd⟩
      · exact ⟨hg.hL, hg.hR, hg.deltas, hg.sumDelta, hg.slack'⟩

/-- `kwokDrainQueue` preserves `GridTrack`. -/
theorem kwokDrainQueue_grid {p : α} (adj : Fin m → List (Fin r))
    {w : Fin m × Fin r → α} (hw : ∀ l v, OnPrecisionGrid p (w (l, v))) (fuel : ℕ) :
    ∀ s : KwokBfsState m r α, GridTrack p s → GridTrack p (kwokDrainQueue adj w fuel s) := by
  induction fuel with
  | zero => intro s hg; rw [kwokDrainQueue_zero]; exact hg
  | succ k ih =>
    intro s hg
    by_cases hdone : s.done = true
    · rw [kwokDrainQueue_succ_done hdone]; exact hg
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      cases hq : s.queue with
      | nil => rw [kwokDrainQueue_succ_nil hnd hq]; exact hg
      | cons u qs =>
        rw [kwokDrainQueue_succ_cons hnd hq]
        have h1 := kwokStepRPrime_grid u hg
        split_ifs
        · exact h1
        · exact kwokScanAdj_grid hw u (adj u) _ h1
        · have h2 := kwokScanAdj_grid hw u (adj u) _ h1
          exact ih _ ⟨h2.hL, h2.hR, h2.deltas, h2.sumDelta, h2.slack'⟩

end KwokGridProofs

end Papers.arxiv_2502_20889
