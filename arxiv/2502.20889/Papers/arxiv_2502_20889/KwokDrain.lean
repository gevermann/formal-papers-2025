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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

/-!
# Sparse Row Scan and Queue-Draining Proofs for Kwok's Algorithm (`arXiv:2502.20889`)

Formalizes the inner queue-draining correctness and exact operation bounds for Section 4.3–4.5
of Shawxing Kwok, *A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite
Graphs* (`arXiv:2502.20889`, `main.tex:830–913`):

* `kwokProcessRow_spec`: **Theorem 4.3.2** and **Supplementary Footnote** (`main.tex:834–897,
  908–913`) for the `r'` virtual-edge shortcut followed by the sparse `ForEach r ∈ G.Adj[l]` loop.
* `kwokDrainQueue_spec`: full queue-draining specification with exact telescoping edge-scan,
  priority-queue, and touched-vertex bounds.
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section KwokDrainProofs

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-! ### Sparse Row Scan (`kwokScanAdj`) and `r'` Shortcut (`kwokStepRPrime`) -/

omit [IsOrderedAddMonoid α] in
private theorem KwokBfsTreeInv.withCost {G0 : Fin m × Fin r → Bool} {w : Fin m × Fin r → α}
    {root : Fin m} {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : KwokBfsState m r α} (ht : KwokBfsTreeInv G0 w root origL origR s) (c : KwokCost) :
    KwokBfsTreeInv G0 w root origL origR { s with cost := c } :=
  ⟨ht.mp, ht.feas, ht.tight, ht.hR_unmatched, ht.hR_nonneg, ht.hL_nonneg, ht.done_grow,
   ht.active_eq, ht.root_free, ht.root_vis, ht.rPrime_free, ht.rStar_free, ht.visR_matched,
   ht.visL_matched_or_root, ht.visL_tree, ht.queue_nodup, ht.queue_stage, ht.stageL_le,
   ht.stageR_le, ht.sumDelta_eq, ht.deltas_pos, ht.heap_mem, ht.rStar_min⟩

omit [IsOrderedAddMonoid α] in
private theorem KwokBfsInv.withCost {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : KwokBfsState m r α} (hs : KwokBfsInv G0 adj w root origL origR s) (c : KwokCost) :
    KwokBfsInv G0 adj w root origL origR { s with cost := c } :=
  ⟨hs.toKwokBfsTreeInv.withCost c, hs.slack'_pos, hs.slack'_attained, hs.slack'_le_scanned⟩

private theorem kwokScanAdj_spec_aux {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    {u : Fin m} (vs : List (Fin r)) :
    ∀ (s : KwokBfsState m r α),
      vs.Nodup →
      (∀ v ∈ vs, v ∈ adj u) →
      KwokBfsTreeInv G0 w root origL origR s →
      (s.done = false → ∀ v, s.stageR v = none → (s.sumDelta : WithTop α) < s.slack' v) →
      (s.done = false → ∀ v (d' : α), s.stageR v = none → s.slack' v = (d' : WithTop α) →
        (∃ x, s.parentR v = some x ∧ (s.stageL x).isSome = true ∧
          effHL s x + effHR s v - paddedWeight G0 w (x, v) + s.sumDelta = d') ∨
        (v = s.rPrime ∧ s.rPrime ∈ vs ∧ d' = s.hL u + s.sumDelta)) →
      (s.done = false → ∀ x, (s.stageL x).isSome = true → x ∉ s.queue →
        ∀ v, s.stageR v = none → (v = s.rPrime ∨ v ∈ adj x) →
          s.slack' v ≤
            (↑(effHL s x + effHR s v - paddedWeight G0 w (x, v) + s.sumDelta) : WithTop α)) →
      (s.done = false → s.queue.head? = some u) →
      ∀ (cov : Finset (Fin r)),
        (s.done = false → ∀ v ∈ cov, s.stageR v = none →
          s.slack' v ≤
            (↑(effHL s u + effHR s v - paddedWeight G0 w (u, v) + s.sumDelta) : WithTop α)) →
        let s' := kwokScanAdj w u vs s
        KwokBfsInv G0 adj w root origL origR s' ∧
        (s'.done = false →
          kwokScannedLeft s' = kwokScannedLeft s ∧
          kwokTouchedMatched s ⊆ kwokTouchedMatched s' ∧
          effHL s' = effHL s ∧ effHR s' = effHR s ∧
          s'.rPrime = s.rPrime ∧ s'.deltas = s.deltas ∧ s'.sumDelta = s.sumDelta ∧
          s'.queue.head? = some u ∧
          (∀ x, (s.stageL x).isSome = true → (s'.stageL x).isSome = true) ∧
          (∀ x, (s.stageR x).isSome = true → (s'.stageR x).isSome = true) ∧
          (∀ x, s'.slack' x ≤ s.slack' x) ∧
          (∀ v, (v ∈ cov ∨ v ∈ vs) → s'.stageR v = none →
            s'.slack' v ≤
              (↑(effHL s' u + effHR s' v - paddedWeight G0 w (u, v) + s'.sumDelta) :
                WithTop α))) ∧
        s'.cost.edgeScans ≤ s.cost.edgeScans + vs.length ∧
        s'.cost.rPrimeChecks = s.cost.rPrimeChecks ∧
        s'.cost.heapInserts + (if s'.done then 0 else m - (kwokTouchedMatched s').card) ≤
          s.cost.heapInserts + (if s.done then 0 else m - (kwokTouchedMatched s).card) ∧
        s'.cost.heapDecKeys + s.cost.edgeScans ≤ s.cost.heapDecKeys + s'.cost.edgeScans ∧
        s'.cost.heapExtractMins = s.cost.heapExtractMins ∧
        s'.cost.heapDeletes + (if s'.done then 0 else m - (kwokVisitedRight s').card) ≤
          s.cost.heapDeletes + (if s.done then 0 else m - (kwokVisitedRight s).card) +
            (if s'.done && !s.done then 1 else 0) ∧
        s'.cost.augSteps ≤ s.cost.augSteps + (if s'.done && !s.done then m else 0) ∧
        s'.cost.deferredUpdates ≤ s.cost.deferredUpdates +
          (if s'.done && !s.done then s.deltas.length + 2 * m else 0) ∧
        (s'.done = false →
          (kwokTouchedRight s').card + s.cost.edgeScans ≤
            (kwokTouchedRight s).card + s'.cost.edgeScans) ∧
        (s'.done = true → s.done = false →
          s'.cost.touchedReset ≤
            s.cost.touchedReset + m + (kwokTouchedRight s).card + vs.length + 1) ∧
        (s'.done = false → s'.cost.touchedReset = s.cost.touchedReset) ∧
        (s.done = true → s'.cost.touchedReset = s.cost.touchedReset) ∧
        s'.cost.stages = s.cost.stages ∧
        s'.cost.maxHeapSize ≤ max s.cost.maxHeapSize m := by
  induction vs with
  | nil =>
    intro s _ _ ht hslp hsla hsls hhead cov hcov
    refine ⟨⟨ht, hslp, ?_, hsls⟩,
      fun hnd => ⟨rfl, Subset.rfl, rfl, rfl, rfl, rfl, rfl, hhead hnd,
        fun _ h => h, fun _ h => h, fun _ => le_rfl, fun v hv hvr => by
          rcases hv with h | h
          · exact hcov hnd v h hvr
          · simp at h⟩,
      by rw [kwokScanAdj_nil]; omega, rfl, le_rfl, le_rfl, rfl,
      by rw [kwokScanAdj_nil]; cases s.done <;> simp,
      by rw [kwokScanAdj_nil]; cases s.done <;> simp,
      by rw [kwokScanAdj_nil]; cases s.done <;> simp,
      fun _ => le_rfl,
      (fun h1 h2 => by rw [kwokScanAdj_nil, h2] at h1; cases h1),
      fun _ => rfl, fun _ => rfl, rfl, le_max_left _ _⟩
    intro hnd v d' hv hsx
    rcases hsla hnd v d' hv hsx with h1 | ⟨_, hmem, _⟩
    · exact h1
    · simp at hmem
  | cons v vs ih =>
    intro s hnodup hsub_adj ht hslp hsla hsls hhead cov hcov
    obtain ⟨hv_not_vs, hvs_nodup⟩ := List.nodup_cons.mp hnodup
    have hv_in_adj : v ∈ adj u := hsub_adj v List.mem_cons_self
    have hvs_sub_adj : ∀ x ∈ vs, x ∈ adj u := fun x hx => hsub_adj x (List.mem_cons_of_mem _ hx)
    have hG0_uv : G0 (u, v) = true := (hadj_iff u v).mp hv_in_adj
    have hw_uv_pos : 0 < w (u, v) := hw_pos u v hG0_uv
    have hwPad_uv : paddedWeight G0 w (u, v) = w (u, v) :=
      paddedWeight_eq_of_posEdges (posEdges_eq_true_iff.mpr ⟨hG0_uv, hw_uv_pos⟩)
    by_cases hdone : s.done = true
    · rw [kwokScanAdj_cons_done hdone]
      refine ⟨⟨ht, (fun hf => by rw [hdone] at hf; cases hf),
        (fun hf => by rw [hdone] at hf; cases hf),
        (fun hf => by rw [hdone] at hf; cases hf)⟩,
        (fun hf => by rw [hdone] at hf; cases hf),
        by omega, rfl, le_rfl, le_rfl, rfl, by simp [hdone], by simp [hdone], by simp [hdone],
        fun _ => le_rfl, (fun _ hf => by rw [hdone] at hf; cases hf),
        fun _ => rfl, fun _ => rfl, rfl, le_max_left _ _⟩
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      have hu_memQ : u ∈ s.queue := List.mem_of_head? (hhead hnd)
      have hu_stage : s.stageL u = some s.deltas.length := ht.queue_stage hnd u hu_memQ
      have hu_vis : (s.stageL u).isSome = true := by simp [hu_stage]
      have heff_u : effHL s u = s.hL u := effHL_of_stage_eq_length hu_stage
      set s0 : KwokBfsState m r α :=
        { s with cost := { s.cost with edgeScans := s.cost.edgeScans + 1 } }
      have hs0_edge : s0.cost.edgeScans = s.cost.edgeScans + 1 := rfl
      have hs0_rp : s0.cost.rPrimeChecks = s.cost.rPrimeChecks := rfl
      have hs0_ins : s0.cost.heapInserts = s.cost.heapInserts := rfl
      have hs0_dec : s0.cost.heapDecKeys = s.cost.heapDecKeys := rfl
      have hs0_ex : s0.cost.heapExtractMins = s.cost.heapExtractMins := rfl
      have hs0_del : s0.cost.heapDeletes = s.cost.heapDeletes := rfl
      have hs0_aug : s0.cost.augSteps = s.cost.augSteps := rfl
      have hs0_def : s0.cost.deferredUpdates = s.cost.deferredUpdates := rfl
      have hs0_rst : s0.cost.touchedReset = s.cost.touchedReset := rfl
      have hs0_stg : s0.cost.stages = s.cost.stages := rfl
      have hs0_mh : s0.cost.maxHeapSize = s.cost.maxHeapSize := rfl
      have hs0_done : s0.done = false := hnd
      have hs0_tr : kwokTouchedRight s0 = kwokTouchedRight s := rfl
      have hs0_tm : kwokTouchedMatched s0 = kwokTouchedMatched s := rfl
      have hs0_vr : kwokVisitedRight s0 = kwokVisitedRight s := rfl
      have hs0_deltas : s0.deltas = s.deltas := rfl
      have ht0 : KwokBfsTreeInv G0 w root origL origR s0 := ht.withCost _
      cases hst_v : s.stageR v with
      | some j =>
        have hv_some : (s.stageR v).isSome = true := by simp [hst_v]
        have hstep : kwokScanAdj w u (v :: vs) s = kwokScanAdj w u vs s0 :=
          kwokScanAdj_cons_visR hnd hv_some
        rw [hstep]
        have hv_ne_rP : v ≠ s.rPrime := by
          intro heq; subst heq
          have := stageR_eq_none_of_pairR_none ht hnd (ht.rPrime_free hnd)
          rw [hst_v] at this; cases this
        have hsla0 : s0.done = false → ∀ x (d' : α), s0.stageR x = none →
            s0.slack' x = (d' : WithTop α) →
            (∃ y, s0.parentR x = some y ∧ (s0.stageL y).isSome = true ∧
              effHL s0 y + effHR s0 x - paddedWeight G0 w (y, x) + s0.sumDelta = d') ∨
            (x = s0.rPrime ∧ s0.rPrime ∈ vs ∧ d' = s0.hL u + s0.sumDelta) := by
          intro hnd0 x d' hx hsx
          rcases hsla hnd0 x d' hx hsx with h1 | ⟨rfl, hmem, hd'⟩
          · exact Or.inl h1
          · rcases List.mem_cons.mp hmem with hvrP | htail
            · exact absurd hvrP.symm hv_ne_rP
            · exact Or.inr ⟨rfl, htail, hd'⟩
        obtain ⟨hinv', hact', he', hrp', hins', hdec', hex', hdel', haug', hdef', htr_le',
          htr_done', htr_nd', _, hst', hmh'⟩ :=
          ih s0 hvs_nodup hvs_sub_adj ht0 hslp hsla0 hsls hhead cov hcov
        rw [hs0_edge, hs0_dec] at hdec'
        rw [hs0_edge, hs0_tr] at htr_le'
        rw [hs0_rst, hs0_tr] at htr_done'
        refine ⟨hinv', fun hnd' => ?_, ?_, hrp'.trans hs0_rp,
          by simpa [hs0_ins, hs0_done, hnd, hs0_tm] using hins', by omega, hex'.trans hs0_ex,
          by simpa [hs0_del, hs0_done, hnd, hs0_vr] using hdel',
          by simpa [hs0_aug, hs0_done, hnd] using haug',
          by simpa [hs0_def, hs0_deltas, hs0_done, hnd] using hdef',
          (fun hnd' => by have := htr_le' hnd'; omega),
          (fun ht' _ => by have := htr_done' ht' hs0_done; simp only [List.length_cons]; omega),
          (fun hnd' => (htr_nd' hnd').trans hs0_rst),
          (fun ht' => by rw [hnd] at ht'; cases ht'), hst'.trans hs0_stg,
          by rw [hs0_mh] at hmh'; exact hmh'⟩
        · obtain ⟨hscan', htm', heL', heR', hrP', hd', hsd', hhd', hvL', hvR', hsl', hcov'⟩ :=
            hact' hnd'
          refine ⟨hscan', htm', heL', heR', hrP', hd', hsd', hhd', hvL', hvR', hsl', ?_⟩
          intro x hx hxr
          rcases hx with hx_cov | hx_cons
          · exact hcov' x (Or.inl hx_cov) hxr
          · rcases List.mem_cons.mp hx_cons with rfl | hx_vs
            · have := hvR' x hv_some; rw [hxr] at this; cases this
            · exact hcov' x (Or.inr hx_vs) hxr
        · simp only [List.length_cons, hs0_edge] at he' ⊢; omega
      | none =>
        have hv_none : s.stageR v = none := hst_v
        have hv_isSome_f : (s.stageR v).isSome = false := by simp [hv_none]
        have heff_v : effHR s v = s.hR v := effHR_of_stage_none hv_none
        have hd_nonneg : 0 ≤ s.hL u + s.hR v - w (u, v) := by
          have hfeas_eff : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r))
              (paddedWeight G0 w) (effHL s) (effHR s) := by simpa [hnd] using ht.feas
          have hle := hfeas_eff u v rfl
          rw [heff_u, heff_v, hwPad_uv] at hle
          exact sub_nonneg.mpr hle
        by_cases hd0 : s.hL u + s.hR v - w (u, v) = 0
        · have htight_uv : paddedWeight G0 w (u, v) = effHL s u + effHR s v := by
            rw [heff_u, heff_v, hwPad_uv]
            exact (sub_eq_zero.mp hd0).symm
          have hdrop0 : ∀ x, x ∈ s0.heap.erase v ↔
              Function.update s0.stageR v (some s0.deltas.length) x = none ∧
                (s0.pairR x).isSome = true ∧ s0.slack' x ≠ ⊤ := by
            intro x
            rw [Finset.mem_erase, ht.heap_mem hnd x]
            by_cases hxv : x = v
            · subst hxv; simp
            · simp [s0, hxv]
          obtain ⟨ht1, hact1, hdone1_spec⟩ := kwokAdvance_spec_tree (s := s0) ht0 hnd hu_vis
            hv_none htight_uv (par' := Function.update s0.parentR v (some u))
            (by simp) (fun x hxv => Function.update_of_ne hxv _ _) (ht.heap_mem hnd) hdrop0
          set s1 := kwokAdvance { s0 with parentR := Function.update s0.parentR v (some u) } v
          by_cases hdone1 : s1.done = true
          · have hstep : kwokScanAdj w u (v :: vs) s = s1 :=
              kwokScanAdj_cons_zero_done hnd hv_isSome_f hd0 hdone1
            rw [hstep]
            obtain ⟨he1, hrp1, hins1, hdec1, hex1, hdel1, haug1, hdef1, htr1, hst1, hmh1⟩ :=
              hdone1_spec hdone1
            rw [hs0_edge] at he1; rw [hs0_rp] at hrp1; rw [hs0_ins] at hins1
            rw [hs0_dec] at hdec1; rw [hs0_ex] at hex1; rw [hs0_del] at hdel1
            rw [hs0_aug] at haug1; rw [hs0_def, hs0_deltas] at hdef1
            rw [hs0_rst, hs0_tr] at htr1; rw [hs0_stg] at hst1; rw [hs0_mh] at hmh1
            refine ⟨⟨ht1, (fun hf => by rw [hdone1] at hf; cases hf),
              (fun hf => by rw [hdone1] at hf; cases hf),
              (fun hf => by rw [hdone1] at hf; cases hf)⟩,
              (fun hf => by rw [hdone1] at hf; cases hf),
              by simp only [List.length_cons, he1]; omega,
              hrp1, by simp only [hdone1, hnd, hins1, ↓reduceIte, Bool.false_eq_true]; omega,
              by rw [hdec1, he1]; omega, hex1,
              by simp only [hdone1, hnd, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
                Bool.and_self]; omega,
              by simp only [hdone1, hnd, ↓reduceIte, Bool.not_false, Bool.and_self]; exact haug1,
              by simp only [hdone1, hnd, ↓reduceIte, Bool.not_false, Bool.and_self]; omega,
              (fun hf => by rw [hdone1] at hf; cases hf),
              (fun _ _ => by simp only [List.length_cons]; omega),
              (fun hf => by rw [hdone1] at hf; cases hf),
              (fun ht' => by rw [hnd] at ht'; cases ht'), hst1,
              hmh1 ▸ le_max_left _ _⟩
          · have hnd1 : s1.done = false := Bool.eq_false_iff.mpr hdone1
            have hstep : kwokScanAdj w u (v :: vs) s = kwokScanAdj w u vs s1 :=
              kwokScanAdj_cons_zero_cont hnd hv_isSome_f hd0 hnd1
            rw [hstep]
            obtain ⟨hvr1_lt, hscan1, htm1_sub, htm1_card, htr1_card, heffL1, heffR1, hslack1, hrP1,
              _, hdel1_eq, hsd1, hvL1, hvR1, hpar1, hhead1, he1, hrp1, hins1, hdec1, hex1, hdel1,
              haug1, hdef1, htr1, hst1, hmh1⟩ := hact1 hnd1
            have hs0_scan : kwokScannedLeft s0 = kwokScannedLeft s := rfl
            rw [hs0_scan] at hscan1
            rw [hs0_edge] at he1; rw [hs0_rp] at hrp1; rw [hs0_ins] at hins1
            rw [hs0_dec] at hdec1; rw [hs0_ex] at hex1; rw [hs0_del] at hdel1
            rw [hs0_aug] at haug1; rw [hs0_def] at hdef1; rw [hs0_rst] at htr1
            rw [hs0_stg] at hst1; rw [hs0_mh] at hmh1
            rw [hs0_tr] at htr1_card; rw [hs0_tm] at htm1_sub htm1_card
            rw [hs0_vr] at hvr1_lt; rw [hs0_deltas] at hdel1_eq
            have hv_vis1 : (s1.stageR v).isSome = true :=
              kwokAdvance_stageR_self _ v
            have hv_ne_rP : v ≠ s.rPrime := by
              intro heq; subst heq
              have := stageR_eq_none_of_pairR_none ht1 hnd1 (hrP1 ▸ ht1.rPrime_free hnd1)
              rw [this] at hv_vis1; cases hv_vis1
            have hx_old : ∀ x, s1.stageR x = none → x ≠ v ∧ s.stageR x = none := by
              intro x hx
              have hxv : x ≠ v := by intro heq; subst heq; rw [hx] at hv_vis1; cases hv_vis1
              have hxs : s.stageR x = none := by
                cases h : s.stageR x with
                | none => rfl
                | some _ => have := hvR1 x (by simp [s0, h]); rw [hx] at this; cases this
              exact ⟨hxv, hxs⟩
            have hhL1_u : s1.hL u = s.hL u := by
              cases hpr : s.pairR v with
              | none =>
                exfalso
                have : s1.done = true := kwokAdvance_done_of_pairR_none hpr
                rw [this] at hnd1; cases hnd1
              | some l' =>
                exact congrFun
                  (kwokAdvance_hL_of_pairR_some
                    (s := { s0 with parentR := Function.update s0.parentR v (some u) })
                    (l' := l') hpr) u
            obtain ⟨hinv', hact', he', hrp', hins', hdec', hex', hdel', haug', hdef', htr_le',
              htr_done', htr_nd', _, hst', hmh'⟩ := ih s1 hvs_nodup hvs_sub_adj ht1
              (fun _ x hx => by
                rw [hslack1, hsd1]
                exact hslp hnd x (hx_old x hx).2)
              (fun _ x d' hx hsx => by
                have ⟨hxv, hxs⟩ := hx_old x hx
                rw [hslack1] at hsx
                rcases hsla hnd x d' hxs hsx with ⟨y, hyp, hyv, hyd⟩ | ⟨hxP, hmem, hd'⟩
                · exact Or.inl ⟨y, (hpar1 x hxv).trans hyp, hvL1 y hyv,
                    by rw [heffL1, heffR1, hsd1]; exact hyd⟩
                · rcases List.mem_cons.mp hmem with hvrP | htail
                  · exact absurd hvrP.symm hv_ne_rP
                  · exact Or.inr ⟨hrP1.symm ▸ hxP, hrP1.symm ▸ htail,
                      by rw [hhL1_u, hsd1]; exact hd'⟩)
              (fun _ x hx hxnot y hy hy_adj => by
                have hx_mem : x ∈ kwokScannedLeft s := by
                  rw [← hscan1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxnot⟩
                have ⟨hxs_vis, hxs_notQ⟩ := (Finset.mem_filter.mp hx_mem).2
                rw [hslack1, heffL1, heffR1, hsd1]
                exact hsls hnd x hxs_vis hxs_notQ y (hx_old y hy).2 (by rwa [hrP1] at hy_adj))
              (fun _ => hhead1 u (hhead hnd)) cov
              (fun _ x hx hxr => by
                rw [hslack1, heffL1, heffR1, hsd1]
                exact hcov hnd x hx (hx_old x hxr).2)
            have hvr_lt_m : (kwokVisitedRight s).card < m := card_kwokVisitedRight_lt ht hnd
            have htm_le_m : (kwokTouchedMatched s1).card ≤ m :=
              le_of_lt (card_kwokTouchedMatched_lt ht1 hnd1)
            have htm_mono_card : (kwokTouchedMatched s).card ≤ (kwokTouchedMatched s1).card :=
              Finset.card_le_card htm1_sub
            refine ⟨hinv', fun hnd' => ?_, ?_, hrp'.trans hrp1, ?_, ?_, hex'.trans hex1, ?_, ?_,
              ?_, ?_, ?_, ?_, (fun ht' => by rw [hnd] at ht'; cases ht'), hst'.trans hst1, ?_⟩
            · obtain ⟨hscan', htm', heL', heR', hrP', hd', hsd', hhd', hvL', hvR', hsl', hcov'⟩ :=
                hact' hnd'
              refine ⟨hscan'.trans hscan1, htm1_sub.trans htm', heL'.trans heffL1,
                heR'.trans heffR1, hrP'.trans hrP1, hd'.trans hdel1_eq, hsd'.trans hsd1, hhd',
                fun x hx => hvL' x (hvL1 x hx), fun x hx => hvR' x (hvR1 x hx),
                fun x => (hsl' x).trans (hslack1 ▸ le_rfl), fun x hx hxr => ?_⟩
              rcases hx with hx_cov | hx_cons
              · exact hcov' x (Or.inl hx_cov) hxr
              · rcases List.mem_cons.mp hx_cons with rfl | hx_vs
                · have := hvR' x hv_vis1; rw [hxr] at this; cases this
                · exact hcov' x (Or.inr hx_vs) hxr
            · simp only [List.length_cons, he1] at he' ⊢; omega
            · simp only [hnd1, hnd, Bool.false_eq_true, ↓reduceIte, hins1] at hins' ⊢
              omega
            · rw [hdec1, he1] at hdec'; omega
            · simp only [hnd1, hnd, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hdel' ⊢
              omega
            · simp only [hnd1, hnd, Bool.not_false, haug1] at haug' ⊢; exact haug'
            · simp only [hnd1, hnd, Bool.not_false, hdef1, hdel1_eq] at hdef' ⊢; exact hdef'
            · intro hnd'
              have := htr_le' hnd'
              rw [he1] at this
              omega
            · intro ht' _
              have := htr_done' ht' hnd1
              simp only [List.length_cons, htr1] at this ⊢
              omega
            · intro hnd'
              exact (htr_nd' hnd').trans htr1
            · rw [hmh1] at hmh'; exact hmh'
        · have hd_pos : 0 < s.hL u + s.hR v - w (u, v) := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
          let d := s.hL u + s.hR v - w (u, v)
          let d' : WithTop α := ((d + s.sumDelta : α) : WithTop α)
          have hd'_gt_sum : (s.sumDelta : WithTop α) < d' := by
            simp only [d', WithTop.coe_lt_coe]
            exact lt_add_of_pos_left s.sumDelta hd_pos
          by_cases hlt : d' < s.slack' v
          · -- Strict decrease of `slack' v`
            let s1_base : KwokBfsState m r α :=
              { s0 with
                slack' := Function.update s0.slack' v d'
                parentR := Function.update s0.parentR v (some u) }
            -- Analyze the 3 subcases (`pairR v = none`, `pairR v = some _ ∧ v ∈ heap`, `∉ heap`)
            -- uniformly via a single state `s1`!
            let s1 : KwokBfsState m r α :=
              match s1_base.pairR v with
              | none =>
                let rStar' := if d' < s1_base.slack' s1_base.rStar then v else s1_base.rStar
                { s1_base with rStar := rStar' }
              | some _ =>
                if v ∈ s1_base.heap then
                  { s1_base with
                    cost := { s1_base.cost with heapDecKeys := s1_base.cost.heapDecKeys + 1 } }
                else
                  let heap' := insert v s1_base.heap
                  { s1_base with
                    heap := heap'
                    cost :=
                      { s1_base.cost with
                        heapInserts := s1_base.cost.heapInserts + 1
                        maxHeapSize := max s1_base.cost.maxHeapSize heap'.card } }
            have hstep : kwokScanAdj w u (v :: vs) s = kwokScanAdj w u vs s1 :=
              kwokScanAdj_cons_lt hnd hv_isSome_f hd0 hlt
            rw [hstep]
            have ⟨hs1_done, hs1_hL, hs1_hR, hs1_pairL, hs1_pairR, hs1_stageL, hs1_stageR,
                hs1_queue, hs1_parentR, hs1_slack', hs1_rPrime, hs1_deltas, hs1_sumDelta⟩ :
                s1.done = false ∧ s1.hL = s.hL ∧ s1.hR = s.hR ∧ s1.pairL = s.pairL ∧
                s1.pairR = s.pairR ∧ s1.stageL = s.stageL ∧ s1.stageR = s.stageR ∧
                s1.queue = s.queue ∧ s1.parentR = Function.update s.parentR v (some u) ∧
                s1.slack' = Function.update s.slack' v d' ∧ s1.rPrime = s.rPrime ∧
                s1.deltas = s.deltas ∧ s1.sumDelta = s.sumDelta := by
              dsimp only [s1]; cases s.pairR v <;> split_ifs <;>
                exact ⟨hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hs1_effL : effHL s1 = effHL s := effHL_congr hs1_hL hs1_stageL hs1_deltas
            have hs1_effR : effHR s1 = effHR s := effHR_congr hs1_hR hs1_stageR hs1_deltas
            have hs1_scan : kwokScannedLeft s1 = kwokScannedLeft s := by
              ext x; simp [mem_kwokScannedLeft, hs1_stageL, hs1_queue]
            have hs1_visR : kwokVisitedRight s1 = kwokVisitedRight s := by
              ext x; simp [mem_kwokVisitedRight, hs1_stageR]
            have hs1_slack_le : ∀ x, s1.slack' x ≤ s.slack' x := by
              intro x
              rw [hs1_slack']
              by_cases hxv : x = v
              · subst hxv; simp [le_of_lt hlt]
              · simp [Function.update_of_ne hxv]
            have hs1_rStar_free : s1.pairR s1.rStar = none := by
              rw [hs1_pairR]
              dsimp only [s1]
              cases hpr : s.pairR v with
              | none =>
                dsimp only
                split_ifs
                · exact hpr
                · exact ht.rStar_free hnd
              | some _ =>
                split_ifs <;> exact ht.rStar_free hnd
            have hs1_rStar_min : ∀ x, s1.pairR x = none → s1.slack' s1.rStar ≤ s1.slack' x := by
              intro x hx
              rw [hs1_pairR] at hx
              rw [hs1_slack']
              dsimp only [s1]
              cases hpr : s.pairR v with
              | none =>
                dsimp only
                split_ifs with hlt_rS
                · by_cases hxv : x = v
                  · subst hxv; simp
                  · simp only [Function.update_self, Function.update_of_ne hxv]
                    by_cases hrSv : s.rStar = v
                    · have hle := ht.rStar_min hnd x hx
                      rw [hrSv] at hle
                      exact (le_of_lt hlt).trans hle
                    · simp only [s1_base, s0, Function.update_of_ne hrSv] at hlt_rS
                      exact (le_of_lt hlt_rS).trans (ht.rStar_min hnd x hx)
                · by_cases hxv : x = v
                  · rw [hxv, Function.update_self]
                    by_cases hrSv : s.rStar = v
                    · rw [hrSv]; simp
                    · simp only [s1_base, s0, Function.update_of_ne hrSv] at hlt_rS ⊢
                      exact le_of_not_gt hlt_rS
                  · simp only [Function.update_of_ne hxv]
                    by_cases hrSv : s.rStar = v
                    · rw [hrSv, Function.update_self]
                      have hle := ht.rStar_min hnd x hx
                      rw [hrSv] at hle
                      exact (le_of_lt hlt).trans hle
                    · simp only [s1_base, s0, Function.update_of_ne hrSv]
                      exact ht.rStar_min hnd x hx
              | some _ =>
                have hxv : x ≠ v := by intro heq; subst heq; rw [hpr] at hx; cases hx
                have hrSv : s.rStar ≠ v := by
                  intro heq; subst heq; have := ht.rStar_free hnd; rw [hpr] at this; cases this
                split_ifs <;>
                  simpa only [s1_base, s0, Function.update_of_ne hxv,
                    Function.update_of_ne hrSv] using ht.rStar_min hnd x hx
            have hs1_heap_mem : ∀ x, x ∈ s1.heap ↔
                s1.stageR x = none ∧ (s1.pairR x).isSome = true ∧ s1.slack' x ≠ ⊤ := by
              intro x
              rw [hs1_stageR, hs1_pairR, hs1_slack']
              dsimp only [s1]
              cases hpr : s.pairR v with
              | none =>
                dsimp only
                by_cases hxv : x = v
                · subst hxv
                  simp [s1_base, s0, hpr, ht.heap_mem hnd x]
                · simp [s1_base, s0, Function.update_of_ne hxv, ht.heap_mem hnd x]
              | some l' =>
                dsimp only
                split_ifs with hv_heap
                · by_cases hxv : x = v
                  · subst hxv
                    simp [s1_base, s0, hv_heap, hv_none, hpr, d']
                  · simp [s1_base, s0, Function.update_of_ne hxv, ht.heap_mem hnd x]
                · by_cases hxv : x = v
                  · subst hxv
                    simp [s1_base, s0, hv_none, hpr, d']
                  · simp [s1_base, s0, Finset.mem_insert, hxv, ht.heap_mem hnd x]
            have ht1 : KwokBfsTreeInv G0 w root origL origR s1 := by
              refine ⟨(by rw [hs1_pairL, hs1_pairR]; exact ht.mp),
                (by simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effL, hs1_effR];
                    simpa [hnd] using ht.feas),
                (fun l x hlx => by
                  simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effL, hs1_effR]
                  rw [hs1_pairL] at hlx
                  simpa [hnd] using ht.tight l x hlx),
                (fun x hx => by
                  simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effR]
                  rw [hs1_pairR] at hx
                  simpa [hnd] using ht.hR_unmatched x hx),
                (fun x => by
                  simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effR]
                  simpa [hnd] using ht.hR_nonneg x),
                (fun l => by
                  simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effL]
                  simpa [hnd] using ht.hL_nonneg l),
                (fun hf => by rw [hs1_done] at hf; cases hf),
                (fun _ => by rw [hs1_pairL, hs1_pairR]; exact ht.active_eq hnd),
                (fun _ => by rw [hs1_pairL]; exact ht.root_free hnd),
                (fun _ => by rw [hs1_stageL]; exact ht.root_vis hnd),
                (fun _ => by rw [hs1_pairR, hs1_rPrime]; exact ht.rPrime_free hnd),
                (fun _ => hs1_rStar_free),
                (fun _ x hx => by
                  rw [hs1_stageR] at hx
                  rw [hs1_pairR, hs1_stageL]
                  exact ht.visR_matched hnd x hx),
                (fun _ l hl => by
                  rw [hs1_stageL] at hl
                  rw [hs1_pairL, hs1_stageR]
                  exact ht.visL_matched_or_root hnd l hl),
                (fun _ l hl => by
                  rw [hs1_stageL] at hl
                  obtain ⟨es, hp, hte⟩ := ht.visL_tree hnd l hl
                  have hv_not : v ∉ es.map Prod.snd := fun hm => by
                    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
                    have := (hte e he).2.2
                    rw [hv_none] at this; cases this
                  refine ⟨es, ?_, ?_⟩
                  · rw [hs1_pairL, hs1_parentR]
                    exact hp.update_parentR hv_not
                  · intro e he
                    rw [hs1_effL, hs1_effR, hs1_stageL, hs1_stageR]
                    exact hte e he),
                (fun _ => by rw [hs1_queue]; exact ht.queue_nodup hnd),
                (fun _ l hl => by
                  rw [hs1_queue] at hl
                  rw [hs1_stageL, hs1_deltas]
                  exact ht.queue_stage hnd l hl),
                (fun _ l j hj => by
                  rw [hs1_stageL] at hj
                  rw [hs1_deltas]
                  exact ht.stageL_le hnd l j hj),
                (fun _ x j hj => by
                  rw [hs1_stageR] at hj
                  rw [hs1_deltas]
                  exact ht.stageR_le hnd x j hj),
                (fun _ => by rw [hs1_sumDelta, hs1_deltas]; exact ht.sumDelta_eq hnd),
                (by rw [hs1_deltas]; exact ht.deltas_pos),
                (fun _ => hs1_heap_mem),
                (fun _ => hs1_rStar_min)⟩
            -- Cost and set relations for `s1` vs `s`
            have htm1_sub : kwokTouchedMatched s ⊆ kwokTouchedMatched s1 := by
              intro x hx
              simp only [mem_kwokTouchedMatched, hs1_pairR, hs1_stageR] at hx ⊢
              refine ⟨hx.1, ?_⟩
              rcases hx.2 with h1 | h2
              · exact Or.inl h1
              · refine Or.inr ?_
                have hx_heap := (ht.heap_mem hnd x).mp h2
                refine (hs1_heap_mem x).mpr ⟨by rw [hs1_stageR]; exact hx_heap.1,
                  by rw [hs1_pairR]; exact hx_heap.2.1, ?_⟩
                rw [hs1_slack']
                by_cases hxv : x = v
                · subst hxv; simp [d']
                · simpa [Function.update_of_ne hxv] using hx_heap.2.2
            have ⟨hs1_edge, hs1_rp, hs1_ex, hs1_del, hs1_aug, hs1_def, hs1_rst, hs1_stg⟩ :
                s1.cost.edgeScans = s.cost.edgeScans + 1 ∧
                s1.cost.rPrimeChecks = s.cost.rPrimeChecks ∧
                s1.cost.heapExtractMins = s.cost.heapExtractMins ∧
                s1.cost.heapDeletes = s.cost.heapDeletes ∧
                s1.cost.augSteps = s.cost.augSteps ∧
                s1.cost.deferredUpdates = s.cost.deferredUpdates ∧
                s1.cost.touchedReset = s.cost.touchedReset ∧
                s1.cost.stages = s.cost.stages := by
              dsimp only [s1]; cases s.pairR v <;> split_ifs <;>
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have hs1_dec : s1.cost.heapDecKeys ≤ s.cost.heapDecKeys + 1 := by
              dsimp only [s1, s1_base]
              cases s.pairR v with
              | none => simp only [hs0_dec]; exact Nat.le_succ _
              | some _ => split_ifs <;> simp only [hs0_dec] <;> omega
            have hs1_ins_tel : s1.cost.heapInserts + (m - (kwokTouchedMatched s1).card) ≤
                s.cost.heapInserts + (m - (kwokTouchedMatched s).card) := by
              have hlt1 : (kwokTouchedMatched s1).card < m :=
                card_kwokTouchedMatched_lt ht1 hs1_done
              have hcard_le : (kwokTouchedMatched s).card ≤ (kwokTouchedMatched s1).card :=
                Finset.card_le_card htm1_sub
              have hs1_ins_cases : s1.cost.heapInserts = s.cost.heapInserts ∨
                  (s1.cost.heapInserts = s.cost.heapInserts + 1 ∧
                    (kwokTouchedMatched s).card < (kwokTouchedMatched s1).card) := by
                cases hpr : s.pairR v with
                | none => exact Or.inl (by simp [s1, s1_base, s0, hpr])
                | some _ =>
                  by_cases hv_h : v ∈ s.heap
                  · exact Or.inl (by simp [s1, s1_base, s0, hpr, hv_h])
                  · refine Or.inr ⟨by simp [s1, s1_base, s0, hpr, hv_h], ?_⟩
                    have hv_not_tm : v ∉ kwokTouchedMatched s := by
                      simp only [mem_kwokTouchedMatched,
                        hv_none, Option.isSome_none, Bool.false_eq_true, false_or]
                      intro h; exact hv_h h.2
                    have hv_in_tm1 : v ∈ kwokTouchedMatched s1 := by
                      simp only [mem_kwokTouchedMatched, hs1_pairR, hpr, Option.isSome_some,
                        true_and]
                      exact Or.inr ((hs1_heap_mem v).mpr ⟨by rw [hs1_stageR]; exact hv_none,
                        by rw [hs1_pairR, hpr]; rfl, by rw [hs1_slack']; simp [d']⟩)
                    exact Finset.card_lt_card
                      (Finset.ssubset_iff_subset_ne.mpr ⟨htm1_sub, fun heq =>
                        hv_not_tm (heq ▸ hv_in_tm1)⟩)
              rcases hs1_ins_cases with h_eq | ⟨h_inc, hlt_c⟩ <;> omega
            have hs1_mh : s1.cost.maxHeapSize ≤ max s.cost.maxHeapSize m := by
              cases hpr : s.pairR v with
              | none => simp only [s1, s1_base, s0, hpr]; exact le_max_left _ _
              | some _ =>
                by_cases hv_h : v ∈ s.heap
                · simp only [s1, s1_base, s0, hpr, hv_h, ↓reduceIte]; exact le_max_left _ _
                · have hcard1 : (insert v s.heap).card < m := by
                    have h := card_heap_lt ht1 hs1_done
                    have h_eq : s1.heap = insert v s.heap := by
                      simp [s1, s1_base, s0, hpr, hv_h]
                    rwa [h_eq] at h
                  have h_mh_eq :
                      s1.cost.maxHeapSize = max s.cost.maxHeapSize (insert v s.heap).card := by
                    simp [s1, s1_base, s0, hpr, hv_h]
                  rw [h_mh_eq]
                  exact max_le_max_left _ (le_of_lt hcard1)
            have hs1_tr_card : (kwokTouchedRight s1).card ≤ (kwokTouchedRight s).card + 1 := by
              have hsub : kwokTouchedRight s1 ⊆ insert v (kwokTouchedRight s) := by
                intro x hx
                simp only [mem_kwokTouchedRight, hs1_stageR, hs1_slack',
                  Finset.mem_insert] at hx ⊢
                by_cases hxv : x = v
                · exact Or.inl hxv
                · exact Or.inr (by simpa [Function.update_of_ne hxv] using hx)
              exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
            obtain ⟨hinv', hact', he', hrp', hins', hdec', hex', hdel', haug', hdef', htr_le',
              htr_done', htr_nd', _, hst', hmh'⟩ := ih s1 hvs_nodup hvs_sub_adj ht1
              (fun _ x hx => by
                rw [hs1_slack', hs1_sumDelta]
                rw [hs1_stageR] at hx
                by_cases hxv : x = v
                · subst hxv; simp [hd'_gt_sum]
                · simp [Function.update_of_ne hxv, hslp hnd x hx])
              (fun _ x dx hx hsx => by
                rw [hs1_stageR] at hx
                rw [hs1_slack'] at hsx
                by_cases hxv : x = v
                · subst hxv
                  simp only [Function.update_self, d', WithTop.coe_eq_coe] at hsx
                  refine Or.inl ⟨u, by rw [hs1_parentR]; simp, by rw [hs1_stageL]; exact hu_vis, ?_⟩
                  rw [hs1_effL, hs1_effR, hs1_sumDelta, heff_u, heff_v, hwPad_uv]
                  exact hsx
                · simp only [Function.update_of_ne hxv] at hsx
                  rcases hsla hnd x dx hx hsx with ⟨y, hyp, hyv, hyd⟩ | ⟨hxP, hmem, hdx⟩
                  · exact Or.inl ⟨y, by rw [hs1_parentR, Function.update_of_ne hxv]; exact hyp,
                      by rw [hs1_stageL]; exact hyv,
                      by rw [hs1_effL, hs1_effR, hs1_sumDelta]; exact hyd⟩
                  · rcases List.mem_cons.mp hmem with hvrP | htail
                    · exact absurd (hxP.trans hvrP) hxv
                    · exact Or.inr ⟨hs1_rPrime.symm ▸ hxP, hs1_rPrime.symm ▸ htail,
                        by rw [hs1_hL, hs1_sumDelta]; exact hdx⟩)
              (fun _ x hx hxnot y hy hy_adj => by
                rw [hs1_stageL] at hx; rw [hs1_queue] at hxnot
                rw [hs1_stageR] at hy; rw [hs1_rPrime] at hy_adj
                rw [hs1_effL, hs1_effR, hs1_sumDelta]
                exact (hs1_slack_le y).trans (hsls hnd x hx hxnot y hy hy_adj))
              (fun _ => by rw [hs1_queue]; exact hhead hnd)
              (insert v cov)
              (fun _ x hx hxr => by
                rw [hs1_stageR] at hxr
                rw [hs1_effL, hs1_effR, hs1_sumDelta]
                rcases Finset.mem_insert.mp hx with rfl | hx_cov
                · rw [hs1_slack', Function.update_self, heff_u, heff_v, hwPad_uv]
                · exact (hs1_slack_le x).trans (hcov hnd x hx_cov hxr))
            refine ⟨hinv', fun hnd' => ?_, ?_, hrp'.trans hs1_rp, ?_, ?_, hex'.trans hs1_ex,
              ?_, ?_, ?_, ?_, ?_, ?_, (fun ht' => by rw [hnd] at ht'; cases ht'),
              hst'.trans hs1_stg, ?_⟩
            · obtain ⟨hscan', htm', heL', heR', hrP', hd', hsd', hhd', hvL', hvR', hsl', hcov'⟩ :=
                hact' hnd'
              refine ⟨hscan'.trans hs1_scan, htm1_sub.trans htm', heL'.trans hs1_effL,
                heR'.trans hs1_effR, hrP'.trans hs1_rPrime, hd'.trans hs1_deltas,
                hsd'.trans hs1_sumDelta, hhd',
                fun x hx => hvL' x (hs1_stageL.symm ▸ hx),
                fun x hx => hvR' x (hs1_stageR.symm ▸ hx),
                fun x => (hsl' x).trans (hs1_slack_le x),
                fun x hx hxr => ?_⟩
              rcases hx with hx_cov | hx_cons
              · exact hcov' x (Or.inl (Finset.mem_insert_of_mem hx_cov)) hxr
              · rcases List.mem_cons.mp hx_cons with rfl | hx_vs
                · exact hcov' x (Or.inl (Finset.mem_insert_self _ _)) hxr
                · exact hcov' x (Or.inr hx_vs) hxr
            · simp only [List.length_cons, hs1_edge] at he' ⊢; omega
            · simp only [hs1_done, hnd, Bool.false_eq_true, ↓reduceIte] at hins' ⊢
              omega
            · simp only [hs1_edge] at hdec' ⊢; omega
            · simp only [hs1_done, hnd, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
                hs1_del, hs1_visR] at hdel' ⊢
              exact hdel'
            · simp only [hs1_done, hnd, Bool.not_false, hs1_aug] at haug' ⊢; exact haug'
            · simp only [hs1_done, hnd, Bool.not_false, hs1_def, hs1_deltas] at hdef' ⊢; exact hdef'
            · intro hnd'
              have := htr_le' hnd'
              rw [hs1_edge] at this
              omega
            · intro ht' _
              have := htr_done' ht' hs1_done
              simp only [List.length_cons, hs1_rst] at this ⊢
              omega
            · intro hnd'; exact (htr_nd' hnd').trans hs1_rst
            · exact hmh'.trans (max_le hs1_mh (le_max_right _ _))
          · -- No decrease of `slack' v` (`s.slack' v ≤ d'`)
            have hstep : kwokScanAdj w u (v :: vs) s = kwokScanAdj w u vs s0 :=
              kwokScanAdj_cons_ge hnd hv_isSome_f hd0 hlt
            rw [hstep]
            have hle_v : s.slack' v ≤ d' := le_of_not_gt hlt
            have hsla0 : s0.done = false → ∀ x (dx : α), s0.stageR x = none →
                s0.slack' x = (dx : WithTop α) →
                (∃ y, s0.parentR x = some y ∧ (s0.stageL y).isSome = true ∧
                  effHL s0 y + effHR s0 x - paddedWeight G0 w (y, x) + s0.sumDelta = dx) ∨
                (x = s0.rPrime ∧ s0.rPrime ∈ vs ∧ dx = s0.hL u + s0.sumDelta) := by
              intro hnd0 x dx hx hsx
              rcases hsla hnd0 x dx hx hsx with h1 | ⟨hxP, hmem, hdx⟩
              · exact Or.inl h1
              · rcases List.mem_cons.mp hmem with hvrP | htail
                · exfalso
                  have hxv : x = v := hxP.trans hvrP
                  subst hxv
                  rw [hsx] at hle_v
                  have hle' : s.hL u + s.sumDelta ≤ d + s.sumDelta := by
                    have h := WithTop.coe_le_coe.mp hle_v
                    simpa only [hdx] using h
                  have hrP_hR : s.hR x = 0 := by
                    have := ht.hR_unmatched x (hxP ▸ ht.rPrime_free hnd)
                    simp only [hnd, Bool.false_eq_true, ↓reduceIte, heff_v] at this
                    exact this
                  have hle_d : s.hL u ≤ d := le_of_add_le_add_right hle'
                  have hd_lt : d < s.hL u := by
                    change s.hL u + s.hR x - w (u, x) < s.hL u
                    rw [hrP_hR, add_zero]
                    exact sub_lt_self (s.hL u) hw_uv_pos
                  exact not_lt_of_ge hle_d hd_lt
                · exact Or.inr ⟨hxP, htail, hdx⟩
            obtain ⟨hinv', hact', he', hrp', hins', hdec', hex', hdel', haug', hdef', htr_le',
              htr_done', htr_nd', _, hst', hmh'⟩ := ih s0 hvs_nodup hvs_sub_adj ht0 hslp hsla0 hsls
              hhead (insert v cov)
              (fun _ x hx hxr => by
                rcases Finset.mem_insert.mp hx with rfl | hx_cov
                · have hL0 : effHL s0 u = effHL s u := rfl
                  have hR0 : effHR s0 x = effHR s x := rfl
                  rw [hL0, hR0]
                  simpa only [s0, d', d, heff_u, heff_v, hwPad_uv] using hle_v
                · exact hcov hnd x hx_cov hxr)
            rw [hs0_edge, hs0_dec] at hdec'
            rw [hs0_edge, hs0_tr] at htr_le'
            rw [hs0_rst, hs0_tr] at htr_done'
            refine ⟨hinv', fun hnd' => ?_, ?_, hrp'.trans hs0_rp,
              by simpa [hs0_ins, hs0_done, hnd, hs0_tm] using hins', by omega, hex'.trans hs0_ex,
              by simpa [hs0_del, hs0_done, hnd, hs0_vr] using hdel',
              by simpa [hs0_aug, hs0_done, hnd] using haug',
              by simpa [hs0_def, hs0_deltas, hs0_done, hnd] using hdef',
              (fun hnd' => by have := htr_le' hnd'; omega),
              (fun ht' _ => by have := htr_done' ht' hs0_done; simp only [List.length_cons]; omega),
              (fun hnd' => (htr_nd' hnd').trans hs0_rst),
              (fun ht' => by rw [hnd] at ht'; cases ht'), hst'.trans hs0_stg,
              by rw [hs0_mh] at hmh'; exact hmh'⟩
            · obtain ⟨hscan', htm', heL', heR', hrP', hd', hsd', hhd', hvL', hvR', hsl', hcov'⟩ :=
                hact' hnd'
              refine ⟨hscan', htm', heL', heR', hrP', hd', hsd', hhd', hvL', hvR', hsl',
                fun x hx hxr => ?_⟩
              rcases hx with hx_cov | hx_cons
              · exact hcov' x (Or.inl (Finset.mem_insert_of_mem hx_cov)) hxr
              · rcases List.mem_cons.mp hx_cons with rfl | hx_vs
                · exact hcov' x (Or.inl (Finset.mem_insert_self _ _)) hxr
                · exact hcov' x (Or.inr hx_vs) hxr
            · simp only [List.length_cons, hs0_edge] at he' ⊢; omega

/-- Full specification of one dequeued-vertex step (`kwokStepRPrime` followed by `kwokScanAdj`)
implementing **Theorem 4.3.2** and the **Supplementary Footnote** (`main.tex:832–897, 908–913`). -/
theorem kwokProcessRow_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    {s : KwokBfsState m r α} (hs : KwokBfsInv G0 adj w root origL origR s) (hnd : s.done = false)
    {u : Fin m} (hhead : s.queue.head? = some u) :
    let s1 := kwokStepRPrime u s
    let s2 := if s1.done then s1 else kwokScanAdj w u (adj u) s1
    KwokBfsInv G0 adj w root origL origR s2 ∧
    (s2.done = false →
      kwokScannedLeft s2 = kwokScannedLeft s ∧
      kwokTouchedMatched s ⊆ kwokTouchedMatched s2 ∧
      effHL s2 = effHL s ∧ effHR s2 = effHR s ∧
      s2.rPrime = s.rPrime ∧ s2.deltas = s.deltas ∧ s2.sumDelta = s.sumDelta ∧
      s2.queue.head? = some u ∧
      (∀ x, (s.stageL x).isSome = true → (s2.stageL x).isSome = true) ∧
      (∀ x, (s.stageR x).isSome = true → (s2.stageR x).isSome = true) ∧
      (∀ v, s2.stageR v = none → (v = s2.rPrime ∨ v ∈ adj u) →
        s2.slack' v ≤
          (↑(effHL s2 u + effHR s2 v - paddedWeight G0 w (u, v) + s2.sumDelta) : WithTop α))) ∧
    s2.cost.edgeScans ≤ s.cost.edgeScans + (adj u).length ∧
    s2.cost.rPrimeChecks = s.cost.rPrimeChecks + 1 ∧
    s2.cost.heapInserts + (if s2.done then 0 else m - (kwokTouchedMatched s2).card) ≤
      s.cost.heapInserts + (m - (kwokTouchedMatched s).card) ∧
    s2.cost.heapDecKeys + s.cost.edgeScans ≤ s.cost.heapDecKeys + s2.cost.edgeScans ∧
    s2.cost.heapExtractMins = s.cost.heapExtractMins ∧
    s2.cost.heapDeletes + (if s2.done then 0 else m - (kwokVisitedRight s2).card) ≤
      s.cost.heapDeletes + (m - (kwokVisitedRight s).card) + (if s2.done then 1 else 0) ∧
    s2.cost.augSteps ≤ s.cost.augSteps + (if s2.done then m else 0) ∧
    s2.cost.deferredUpdates ≤ s.cost.deferredUpdates +
      (if s2.done then s.deltas.length + 2 * m else 0) ∧
    (s2.done = false →
      (kwokTouchedRight s2).card + s.cost.edgeScans ≤
        (kwokTouchedRight s).card + 1 + s2.cost.edgeScans) ∧
    (s2.done = true →
      s2.cost.touchedReset ≤
        s.cost.touchedReset + m + (kwokTouchedRight s).card + (adj u).length + 2) ∧
    (s2.done = false → s2.cost.touchedReset = s.cost.touchedReset) ∧
    s2.cost.stages = s.cost.stages ∧
    s2.cost.maxHeapSize ≤ max s.cost.maxHeapSize m := by
  have hu_memQ : u ∈ s.queue := List.mem_of_head? hhead
  have hu_stage : s.stageL u = some s.deltas.length := hs.queue_stage hnd u hu_memQ
  have hu_vis : (s.stageL u).isSome = true := by simp [hu_stage]
  have heff_u : effHL s u = s.hL u := effHL_of_stage_eq_length hu_stage
  have hrP_free : s.pairR s.rPrime = none := hs.rPrime_free hnd
  have hrP_none : s.stageR s.rPrime = none :=
    stageR_eq_none_of_pairR_none hs.toKwokBfsTreeInv hnd hrP_free
  have heff_rP : effHR s s.rPrime = 0 := by simpa [hnd] using hs.hR_unmatched s.rPrime hrP_free
  have hL_nonneg : 0 ≤ s.hL u := by
    have := hs.hL_nonneg u; simp only [hnd, Bool.false_eq_true, ↓reduceIte, heff_u] at this
    exact this
  let s0 : KwokBfsState m r α :=
    { s with cost := { s.cost with rPrimeChecks := s.cost.rPrimeChecks + 1 } }
  by_cases hhL0 : s.hL u = 0
  · -- Shortcut termination via `r'` (`main.tex:835–842`)
    have hwPad_0 : paddedWeight G0 w (u, s.rPrime) = 0 := by
      have hle : paddedWeight G0 w (u, s.rPrime) ≤ effHL s u + effHR s s.rPrime := by
        have hfeas : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r))
            (paddedWeight G0 w) (effHL s) (effHR s) := by simpa [hnd] using hs.feas
        exact hfeas u s.rPrime rfl
      rw [heff_u, hhL0, heff_rP, add_zero] at hle
      exact le_antisymm hle (paddedWeight_nonneg G0 w _)
    have htight_rP : paddedWeight G0 w (u, s.rPrime) = effHL s u + effHR s s.rPrime := by
      rw [hwPad_0, heff_u, hhL0, heff_rP, add_zero]
    have hs1_eq : kwokStepRPrime u s =
        kwokAdvance
          { s0 with parentR := Function.update s0.parentR s0.rPrime (some u) } s0.rPrime :=
      kwokStepRPrime_zero hnd hhL0
    have hdone1' : (kwokAdvance
        { s0 with parentR := Function.update s0.parentR s0.rPrime (some u) } s0.rPrime).done =
        true :=
      kwokAdvance_done_of_pairR_none hrP_free
    obtain ⟨hinv1, _, hdone1_spec⟩ :=
      kwokAdvance_spec_general (s := s0) (hs.withCost _) hnd hu_vis hrP_none htight_rP
        (par' := Function.update s0.parentR s0.rPrime (some u)) (by simp [s0])
        (fun x hx => Function.update_of_ne hx _ _)
    obtain ⟨he1, hrp1, hins1, hdec1, hex1, hdel1, haug1, hdef1, htr1, hst1, hmh1⟩ :=
      hdone1_spec hdone1'
    dsimp only [s0] at he1 hrp1 hins1 hdec1 hex1 hdel1 haug1 hdef1 htr1 hst1 hmh1
    dsimp only
    rw [hs1_eq]
    simp only [hdone1', ↓reduceIte]
    refine ⟨hinv1, (fun hf => by cases hf),
      (by rw [he1]; exact Nat.le_add_right _ _), hrp1,
      (by rw [hins1]; omega), (by rw [hdec1, he1]), hex1,
      (by have : (kwokAdvance
            { s0 with parentR := Function.update s0.parentR s0.rPrime (some u) }
            s0.rPrime).cost.heapDeletes ≤ s.cost.heapDeletes + 1 := hdel1
          omega),
      haug1,
      (by have : (kwokAdvance
            { s0 with parentR := Function.update s0.parentR s0.rPrime (some u) }
            s0.rPrime).cost.deferredUpdates ≤ s.cost.deferredUpdates + s.deltas.length + 2 * m :=
            hdef1
          omega),
      (fun hf => by cases hf),
      (fun _ => by
        have : (kwokAdvance
            { s0 with parentR := Function.update s0.parentR s0.rPrime (some u) }
            s0.rPrime).cost.touchedReset ≤
          s.cost.touchedReset + m + (kwokTouchedRight s).card + 1 := htr1
        omega),
      (fun hf => by cases hf), hst1,
      hmh1 ▸ le_max_left _ _⟩
  · -- `0 < s.hL u` (`main.tex:844–897`)
    have hhL_pos : 0 < s.hL u := lt_of_le_of_ne hL_nonneg (Ne.symm hhL0)
    let dVirt : WithTop α := ((s.hL u + s.sumDelta : α) : WithTop α)
    have hdVirt_gt : (s.sumDelta : WithTop α) < dVirt := by
      simp only [dVirt, WithTop.coe_lt_coe]
      exact lt_add_of_pos_left s.sumDelta hhL_pos
    let s1 : KwokBfsState m r α :=
      if dVirt < s0.slack' s0.rPrime then
        let s1a :=
          { s0 with
            slack' := Function.update s0.slack' s0.rPrime dVirt
            parentR := Function.update s0.parentR s0.rPrime (some u) }
        { s1a with rStar := if dVirt < s1a.slack' s1a.rStar then s1a.rPrime else s1a.rStar }
      else s0
    have hs1_eq : kwokStepRPrime u s = s1 := kwokStepRPrime_pos hnd hhL0
    have ⟨hs1_done, hs1_hL, hs1_hR, hs1_pairL, hs1_pairR, hs1_stageL, hs1_stageR, hs1_queue,
        hs1_heap, hs1_rPrime, hs1_deltas, hs1_sumDelta, hs1_cost⟩ :
        s1.done = false ∧ s1.hL = s.hL ∧ s1.hR = s.hR ∧ s1.pairL = s.pairL ∧
        s1.pairR = s.pairR ∧ s1.stageL = s.stageL ∧ s1.stageR = s.stageR ∧ s1.queue = s.queue ∧
        s1.heap = s.heap ∧ s1.rPrime = s.rPrime ∧ s1.deltas = s.deltas ∧
        s1.sumDelta = s.sumDelta ∧ s1.cost = s0.cost := by
      dsimp only [s1]; split_ifs <;> exact ⟨hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
    have hs1_effL : effHL s1 = effHL s := effHL_congr hs1_hL hs1_stageL hs1_deltas
    have hs1_effR : effHR s1 = effHR s := effHR_congr hs1_hR hs1_stageR hs1_deltas
    have hs1_scan : kwokScannedLeft s1 = kwokScannedLeft s := by
      ext x; simp [mem_kwokScannedLeft, hs1_stageL, hs1_queue]
    have hs1_visR : kwokVisitedRight s1 = kwokVisitedRight s := by
      ext x; simp [mem_kwokVisitedRight, hs1_stageR]
    have hs1_tm : kwokTouchedMatched s1 = kwokTouchedMatched s := by
      ext x; simp [mem_kwokTouchedMatched, hs1_pairR, hs1_stageR, hs1_heap]
    have hs1_slack_le : ∀ x, s1.slack' x ≤ s.slack' x := by
      intro x
      by_cases hlt : dVirt < s0.slack' s0.rPrime
      · have h_eq : s1.slack' x = Function.update s.slack' s.rPrime dVirt x := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
        rw [h_eq]
        by_cases hx : x = s.rPrime
        · rw [hx, Function.update_self]; exact le_of_lt hlt
        · rw [Function.update_of_ne hx]
      · have h_eq : s1.slack' x = s.slack' x := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
        rw [h_eq]
    have hs1_slack_rP_le : s1.slack' s.rPrime ≤ dVirt := by
      by_cases hlt : dVirt < s0.slack' s0.rPrime
      · have h_eq : s1.slack' s.rPrime = dVirt := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0, Function.update_self]
        rw [h_eq]
      · have h_eq : s1.slack' s.rPrime = s.slack' s.rPrime := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
        rw [h_eq]; exact le_of_not_gt hlt
    have hs1_tr_card : (kwokTouchedRight s1).card ≤ (kwokTouchedRight s).card + 1 := by
      have hsub : kwokTouchedRight s1 ⊆ insert s.rPrime (kwokTouchedRight s) := by
        intro x hx
        simp only [mem_kwokTouchedRight, hs1_stageR, Finset.mem_insert] at hx ⊢
        by_cases hxP : x = s.rPrime
        · exact Or.inl hxP
        · refine Or.inr ?_
          have hsl : s1.slack' x = s.slack' x := by
            dsimp only [s1]; split_ifs <;> simp [s0, Function.update_of_ne hxP]
          rwa [← hsl]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hs1_rStar_free : s1.pairR s1.rStar = none := by
      rw [hs1_pairR]
      dsimp only [s1]
      split_ifs
      · exact hrP_free
      · exact hs.rStar_free hnd
      · exact hs.rStar_free hnd
    have hs1_rStar_min : ∀ x, s1.pairR x = none → s1.slack' s1.rStar ≤ s1.slack' x := by
      intro x hx
      rw [hs1_pairR] at hx
      dsimp only [s1]
      split_ifs with hlt hlt_rS
      · by_cases hxP : x = s.rPrime
        · subst hxP; simp [s0]
        · simp only [s0, Function.update_self, Function.update_of_ne hxP]
          by_cases hrSP : s.rStar = s.rPrime
          · have hle := hs.rStar_min hnd x hx
            rw [hrSP] at hle
            exact (le_of_lt hlt).trans hle
          · simp only [s0, Function.update_of_ne hrSP] at hlt_rS
            exact (le_of_lt hlt_rS).trans (hs.rStar_min hnd x hx)
      · by_cases hxP : x = s.rPrime
        · subst hxP
          simp only [s0, Function.update_self]
          by_cases hrSP : s.rStar = s.rPrime
          · rw [hrSP]; simp
          · simp only [s0, Function.update_of_ne hrSP] at hlt_rS ⊢
            exact le_of_not_gt hlt_rS
        · simp only [s0, Function.update_of_ne hxP]
          by_cases hrSP : s.rStar = s.rPrime
          · rw [hrSP, Function.update_self]
            have hle := hs.rStar_min hnd x hx
            rw [hrSP] at hle
            exact (le_of_lt hlt).trans hle
          · simp only [Function.update_of_ne hrSP]
            exact hs.rStar_min hnd x hx
      · exact hs.rStar_min hnd x hx
    have hs1_heap_mem : ∀ x, x ∈ s1.heap ↔
        s1.stageR x = none ∧ (s1.pairR x).isSome = true ∧ s1.slack' x ≠ ⊤ := by
      intro x
      rw [hs1_heap, hs1_stageR, hs1_pairR, hs.heap_mem hnd x]
      by_cases hxP : x = s.rPrime
      · subst hxP; simp [hrP_free]
      · have h_eq : s1.slack' x = s.slack' x := by
          dsimp only [s1]; split_ifs <;> simp [s0, Function.update_of_ne hxP]
        rw [h_eq]
    have ht1 : KwokBfsTreeInv G0 w root origL origR s1 := by
      refine ⟨(by rw [hs1_pairL, hs1_pairR]; exact hs.mp),
        (by simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effL, hs1_effR];
            simpa [hnd] using hs.feas),
        (fun l x hlx => by
          simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effL, hs1_effR]
          rw [hs1_pairL] at hlx; simpa [hnd] using hs.tight l x hlx),
        (fun x hx => by
          simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effR]
          rw [hs1_pairR] at hx; simpa [hnd] using hs.hR_unmatched x hx),
        (fun x => by
          simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effR]
          simpa [hnd] using hs.hR_nonneg x),
        (fun l => by
          simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_effL]
          simpa [hnd] using hs.hL_nonneg l),
        (fun hf => by rw [hs1_done] at hf; cases hf),
        (fun _ => by rw [hs1_pairL, hs1_pairR]; exact hs.active_eq hnd),
        (fun _ => by rw [hs1_pairL]; exact hs.root_free hnd),
        (fun _ => by rw [hs1_stageL]; exact hs.root_vis hnd),
        (fun _ => by rw [hs1_pairR, hs1_rPrime]; exact hrP_free),
        (fun _ => hs1_rStar_free),
        (fun _ x hx => by
          rw [hs1_stageR] at hx; rw [hs1_pairR, hs1_stageL]; exact hs.visR_matched hnd x hx),
        (fun _ l hl => by
          rw [hs1_stageL] at hl; rw [hs1_pairL, hs1_stageR]
          exact hs.visL_matched_or_root hnd l hl),
        (fun _ l hl => by
          rw [hs1_stageL] at hl
          obtain ⟨es, hp, hte⟩ := hs.visL_tree hnd l hl
          have hrP_not : s.rPrime ∉ es.map Prod.snd := fun hm => by
            obtain ⟨e, he, he2⟩ := List.mem_map.mp hm
            have := (hte e he).2.2
            rw [he2, hrP_none] at this; cases this
          refine ⟨es, ?_, ?_⟩
          · rw [hs1_pairL]
            by_cases hlt : dVirt < s0.slack' s0.rPrime
            · have h_eq : s1.parentR = Function.update s.parentR s.rPrime (some u) := by
                dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
              rw [h_eq]; exact hp.update_parentR hrP_not
            · have h_eq : s1.parentR = s.parentR := by
                dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
              rw [h_eq]; exact hp
          · intro e he
            rw [hs1_effL, hs1_effR, hs1_stageL, hs1_stageR]
            exact hte e he),
        (fun _ => by rw [hs1_queue]; exact hs.queue_nodup hnd),
        (fun _ l hl => by
          rw [hs1_queue] at hl
          rw [hs1_stageL, hs1_deltas]
          exact hs.queue_stage hnd l hl),
        (fun _ l j hj => by
          rw [hs1_stageL] at hj
          rw [hs1_deltas]
          exact hs.stageL_le hnd l j hj),
        (fun _ x j hj => by
          rw [hs1_stageR] at hj
          rw [hs1_deltas]
          exact hs.stageR_le hnd x j hj),
        (fun _ => by rw [hs1_sumDelta, hs1_deltas]; exact hs.sumDelta_eq hnd),
        (by rw [hs1_deltas]; exact hs.deltas_pos),
        (fun _ => hs1_heap_mem),
        (fun _ => hs1_rStar_min)⟩
    -- Coverage set before scanning `adj u`: `{r'}` if `r' ∉ adj u`, else `∅`!
    let cov0 : Finset (Fin r) := if s.rPrime ∈ adj u then ∅ else {s.rPrime}
    have hs1_slp : s1.done = false → ∀ x, s1.stageR x = none →
        (s1.sumDelta : WithTop α) < s1.slack' x := by
      intro _ x hx
      rw [hs1_stageR] at hx; rw [hs1_sumDelta]
      by_cases hlt : dVirt < s0.slack' s0.rPrime
      · have h_eq : s1.slack' x = Function.update s.slack' s.rPrime dVirt x := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
        rw [h_eq]
        by_cases hxP : x = s.rPrime
        · rw [hxP, Function.update_self]; exact hdVirt_gt
        · rw [Function.update_of_ne hxP]; exact hs.slack'_pos hnd x hx
      · have h_eq : s1.slack' x = s.slack' x := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
        rw [h_eq]; exact hs.slack'_pos hnd x hx
    have hs1_sla : s1.done = false → ∀ x (dx : α), s1.stageR x = none →
        s1.slack' x = (dx : WithTop α) →
        (∃ y, s1.parentR x = some y ∧ (s1.stageL y).isSome = true ∧
          effHL s1 y + effHR s1 x - paddedWeight G0 w (y, x) + s1.sumDelta = dx) ∨
        (x = s1.rPrime ∧ s1.rPrime ∈ adj u ∧ dx = s1.hL u + s1.sumDelta) := by
      intro _ x dx hx hsx
      rw [hs1_stageR] at hx
      by_cases hlt : dVirt < s0.slack' s0.rPrime
      · have hs1_sl_eq : s1.slack' x = Function.update s.slack' s.rPrime dVirt x := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
        have hs1_par_eq : s1.parentR x = Function.update s.parentR s.rPrime (some u) x := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
        rw [hs1_sl_eq] at hsx
        by_cases hxP : x = s.rPrime
        · subst hxP
          simp only [Function.update_self, dVirt, WithTop.coe_eq_coe] at hsx
          by_cases hrP_adj : s.rPrime ∈ adj u
          · exact Or.inr ⟨by rw [hs1_rPrime], by rw [hs1_rPrime]; exact hrP_adj,
              by rw [hs1_hL, hs1_sumDelta]; exact hsx.symm⟩
          · have hG0_f : G0 (u, s.rPrime) = false :=
              Bool.eq_false_iff.mpr fun ht => hrP_adj ((hadj_iff u s.rPrime).mpr ht)
            have hwPad_0 : paddedWeight G0 w (u, s.rPrime) = 0 :=
              paddedWeight_eq_zero_of_not_posEdges
                (Bool.eq_false_iff.mpr fun ht => by
                  have := (posEdges_eq_true_iff.mp ht).1; rw [hG0_f] at this; cases this)
            refine Or.inl ⟨u, by rw [hs1_par_eq]; simp, by rw [hs1_stageL]; exact hu_vis, ?_⟩
            rw [hs1_effL, hs1_effR, hs1_sumDelta, heff_u, heff_rP, hwPad_0, add_zero, sub_zero]
            exact hsx
        · simp only [Function.update_of_ne hxP] at hsx
          obtain ⟨y, hyp, hyv, hyd⟩ := hs.slack'_attained hnd x dx hx hsx
          exact Or.inl ⟨y, by rw [hs1_par_eq, Function.update_of_ne hxP]; exact hyp,
            by rw [hs1_stageL]; exact hyv, by rw [hs1_effL, hs1_effR, hs1_sumDelta]; exact hyd⟩
      · have hs1_sl_eq : s1.slack' x = s.slack' x := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
        have hs1_par_eq : s1.parentR x = s.parentR x := by
          dsimp only [s1]; simp only [hlt, ↓reduceIte, s0]
        rw [hs1_sl_eq] at hsx
        obtain ⟨y, hyp, hyv, hyd⟩ := hs.slack'_attained hnd x dx hx hsx
        exact Or.inl ⟨y, by rw [hs1_par_eq]; exact hyp,
          by rw [hs1_stageL]; exact hyv, by rw [hs1_effL, hs1_effR, hs1_sumDelta]; exact hyd⟩
    have hs1_sls : s1.done = false → ∀ x, (s1.stageL x).isSome = true → x ∉ s1.queue →
        ∀ y, s1.stageR y = none → (y = s1.rPrime ∨ y ∈ adj x) →
          s1.slack' y ≤
            (↑(effHL s1 x + effHR s1 y - paddedWeight G0 w (x, y) + s1.sumDelta) : WithTop α) := by
      intro _ x hx hxnot y hy hy_adj
      rw [hs1_stageL] at hx; rw [hs1_queue] at hxnot; rw [hs1_stageR] at hy
      rw [hs1_rPrime] at hy_adj; rw [hs1_effL, hs1_effR, hs1_sumDelta]
      exact (hs1_slack_le y).trans (hs.slack'_le_scanned hnd x hx hxnot y hy hy_adj)
    have hs1_cov0 : s1.done = false → ∀ x ∈ cov0, s1.stageR x = none →
        s1.slack' x ≤
          (↑(effHL s1 u + effHR s1 x - paddedWeight G0 w (u, x) + s1.sumDelta) : WithTop α) := by
      intro _ x hx _
      dsimp only [cov0] at hx
      split_ifs at hx with hrP_adj
      · simp at hx
      · rw [Finset.mem_singleton.mp hx]
        have hG0_f : G0 (u, s.rPrime) = false :=
          Bool.eq_false_iff.mpr fun ht => hrP_adj ((hadj_iff u s.rPrime).mpr ht)
        have hwPad_0 : paddedWeight G0 w (u, s.rPrime) = 0 :=
          paddedWeight_eq_zero_of_not_posEdges
            (Bool.eq_false_iff.mpr fun ht => by
              have := (posEdges_eq_true_iff.mp ht).1; rw [hG0_f] at this; cases this)
        rw [hs1_effL, hs1_effR, hs1_sumDelta, heff_u, heff_rP, hwPad_0, add_zero, sub_zero]
        exact hs1_slack_rP_le
    obtain ⟨hinv', hact', he', hrp', hins', hdec', hex', hdel', haug', hdef', htr_le',
      htr_done', htr_nd', _, hst', hmh'⟩ :=
      kwokScanAdj_spec_aux hadj_iff hw_pos (adj u) s1 (hadj_nodup u) (fun _ h => h) ht1
        hs1_slp hs1_sla hs1_sls (fun _ => by rw [hs1_queue]; exact hhead) cov0 hs1_cov0
    dsimp only
    simp only [hs1_eq, hs1_done, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hinv', fun hnd' => ?_, ?_, by rw [hrp', hs1_cost], ?_, ?_,
      by rw [hex', hs1_cost], ?_, ?_, ?_, ?_, ?_, ?_, by rw [hst', hs1_cost],
      by rw [hs1_cost] at hmh'; exact hmh'⟩
    · obtain ⟨hscan', htm', heL', heR', hrP', hd', hsd', hhd', hvL', hvR', _, hcov'⟩ := hact' hnd'
      refine ⟨hscan'.trans hs1_scan, hs1_tm ▸ htm', heL'.trans hs1_effL, heR'.trans hs1_effR,
        hrP'.trans hs1_rPrime, hd'.trans hs1_deltas, hsd'.trans hs1_sumDelta, hhd',
        fun x hx => hvL' x (hs1_stageL.symm ▸ hx), fun x hx => hvR' x (hs1_stageR.symm ▸ hx),
        fun v hv hv_adj => ?_⟩
      rcases hv_adj with rfl | hv_in
      · rw [hrP', hs1_rPrime] at hv ⊢
        by_cases hrP_in : s.rPrime ∈ adj u
        · exact hcov' s.rPrime (Or.inr hrP_in) hv
        · exact hcov' s.rPrime (Or.inl (by simp [cov0, hrP_in])) hv
      · exact hcov' v (Or.inr hv_in) hv
    · rw [hs1_cost] at he'; exact he'
    · simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, hs1_cost, hs1_tm] at hins' ⊢
      exact hins'
    · rw [hs1_cost] at hdec'; exact hdec'
    · simp only [hs1_done, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true, hs1_cost,
        hs1_visR] at hdel' ⊢
      exact hdel'
    · simp only [hs1_done, Bool.not_false, Bool.and_true, hs1_cost] at haug' ⊢; exact haug'
    · simp only [hs1_done, Bool.not_false, Bool.and_true, hs1_cost, hs1_deltas] at hdef' ⊢
      exact hdef'
    · intro hnd'
      have := htr_le' hnd'
      have hs1_edge : s1.cost.edgeScans = s.cost.edgeScans := by rw [hs1_cost]
      rw [hs1_edge] at this
      omega
    · intro ht'
      have := htr_done' ht' hs1_done
      have hs1_rst : s1.cost.touchedReset = s.cost.touchedReset := by rw [hs1_cost]
      rw [hs1_rst] at this
      omega
    · intro hnd'
      exact (htr_nd' hnd').trans (by rw [hs1_cost])

/-- Specification of `kwokDrainQueue`: drains `Q` completely (or terminates with `done = true`)
while scanning each left vertex `u ∈ T.L` at most once. -/
theorem kwokDrainQueue_spec {G0 : Fin m × Fin r → Bool} {adj : Fin m → List (Fin r)}
    {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    (hadj_iff : ∀ l v, v ∈ adj l ↔ G0 (l, v) = true)
    (hadj_nodup : ∀ l, (adj l).Nodup)
    (hw_pos : ∀ l v, G0 (l, v) = true → 0 < w (l, v))
    (fuel : ℕ) :
    ∀ (s : KwokBfsState m r α),
      KwokBfsInv G0 adj w root origL origR s →
      m - (kwokScannedLeft s).card ≤ fuel →
      let s' := kwokDrainQueue adj w fuel s
      KwokBfsInv G0 adj w root origL origR s' ∧
      (s'.done = false →
        s'.queue = [] ∧
        kwokScannedLeft s ⊆ kwokScannedLeft s' ∧
        kwokTouchedMatched s ⊆ kwokTouchedMatched s' ∧
        (kwokVisitedRight s).card ≤ (kwokVisitedRight s').card ∧
        effHL s' = effHL s ∧ effHR s' = effHR s ∧
        s'.rPrime = s.rPrime ∧ s'.deltas = s.deltas ∧ s'.sumDelta = s.sumDelta ∧
        s'.cost.edgeScans + ∑ l ∈ Finset.univ \ kwokScannedLeft s', (adj l).length ≤
          s.cost.edgeScans + ∑ l ∈ Finset.univ \ kwokScannedLeft s, (adj l).length ∧
        s'.cost.rPrimeChecks + (m - (kwokScannedLeft s').card) ≤
          s.cost.rPrimeChecks + (m - (kwokScannedLeft s).card)) ∧
      s'.cost.edgeScans ≤
        s.cost.edgeScans + ∑ l ∈ Finset.univ \ kwokScannedLeft s, (adj l).length ∧
      s'.cost.rPrimeChecks ≤ s.cost.rPrimeChecks + (m - (kwokScannedLeft s).card) ∧
      s'.cost.heapInserts + (if s'.done then 0 else m - (kwokTouchedMatched s').card) ≤
        s.cost.heapInserts + (if s.done then 0 else m - (kwokTouchedMatched s).card) ∧
      s'.cost.heapDecKeys + s.cost.edgeScans ≤ s.cost.heapDecKeys + s'.cost.edgeScans ∧
      s'.cost.heapExtractMins = s.cost.heapExtractMins ∧
      s'.cost.heapDeletes + (if s'.done then 0 else m - (kwokVisitedRight s').card) ≤
        s.cost.heapDeletes + (if s.done then 0 else m - (kwokVisitedRight s).card) +
          (if s'.done && !s.done then 1 else 0) ∧
      s'.cost.augSteps ≤ s.cost.augSteps + (if s'.done && !s.done then m else 0) ∧
      s'.cost.deferredUpdates ≤ s.cost.deferredUpdates +
        (if s'.done && !s.done then s.deltas.length + 2 * m else 0) ∧
      (s'.done = false →
        (kwokTouchedRight s').card + s.cost.edgeScans + s.cost.rPrimeChecks ≤
          (kwokTouchedRight s).card + s'.cost.edgeScans + s'.cost.rPrimeChecks) ∧
      (s'.done = true → s.done = false →
        s'.cost.touchedReset ≤ s.cost.touchedReset + m + (kwokTouchedRight s).card +
          (∑ l ∈ Finset.univ \ kwokScannedLeft s, (adj l).length) +
          (m - (kwokScannedLeft s).card) + 1) ∧
      (s'.done = false → s'.cost.touchedReset = s.cost.touchedReset) ∧
      (s.done = true → s'.cost.touchedReset = s.cost.touchedReset) ∧
      s'.cost.stages = s.cost.stages ∧
      s'.cost.maxHeapSize ≤ max s.cost.maxHeapSize m := by
  induction fuel with
  | zero =>
    intro s hs hfuel
    dsimp only
    rw [kwokDrainQueue_zero]
    by_cases hdone : s.done = true
    · exact ⟨hs, (fun hf => by rw [hdone] at hf; cases hf), by omega, by omega, le_rfl, le_rfl,
        rfl, by simp [hdone], by simp [hdone], by simp [hdone],
        fun _ => le_rfl, (fun _ hf => by rw [hdone] at hf; cases hf),
        fun _ => rfl, fun _ => rfl, rfl, le_max_left _ _⟩
    · have hnd := Bool.eq_false_iff.mpr hdone
      have hcard_eq : (kwokScannedLeft s).card = m := by
        have := card_kwokScannedLeft_le s; omega
      have huniv : kwokScannedLeft s = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard_eq)
      have hq_nil : s.queue = [] := by
        cases hq : s.queue with
        | nil => rfl
        | cons u qs =>
          have hu_in : u ∈ kwokScannedLeft s := huniv ▸ Finset.mem_univ u
          exact absurd (hq ▸ List.mem_cons_self) (mem_kwokScannedLeft.mp hu_in).2
      exact ⟨hs, fun _ => ⟨hq_nil, Subset.rfl, Subset.rfl, le_rfl, rfl, rfl, rfl, rfl, rfl,
        le_rfl, le_rfl⟩, by omega, by omega, le_rfl, le_rfl, rfl, by simp [hnd], by simp [hnd],
        by simp [hnd], fun _ => le_rfl, (fun h1 h2 => by rw [h2] at h1; cases h1),
        fun _ => rfl, fun _ => rfl, rfl, le_max_left _ _⟩
  | succ k ih =>
    intro s hs hfuel
    by_cases hdone : s.done = true
    · rw [kwokDrainQueue_succ_done hdone]
      exact ⟨hs, (fun hf => by rw [hdone] at hf; cases hf), by omega, by omega, le_rfl, le_rfl,
        rfl, by simp [hdone], by simp [hdone], by simp [hdone],
        fun _ => le_rfl, (fun _ hf => by rw [hdone] at hf; cases hf),
        fun _ => rfl, fun _ => rfl, rfl, le_max_left _ _⟩
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      cases hq : s.queue with
      | nil =>
        rw [kwokDrainQueue_succ_nil hnd hq]
        exact ⟨hs, fun _ => ⟨hq, Subset.rfl, Subset.rfl, le_rfl, rfl, rfl, rfl, rfl, rfl,
          le_rfl, le_rfl⟩, by omega, by omega, le_rfl, le_rfl, rfl, by simp [hnd], by simp [hnd],
          by simp [hnd], fun _ => le_rfl, (fun h1 h2 => by rw [h2] at h1; cases h1),
          fun _ => rfl, fun _ => rfl, rfl, le_max_left _ _⟩
      | cons u qs =>
        have hhead : s.queue.head? = some u := by simp [hq]
        have hu_not_scan : u ∉ kwokScannedLeft s := by
          simp [mem_kwokScannedLeft, hq]
        have hu_in_rem : u ∈ Finset.univ \ kwokScannedLeft s :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu_not_scan⟩
        have hcard_lt : (kwokScannedLeft s).card < m := by
          have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr
            (fun (h : kwokScannedLeft s = Finset.univ) => hu_not_scan (h ▸ Finset.mem_univ u)))
          simpa only [Finset.card_univ, Fintype.card_fin] using h
        have hsum_split : ∑ l ∈ Finset.univ \ kwokScannedLeft s, (adj l).length =
            (adj u).length + ∑ l ∈ (Finset.univ \ kwokScannedLeft s).erase u, (adj l).length :=
          (Finset.add_sum_erase _ _ hu_in_rem).symm
        obtain ⟨hinv2, hact2, he2, hrp2, hins2, hdec2, hex2, hdel2, haug2, hdef2, htr2_le,
          htr2_done, htr2_nd, hst2, hmh2⟩ :=
          kwokProcessRow_spec hadj_iff hadj_nodup hw_pos hs hnd hhead
        set s1 := kwokStepRPrime u s
        set s2 := if s1.done then s1 else kwokScanAdj w u (adj u) s1
        by_cases hdone2 : s2.done = true
        · have hstep : kwokDrainQueue adj w (k + 1) s = s2 := by
            rw [kwokDrainQueue_succ_cons hnd hq]
            change (if s1.done = true then s1
              else if (kwokScanAdj w u (adj u) s1).done = true then kwokScanAdj w u (adj u) s1
              else kwokDrainQueue adj w k { kwokScanAdj w u (adj u) s1 with
                queue := (kwokScanAdj w u (adj u) s1).queue.tail }) = s2
            by_cases hdone1 : s1.done = true
            · simp only [s2, hdone1, ↓reduceIte]
            · have hnd1 : s1.done = false := Bool.eq_false_iff.mpr hdone1
              have hdone2' : (kwokScanAdj w u (adj u) s1).done = true := by
                simpa [s2, hnd1] using hdone2
              simp only [s2, hnd1, Bool.false_eq_true, ↓reduceIte, hdone2']
          rw [hstep]
          refine ⟨hinv2, (fun hf => by rw [hdone2] at hf; cases hf),
            by omega, by omega, by simpa [hnd] using hins2, hdec2, hex2,
            by simpa [hnd, hdone2] using hdel2, by simpa [hnd, hdone2] using haug2,
            by simpa [hnd, hdone2] using hdef2,
            (fun hf => by rw [hdone2] at hf; cases hf),
            (fun _ _ => by have := htr2_done hdone2; omega),
            (fun hf => by rw [hdone2] at hf; cases hf),
            (fun ht => by rw [hnd] at ht; cases ht), hst2, hmh2⟩
        · have hnd2 : s2.done = false := Bool.eq_false_iff.mpr hdone2
          have hnd1 : s1.done = false := by
            by_contra h1
            have ht1 : s1.done = true := Bool.eq_true_of_not_eq_false h1
            have : s2.done = true := by simp [s2, ht1]
            rw [this] at hnd2; cases hnd2
          have hstep : kwokDrainQueue adj w (k + 1) s =
              kwokDrainQueue adj w k { s2 with queue := s2.queue.tail } := by
            rw [kwokDrainQueue_succ_cons hnd hq]
            change (if s1.done = true then s1
              else if (kwokScanAdj w u (adj u) s1).done = true then kwokScanAdj w u (adj u) s1
              else kwokDrainQueue adj w k { kwokScanAdj w u (adj u) s1 with
                queue := (kwokScanAdj w u (adj u) s1).queue.tail }) = _
            have hnd2' : (kwokScanAdj w u (adj u) s1).done = false := by
              simpa [s2, hnd1] using hnd2
            simp only [s2, hnd1, Bool.false_eq_true, ↓reduceIte]
            split_ifs with h2'
            · exact absurd h2' (by rw [hnd2']; decide)
            · rfl
          rw [hstep]
          obtain ⟨hscan2, htm2, heL2, heR2, hrP2, hd2, hsd2, hhead2, hvL2, hvR2, hcov2⟩ :=
            hact2 hnd2
          obtain ⟨qs2, hq2⟩ : ∃ qs2, s2.queue = u :: qs2 := by
            cases hq' : s2.queue with
            | nil => rw [hq'] at hhead2; cases hhead2
            | cons a as => rw [hq'] at hhead2; exact ⟨as, by simp [Option.some.inj hhead2]⟩
          have hu_not_qs2 : u ∉ qs2 := (List.nodup_cons.mp (hq2 ▸ hinv2.queue_nodup hnd2)).1
          have hqs2_nodup : qs2.Nodup := (List.nodup_cons.mp (hq2 ▸ hinv2.queue_nodup hnd2)).2
          have hu_vis2 : (s2.stageL u).isSome = true := by
            have := hinv2.queue_stage hnd2 u (hq2 ▸ List.mem_cons_self); simp [this]
          set s3 : KwokBfsState m r α := { s2 with queue := s2.queue.tail }
          have hs3_cost : s3.cost = s2.cost := rfl
          have hs3_done : s3.done = false := hnd2
          have hs3_deltas : s3.deltas = s2.deltas := rfl
          have hs3_tm : kwokTouchedMatched s3 = kwokTouchedMatched s2 := rfl
          have hs3_vr : kwokVisitedRight s3 = kwokVisitedRight s2 := rfl
          have hs3_tr : kwokTouchedRight s3 = kwokTouchedRight s2 := rfl
          have hs3_queue : s3.queue = qs2 := by simp [s3, hq2]
          have hs3_inv : KwokBfsInv G0 adj w root origL origR s3 := by
            refine ⟨⟨hinv2.mp, hinv2.feas, hinv2.tight, hinv2.hR_unmatched, hinv2.hR_nonneg,
              hinv2.hL_nonneg, hinv2.done_grow, hinv2.active_eq, hinv2.root_free, hinv2.root_vis,
              hinv2.rPrime_free, hinv2.rStar_free, hinv2.visR_matched, hinv2.visL_matched_or_root,
              hinv2.visL_tree, (fun _ => hs3_queue ▸ hqs2_nodup),
              (fun hnd3 x hx =>
                hinv2.queue_stage hnd3 x (hq2 ▸ List.mem_cons_of_mem _ (hs3_queue ▸ hx))),
              hinv2.stageL_le, hinv2.stageR_le, hinv2.sumDelta_eq, hinv2.deltas_pos,
              hinv2.heap_mem, hinv2.rStar_min⟩,
              hinv2.slack'_pos, hinv2.slack'_attained, ?_⟩
            intro hnd3 x hx hxnot v hv hv_adj
            by_cases hxu : x = u
            · subst hxu; exact hcov2 v hv hv_adj
            · apply hinv2.slack'_le_scanned hnd3 x hx _ v hv hv_adj
              rw [hq2, List.mem_cons]; push Not; exact ⟨hxu, hs3_queue ▸ hxnot⟩
          have hscan3 : kwokScannedLeft s3 = insert u (kwokScannedLeft s) := by
            rw [← hscan2]
            ext x
            simp only [mem_kwokScannedLeft, s3, Finset.mem_insert, hq2, List.mem_cons]
            by_cases hxu : x = u
            · subst hxu; simp [hu_vis2, hu_not_qs2]
            · simp [hxu]
          have hcard3 : (kwokScannedLeft s3).card = (kwokScannedLeft s).card + 1 := by
            rw [hscan3, Finset.card_insert_of_notMem hu_not_scan]
          have hrem3 : Finset.univ \ kwokScannedLeft s3 =
              (Finset.univ \ kwokScannedLeft s).erase u := by
            rw [hscan3]; ext x; simp
          have hvr2_le : (kwokVisitedRight s).card ≤ (kwokVisitedRight s3).card :=
            Finset.card_le_card fun x hx => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hvR2 x (Finset.mem_filter.mp hx).2⟩
          obtain ⟨hinv', hact', he', hrp', hins', hdec', hex', hdel', haug', hdef', htr_le',
            htr_done', htr_nd', _, hst', hmh'⟩ := ih s3 hs3_inv (by omega)
          have htr2_le' : (kwokTouchedRight s2).card + s.cost.edgeScans ≤
              (kwokTouchedRight s).card + 1 + s2.cost.edgeScans := htr2_le hnd2
          rw [hs3_cost] at he' hrp' hins' hdec' hex' hdel' haug' hdef'
          rw [hs3_cost] at htr_le' htr_done' htr_nd' hst' hmh'
          rw [hs3_tr] at htr_le' htr_done'
          rw [hs3_tm] at hins'
          rw [hs3_vr] at hdel'
          rw [hs3_deltas] at hdef'
          refine ⟨hinv', fun hnd' => ?_, ?_, ?_, ?_, ?_, hex'.trans hex2, ?_, ?_, ?_, ?_, ?_,
            (fun hnd' => (htr_nd' hnd').trans (htr2_nd hnd2)),
            (fun ht => by rw [hnd] at ht; cases ht), hst'.trans hst2, ?_⟩
          · obtain ⟨hq', hsc', htm', hvr', heL', heR', hrP', hd', hsd', he_tel', hrp_tel'⟩ :=
              hact' hnd'
            refine ⟨hq', (hscan3 ▸ Finset.subset_insert _ _).trans hsc', htm2.trans htm',
              hvr2_le.trans hvr', heL'.trans heL2, heR'.trans heR2, hrP'.trans hrP2,
              hd'.trans hd2, hsd'.trans hsd2, ?_, ?_⟩
            · rw [hrem3, hs3_cost] at he_tel'; omega
            · rw [hs3_cost] at hrp_tel'; omega
          · rw [hrem3] at he'; omega
          · omega
          · simp only [hs3_done, hnd2, hnd, Bool.false_eq_true, ↓reduceIte] at hins' hins2 ⊢
            exact hins'.trans hins2
          · omega
          · simp only [hs3_done, hnd2, hnd, Bool.false_eq_true, ↓reduceIte,
              Bool.not_false] at hdel' hdel2 ⊢
            omega
          · simp only [hs3_done, hnd, Bool.not_false] at haug' haug2 ⊢
            have haug2' : s2.cost.augSteps ≤ s.cost.augSteps := by
              simpa [hnd2] using haug2
            omega
          · simp only [hs3_done, hnd, Bool.not_false, hd2] at hdef' hdef2 ⊢
            have hdef2' : s2.cost.deferredUpdates ≤ s.cost.deferredUpdates := by
              simpa [hnd2] using hdef2
            omega
          · intro hnd'
            have := htr_le' hnd'
            omega
          · intro ht' _
            have := htr_done' ht' hs3_done
            rw [hrem3, hcard3, htr2_nd hnd2] at this
            omega
          · exact hmh'.trans (max_le hmh2 (le_max_right _ _))

end KwokDrainProofs

end Papers.arxiv_2502_20889
