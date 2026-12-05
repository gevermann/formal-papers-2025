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

public import Papers.arxiv_2502_20889.HungarianBfs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Dual-Adjustment and BFS Phase Specification (`arXiv:2502.20889`)

Executable dual-adjustment loop (`minUnvisitedSlack`, `bfsAdvanceZeroSlack`, `bfsDualAdjust`,
`bfsLoop`, `runBfsPhase`) and full phase correctness and cost specifications for Shawxing Kwok,
*A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite Graphs*
(`arXiv:2502.20889`, `main.tex:450–556, 609`).

## Main definitions

* `minUnvisitedSlack`, `subWithTop`: minimum unvisited right-vertex slack and `WithTop` shift.
* `bfsAdvanceZeroSlack`, `bfsDualAdjust`, `bfsLoop`, `runBfsPhase`: Section 3.2 dual adjustment
  and full BFS phase.

## Main results

* `runBfsPhase_spec`: full BFS phase postcondition (**Lemma 3.1.1**, **Corollaries 3.1.4–3.1.5**,
  and **Section 3.4** per-phase cost bounds).
* `runBfsPhase_zeroRow_cost`: **Section 3.4** fast virtual-row termination with `≤ r` edge scans
  and `0` dual adjustments (`main.tex:609`).
-/

public section

namespace Papers.arxiv_2502_20889

open Finset
open Cslib.Algorithms.Lean.MaxFlow

section PhaseAlgorithm

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Minimum slack `δ = min { r.slack : r ∈ R - T.R }` (`main.tex:491`). -/
@[expose] def minUnvisitedSlack (s : BfsState m r α) : WithTop α :=
  (List.finRange r).foldl (fun acc v => if s.visR v then acc else min acc (s.slack v)) ⊤

/-- Subtract `δ` from a `WithTop α` value. -/
@[expose] def subWithTop (x : WithTop α) (δ : α) : WithTop α :=
  match x with
  | ⊤ => ⊤
  | (a : α) => ((a - δ : α) : WithTop α)

/-- Post-dual-update `Advance` scan (`main.tex:511–517`): advance every unvisited `v` with
`v.slack = 0`. -/
@[expose] def bfsAdvanceZeroSlack : List (Fin r) → BfsState m r α → BfsState m r α
  | [], s => s
  | v :: vs, s =>
    if s.done then s
    else if !s.visR v && decide (s.slack v = ((0 : α) : WithTop α)) then
      let s1 := bfsAdvance s v
      if s1.done then s1 else bfsAdvanceZeroSlack vs s1
    else
      bfsAdvanceZeroSlack vs s

/-- Dual adjustment step (`main.tex:487–517`). -/
@[expose] def bfsDualAdjust (s : BfsState m r α) : BfsState m r α :=
  match minUnvisitedSlack s with
  | ⊤ => s
  | (δ : α) =>
    let s1 : BfsState m r α :=
      { s with
        hL := fun l => if s.visL l then s.hL l - δ else s.hL l
        hR := fun v => if s.visR v then s.hR v + δ else s.hR v
        slack := fun v => if s.visR v then s.slack v else subWithTop (s.slack v) δ
        cost :=
          { s.cost with
            dualAdjusts := s.cost.dualAdjusts + 1
            dualWork := s.cost.dualWork + m + r } }
    bfsAdvanceZeroSlack (List.finRange r) s1

/-- Outer `While true` loop of `BFS` (`main.tex:454–518`). -/
@[expose] def bfsLoop (w : Fin m × Fin r → α) : ℕ → BfsState m r α → BfsState m r α
  | 0, s => s
  | fuel + 1, s =>
    if s.done then s
    else
      let s1 := bfsDrainQueue w m s
      if s1.done then s1
      else bfsLoop w fuel (bfsDualAdjust s1)

/-- Initialize and run one `BFS` phase from unmatched `root` (`main.tex:418–430`). -/
@[expose] def runBfsPhase (w : Fin m × Fin r → α) (hL : Fin m → α) (hR : Fin r → α)
    (pairL : Fin m → Option (Fin r)) (pairR : Fin r → Option (Fin m))
    (cost : HungarianCost) (root : Fin m) : BfsState m r α :=
  let init : BfsState m r α :=
    { hL := hL
      hR := hR
      pairL := pairL
      pairR := pairR
      visL := fun l => decide (l = root)
      visR := fun _ => false
      queue := [root]
      parentR := fun _ => none
      slack := fun _ => ⊤
      done := false
      cost := cost }
  bfsLoop w m init

end PhaseAlgorithm

/-! ### Dual Adjustment and Full BFS Phase Proofs -/

section BfsPhaseProofs

variable {m r : ℕ} {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

omit [AddCommGroup α] [IsOrderedAddMonoid α] in
private theorem minUnvisitedSlack_spec (s : BfsState m r α) :
    (∀ v, s.visR v = false → minUnvisitedSlack s ≤ s.slack v) ∧
    (minUnvisitedSlack s = ⊤ ∨
      ∃ v, s.visR v = false ∧ minUnvisitedSlack s = s.slack v) := by
  have hfold : ∀ (vs : List (Fin r)) (acc : WithTop α),
      (acc = ⊤ ∨ ∃ v, s.visR v = false ∧ acc = s.slack v) →
      let res := vs.foldl (fun a v => if s.visR v then a else min a (s.slack v)) acc
      res ≤ acc ∧
      (∀ v ∈ vs, s.visR v = false → res ≤ s.slack v) ∧
      (res = ⊤ ∨ ∃ v, s.visR v = false ∧ res = s.slack v) := by
    intro vs
    induction vs with
    | nil =>
      intro acc hacc
      exact ⟨le_rfl, fun _ hv => by simp at hv, hacc⟩
    | cons v vs ih =>
      intro acc hacc
      dsimp only [List.foldl_cons]
      by_cases hv : s.visR v = true
      · simp only [hv, ↓reduceIte]
        obtain ⟨hle, hmem, hex⟩ := ih acc hacc
        refine ⟨hle, fun x hx hxr => ?_, hex⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [hv] at hxr; cases hxr
        · exact hmem x hx' hxr
      · have hvf : s.visR v = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte]
        have hacc' : min acc (s.slack v) = ⊤ ∨
            ∃ w, s.visR w = false ∧ min acc (s.slack v) = s.slack w := by
          rcases le_total acc (s.slack v) with h | h
          · rw [min_eq_left h]; exact hacc
          · rw [min_eq_right h]; exact Or.inr ⟨v, hvf, rfl⟩
        obtain ⟨hle, hmem, hex⟩ := ih (min acc (s.slack v)) hacc'
        refine ⟨hle.trans (min_le_left _ _), fun x hx hxr => ?_, hex⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hle.trans (min_le_right _ _)
        · exact hmem x hx' hxr
  obtain ⟨_, hmem, hex⟩ := hfold (List.finRange r) ⊤ (Or.inl rfl)
  exact ⟨fun v hv => hmem v (List.mem_finRange v) hv, hex⟩

private theorem bfsAdvanceZeroSlack_spec {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    (vs : List (Fin r)) :
    ∀ (s : BfsState m r α),
      MatchingPair s.pairL s.pairR →
      IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) w s.hL s.hR →
      (∀ l v, s.pairL l = some v → w (l, v) = s.hL l + s.hR v) →
      (∀ v, s.pairR v = none → s.hR v = 0) →
      (∀ v, 0 ≤ s.hR v) →
      (∀ l, s.pairL l = none → (s.done = false → l ≠ root) → s.hL l = initLabelL w l) →
      (s.done = true →
        matchedLeft (pairToMatching s.pairL) = insert root (matchedLeft (pairToMatching origL)) ∧
        matchedRight (pairToMatching origL) ⊆ matchedRight (pairToMatching s.pairL) ∧
        (pairToMatching s.pairL).card = (pairToMatching origL).card + 1) →
      (s.done = false → s.pairL = origL ∧ s.pairR = origR) →
      (s.done = false → s.pairL root = none) →
      (s.done = false → s.visL root = true) →
      (s.done = false → ∀ v, s.visR v = true → ∃ l, s.pairR v = some l ∧ s.visL l = true) →
      (s.done = false → ∀ l, s.visL l = true →
        l = root ∨ ∃ v, s.pairL l = some v ∧ s.visR v = true) →
      (s.done = false → ∀ l, s.visL l = true →
        ∃ es, TreePath root s.pairL s.parentR l es ∧
          (∀ e ∈ es, w e = s.hL e.1 + s.hR e.2 ∧ s.visL e.1 = true ∧ s.visR e.2 = true)) →
      (s.done = false → s.queue.Nodup) →
      (s.done = false → ∀ l ∈ s.queue, s.visL l = true) →
      (s.done = false → ∀ v, s.visR v = false → ((0 : α) : WithTop α) ≤ s.slack v) →
      (s.done = false → ∀ v, v ∉ vs → s.visR v = false → ((0 : α) : WithTop α) < s.slack v) →
      (s.done = false → ∀ v (d : α), s.visR v = false → s.slack v = (d : WithTop α) →
        ∃ u, s.parentR v = some u ∧ s.visL u = true ∧ s.hL u + s.hR v - w (u, v) = d) →
      (s.done = false → ∀ u, s.visL u = true → u ∉ s.queue →
        ∀ v, s.visR v = false → s.slack v ≤ (↑(s.hL u + s.hR v - w (u, v)) : WithTop α)) →
      let s' := bfsAdvanceZeroSlack vs s
      BfsInv w root origL origR s' ∧
      (s'.done = false →
        scannedLeft s' = scannedLeft s ∧
        (visitedRight s).card ≤ (visitedRight s').card ∧
        ((∃ v ∈ vs, s.visR v = false ∧ s.slack v = ((0 : α) : WithTop α)) →
          (visitedRight s).card < (visitedRight s').card)) ∧
      s'.cost.edgeScans = s.cost.edgeScans ∧
      s'.cost.dualAdjusts = s.cost.dualAdjusts ∧
      s'.cost.dualWork = s.cost.dualWork ∧
      s'.cost.augSteps ≤ s.cost.augSteps + (if s'.done && !s.done then m else 0) := by
  induction vs with
  | nil =>
    intro s hmp hfeas htight hRu hRn hLu hdg hae hrf hrv hvRm hvLm hvLt hqn hqv hsl0 hslp hsla hsls
    refine ⟨⟨hmp, hfeas, htight, hRu, hRn, hLu, hdg, hae, hrf, hrv, hvRm, hvLm, hvLt, hqn, hqv,
      fun hnd v hv => hslp hnd v (by simp) hv, hsla, hsls⟩,
      fun _ => ⟨rfl, le_rfl, fun ⟨_, hmem, _⟩ => by simp at hmem⟩, rfl, rfl, rfl,
      by simp [bfsAdvanceZeroSlack]⟩
  | cons v vs ih =>
    intro s hmp hfeas htight hRu hRn hLu hdg hae hrf hrv hvRm hvLm hvLt hqn hqv hsl0 hslp hsla hsls
    by_cases hdone : s.done = true
    · have hstep : bfsAdvanceZeroSlack (v :: vs) s = s := by
        conv_lhs => unfold bfsAdvanceZeroSlack
        simp only [hdone, ↓reduceIte]
      rw [hstep]
      have hs : BfsInv w root origL origR s :=
        ⟨hmp, hfeas, htight, hRu, hRn, hLu, hdg, hae, hrf, hrv, hvRm, hvLm, hvLt, hqn, hqv,
         (fun hf => by rw [hdone] at hf; cases hf), hsla, hsls⟩
      refine ⟨hs, (fun hf => by rw [hdone] at hf; cases hf),
        rfl, rfl, rfl, by simp [hdone]⟩
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      by_cases hcond : (!s.visR v && decide (s.slack v = ((0 : α) : WithTop α))) = true
      · have ⟨hv_false, hv_zero⟩ : s.visR v = false ∧ s.slack v = ((0 : α) : WithTop α) := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          exact hcond
        obtain ⟨u, hpar_v, hu_vis, hd0⟩ := hsla hnd v 0 hv_false hv_zero
        have htight_uv : w (u, v) = s.hL u + s.hR v := (sub_eq_zero.mp hd0).symm
        have hs_tree : BfsTreeInv w root origL origR s :=
          ⟨hmp, hfeas, htight, hRu, hRn, hLu, hdg, hae, hrf, hrv, hvRm, hvLm, hvLt, hqn, hqv⟩
        obtain ⟨hs1_tree, hact1, hdone1_spec⟩ :=
          bfsAdvance_spec_tree hs_tree hnd hu_vis hv_false htight_uv
            (par' := s.parentR) hpar_v (fun _ _ => rfl)
        set s1 := bfsAdvance s v
        by_cases hdone1 : s1.done = true
        · have hstep : bfsAdvanceZeroSlack (v :: vs) s = s1 := by
            conv_lhs => unfold bfsAdvanceZeroSlack
            simp only [hnd, Bool.false_eq_true, ↓reduceIte, hcond]
            change (if s1.done = true then s1 else bfsAdvanceZeroSlack vs s1) = s1
            simp only [hdone1, ↓reduceIte]
          rw [hstep]
          obtain ⟨he1, hda1, hdw1, haug1⟩ := hdone1_spec hdone1
          have hs1 : BfsInv w root origL origR s1 :=
            ⟨hs1_tree.mp, hs1_tree.feas, hs1_tree.tight, hs1_tree.hR_unmatched,
             hs1_tree.hR_nonneg, hs1_tree.hL_unmatched, hs1_tree.done_grow,
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf),
             (fun hf => by rw [hdone1] at hf; cases hf)⟩
          refine ⟨hs1, (fun hf => by rw [hdone1] at hf; cases hf), he1, hda1, hdw1, ?_⟩
          simpa only [hdone1, hnd, Bool.not_false, Bool.and_self, ↓reduceIte] using haug1
        · have hnd1 : s1.done = false := Bool.eq_false_iff.mpr hdone1
          have hstep : bfsAdvanceZeroSlack (v :: vs) s = bfsAdvanceZeroSlack vs s1 := by
            conv_lhs => unfold bfsAdvanceZeroSlack
            simp only [hnd, Bool.false_eq_true, ↓reduceIte, hcond]
            change (if s1.done = true then s1 else bfsAdvanceZeroSlack vs s1) =
              bfsAdvanceZeroSlack vs s1
            simp only [hnd1, Bool.false_eq_true, ↓reduceIte]
          rw [hstep]
          obtain ⟨hvr_lt, hscan1, hhL1, hhR1, hslack1, hvis_mono1, hpar1, _, hcost1⟩ := hact1 hnd1
          have hv_vis1 : s1.visR v = true := bfsAdvance_visR_self s v
          have hvisL_mono1 : ∀ x, s.visL x = true → s1.visL x = true :=
            fun _ hx => bfsAdvance_visL_mono hx
          have hvisR_eq_false : ∀ x, s1.visR x = false → x ≠ v ∧ s.visR x = false := by
            intro x hx
            have hxv : x ≠ v := by intro heq; subst heq; rw [hv_vis1] at hx; cases hx
            have hxs : s.visR x = false := by
              cases h : s.visR x with
              | false => rfl
              | true => rw [hvis_mono1 x h] at hx; cases hx
            exact ⟨hxv, hxs⟩
          obtain ⟨hs', hact', he', hda', hdw', haug'⟩ := ih s1
            hs1_tree.mp hs1_tree.feas hs1_tree.tight hs1_tree.hR_unmatched hs1_tree.hR_nonneg
            hs1_tree.hL_unmatched hs1_tree.done_grow hs1_tree.active_eq hs1_tree.root_free
            hs1_tree.root_vis hs1_tree.visR_matched hs1_tree.visL_matched_or_root
            hs1_tree.visL_tree hs1_tree.queue_nodup hs1_tree.queue_visL
            (fun _ x hx => hslack1 ▸ hsl0 hnd x (hvisR_eq_false x hx).2)
            (fun _ x hxnot hx => by
              have ⟨hxv, hxs⟩ := hvisR_eq_false x hx
              rw [hslack1]
              exact hslp hnd x (by simp [hxv, hxnot]) hxs)
            (fun _ x dx hx hsx => by
              have ⟨hxv, hxs⟩ := hvisR_eq_false x hx
              rw [hslack1] at hsx
              obtain ⟨u0, hu0p, hu0v, hu0d⟩ := hsla hnd x dx hxs hsx
              exact ⟨u0, (hpar1 x hxv).trans hu0p, hvisL_mono1 u0 hu0v,
                by rw [hhL1, hhR1]; exact hu0d⟩)
            (fun _ x hx hxnot y hy => by
              have hx_mem : x ∈ scannedLeft s := by
                rw [← hscan1]
                exact mem_scannedLeft.mpr ⟨hx, hxnot⟩
              have ⟨hxs_vis, hxs_notQ⟩ := mem_scannedLeft.mp hx_mem
              rw [hslack1, hhL1, hhR1]
              exact hsls hnd x hxs_vis hxs_notQ y (hvisR_eq_false y hy).2)
          refine ⟨hs', fun hnd' => ?_, by rw [he', hcost1],
            by rw [hda', hcost1], by rw [hdw', hcost1], ?_⟩
          · obtain ⟨hscan', hvr_le', _⟩ := hact' hnd'
            exact ⟨hscan'.trans hscan1, le_of_lt (hvr_lt.trans_le hvr_le'),
              fun _ => hvr_lt.trans_le hvr_le'⟩
          · simp only [hcost1, hnd1, hnd] at haug' ⊢; exact haug'
      · have hstep : bfsAdvanceZeroSlack (v :: vs) s = bfsAdvanceZeroSlack vs s := by
          conv_lhs => unfold bfsAdvanceZeroSlack
          simp only [hnd, Bool.false_eq_true, ↓reduceIte, hcond]
        rw [hstep]
        have hv_pos_if : s.visR v = false → ((0 : α) : WithTop α) < s.slack v := by
          intro hvf
          have hne0 : s.slack v ≠ ((0 : α) : WithTop α) := by
            intro heq
            have : (!s.visR v && decide (s.slack v = ((0 : α) : WithTop α))) = true := by
              simp [hvf, heq]
            exact hcond this
          exact lt_of_le_of_ne (hsl0 hnd v hvf) (Ne.symm hne0)
        obtain ⟨hs', hact', he', hda', hdw', haug'⟩ := ih s
          hmp hfeas htight hRu hRn hLu hdg hae hrf hrv hvRm hvLm hvLt hqn hqv hsl0
          (fun hnd' x hxnot hx => by
            by_cases hxv : x = v
            · subst hxv; exact hv_pos_if hx
            · exact hslp hnd' x (by simp [hxv, hxnot]) hx)
          hsla hsls
        refine ⟨hs', fun hnd' => ?_, he', hda', hdw', haug'⟩
        obtain ⟨hscan', hvr_le', hvr_lt'⟩ := hact' hnd'
        refine ⟨hscan', hvr_le', fun ⟨x, hx, hxf, hx0⟩ => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · have : (!s.visR x && decide (s.slack x = ((0 : α) : WithTop α))) = true := by
            simp [hxf, hx0]
          exact absurd this hcond
        · exact hvr_lt' ⟨x, hx', hxf, hx0⟩

private theorem bfsDualAdjust_spec {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    {s : BfsState m r α} (hs : BfsInv w root origL origR s) (hnd : s.done = false)
    (hq : s.queue = []) (hmr : m ≤ r) :
    let s' := bfsDualAdjust s
    BfsInv w root origL origR s' ∧
    (s'.done = false →
      scannedLeft s' = scannedLeft s ∧
      (visitedRight s).card < (visitedRight s').card) ∧
    s'.cost.edgeScans = s.cost.edgeScans ∧
    s'.cost.dualAdjusts = s.cost.dualAdjusts + 1 ∧
    s'.cost.dualWork = s.cost.dualWork + m + r ∧
    s'.cost.augSteps ≤ s.cost.augSteps + (if s'.done then m else 0) := by
  have hcard_lt : (visitedRight s).card < r := (card_visitedRight_lt hs hnd).trans_le hmr
  have hex_unvis : ∃ v₀ : Fin r, s.visR v₀ = false := by
    by_contra hall
    push Not at hall
    have huniv : visitedRight s = Finset.univ := by
      ext v
      simp only [mem_visitedRight, Finset.mem_univ, iff_true]
      exact Bool.eq_true_of_not_eq_false (hall v)
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard_lt
    omega
  obtain ⟨v₀, hv₀⟩ := hex_unvis
  have hroot_vis : s.visL root = true := hs.root_vis hnd
  have hroot_notQ : root ∉ s.queue := by rw [hq]; simp
  have hv₀_le : s.slack v₀ ≤ (↑(s.hL root + s.hR v₀ - w (root, v₀)) : WithTop α) :=
    hs.slack_le_scanned hnd root hroot_vis hroot_notQ v₀ hv₀
  obtain ⟨hmin_le, hmin_ex⟩ := minUnvisitedSlack_spec s
  have hmin_ne_top : minUnvisitedSlack s ≠ ⊤ := by
    intro htop
    have hle := hmin_le v₀ hv₀
    rw [htop] at hle
    exact absurd (hle.trans hv₀_le) (by simp)
  obtain ⟨vstar, hvstar_unvis, hmin_eq_vstar⟩ := hmin_ex.resolve_left hmin_ne_top
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : α, minUnvisitedSlack s = (δ : WithTop α) :=
    WithTop.ne_top_iff_exists.mp hmin_ne_top |> fun ⟨δ, h⟩ => ⟨δ, h.symm⟩
  have hδ_pos : 0 < δ := by
    have hpos := hs.slack_pos hnd vstar hvstar_unvis
    rw [← hmin_eq_vstar, hδ_eq] at hpos
    exact WithTop.coe_lt_coe.mp hpos
  unfold bfsDualAdjust
  rw [hδ_eq]
  dsimp only
  let TL : Finset (Fin m) := Finset.univ.filter fun l => s.visL l = true
  let TR : Finset (Fin r) := Finset.univ.filter fun v => s.visR v = true
  have hhL_eq : (fun l => if s.visL l then s.hL l - δ else s.hL l) = dualUpdateL s.hL TL δ := by
    funext l
    by_cases hl : s.visL l = true
    · have hmem : l ∈ TL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
      rw [dualUpdateL_of_mem _ _ hmem]
      simp [hl]
    · have hnot : l ∉ TL := fun hm => hl (Finset.mem_filter.mp hm).2
      rw [dualUpdateL_of_notMem _ _ hnot]
      simp [hl]
  have hhR_eq : (fun v => if s.visR v then s.hR v + δ else s.hR v) = dualUpdateR s.hR TR δ := by
    funext v
    by_cases hv : s.visR v = true
    · have hmem : v ∈ TR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [dualUpdateR_of_mem _ _ hmem]
      simp [hv]
    · have hnot : v ∉ TR := fun hm => hv (Finset.mem_filter.mp hm).2
      rw [dualUpdateR_of_notMem _ _ hnot]
      simp [hv]
  have hδ_le_cut : ∀ l ∈ TL, ∀ v ∉ TR, completeBipartite (Fin m) (Fin r) (l, v) = true →
      δ ≤ s.hL l + s.hR v - w (l, v) := by
    intro l hl v hv _
    have hl' : s.visL l = true := (Finset.mem_filter.mp hl).2
    have hv' : s.visR v = false :=
      Bool.eq_false_iff.mpr fun ht => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
    have h1 : (δ : WithTop α) ≤ s.slack v := hδ_eq ▸ hmin_le v hv'
    have h2 : s.slack v ≤ (↑(s.hL l + s.hR v - w (l, v)) : WithTop α) :=
      hs.slack_le_scanned hnd l hl' (by rw [hq]; simp) v hv'
    exact WithTop.coe_le_coe.mp (h1.trans h2)
  have hfeas1 : IsFeasibleLabeling (completeBipartite (Fin m) (Fin r)) w
      (fun l => if s.visL l then s.hL l - δ else s.hL l)
      (fun v => if s.visR v then s.hR v + δ else s.hR v) := by
    rw [hhL_eq, hhR_eq]
    exact dualUpdate_feasible hs.feas hδ_pos.le hδ_le_cut
  have hcompat_M : ∀ e ∈ pairToMatching s.pairL, e.1 ∈ TL ↔ e.2 ∈ TR := by
    intro ⟨l, v⟩ he
    have hlv : s.pairL l = some v := mem_pairToMatching.mp he
    have hvl : s.pairR v = some l := (hs.mp l v).mp hlv
    simp only [TL, TR, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hl
      rcases hs.visL_matched_or_root hnd l hl with rfl | ⟨v', hv'p, hv'vis⟩
      · rw [hs.root_free hnd] at hlv; cases hlv
      · rwa [Option.some.inj (hlv.symm.trans hv'p)]
    · intro hv
      obtain ⟨l', hl'p, hl'vis⟩ := hs.visR_matched hnd v hv
      rwa [Option.some.inj (hvl.symm.trans hl'p)]
  have htight1 : ∀ l v, s.pairL l = some v →
      w (l, v) = (if s.visL l then s.hL l - δ else s.hL l) +
        (if s.visR v then s.hR v + δ else s.hR v) := by
    intro l v hlv
    change w (l, v) = (fun x => if s.visL x then s.hL x - δ else s.hL x) l +
      (fun y => if s.visR y then s.hR y + δ else s.hR y) v
    rw [hhL_eq, hhR_eq]
    exact dualUpdate_tight_matched (fun e he => hs.tight e.1 e.2 (mem_pairToMatching.mp he))
      hcompat_M (l, v) (mem_pairToMatching.mpr hlv)
  let s1 : BfsState m r α :=
    { s with
      hL := fun l => if s.visL l then s.hL l - δ else s.hL l
      hR := fun v => if s.visR v then s.hR v + δ else s.hR v
      slack := fun v => if s.visR v then s.slack v else subWithTop (s.slack v) δ
      cost :=
        { s.cost with
          dualAdjusts := s.cost.dualAdjusts + 1
          dualWork := s.cost.dualWork + m + r } }
  have hvstar_slack1 : s1.slack vstar = ((0 : α) : WithTop α) := by
    have hvs : s.slack vstar = (δ : WithTop α) := hmin_eq_vstar.symm.trans hδ_eq
    simp [s1, hvstar_unvis, hvs, subWithTop]
  obtain ⟨hs', hact', he', hda', hdw', haug'⟩ := bfsAdvanceZeroSlack_spec (List.finRange r) s1
    hs.mp hfeas1 htight1
    (fun v hv => by
      have hv_unvis : s.visR v = false := by
        cases h : s.visR v with
        | false => rfl
        | true =>
          obtain ⟨l, hl, _⟩ := hs.visR_matched hnd v h
          rw [hv] at hl; cases hl
      simp [s1, hv_unvis, hs.hR_unmatched v hv])
    (fun v => by
      simp only [s1]
      split_ifs
      · exact add_nonneg (hs.hR_nonneg v) hδ_pos.le
      · exact hs.hR_nonneg v)
    (fun l hl hne => by
      have hl_unvis : s.visL l = false := by
        cases h : s.visL l with
        | false => rfl
        | true =>
          rcases hs.visL_matched_or_root hnd l h with rfl | ⟨v, hv, _⟩
          · exact absurd rfl (hne hnd)
          · rw [hl] at hv; cases hv
      simp [s1, hl_unvis, hs.hL_unmatched l hl hne])
    (fun ht => by rw [hnd] at ht; cases ht)
    hs.active_eq hs.root_free hs.root_vis hs.visR_matched hs.visL_matched_or_root
    (fun hnd1 l hl => by
      obtain ⟨es, hp, ht⟩ := hs.visL_tree hnd1 l hl
      refine ⟨es, hp, fun e he => ?_⟩
      obtain ⟨h1, h2, h3⟩ := ht e he
      refine ⟨?_, h2, h3⟩
      simp only [s1, h2, h3, ↓reduceIte]
      rw [h1]; abel)
    hs.queue_nodup hs.queue_visL
    (fun _ v hv => by
      dsimp only [s1] at hv ⊢
      simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have hle : (δ : WithTop α) ≤ s.slack v := hδ_eq ▸ hmin_le v hv
      cases hsv : s.slack v with
      | top => simp [subWithTop]
      | coe a =>
        rw [hsv] at hle
        simp only [subWithTop, WithTop.coe_le_coe]
        exact sub_nonneg.mpr (WithTop.coe_le_coe.mp hle))
    (fun _ v hvnot => absurd (List.mem_finRange v) hvnot)
    (fun _ v d hv hsx => by
      dsimp only [s1] at hv hsx
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at hsx
      cases hsv : s.slack v with
      | top => rw [hsv] at hsx; simp [subWithTop] at hsx
      | coe a =>
        rw [hsv] at hsx
        simp only [subWithTop, WithTop.coe_eq_coe] at hsx
        obtain ⟨u, hup, huv, hud⟩ := hs.slack_attained hnd v a hv hsv
        refine ⟨u, hup, huv, ?_⟩
        dsimp only [s1]
        simp only [huv, hv, ↓reduceIte, Bool.false_eq_true]
        rw [← hsx, ← hud]; abel)
    (fun _ u hu hunot v hv => by
      dsimp only [s1] at hu hv ⊢
      simp only [hv, hu, ↓reduceIte, Bool.false_eq_true]
      have hle := hs.slack_le_scanned hnd u hu hunot v hv
      cases hsv : s.slack v with
      | top =>
        rw [hsv] at hle
        exact absurd hle (by simp)
      | coe a =>
        rw [hsv] at hle
        simp only [subWithTop, WithTop.coe_le_coe] at hle ⊢
        have : s.hL u - δ + s.hR v - w (u, v) = (s.hL u + s.hR v - w (u, v)) - δ := by abel
        rw [this]
        exact sub_le_sub_right hle δ)
  refine ⟨hs', fun hnd' => ?_, he', hda', hdw', by simpa [s1, hnd] using haug'⟩
  obtain ⟨hscan', _, hvr_lt'⟩ := hact' hnd'
  exact ⟨hscan', hvr_lt' ⟨vstar, List.mem_finRange vstar, hvstar_unvis, hvstar_slack1⟩⟩

private theorem bfsLoop_spec {w : Fin m × Fin r → α} {root : Fin m}
    {origL : Fin m → Option (Fin r)} {origR : Fin r → Option (Fin m)}
    (hmr : m ≤ r) (fuel : ℕ) :
    ∀ (s : BfsState m r α),
      BfsInv w root origL origR s →
      m - (visitedRight s).card ≤ fuel →
      let s' := bfsLoop w fuel s
      BfsInv w root origL origR s' ∧
      s'.done = true ∧
      s'.cost.edgeScans ≤ s.cost.edgeScans + (m - (scannedLeft s).card) * r ∧
      s'.cost.dualAdjusts ≤ s.cost.dualAdjusts + (m - (visitedRight s).card) ∧
      s'.cost.dualWork ≤ s.cost.dualWork + (m - (visitedRight s).card) * (m + r) ∧
      s'.cost.augSteps ≤ s.cost.augSteps + (if s.done then 0 else m) := by
  induction fuel with
  | zero =>
    intro s hs hfuel
    unfold bfsLoop
    by_cases hdone : s.done = true
    · exact ⟨hs, hdone, by omega, by omega, by omega, by simp [hdone]⟩
    · have hnd := Bool.eq_false_iff.mpr hdone
      have := card_visitedRight_lt hs hnd
      omega
  | succ k ih =>
    intro s hs hfuel
    by_cases hdone : s.done = true
    · have hstep : bfsLoop w (k + 1) s = s := by
        conv_lhs => unfold bfsLoop
        simp only [hdone, ↓reduceIte]
      rw [hstep]
      exact ⟨hs, hdone, by omega, by omega, by omega, by simp [hdone]⟩
    · have hnd : s.done = false := Bool.eq_false_iff.mpr hdone
      obtain ⟨hs1, hact1, he1, hda1, hdw1, haug1⟩ :=
        bfsDrainQueue_spec m s hs (by omega)
      set s1 := bfsDrainQueue w m s
      by_cases hdone1 : s1.done = true
      · have hstep : bfsLoop w (k + 1) s = s1 := by
          conv_lhs => unfold bfsLoop
          simp only [hnd, Bool.false_eq_true, ↓reduceIte]
          change (if s1.done = true then s1 else bfsLoop w k (bfsDualAdjust s1)) = s1
          simp only [hdone1, ↓reduceIte]
        rw [hstep]
        refine ⟨hs1, hdone1, he1, by omega, by omega, ?_⟩
        simpa [hdone1, hnd] using haug1
      · have hnd1 : s1.done = false := Bool.eq_false_iff.mpr hdone1
        have hstep : bfsLoop w (k + 1) s = bfsLoop w k (bfsDualAdjust s1) := by
          conv_lhs => unfold bfsLoop
          simp only [hnd, Bool.false_eq_true, ↓reduceIte]
          change (if s1.done = true then s1 else bfsLoop w k (bfsDualAdjust s1)) =
            bfsLoop w k (bfsDualAdjust s1)
          simp only [hnd1, Bool.false_eq_true, ↓reduceIte]
        rw [hstep]
        obtain ⟨hq1, _, _, hvr1_le, he1_tel⟩ := hact1 hnd1
        obtain ⟨hs2, hact2, he2, hda2, hdw2, haug2⟩ :=
          bfsDualAdjust_spec hs1 hnd1 hq1 hmr
        set s2 := bfsDualAdjust s1
        have hvr_lt_m : (visitedRight s).card < m := card_visitedRight_lt hs hnd
        by_cases hdone2 : s2.done = true
        · have hloop_id : bfsLoop w k s2 = s2 := by cases k <;> simp [bfsLoop, hdone2]
          rw [hloop_id]
          have h1 : 1 * (m + r) ≤ (m - (visitedRight s).card) * (m + r) :=
            Nat.mul_le_mul_right (m + r) (by omega)
          refine ⟨hs2, hdone2, by omega, by omega, by omega, ?_⟩
          have haug1' : s1.cost.augSteps ≤ s.cost.augSteps := by simpa [hnd1] using haug1
          have haug2' : s2.cost.augSteps ≤ s1.cost.augSteps + m := by simpa [hdone2] using haug2
          simp only [hnd, Bool.false_eq_true, ↓reduceIte]
          omega
        · have hnd2 : s2.done = false := Bool.eq_false_iff.mpr hdone2
          obtain ⟨hscan2, hvr2_lt⟩ := hact2 hnd2
          have hvr_lt : (visitedRight s).card < (visitedRight s2).card :=
            lt_of_le_of_lt hvr1_le hvr2_lt
          have hfuel2 : m - (visitedRight s2).card ≤ k := by omega
          obtain ⟨hs', hdone', he', hda', hdw', haug'⟩ := ih s2 hs2 hfuel2
          have hmul_sub : (m - (visitedRight s2).card) * (m + r) + (m + r) ≤
              (m - (visitedRight s).card) * (m + r) := by
            have hle : (m - (visitedRight s2).card) + 1 ≤ m - (visitedRight s).card := by omega
            calc (m - (visitedRight s2).card) * (m + r) + (m + r)
                = ((m - (visitedRight s2).card) + 1) * (m + r) := by ring
              _ ≤ (m - (visitedRight s).card) * (m + r) := Nat.mul_le_mul_right _ hle
          refine ⟨hs', hdone', ?_, ?_, ?_, ?_⟩
          · rw [he2, hscan2] at he'
            omega
          · omega
          · omega
          · have haug1' : s1.cost.augSteps ≤ s.cost.augSteps := by simpa [hnd1] using haug1
            have haug2' : s2.cost.augSteps ≤ s1.cost.augSteps := by simpa [hnd2] using haug2
            have haug'' : (bfsLoop w k s2).cost.augSteps ≤ s2.cost.augSteps + m := by
              simpa [hnd2] using haug'
            simp only [hnd, Bool.false_eq_true, ↓reduceIte]
            omega

/-- Full specification of one BFS phase (`runBfsPhase`) from an unmatched left vertex `root`
(`Lemma 3.1.1`, `Corollaries 3.1.4–3.1.5`, and `Section 3.4` per-phase operation bounds). -/
theorem runBfsPhase_spec {w : Fin m × Fin r → α} {hL : Fin m → α} {hR : Fin r → α}
    {pairL : Fin m → Option (Fin r)} {pairR : Fin r → Option (Fin m)}
    (hinv : OuterInv w hL hR pairL pairR) (hmr : m ≤ r)
    (cost : HungarianCost) {root : Fin m} (hroot : pairL root = none) :
    let res := runBfsPhase w hL hR pairL pairR cost root
    OuterInv w res.hL res.hR res.pairL res.pairR ∧
    matchedLeft (pairToMatching res.pairL) = insert root (matchedLeft (pairToMatching pairL)) ∧
    matchedRight (pairToMatching pairL) ⊆ matchedRight (pairToMatching res.pairL) ∧
    (pairToMatching res.pairL).card = (pairToMatching pairL).card + 1 ∧
    res.cost.edgeScans ≤ cost.edgeScans + m * r ∧
    res.cost.dualAdjusts ≤ cost.dualAdjusts + m ∧
    res.cost.dualWork ≤ cost.dualWork + m * (m + r) ∧
    res.cost.augSteps ≤ cost.augSteps + m := by
  let init : BfsState m r α :=
    { hL := hL, hR := hR, pairL := pairL, pairR := pairR
      visL := fun l => decide (l = root), visR := fun _ => false
      queue := [root], parentR := fun _ => none, slack := fun _ => ⊤
      done := false, cost := cost }
  have hinit : BfsInv w root pairL pairR init := by
    refine ⟨hinv.mp, hinv.feas, hinv.tight, hinv.hR_unmatched, hinv.hR_nonneg,
      (fun l hl _ => hinv.hL_unmatched l hl),
      (fun ht => by cases ht), (fun _ => ⟨rfl, rfl⟩),
      (fun _ => hroot), (fun _ => by simp [init]),
      (fun _ _ hv => by cases hv),
      (fun _ l hl => Or.inl (by simpa [init] using hl)),
      (fun _ l hl => ⟨[], (by simpa [init] using hl : l = root) ▸ TreePath.root,
        fun _ he => by simp at he⟩),
      (fun _ => List.nodup_singleton _), (fun _ l hl => by simp [init, List.mem_singleton.mp hl]),
      (fun _ _ _ => WithTop.coe_lt_top 0), (fun _ _ _ _ h => nomatch h),
      (fun _ u hu hunot _ _ => absurd (by simpa [init] using hu) (by simpa [init] using hunot))⟩
  have hscan0 : (scannedLeft init).card = 0 := by
    have : scannedLeft init = ∅ := by ext l; simp [mem_scannedLeft, init]
    simp [this]
  have hvis0 : (visitedRight init).card = 0 := by
    have : visitedRight init = ∅ := by ext v; simp [mem_visitedRight, init]
    simp [this]
  obtain ⟨hs', hdone', he', hda', hdw', haug'⟩ :=
    bfsLoop_spec hmr m init hinit (by omega)
  obtain ⟨hML, hMR, hcard⟩ := hs'.done_grow hdone'
  refine ⟨⟨hs'.mp, hs'.feas, hs'.tight, hs'.hR_unmatched, hs'.hR_nonneg,
      fun l hl => hs'.hL_unmatched l hl (fun hf => by rw [hdone'] at hf; cases hf)⟩,
    hML, hMR, hcard, ?_, ?_, ?_, ?_⟩
  · simpa [runBfsPhase, init, hscan0] using he'
  · simpa [runBfsPhase, init, hvis0] using hda'
  · simpa [runBfsPhase, init, hvis0] using hdw'
  · simpa [runBfsPhase, init] using haug'

/-- **Section 3.4 virtual-row fast termination** (`main.tex:609`):
when `root` is a zero-weight virtual row (`∀ v, w (root, v) = 0`) with `hL root = 0`, `runBfsPhase`
terminates during the very first row scan with `≤ r` edge scans, `0` dual adjustments, and `0`
dual work. -/
theorem runBfsPhase_zeroRow_cost {w : Fin m × Fin r → α} {hL : Fin m → α} {hR : Fin r → α}
    {pairL : Fin m → Option (Fin r)} {pairR : Fin r → Option (Fin m)}
    (hinv : OuterInv w hL hR pairL pairR) (hmr : m ≤ r)
    (cost : HungarianCost) {root : Fin m} (hroot : pairL root = none)
    (hzero_w : ∀ v, w (root, v) = 0) (hhL_root : hL root = 0) :
    let res := runBfsPhase w hL hR pairL pairR cost root
    res.cost.edgeScans ≤ cost.edgeScans + r ∧
    res.cost.dualAdjusts = cost.dualAdjusts ∧
    res.cost.dualWork = cost.dualWork ∧
    res.cost.augSteps ≤ cost.augSteps + m := by
  have hm_pos : 0 < m := Fin.pos root
  obtain ⟨v₀, hv₀⟩ := exists_unmatched_right hinv.mp hmr hroot
  let init : BfsState m r α :=
    { hL := hL, hR := hR, pairL := pairL, pairR := pairR
      visL := fun l => decide (l = root), visR := fun _ => false
      queue := [root], parentR := fun _ => none, slack := fun _ => ⊤
      done := false, cost := cost }
  have hinit : BfsInv w root pairL pairR init := by
    refine ⟨hinv.mp, hinv.feas, hinv.tight, hinv.hR_unmatched, hinv.hR_nonneg,
      (fun l hl _ => hinv.hL_unmatched l hl),
      (fun ht => by cases ht), (fun _ => ⟨rfl, rfl⟩),
      (fun _ => hroot), (fun _ => by simp [init]),
      (fun _ _ hv => by cases hv),
      (fun _ l hl => Or.inl (by simpa [init] using hl)),
      (fun _ l hl => ⟨[], (by simpa [init] using hl : l = root) ▸ TreePath.root,
        fun _ he => by simp at he⟩),
      (fun _ => List.nodup_singleton _), (fun _ l hl => by simp [init, List.mem_singleton.mp hl]),
      (fun _ _ _ => WithTop.coe_lt_top 0), (fun _ _ _ _ h => nomatch h),
      (fun _ u hu hunot _ _ => absurd (by simpa [init] using hu) (by simpa [init] using hunot))⟩
  have hscan_done : (bfsScanRow w root (List.finRange r) init).done = true :=
    bfsScanRow_stops_at_zero_unmatched hzero_w (List.finRange r) init hhL_root
      ⟨v₀, List.mem_finRange v₀, rfl, hv₀, hinv.hR_unmatched v₀ hv₀⟩
  obtain ⟨_, _, he1, hda1, hdw1, haug1⟩ :=
    bfsScanRow_spec (List.finRange r) init hinit (fun _ => rfl) ∅ (by simp)
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hrun_eq : runBfsPhase w hL hR pairL pairR cost root =
      bfsScanRow w root (List.finRange r) init := by
    unfold runBfsPhase
    change bfsLoop w m init = bfsScanRow w root (List.finRange r) init
    have hdrain_eq : bfsDrainQueue w m init = bfsScanRow w root (List.finRange r) init := by
      have h1 : bfsDrainQueue w m init = bfsDrainQueue w (k + 1) init :=
        congrArg (fun f => bfsDrainQueue w f init) hk
      rw [h1]
      exact bfsDrainQueue_succ_cons_done rfl rfl hscan_done
    have hfuel_eq : bfsLoop w m init = bfsLoop w (k + 1) init :=
      congrArg (fun f => bfsLoop w f init) hk
    rw [hfuel_eq]
    simp only [bfsLoop, init, Bool.false_eq_true, ↓reduceIte]
    change (if (bfsDrainQueue w m init).done = true then bfsDrainQueue w m init
      else bfsLoop w k (bfsDualAdjust (bfsDrainQueue w m init))) =
      bfsScanRow w root (List.finRange r) init
    rw [hdrain_eq]
    simp only [hscan_done, ↓reduceIte]
  rw [hrun_eq]
  rw [List.length_finRange] at he1
  exact ⟨he1, hda1, hdw1, by simpa [hscan_done, init] using haug1⟩

end BfsPhaseProofs

end Papers.arxiv_2502_20889
