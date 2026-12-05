module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.ReachabilityDoubleCountDefs
public import Papers.arxiv_2512_09374.ReachabilityDoubleCountInner
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Middle Loop Correctness (`vLoop` and `kLoop`) for `layeredDCQM`

Defines `evalAfterV` and `evalAfterK` and proves the middle loop invariants (`vLoop` and `kLoop`)
for the stack-free layered double-counting machine `layeredDCQM`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

section LayeredDCProof

namespace DCValidCtx

variable {E SInit SEdge SWeight : Type} (C : DCValidCtx E SInit SEdge SWeight)

/-- Target-evaluation accumulator after finishing `v ∈ [v0, width)` at `(l0, s, k)`. -/
@[expose] def evalAfterV (l0 s k v0 : ℕ) (eh : Bool) (ed : ℕ) : Bool × ℕ :=
  if l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧ v0 ≤ C.targetV ∧ C.targetV < C.width
  then
    match layerMinDist C.G C.w l0 s (k + 1) C.targetV with
    | none => (eh, ed)
    | some d => (true, d)
  else (eh, ed)

private theorem bool_imp_false_elim {a b : Bool} (h : ¬ (a = true → b = true)) :
    a = true ∧ b = false := by
  cases a <;> cases b <;> simp_all

/-- Lemma C: Phase 3 (`v`-loop) checks isolation at layer `l0 + k + 1` and accumulates
`(layerReachCount (k + 1), layerDistSum (k + 1))`. -/
private theorem layerCountSum_le (l0 s k : ℕ) (hk : l0 + k ≤ C.depth) (hs : s < C.width) :
    layerReachCount C.G C.w l0 s k ≤ C.width ∧
    layerDistSum C.G C.w l0 s k ≤ C.width * (C.depth * C.Wmax) := by
  refine ⟨C.hGw ▸ C.reachPref_le l0 s k C.G.width, ?_⟩
  have h1 := C.sumPref_le (l0 := l0) (s := s) (k := k) (m := C.width) hk hs le_rfl
  have h2 : C.width * (k * C.Wmax) ≤ C.width * (C.depth * C.Wmax) :=
    Nat.mul_le_mul_left C.width (Nat.mul_le_mul_right C.Wmax (by omega))
  simpa [layerDistSum_eq, C.hGw] using h1.trans h2

theorem vLoop (l0 s k : ℕ) (hl0 : l0 < C.depth) (hs : s < C.width)
    (hk : l0 + k + 1 ≤ C.depth)
    (hIsoK : ∀ u (hu : u < C.G.width),
      IsMinIsolatingPair C.G.toLayeredDigraph C.wV
        (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
        (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, hu⟩))
    (fPh2 : ℕ)
    (hPh2 : ∀ eh ed, ed ≤ C.depth * C.Wmax →
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fPh2
        (C.params, (2, l0, s, k + 1, layerReachCount C.G C.w l0 s (k + 1),
          layerDistSum C.G C.w l0 s (k + 1), 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) :
    ∀ (remV : ℕ) (_ : remV ≤ C.width) (eh : Bool) (ed : ℕ) (_ : ed ≤ C.depth * C.Wmax),
      let v0 := C.width - remV
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (remV * (C.fU + C.tW + 6) + 2 + fPh2)
        (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          layerReachPrefix C.G C.w l0 s (k + 1) v0, layerSumPrefix C.G C.w l0 s (k + 1) v0),
          (v0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
      ((∀ v (hv : v < C.width), v0 ≤ v →
          IsMinIsolatingPair C.G.toLayeredDigraph C.wV
            (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + k + 1, by have := C.hGd; omega⟩, ⟨v, C.hGw ▸ hv⟩)) →
        C.M.acceptCount C.input (remV * (C.fU + C.tW + 6) + 2 + fPh2)
          (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            layerReachPrefix C.G C.w l0 s (k + 1) v0, layerSumPrefix C.G C.w l0 s (k + 1) v0),
            (v0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
          let ev := C.evalAfterV l0 s k v0 eh ed
          C.M.acceptCount C.input fPh2
            (C.params, (2, l0, s, k + 1, layerReachCount C.G C.w l0 s (k + 1),
              layerDistSum C.G C.w l0 s (k + 1), 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, ev.1, ev.2, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) ∧
      ((∃ v, ∃ hv : v < C.width, v0 ≤ v ∧
          ¬ IsMinIsolatingPair C.G.toLayeredDigraph C.wV
            (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + k + 1, by have := C.hGd; omega⟩, ⟨v, C.hGw ▸ hv⟩)) →
        C.M.acceptCount C.input (remV * (C.fU + C.tW + 6) + 2 + fPh2)
          (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            layerReachPrefix C.G C.w l0 s (k + 1) v0, layerSumPrefix C.G C.w l0 s (k + 1) v0),
            (v0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] = 0) := by
  obtain ⟨hcK_le, hsK_le⟩ := C.layerCountSum_le l0 s k (by omega) hs
  intro remV
  induction remV with
  | zero =>
    dsimp only
    intro _ eh ed hed
    simp only [Nat.sub_zero]
    let st3 : DCState E SInit SEdge SWeight :=
      (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
        layerReachPrefix C.G C.w l0 s (k + 1) C.width,
        layerSumPrefix C.G C.w l0 s (k + 1) C.width), (C.width, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact3 : C.M.action st3 = .nop := by simp [st3, layeredDCQM_action]
    have hnc_le : layerReachPrefix C.G C.w l0 s (k + 1) C.width ≤ C.width :=
      C.reachPref_le l0 s (k + 1) C.width
    have hns_le : layerSumPrefix C.G C.w l0 s (k + 1) C.width ≤ C.width * (C.depth * C.Wmax) :=
      (C.sumPref_le (by omega) hs le_rfl).trans
        (Nat.mul_le_mul_left C.width (Nat.mul_le_mul_right C.Wmax (by omega)))
    have hSz3 := C.sz 3 l0 s k (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k)
      (layerReachPrefix C.G C.w l0 s (k + 1) C.width)
      (layerSumPrefix C.G C.w l0 s (k + 1) C.width) C.width 0 0 0 0 0 0 0 0 ed 0 false true eh
      C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK_le hsK_le hnc_le
      hns_le le_rfl (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hed (Nat.zero_le _) C.hDefEd C.hDefW
    have hnxt3 : C.M.next (st3, none) =
        (C.params, (2, l0, s, k + 1, layerReachCount C.G C.w l0 s (k + 1),
          layerDistSum C.G C.w l0 s (k + 1), 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp [st3, layeredDCQM_next, layerReachCount_eq, layerDistSum_eq, C.hGw]
    have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (fPh2 + 1) st3 [] :=
      .nop hSz3 hact3 (by rw [hnxt3]; exact hPh2 eh ed hed)
    have hle : fPh2 + 1 ≤ 0 * (C.fU + C.tW + 6) + 2 + fPh2 := by omega
    refine ⟨hB.mono_fuel hle, fun _ => ?_, fun ⟨v, hv, hge, _⟩ => by omega⟩
    rw [hB.acceptCount_eq_of_le hle]
    have hev : C.evalAfterV l0 s k C.width eh ed = (eh, ed) := by
      unfold evalAfterV; split_ifs with h <;> [omega; rfl]
    simp [StackNondetQM.acceptCount_succ, hact3, hnxt3, hev]
  | succ remV ihV =>
    dsimp only
    intro hrem eh ed hed
    set v := C.width - (remV + 1)
    have hv_lt : v < C.width := by omega
    have hv_succ : v + 1 = C.width - remV := by omega
    set nc := layerReachPrefix C.G C.w l0 s (k + 1) v
    set ns := layerSumPrefix C.G C.w l0 s (k + 1) v
    have hnc_le : nc ≤ C.width := (C.reachPref_le l0 s (k + 1) v).trans hv_lt.le
    have hns_le : ns ≤ C.width * (C.depth * C.Wmax) :=
      (C.sumPref_le (by omega) hs hv_lt.le).trans
        (Nat.mul_le_mul hv_lt.le (Nat.mul_le_mul_right C.Wmax (by omega)))
    set t := bestTriplePrefix C.G C.w l0 s k v C.width
    have hbt := bestTriplePrefix_spec C.G C.w l0 s k v C.width
    have hiso_v := isMinIsolating_succ_iff C.G C.w (C.hGw ▸ hs) (by have := C.hGd; omega)
      (C.hGw ▸ hv_lt) hIsoK
    have ht_eq : bestTriplePrefix C.G C.w l0 s k v C.G.width = t := by simp [t, C.hGw]
    rw [ht_eq] at hiso_v
    have htW_le : t.2.1 ≤ C.depth * C.Wmax := by
      cases hbp : bestPredDistPrefix C.G C.w l0 s k v C.width with
      | none =>
        -- If `bestPredDistPrefix = none`, `t.2.1` might still be `0`! Check:
        have ht0 : t = (false, 0, true) := by
          clear hbt hiso_v ht_eq
          have hnone := (bestPredDistPrefix_eq_none_iff C.G C.w l0 s k v C.width).mp hbp
          suffices h : ∀ m ≤ C.width, bestTriplePrefix C.G C.w l0 s k v m = (false, 0, true) from
            h C.width le_rfl
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro hm
            rw [bestTriplePrefix_succ, ihm (by omega)]
            by_cases hem : C.G.edge (l0 + k) m v = true
            · simp [hem, hnone m (by omega) hem]
            · simp [hem]
        rw [ht0]; exact Nat.zero_le _
      | some d =>
        obtain ⟨_, h2, _⟩ := hbt.2 d hbp
        obtain ⟨⟨u, hu, _, hlu⟩, _⟩ :=
          (bestPredDistPrefix_eq_some_iff C.G C.w l0 s k v C.width d).mp hbp
        have := C.wmax_path (by omega) hs hu hlu
        rw [h2]; exact this.trans (Nat.mul_le_mul_right C.Wmax (by omega))
    let fNext := remV * (C.fU + C.tW + 6) + 2 + fPh2
    have hSz11 := C.sz 11 l0 s k (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k)
      nc ns v C.width (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k) 0 0 0 0
      t.2.1 ed 0 t.1 t.2.2 eh C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le hs.le (by omega)
      hcK_le hsK_le hnc_le hns_le hv_lt.le le_rfl hcK_le hsK_le (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) htW_le hed (Nat.zero_le _) C.hDefEd C.hDefW
    let st11 : DCState E SInit SEdge SWeight :=
      (C.params, (11, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
        nc, ns), (v, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
        0, 0, 0, 0), (t.1, t.2.1, t.2.2, eh, ed, 0),
        C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact11 : C.M.action st11 = .nop := by simp [st11, layeredDCQM_action]
    -- Phase 11 behavior across the 3 cases on `(t.1, t.2.2)`
    have hPh11_res :
        C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (C.tW + 3 + fNext) st11 [] ∧
        ((t.1 = true → t.2.2 = true) →
          C.M.acceptCount C.input (C.tW + 3 + fNext) st11 [] =
            let ev1 :=
              if l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧ v = C.targetV then
                match layerMinDist C.G C.w l0 s (k + 1) v with
                | none => (eh, ed)
                | some d => (true, d)
              else (eh, ed)
            C.M.acceptCount C.input fNext
              (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
                layerReachPrefix C.G C.w l0 s (k + 1) (v + 1),
                layerSumPrefix C.G C.w l0 s (k + 1) (v + 1)),
                (v + 1, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, ev1.1, ev1.2, 0),
                C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) ∧
        ((t.1 = true ∧ t.2.2 = false) →
          C.M.acceptCount C.input (C.tW + 3 + fNext) st11 [] = 0) := by
      cases ht1 : t.1 with
      | false =>
        have hbpN : bestPredDist C.G C.w l0 s k v = none := by
          cases hbp : bestPredDist C.G C.w l0 s k v with
          | none => rfl
          | some d =>
            have h1 := (hbt.2 d (by simpa [bestPredDist_eq, C.hGw] using hbp)).1
            rw [ht1] at h1; cases h1
        have hlmN : layerMinDist C.G C.w l0 s (k + 1) v = none := by
          rw [layerMinDist_succ, hbpN]; rfl
        have hnxt11 : C.M.next (st11, none) =
            (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
              layerReachPrefix C.G C.w l0 s (k + 1) (v + 1),
              layerSumPrefix C.G C.w l0 s (k + 1) (v + 1)),
              (v + 1, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
          simp [st11, layeredDCQM_next, ht1, nc, ns, layerReachPrefix_succ, layerSumPrefix_succ,
            hlmN]
        have hrec := (ihV (by omega) eh ed hed).1
        rw [← hv_succ] at hrec
        have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (fNext + 1) st11 [] :=
          .nop hSz11 hact11 (by rw [hnxt11]; exact hrec)
        have hle : fNext + 1 ≤ C.tW + 3 + fNext := by omega
        refine ⟨hB.mono_fuel hle, fun _ => ?_, fun h => by cases h.1⟩
        rw [hB.acceptCount_eq_of_le hle]
        simp only [StackNondetQM.acceptCount_succ, hact11, hnxt11, hlmN]
        split_ifs <;> rfl
      | true =>
        cases ht2 : t.2.2 with
        | false =>
          have hnxt11 : C.M.next (st11, none) =
              (C.params, (19, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
                nc, ns), (v, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
                0, 0, 0, 0), (true, t.2.1, false, eh, ed, 0),
                C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
            simp only [st11, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ht1, ht2,
              Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hBR, hAR⟩ := C.rejRun (C.tW + 1 + fNext) l0 s k (layerReachCount C.G C.w l0 s k)
            (layerDistSum C.G C.w l0 s k) nc ns v C.width (layerReachCount C.G C.w l0 s k)
            (layerDistSum C.G C.w l0 s k) 0 0 0 0 t.2.1 ed 0 true false eh hl0.le hs.le (by omega)
            hcK_le hsK_le hnc_le hns_le hv_lt.le le_rfl hcK_le hsK_le (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) htW_le hed (Nat.zero_le _)
          rw [show C.tW + 3 + fNext = (C.tW + 1 + fNext + 1) + 1 by omega]
          refine ⟨.nop hSz11 hact11 (by rw [hnxt11]; exact hBR),
            (fun h => by have := h rfl; cases this),
            fun _ => by
              rw [StackNondetQM.acceptCount_succ, hact11]; dsimp only
              rw [hnxt11, hAR]⟩
        | true =>
          have hbpS : bestPredDist C.G C.w l0 s k v = some t.2.1 := by
            cases hbp : bestPredDist C.G C.w l0 s k v with
            | none =>
              have h1 := hbt.1 (by simpa [bestPredDist_eq, C.hGw] using hbp)
              rw [ht1] at h1; cases h1
            | some d =>
              have h2 := (hbt.2 d (by simpa [bestPredDist_eq, C.hGw] using hbp)).2.1
              rw [h2]
          have hlmS : layerMinDist C.G C.w l0 s (k + 1) v = some (t.2.1 + C.w (l0 + k + 1) v) := by
            rw [layerMinDist_succ, hbpS]; rfl
          have hdNew_le : t.2.1 + C.w (l0 + k + 1) v ≤ C.depth * C.Wmax :=
            (C.wmax_path (by omega) hs hv_lt hlmS).trans (Nat.mul_le_mul_right C.Wmax (by omega))
          have hnxt11 : C.M.next (st11, none) =
              (C.params, (17, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
                nc, ns), (v, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
                0, 0, 0, 0), (true, t.2.1, true, eh, ed, 3),
                C.B.initState, C.B.defaultEdge, C.B.startWeight (C.env, l0 + k + 1, v)) := by
            simp only [st11, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ht1, ht2,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨sw1, hsw1, hwans1⟩ := C.hWRun (l0 + k + 1) (by omega) v hv_lt
          have hDoneW := hsw1.done_eq_true
          let hit := decide (l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧ v = C.targetV)
          let eh' := if hit then true else eh
          let ed' := if hit then t.2.1 + C.w (l0 + k + 1) v else ed
          have hed' : ed' ≤ C.depth * C.Wmax := by dsimp only [ed']; split_ifs <;> assumption
          have hnxt17 : C.M.next ((C.params, (17, l0, s, k, layerReachCount C.G C.w l0 s k,
              layerDistSum C.G C.w l0 s k, nc, ns), (v, C.width, layerReachCount C.G C.w l0 s k,
              layerDistSum C.G C.w l0 s k, 0, 0, 0, 0), (true, t.2.1, true, eh, ed, 3),
              C.B.initState, C.B.defaultEdge, sw1), none) =
              (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
                layerReachPrefix C.G C.w l0 s (k + 1) (v + 1),
                layerSumPrefix C.G C.w l0 s (k + 1) (v + 1)),
                (v + 1, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh', ed', 0),
                C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
            simp only [layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hDoneW, hwans1,
              nc, ns, layerReachPrefix_succ, layerSumPrefix_succ, hlmS, Option.isSome_some,
              Option.getD_some, hit, eh', ed', ↓reduceIte]
          have hrec := (ihV (by omega) eh' ed' hed').1
          rw [← hv_succ] at hrec
          obtain ⟨hBW, hAW⟩ := weightSub_run C.B (params := C.params) hsw1
            (fun sw hsw => C.sz 17 l0 s k (layerReachCount C.G C.w l0 s k)
              (layerDistSum C.G C.w l0 s k) nc ns v C.width (layerReachCount C.G C.w l0 s k)
              (layerDistSum C.G C.w l0 s k) 0 0 0 0 t.2.1 ed 3 true true eh C.B.defaultEdge sw
              (by omega) hl0.le hs.le (by omega) hcK_le hsK_le hnc_le hns_le hv_lt.le le_rfl hcK_le
              hsK_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) htW_le hed
              (by omega) C.hDefEd hsw)
            (by rw [hnxt17]; exact hrec)
          have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
              (C.tW + 1 + fNext + 1) st11 [] :=
            .nop hSz11 hact11 (by rw [hnxt11]; exact hBW)
          have hle : C.tW + 1 + fNext + 1 ≤ C.tW + 3 + fNext := by omega
          refine ⟨hB.mono_fuel hle, fun _ => ?_, fun h => by cases h.2⟩
          rw [hB.acceptCount_eq_of_le hle]
          rw [StackNondetQM.acceptCount_succ, hact11]; dsimp only
          rw [hnxt11, hAW, hnxt17, hlmS]
          by_cases hh : l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧ v = C.targetV
          · have hhit : hit = true := decide_eq_true hh
            dsimp only [eh', ed']; rw [hhit, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left hh]
          · have hhit : hit = false := decide_eq_false hh
            dsimp only [eh', ed']
            rw [hhit, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
              ite_eq_right hh]
    -- Now enter `phase = 4` via `uLoop` from `phase = 3`!
    obtain ⟨hBU, _, hAU⟩ := C.uLoop l0 s k v hl0 hs hk hv_lt hIsoK nc ns ed eh hnc_le hns_le hed
      (C.tW + 3 + fNext) hPh11_res.1 C.width le_rfl 0 0 0 0 false true
      (Nat.zero_le _) (fun _ => by simp [layerSumPrefix_zero]) (Nat.zero_le _)
      (fun _ _ => by simp [bestTriplePrefix_zero]) (Nat.zero_le _) (Nat.zero_le _)
    simp only [Nat.sub_self] at hBU hAU
    let st3 : DCState E SInit SEdge SWeight :=
      (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
        nc, ns), (v, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
        C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact3 : C.M.action st3 = .nop := by
      simp only [st3, layeredDCQM_action, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    have hnxt3 : C.M.next (st3, none) =
        (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          nc, ns), (v, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp only [st3, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hv_lt, ↓reduceIte]
    have hSz3 := C.sz 3 l0 s k (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k)
      nc ns v 0 0 0 0 0 0 0 0 ed 0 false true eh C.B.defaultEdge C.B.defaultWeight
      (by omega) hl0.le hs.le (by omega) hcK_le hsK_le hnc_le hns_le hv_lt.le (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) hed (Nat.zero_le _) C.hDefEd C.hDefW
    have hB3 : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
        (C.width * (C.fPath + 3) + 3 + (C.tW + 3 + fNext) + 1) st3 [] :=
      .nop hSz3 hact3 (by rw [hnxt3]; exact hBU)
    have hle3 : C.width * (C.fPath + 3) + 3 + (C.tW + 3 + fNext) + 1 ≤
        (remV + 1) * (C.fU + C.tW + 6) + 2 + fPh2 := by
      have hm : C.width * (C.fPath + 3) ≤ (C.width + 1) * (C.fPath + 3) :=
        Nat.mul_le_mul_right _ (Nat.le_succ C.width)
      have hr : (remV + 1) * (C.fU + C.tW + 6) + 2 + fPh2 =
          (C.fU + C.tW + 6) + fNext := by dsimp only [fNext]; ring
      have hfU : C.fU = (C.width + 1) * (C.fPath + 3) + 4 := rfl
      omega
    have hStep3 : C.M.acceptCount C.input ((remV + 1) * (C.fU + C.tW + 6) + 2 + fPh2)
        (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          nc, ns), (v, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
        C.M.acceptCount C.input (C.tW + 3 + fNext)
          (C.params, (11, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            nc, ns), (v, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            0, 0, 0, 0), (t.1, t.2.1, t.2.2, eh, ed, 0),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] := by
      change C.M.acceptCount C.input _ st3 [] = _
      rw [hB3.acceptCount_eq_of_le hle3]
      rw [StackNondetQM.acceptCount_succ, hact3]; dsimp only
      rw [hnxt3]
      exact hAU ⟨by simp [layerReachPrefix_zero], by simp [layerSumPrefix_zero]⟩
    refine ⟨hB3.mono_fuel hle3, ?_, ?_⟩
    · intro hall
      rw [hStep3]
      have hcond : t.1 = true → t.2.2 = true := hiso_v.mp (hall v hv_lt le_rfl)
      rw [hPh11_res.2.1 hcond]
      let ev1 :=
        if l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧ v = C.targetV then
          match layerMinDist C.G C.w l0 s (k + 1) v with
          | none => (eh, ed)
          | some d => (true, d)
        else (eh, ed)
      have hev1_le : ev1.2 ≤ C.depth * C.Wmax := by
        dsimp only [ev1]
        split_ifs with h
        · cases hlm : layerMinDist C.G C.w l0 s (k + 1) v with
          | none => exact hed
          | some d =>
            exact (C.wmax_path (by omega) hs hv_lt hlm).trans
              (Nat.mul_le_mul_right C.Wmax (by omega))
        · exact hed
      have hih := (ihV (by omega) ev1.1 ev1.2 hev1_le).2.1
      rw [← hv_succ] at hih
      rw [hih (fun v' hv' hge => hall v' hv' (by omega))]
      have hevEq : C.evalAfterV l0 s k (v + 1) ev1.1 ev1.2 = C.evalAfterV l0 s k v eh ed := by
        unfold evalAfterV
        dsimp only [ev1]
        by_cases hbase : l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL
        · rcases hbase with ⟨hlEq, hsEq, htEq⟩
          subst hlEq; subst hsEq; rw [← htEq]
          by_cases hveq : v = C.targetV
          · rw [← hveq]
            have h1 : ¬(v + 1 ≤ v) := by omega
            cases layerMinDist C.G C.w C.startL C.startV (k + 1) v <;> simp [h1, hv_lt]
          · have hiff : (v + 1 ≤ C.targetV ∧ C.targetV < C.width) ↔
                (v ≤ C.targetV ∧ C.targetV < C.width) := by omega
            simp only [hveq, hiff, true_and, and_false, ↓reduceIte]
        · have h1 : ¬(l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧ v = C.targetV) :=
            fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩
          have h2 : ¬(l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧
              v + 1 ≤ C.targetV ∧ C.targetV < C.width) := fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩
          have h3 : ¬(l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧
              v ≤ C.targetV ∧ C.targetV < C.width) := fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩
          simp only [h1, h2, h3, ↓reduceIte]
      rw [hevEq]
    · rintro ⟨vBad, hvBad, hge, hnot⟩
      rw [hStep3]
      by_cases hveq : vBad = v
      · subst hveq
        have hfail : t.1 = true ∧ t.2.2 = false :=
          bool_imp_false_elim fun hc => hnot (hiso_v.mpr hc)
        exact hPh11_res.2.2 hfail
      · by_cases hcond : t.1 = true → t.2.2 = true
        · rw [hPh11_res.2.1 hcond]
          let ev1 :=
            if l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧ v = C.targetV then
              match layerMinDist C.G C.w l0 s (k + 1) v with
              | none => (eh, ed)
              | some d => (true, d)
            else (eh, ed)
          have hev1_le : ev1.2 ≤ C.depth * C.Wmax := by
            dsimp only [ev1]
            split_ifs with h
            · cases hlm : layerMinDist C.G C.w l0 s (k + 1) v with
              | none => exact hed
              | some d =>
                exact (C.wmax_path (by omega) hs hv_lt hlm).trans
                  (Nat.mul_le_mul_right C.Wmax (by omega))
            · exact hed
          have hih := (ihV (by omega) ev1.1 ev1.2 hev1_le).2.2
          rw [← hv_succ] at hih
          exact hih ⟨vBad, hvBad, by omega, hnot⟩
        · exact hPh11_res.2.2 (bool_imp_false_elim hcond)

/-- Target-evaluation accumulator after finishing `k ∈ [k0, kMaxOf l0)` at `(l0, s)`. -/
@[expose] def evalAfterK (l0 s k0 : ℕ) (eh : Bool) (ed : ℕ) : Bool × ℕ :=
  if l0 = C.startL ∧ s = C.startV ∧ l0 + k0 < C.targetL ∧
      C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width then
    match layerMinDist C.G C.w l0 s (C.targetL - l0) C.targetV with
    | none => (eh, ed)
    | some d => (true, d)
  else (eh, ed)

theorem evalAfterK_eq (l0 s k0 : ℕ) (eh : Bool) (ed : ℕ) :
    C.evalAfterK l0 s k0 eh ed =
      if l0 = C.startL ∧ s = C.startV ∧ l0 + k0 < C.targetL ∧
          C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width then
        match layerMinDist C.G C.w l0 s (C.targetL - l0) C.targetV with
        | none => (eh, ed)
        | some d => (true, d)
      else (eh, ed) := rfl

/-- Auxiliary lemma for `kLoop`: when isolation fails at some `vBad < width` on layer `l0 + k + 1`,
the `v`-loop halts and rejects at or before `vBad` without reaching `phase = 2`. -/
private theorem vLoop_stopAtBad (l0 s k vBad : ℕ) (hl0 : l0 < C.depth) (hs : s < C.width)
    (hkD : l0 + k + 1 ≤ C.depth) (hvBad : vBad < C.width)
    (hIsoK0 : ∀ u (hu : u < C.G.width),
      IsMinIsolatingPair C.G.toLayeredDigraph C.wV
        (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
        (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, hu⟩))
    (hnot : ¬ IsMinIsolatingPair C.G.toLayeredDigraph C.wV
      (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
      (⟨l0 + k + 1, by have := C.hGd; omega⟩, ⟨vBad, C.hGw ▸ hvBad⟩)) :
    ∀ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ vBad + 1) (eh' : Bool) (ed' : ℕ),
      ed' ≤ C.depth * C.Wmax →
      let v0 := vBad + 1 - m
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (m * (C.fU + C.tW + 6))
        (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          layerReachPrefix C.G C.w l0 s (k + 1) v0, layerSumPrefix C.G C.w l0 s (k + 1) v0),
          (v0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh', ed', 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
      C.M.acceptCount C.input (m * (C.fU + C.tW + 6))
        (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          layerReachPrefix C.G C.w l0 s (k + 1) v0, layerSumPrefix C.G C.w l0 s (k + 1) v0),
          (v0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh', ed', 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] = 0 := by
  obtain ⟨hcK_le, hsK_le⟩ := C.layerCountSum_le l0 s k (by omega) hs
  intro m
  induction m with
  | zero => dsimp only; intro h1; omega
  | succ m ihm =>
    dsimp only
    intro _ hm eh' ed' hed'
    set v0 := vBad + 1 - (m + 1)
    have hv0_lt : v0 < C.width := by omega
    set nc0 := layerReachPrefix C.G C.w l0 s (k + 1) v0
    set ns0 := layerSumPrefix C.G C.w l0 s (k + 1) v0
    have hnc0 : nc0 ≤ C.width := (C.reachPref_le l0 s (k + 1) v0).trans hv0_lt.le
    have hns0 : ns0 ≤ C.width * (C.depth * C.Wmax) :=
      (C.sumPref_le (by omega) hs hv0_lt.le).trans
        (Nat.mul_le_mul hv0_lt.le (Nat.mul_le_mul_right C.Wmax (by omega)))
    set t0 := bestTriplePrefix C.G C.w l0 s k v0 C.width
    have hbt0 := bestTriplePrefix_spec C.G C.w l0 s k v0 C.width
    have ht0W : t0.2.1 ≤ C.depth * C.Wmax := by
      cases hbp : bestPredDistPrefix C.G C.w l0 s k v0 C.width with
      | none =>
        have hnone := (bestPredDistPrefix_eq_none_iff C.G C.w l0 s k v0 C.width).mp hbp
        have htEq : ∀ r ≤ C.width,
            bestTriplePrefix C.G C.w l0 s k v0 r = (false, 0, true) := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ r ihr =>
            intro hr; rw [bestTriplePrefix_succ, ihr (by omega)]
            by_cases hem : C.G.edge (l0 + k) r v0 = true
            · simp [hem, hnone r (by omega) hem]
            · simp [hem]
        rw [show t0 = (false, 0, true) from htEq C.width le_rfl]; exact Nat.zero_le _
      | some d =>
        obtain ⟨_, h2, _⟩ := hbt0.2 d hbp
        obtain ⟨⟨u, hu, _, hlu⟩, _⟩ :=
          (bestPredDistPrefix_eq_some_iff C.G C.w l0 s k v0 C.width d).mp hbp
        rw [h2]
        exact (C.wmax_path (by omega) hs hu hlu).trans
          (Nat.mul_le_mul_right C.Wmax (by omega))
    have hSz11 := C.sz 11 l0 s k (layerReachCount C.G C.w l0 s k)
      (layerDistSum C.G C.w l0 s k) nc0 ns0 v0 C.width (layerReachCount C.G C.w l0 s k)
      (layerDistSum C.G C.w l0 s k) 0 0 0 0 t0.2.1 ed' 0 t0.1 t0.2.2 eh'
      C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK_le hsK_le
      hnc0 hns0 hv0_lt.le le_rfl hcK_le hsK_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) ht0W hed' (Nat.zero_le _) C.hDefEd C.hDefW
    let st11 : DCState E SInit SEdge SWeight :=
      (C.params, (11, l0, s, k, layerReachCount C.G C.w l0 s k,
        layerDistSum C.G C.w l0 s k, nc0, ns0),
        (v0, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
        0, 0, 0, 0), (t0.1, t0.2.1, t0.2.2, eh', ed', 0),
        C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact11 : C.M.action st11 = .nop := by
      simp only [st11, layeredDCQM_action, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    have hPh11_0 :
        C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
          (C.tW + 3 + m * (C.fU + C.tW + 6)) st11 [] ∧
        C.M.acceptCount C.input (C.tW + 3 + m * (C.fU + C.tW + 6)) st11 [] = 0 := by
      by_cases hfail : t0.1 = true ∧ t0.2.2 = false
      · rcases hfail with ⟨ht1, ht2⟩
        have hnxt11 : C.M.next (st11, none) =
            (C.params, (19, l0, s, k, layerReachCount C.G C.w l0 s k,
              layerDistSum C.G C.w l0 s k, nc0, ns0),
              (v0, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
              0, 0, 0, 0), (true, t0.2.1, false, eh', ed', 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
          simp only [st11, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ht1, ht2,
            Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hBR, hAR⟩ := C.rejRun (C.tW + 1 + m * (C.fU + C.tW + 6)) l0 s k
          (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k) nc0 ns0 v0 C.width
          (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k) 0 0 0 0 t0.2.1 ed' 0
          true false eh' hl0.le hs.le (by omega) hcK_le hsK_le hnc0 hns0 hv0_lt.le le_rfl
          hcK_le hsK_le (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
          ht0W hed' (Nat.zero_le _)
        rw [show C.tW + 3 + m * (C.fU + C.tW + 6) =
          (C.tW + 1 + m * (C.fU + C.tW + 6) + 1) + 1 by omega]
        refine ⟨.nop hSz11 hact11 (by rw [hnxt11]; exact hBR), ?_⟩
        rw [StackNondetQM.acceptCount_succ, hact11]; dsimp only
        rw [hnxt11, hAR]
      · have hm_pos : 1 ≤ m := by
          by_contra h0
          have hvEq : v0 = vBad := by omega
          have hiso_b := isMinIsolating_succ_iff C.G C.w (C.hGw ▸ hs)
            (by have := C.hGd; omega) (C.hGw ▸ hvBad) hIsoK0
          have htEq : bestTriplePrefix C.G C.w l0 s k vBad C.G.width = t0 := by
            simp [t0, C.hGw, hvEq]
          have hcond : t0.1 = true → t0.2.2 = true := by
            intro h1; cases h2 : t0.2.2; · exact absurd ⟨h1, h2⟩ hfail
            · rfl
          exact hnot (hiso_b.mpr (htEq.symm ▸ hcond))
        have hv0_succ : v0 + 1 = vBad + 1 - m := by omega
        cases ht1 : t0.1 with
        | false =>
          have hbpN : bestPredDist C.G C.w l0 s k v0 = none := by
            cases hbp : bestPredDist C.G C.w l0 s k v0 with
            | none => rfl
            | some d =>
              have h1 := (hbt0.2 d (by simpa [bestPredDist_eq, C.hGw] using hbp)).1
              rw [ht1] at h1; cases h1
          have hlmN : layerMinDist C.G C.w l0 s (k + 1) v0 = none := by
            rw [layerMinDist_succ, hbpN]; rfl
          have hnxt11 : C.M.next (st11, none) =
              (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k,
                layerDistSum C.G C.w l0 s k,
                layerReachPrefix C.G C.w l0 s (k + 1) (v0 + 1),
                layerSumPrefix C.G C.w l0 s (k + 1) (v0 + 1)),
                (v0 + 1, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh', ed', 0),
                C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
            simp only [st11, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ht1,
              Bool.not_false, Bool.false_eq_true, nc0, ns0, layerReachPrefix_succ,
              layerSumPrefix_succ, hlmN, Option.isSome_none, Option.getD_none, add_zero,
              ↓reduceIte]
          obtain ⟨hBm, hAm⟩ := ihm hm_pos (by omega) eh' ed' hed'
          rw [← hv0_succ] at hBm hAm
          have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
              (m * (C.fU + C.tW + 6) + 1) st11 [] :=
            .nop hSz11 hact11 (by rw [hnxt11]; exact hBm)
          have hle : m * (C.fU + C.tW + 6) + 1 ≤ C.tW + 3 + m * (C.fU + C.tW + 6) := by omega
          refine ⟨hB.mono_fuel hle, ?_⟩
          rw [hB.acceptCount_eq_of_le hle]
          rw [StackNondetQM.acceptCount_succ, hact11]; dsimp only
          rw [hnxt11, hAm]
        | true =>
          have ht2 : t0.2.2 = true := by
            cases h2 : t0.2.2; · exact absurd ⟨ht1, h2⟩ hfail
            · rfl
          have hbpS : bestPredDist C.G C.w l0 s k v0 = some t0.2.1 := by
            cases hbp : bestPredDist C.G C.w l0 s k v0 with
            | none =>
              have h1 := hbt0.1 (by simpa [bestPredDist_eq, C.hGw] using hbp)
              rw [ht1] at h1; cases h1
            | some d =>
              have h2 := (hbt0.2 d (by simpa [bestPredDist_eq, C.hGw] using hbp)).2.1
              rw [h2]
          have hlmS : layerMinDist C.G C.w l0 s (k + 1) v0 =
              some (t0.2.1 + C.w (l0 + k + 1) v0) := by rw [layerMinDist_succ, hbpS]; rfl
          have hdNew_le : t0.2.1 + C.w (l0 + k + 1) v0 ≤ C.depth * C.Wmax :=
            (C.wmax_path (by omega) hs hv0_lt hlmS).trans
              (Nat.mul_le_mul_right C.Wmax (by omega))
          have hnxt11 : C.M.next (st11, none) =
              (C.params, (17, l0, s, k, layerReachCount C.G C.w l0 s k,
                layerDistSum C.G C.w l0 s k, nc0, ns0),
                (v0, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
                0, 0, 0, 0), (true, t0.2.1, true, eh', ed', 3),
                C.B.initState, C.B.defaultEdge, C.B.startWeight (C.env, l0 + k + 1, v0)) := by
            simp only [st11, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ht1, ht2,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨sw1, hsw1, hwans1⟩ := C.hWRun (l0 + k + 1) (by omega) v0 hv0_lt
          have hDoneW := hsw1.done_eq_true
          let hit := decide (l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧
            v0 = C.targetV)
          let eh'' := if hit then true else eh'
          let ed'' := if hit then t0.2.1 + C.w (l0 + k + 1) v0 else ed'
          have hed'' : ed'' ≤ C.depth * C.Wmax := by
            dsimp only [ed'']; split_ifs <;> assumption
          have hnxt17 : C.M.next ((C.params, (17, l0, s, k, layerReachCount C.G C.w l0 s k,
              layerDistSum C.G C.w l0 s k, nc0, ns0), (v0, C.width,
              layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k, 0, 0, 0, 0),
              (true, t0.2.1, true, eh', ed', 3), C.B.initState, C.B.defaultEdge, sw1),
              none) =
              (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k,
                layerDistSum C.G C.w l0 s k,
                layerReachPrefix C.G C.w l0 s (k + 1) (v0 + 1),
                layerSumPrefix C.G C.w l0 s (k + 1) (v0 + 1)),
                (v0 + 1, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh'', ed'', 0),
                C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
            simp only [layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hDoneW, hwans1,
              nc0, ns0, layerReachPrefix_succ, layerSumPrefix_succ, hlmS, Option.isSome_some,
              Option.getD_some, hit, eh'', ed'', ↓reduceIte]
          obtain ⟨hBm, hAm⟩ := ihm hm_pos (by omega) eh'' ed'' hed''
          rw [← hv0_succ] at hBm hAm
          obtain ⟨hBW, hAW⟩ := weightSub_run C.B (params := C.params) hsw1
            (fun sw hsw => C.sz 17 l0 s k (layerReachCount C.G C.w l0 s k)
              (layerDistSum C.G C.w l0 s k) nc0 ns0 v0 C.width
              (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k) 0 0 0 0 t0.2.1
              ed' 3 true true eh' C.B.defaultEdge sw (by omega) hl0.le hs.le (by omega)
              hcK_le hsK_le hnc0 hns0 hv0_lt.le le_rfl hcK_le hsK_le (Nat.zero_le _)
              (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) ht0W hed' (by omega)
              C.hDefEd hsw)
            (by rw [hnxt17]; exact hBm)
          have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
              (C.tW + 1 + m * (C.fU + C.tW + 6) + 1) st11 [] :=
            .nop hSz11 hact11 (by rw [hnxt11]; exact hBW)
          have hle : C.tW + 1 + m * (C.fU + C.tW + 6) + 1 ≤
              C.tW + 3 + m * (C.fU + C.tW + 6) := by omega
          refine ⟨hB.mono_fuel hle, ?_⟩
          rw [hB.acceptCount_eq_of_le hle]
          rw [StackNondetQM.acceptCount_succ, hact11]; dsimp only
          rw [hnxt11, hAW, hnxt17, hAm]
    obtain ⟨hBU, _, hAU⟩ := C.uLoop l0 s k v0 hl0 hs hkD hv0_lt hIsoK0 nc0 ns0 ed' eh'
      hnc0 hns0 hed' (C.tW + 3 + m * (C.fU + C.tW + 6)) hPh11_0.1 C.width le_rfl 0 0 0 0
      false true (Nat.zero_le _) (fun _ => by simp [layerSumPrefix_zero]) (Nat.zero_le _)
      (fun _ _ => by simp [bestTriplePrefix_zero]) (Nat.zero_le _) (Nat.zero_le _)
    simp only [Nat.sub_self] at hBU hAU
    let st3 : DCState E SInit SEdge SWeight :=
      (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
        nc0, ns0), (v0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh', ed', 0),
        C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact3 : C.M.action st3 = .nop := by
      simp only [st3, layeredDCQM_action, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    have hnxt3 : C.M.next (st3, none) =
        (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          nc0, ns0), (v0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh', ed', 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp only [st3, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hv0_lt,
        ↓reduceIte]
    have hSz3 := C.sz 3 l0 s k (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k)
      nc0 ns0 v0 0 0 0 0 0 0 0 0 ed' 0 false true eh' C.B.defaultEdge C.B.defaultWeight
      (by omega) hl0.le hs.le (by omega) hcK_le hsK_le hnc0 hns0 hv0_lt.le (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) hed' (Nat.zero_le _) C.hDefEd C.hDefW
    have hB3 : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
        (C.width * (C.fPath + 3) + 3 + (C.tW + 3 + m * (C.fU + C.tW + 6)) + 1) st3 [] :=
      .nop hSz3 hact3 (by rw [hnxt3]; exact hBU)
    have hle3 : C.width * (C.fPath + 3) + 3 + (C.tW + 3 + m * (C.fU + C.tW + 6)) + 1 ≤
        (m + 1) * (C.fU + C.tW + 6) := by
      have hm1 : C.width * (C.fPath + 3) ≤ (C.width + 1) * (C.fPath + 3) :=
        Nat.mul_le_mul_right _ (Nat.le_succ C.width)
      have hr : (m + 1) * (C.fU + C.tW + 6) =
          (C.fU + C.tW + 6) + m * (C.fU + C.tW + 6) := by ring
      have hfU : C.fU = (C.width + 1) * (C.fPath + 3) + 4 := rfl
      omega
    refine ⟨hB3.mono_fuel hle3, ?_⟩
    rw [hB3.acceptCount_eq_of_le hle3]
    rw [StackNondetQM.acceptCount_succ, hact3]; dsimp only
    rw [hnxt3, hAU ⟨by simp [layerReachPrefix_zero], by simp [layerSumPrefix_zero]⟩, hPh11_0.2]

/-- Lemma D: Phase 2 (`k`-loop) checks isolation across all `k < kMaxOf l0` from `(l0, s)`. -/
theorem kLoop (l0 s : ℕ) (hl0 : l0 < C.depth) (hs : s < C.width)
    (fPh1 : ℕ)
    (hPh1 : ∀ eh ed, ed ≤ C.depth * C.Wmax →
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fPh1
        (C.params, (1, l0, s + 1, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) :
    ∀ (remK : ℕ) (_ : remK ≤ C.kMaxOf l0) (eh : Bool) (ed : ℕ) (_ : ed ≤ C.depth * C.Wmax),
      let k0 := C.kMaxOf l0 - remK
      (∀ u (hu : u < C.G.width),
        IsMinIsolatingPair C.G.toLayeredDigraph C.wV
          (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
          (⟨l0 + k0, by
            simp only [k0, kMaxOf_eq] at *
            have := Nat.min_le_right ((l0 / C.span + 1) * C.span) C.depth
            have := C.hGd; omega⟩, ⟨u, hu⟩)) →
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (remK * (C.fV + 4) + 2 + fPh1)
        (C.params, (2, l0, s, k0, layerReachCount C.G C.w l0 s k0, layerDistSum C.G C.w l0 s k0,
          0, 0), (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
      ((∀ (k : ℕ) (hk : k < C.kMaxOf l0), k0 ≤ k → ∀ v (hv : v < C.width),
          IsMinIsolatingPair C.G.toLayeredDigraph C.wV
            (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + k + 1, by
              rw [kMaxOf_eq] at hk
              have := Nat.min_le_right ((l0 / C.span + 1) * C.span) C.depth
              have := C.hGd; omega⟩,
              ⟨v, C.hGw ▸ hv⟩)) →
        C.M.acceptCount C.input (remK * (C.fV + 4) + 2 + fPh1)
          (C.params, (2, l0, s, k0, layerReachCount C.G C.w l0 s k0, layerDistSum C.G C.w l0 s k0,
            0, 0), (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
          let ev := C.evalAfterK l0 s k0 eh ed
          C.M.acceptCount C.input fPh1
            (C.params, (1, l0, s + 1, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, ev.1, ev.2, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) ∧
      ((∃ k, ∃ hk : k < C.kMaxOf l0, k0 ≤ k ∧ ∃ v, ∃ hv : v < C.width,
          ¬ IsMinIsolatingPair C.G.toLayeredDigraph C.wV
            (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + k + 1, by
              simp only [kMaxOf_eq] at *
              have := Nat.min_le_right ((l0 / C.span + 1) * C.span) C.depth
              have := C.hGd; omega⟩,
              ⟨v, C.hGw ▸ hv⟩)) →
        C.M.acceptCount C.input (remK * (C.fV + 4) + 2 + fPh1)
          (C.params, (2, l0, s, k0, layerReachCount C.G C.w l0 s k0, layerDistSum C.G C.w l0 s k0,
            0, 0), (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] = 0) := by
  have hkMax_le : l0 + C.kMaxOf l0 ≤ C.depth := by
    rw [kMaxOf_eq]
    have := Nat.min_le_right ((l0 / C.span + 1) * C.span) C.depth
    omega
  intro remK
  induction remK with
  | zero =>
    dsimp only
    intro _ eh ed hed _
    simp only [Nat.sub_zero]
    let st2 : DCState E SInit SEdge SWeight :=
      (C.params, (2, l0, s, C.kMaxOf l0, layerReachCount C.G C.w l0 s (C.kMaxOf l0),
        layerDistSum C.G C.w l0 s (C.kMaxOf l0), 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact2 : C.M.action st2 = .nop := by simp [st2, layeredDCQM_action]
    obtain ⟨hcK_le, hsK_le⟩ := C.layerCountSum_le l0 s (C.kMaxOf l0) hkMax_le hs
    have hSz2 := C.sz 2 l0 s (C.kMaxOf l0) (layerReachCount C.G C.w l0 s (C.kMaxOf l0))
      (layerDistSum C.G C.w l0 s (C.kMaxOf l0)) 0 0 0 0 0 0 0 0 0 0 0 ed 0 false true eh
      C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK_le hsK_le
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) hed (Nat.zero_le _) C.hDefEd C.hDefW
    have hnxt2 : C.M.next (st2, none) =
        (C.params, (1, l0, s + 1, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp [st2, layeredDCQM_next, kMaxOf_eq]
    have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (fPh1 + 1) st2 [] :=
      .nop hSz2 hact2 (by rw [hnxt2]; exact hPh1 eh ed hed)
    have hle : fPh1 + 1 ≤ 0 * (C.fV + 4) + 2 + fPh1 := by omega
    refine ⟨hB.mono_fuel hle, fun _ => ?_, fun ⟨k, hk, hge, _⟩ => by omega⟩
    rw [hB.acceptCount_eq_of_le hle]
    have hev : C.evalAfterK l0 s (C.kMaxOf l0) eh ed = (eh, ed) := by
      unfold evalAfterK; split_ifs with h <;> [omega; rfl]
    simp [StackNondetQM.acceptCount_succ, hact2, hnxt2, hev]
  | succ remK ihK =>
    dsimp only
    intro hrem eh ed hed hIsoK0
    set k := C.kMaxOf l0 - (remK + 1)
    have hk_lt : k < C.kMaxOf l0 := by omega
    have hk_succ : k + 1 = C.kMaxOf l0 - remK := by omega
    have hkD : l0 + k + 1 ≤ C.depth := by omega
    obtain ⟨hcK_le, hsK_le⟩ := C.layerCountSum_le l0 s k (by omega) hs
    let st2 : DCState E SInit SEdge SWeight :=
      (C.params, (2, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k, 0, 0),
        (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
        C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact2 : C.M.action st2 = .nop := by simp [st2, layeredDCQM_action]
    have hnxt2 : C.M.next (st2, none) =
        (C.params, (3, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          layerReachPrefix C.G C.w l0 s (k + 1) 0, layerSumPrefix C.G C.w l0 s (k + 1) 0),
          (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp [st2, layeredDCQM_next, hk_lt, layerReachPrefix_zero, layerSumPrefix_zero]
    have hSz2 := C.sz 2 l0 s k (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k)
      0 0 0 0 0 0 0 0 0 0 0 ed 0 false true eh C.B.defaultEdge C.B.defaultWeight
      (by omega) hl0.le hs.le (by omega) hcK_le hsK_le (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hed (Nat.zero_le _)
      C.hDefEd C.hDefW
    let fNext := remK * (C.fV + 4) + 2 + fPh1
    by_cases hIsoNext : ∀ v (hv : v < C.width),
        IsMinIsolatingPair C.G.toLayeredDigraph C.wV
          (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
          (⟨l0 + k + 1, by have := C.hGd; omega⟩, ⟨v, C.hGw ▸ hv⟩)
    · have hIsoNext' : ∀ u (hu : u < C.G.width),
          IsMinIsolatingPair C.G.toLayeredDigraph C.wV
            (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + (C.kMaxOf l0 - remK), by have := C.hGd; omega⟩, ⟨u, hu⟩) := fun u hu => by
        have := hIsoNext u (C.hGw ▸ hu)
        simpa only [← hk_succ, Nat.add_assoc] using this
      have hPh2_next : ∀ eh' ed', ed' ≤ C.depth * C.Wmax →
          C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fNext
            (C.params, (2, l0, s, k + 1, layerReachCount C.G C.w l0 s (k + 1),
              layerDistSum C.G C.w l0 s (k + 1), 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, eh', ed', 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] := by
        intro eh' ed' hed'
        have := (ihK (by omega) eh' ed' hed' hIsoNext').1
        rwa [← hk_succ] at this
      obtain ⟨hBV, hAV_good, _⟩ := C.vLoop l0 s k hl0 hs hkD hIsoK0 fNext hPh2_next
        C.width le_rfl eh ed hed
      simp only [Nat.sub_self] at hBV hAV_good
      have hB2 : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
          (C.width * (C.fU + C.tW + 6) + 2 + fNext + 1) _ [] :=
        .nop hSz2 hact2 (by rw [hnxt2]; exact hBV)
      have hle2 : C.width * (C.fU + C.tW + 6) + 2 + fNext + 1 ≤
          (remK + 1) * (C.fV + 4) + 2 + fPh1 := by
        have hm : C.width * (C.fU + C.tW + 6) ≤ (C.width + 1) * (C.fU + C.tW + 6) :=
          Nat.mul_le_mul_right _ (Nat.le_succ C.width)
        have hr : (remK + 1) * (C.fV + 4) + 2 + fPh1 = (C.fV + 4) + fNext := by
          dsimp only [fNext]; ring
        have hfV : C.fV = (C.width + 1) * (C.fU + C.tW + 6) + 4 := rfl
        omega
      have hStep2 : C.M.acceptCount C.input ((remK + 1) * (C.fV + 4) + 2 + fPh1)
          (C.params, (2, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            0, 0), (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
          let ev := C.evalAfterV l0 s k 0 eh ed
          C.M.acceptCount C.input fNext
            (C.params, (2, l0, s, k + 1, layerReachCount C.G C.w l0 s (k + 1),
              layerDistSum C.G C.w l0 s (k + 1), 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, ev.1, ev.2, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] := by
        rw [hB2.acceptCount_eq_of_le hle2]
        rw [StackNondetQM.acceptCount_succ, hact2]; dsimp only
        rw [hnxt2]
        exact hAV_good (fun v hv _ => hIsoNext v hv)
      let ev := C.evalAfterV l0 s k 0 eh ed
      have hev_le : ev.2 ≤ C.depth * C.Wmax := by
        dsimp only [ev, evalAfterV]
        split_ifs with h
        · cases hlm : layerMinDist C.G C.w l0 s (k + 1) C.targetV with
          | none => exact hed
          | some d =>
            exact (C.wmax_path (by omega) hs h.2.2.2.2 hlm).trans
              (Nat.mul_le_mul_right C.Wmax (by omega))
        · exact hed
      have hih := ihK (by omega) ev.1 ev.2 hev_le hIsoNext'
      rw [← hk_succ] at hih
      refine ⟨hB2.mono_fuel hle2, ?_, ?_⟩
      · intro hall
        rw [hStep2, hih.2.1 (fun k' hk' hge v hv => hall k' hk' (by omega) v hv)]
        have hevEq : C.evalAfterK l0 s (k + 1) ev.1 ev.2 = C.evalAfterK l0 s k eh ed := by
          unfold evalAfterK
          dsimp only [ev, evalAfterV]
          by_cases hbase : l0 = C.startL ∧ s = C.startV ∧ C.targetV < C.width
          · rcases hbase with ⟨hlEq, hsEq, htv⟩
            rw [hlEq, hsEq]
            by_cases ht : C.startL + k + 1 = C.targetL
            · have h1 : ¬(C.startL + (k + 1) < C.targetL) := by omega
              have h2 : C.startL + k < C.targetL ∧ C.targetL ≤ C.startL + C.kMaxOf C.startL := by
                rw [← hlEq]; omega
              have hsub : C.targetL - C.startL = k + 1 := by omega
              simp only [ht, h1, h2, hsub, htv, Nat.zero_le, and_self,
                true_and, false_and, ↓reduceIte]
            · have hiff' : (C.startL + (k + 1) < C.targetL ∧
                  C.targetL ≤ C.startL + C.kMaxOf C.startL) ↔
                  (C.startL + k < C.targetL ∧
                  C.targetL ≤ C.startL + C.kMaxOf C.startL) := by
                omega
              simp only [ht, htv, Nat.zero_le, and_self, true_and, and_true, ↓reduceIte, hiff']
          · have h1 : ¬(l0 = C.startL ∧ s = C.startV ∧ l0 + k + 1 = C.targetL ∧
                0 ≤ C.targetV ∧ C.targetV < C.width) := fun h => hbase ⟨h.1, h.2.1, h.2.2.2.2⟩
            have h2 : ¬(l0 = C.startL ∧ s = C.startV ∧ l0 + (k + 1) < C.targetL ∧
                C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) :=
              fun h => hbase ⟨h.1, h.2.1, h.2.2.2.2⟩
            have h3 : ¬(l0 = C.startL ∧ s = C.startV ∧ l0 + k < C.targetL ∧
                C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) :=
              fun h => hbase ⟨h.1, h.2.1, h.2.2.2.2⟩
            simp only [h1, h2, h3, ↓reduceIte]
        rw [hevEq]
      · rintro ⟨kBad, hkBad, hge, vBad, hvBad, hnot⟩
        rw [hStep2]
        have hne : kBad ≠ k := by
          intro h; subst h; exact hnot (hIsoNext vBad hvBad)
        exact hih.2.2 ⟨kBad, hkBad, by omega, vBad, hvBad, hnot⟩
    · -- Isolation fails at layer `l0 + k + 1`: `vLoop_stopAtBad` halts and rejects at `≤ vBad`.
      push Not at hIsoNext
      obtain ⟨vBad, hvBad, hnot⟩ := hIsoNext
      obtain ⟨hBStop, hAStop⟩ :=
        C.vLoop_stopAtBad l0 s k vBad hl0 hs hkD hvBad hIsoK0 hnot
          (vBad + 1) (Nat.succ_pos _) le_rfl eh ed hed
      simp only [Nat.sub_self] at hBStop hAStop
      have hB2 : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
          ((vBad + 1) * (C.fU + C.tW + 6) + 1) st2 [] :=
        .nop hSz2 hact2 (by rw [hnxt2]; exact hBStop)
      have hle2 : (vBad + 1) * (C.fU + C.tW + 6) + 1 ≤ (remK + 1) * (C.fV + 4) + 2 + fPh1 := by
        have hm1 : (vBad + 1) * (C.fU + C.tW + 6) ≤ C.fV := by
          change (vBad + 1) * (C.fU + C.tW + 6) ≤ (C.width + 1) * (C.fU + C.tW + 6) + 4
          exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_right _ 4)
        have hm2 : C.fV + 4 ≤ (remK + 1) * (C.fV + 4) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        exact Nat.le_trans (Nat.add_le_add_right hm1 1) (by omega)
      refine ⟨hB2.mono_fuel hle2, fun hall => absurd (hall k hk_lt le_rfl vBad hvBad) hnot,
        fun _ => ?_⟩
      rw [hB2.acceptCount_eq_of_le hle2]
      rw [StackNondetQM.acceptCount_succ, hact2]; dsimp only
      rw [hnxt2, hAStop]


end DCValidCtx

end LayeredDCProof

end Papers.arxiv_2512_09374
