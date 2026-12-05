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
import Papers.arxiv_2512_09374.ReachabilityDoubleCountMid
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Correctness and Unconditional Unambiguity of `layeredDCQM`

Proves `layeredDCQM_reject_init` and `layeredDCQM_valid_spec`: for any `LayeredDCBackend`, the
stack-free nondeterministic query machine `layeredDCQM B` runs within the explicit polynomial fuel
`tI + 1 + dcBodyFuel ...` and workspace `Smax`, has `acceptCount ≤ 1` unconditionally on every
input (even on non-isolating weights or malformed inputs), and accepts with `acceptCount = 1` iff
the block system `B^blockExp` is min-isolating and the selected `evalMode` condition holds
(`0`: `WeightCheck`, `1`: reachability, `2`: exact minimum full-path weight `= targetW`,
`≥ 3`: bit `targetW` of minimum full-path weight).
-/

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

section LayeredDCProof

namespace DCValidCtx

variable {E SInit SEdge SWeight : Type} (C : DCValidCtx E SInit SEdge SWeight)

private theorem kMaxOf_add_le (l : ℕ) (hl : l ≤ C.depth) : l + C.kMaxOf l ≤ C.depth := by
  rw [kMaxOf_eq]
  have := Nat.min_le_right ((l / C.span + 1) * C.span) C.depth
  omega

/-- Target-evaluation accumulator after finishing `(l0, s)` for `s ∈ [s0, width)`. -/
private def evalAfterS (l0 s0 : ℕ) (eh : Bool) (ed : ℕ) : Bool × ℕ :=
  if l0 = C.startL ∧ s0 ≤ C.startV ∧ C.startV < C.width ∧
      l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width then
    match layerMinDist C.G C.w l0 C.startV (C.targetL - l0) C.targetV with
    | none => (eh, ed)
    | some d => (true, d)
  else (eh, ed)

/-- Target-evaluation accumulator after finishing `l0 ∈ [l0Start, depth)`. -/
private def evalAfterL0 (l0Start : ℕ) (eh : Bool) (ed : ℕ) : Bool × ℕ :=
  if l0Start ≤ C.startL ∧ C.startL < C.depth ∧ C.startV < C.width ∧
      C.startL < C.targetL ∧ C.targetL ≤ C.startL + C.kMaxOf C.startL ∧
      C.targetV < C.width then
    match layerMinDist C.G C.w C.startL C.startV (C.targetL - C.startL) C.targetV with
    | none => (eh, ed)
    | some d => (true, d)
  else (eh, ed)

/-- Lemma E1: Inner `s`-loop of Phase 1 at a fixed start layer `l0 < depth`. -/
private theorem sLoop (l0 : ℕ) (hl0 : l0 < C.depth) (fNextL : ℕ)
    (hNextL : ∀ eh ed, ed ≤ C.depth * C.Wmax →
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fNextL
        (C.params, (1, l0 + 1, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) :
    ∀ (remS : ℕ) (_ : remS ≤ C.width) (eh : Bool) (ed : ℕ) (_ : ed ≤ C.depth * C.Wmax),
      let s0 := C.width - remS
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (remS * (C.fK + 4) + 2 + fNextL)
        (C.params, (1, l0, s0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
      ((∀ s (hs : s < C.width), s0 ≤ s → ∀ k (hk : k < C.kMaxOf l0), ∀ v (hv : v < C.width),
          IsMinIsolatingPair C.G.toLayeredDigraph C.wV
            (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + k + 1, by
              have := C.kMaxOf_add_le l0 hl0.le; have := C.hGd; omega⟩,
              ⟨v, C.hGw ▸ hv⟩)) →
        C.M.acceptCount C.input (remS * (C.fK + 4) + 2 + fNextL)
          (C.params, (1, l0, s0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
          let ev := C.evalAfterS l0 s0 eh ed
          C.M.acceptCount C.input fNextL
            (C.params, (1, l0 + 1, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, ev.1, ev.2, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) ∧
      ((∃ s, ∃ hs : s < C.width, s0 ≤ s ∧ ∃ k, ∃ hk : k < C.kMaxOf l0, ∃ v, ∃ hv : v < C.width,
          ¬ IsMinIsolatingPair C.G.toLayeredDigraph C.wV
            (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + k + 1, by
              have := C.kMaxOf_add_le l0 hl0.le; have := C.hGd; omega⟩,
              ⟨v, C.hGw ▸ hv⟩)) →
        C.M.acceptCount C.input (remS * (C.fK + 4) + 2 + fNextL)
          (C.params, (1, l0, s0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, eh, ed, 0),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] = 0) := by
  intro remS
  induction remS with
  | zero =>
    dsimp only
    intro _ eh ed hed
    simp only [Nat.sub_zero]
    let st1 := (C.params, (1, l0, C.width, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact1 : C.M.action st1 = .nop := by simp [st1, layeredDCQM_action]
    have hnxt1 : C.M.next (st1, none) =
        (C.params, (1, l0 + 1, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp [st1, layeredDCQM_next, hl0]
    have hSz1 := C.sz 1 l0 C.width 0 1 0 0 0 0 0 0 0 0 0 0 0 0 ed 0 false true eh
      C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le le_rfl (Nat.zero_le _) C.hw1
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) hed (Nat.zero_le _) C.hDefEd C.hDefW
    have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (fNextL + 1) st1 [] :=
      .nop hSz1 hact1 (by rw [hnxt1]; exact hNextL eh ed hed)
    have hle : fNextL + 1 ≤ 0 * (C.fK + 4) + 2 + fNextL := by omega
    refine ⟨hB.mono_fuel hle, fun _ => ?_, fun ⟨s, hs, hge, _⟩ => by omega⟩
    rw [hB.acceptCount_eq_of_le hle]
    have hev : C.evalAfterS l0 C.width eh ed = (eh, ed) := by
      unfold evalAfterS; split_ifs with h <;> [omega; rfl]
    simp [StackNondetQM.acceptCount_succ, hact1, hnxt1, hev]
  | succ remS ihS =>
    dsimp only
    intro hrem eh ed hed
    set s := C.width - (remS + 1)
    have hs_lt : s < C.width := by omega
    have hs_succ : s + 1 = C.width - remS := by omega
    let st1 := (C.params, (1, l0, s, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact1 : C.M.action st1 = .nop := by simp [st1, layeredDCQM_action]
    have hnxt1 : C.M.next (st1, none) =
        (C.params, (2, l0, s, 0, layerReachCount C.G C.w l0 s 0, layerDistSum C.G C.w l0 s 0,
          0, 0), (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, eh, ed, 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp [st1, layeredDCQM_next, hl0, hs_lt, layerReachCount_zero C.G C.w (C.hGw ▸ hs_lt),
        layerDistSum_zero]
    have hSz1 := C.sz 1 l0 s 0 1 0 0 0 0 0 0 0 0 0 0 0 0 ed 0 false true eh
      C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le hs_lt.le (Nat.zero_le _) C.hw1
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) hed (Nat.zero_le _) C.hDefEd C.hDefW
    let fNext := remS * (C.fK + 4) + 2 + fNextL
    have hPh1_next : ∀ eh' ed', ed' ≤ C.depth * C.Wmax →
        C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fNext
          (C.params, (1, l0, s + 1, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, eh', ed', 0),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] := by
      intro eh' ed' hed'
      have := (ihS (by omega) eh' ed' hed').1
      rwa [← hs_succ] at this
    have hIso0 : ∀ u (hu : u < C.G.width),
        IsMinIsolatingPair C.G.toLayeredDigraph C.wV
          (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs_lt⟩)
          (⟨l0 + 0, by have := C.hGd; omega⟩, ⟨u, hu⟩) := fun u hu p q _ _ =>
      LayeredDigraph.Path.eq_of_layer_le_succ
        (by simp [RectLayeredDigraph.toLayeredDigraph_layer]) p q
    obtain ⟨hBK, hAK_good, hAK_bad⟩ := C.kLoop l0 s hl0 hs_lt fNext hPh1_next
      (C.kMaxOf l0) le_rfl eh ed hed (by simpa only [Nat.sub_self] using hIso0)
    simp only [Nat.sub_self] at hBK hAK_good hAK_bad
    have hB1 : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
        (C.kMaxOf l0 * (C.fV + 4) + 2 + fNext + 1) st1 [] :=
      .nop hSz1 hact1 (by rw [hnxt1]; exact hBK)
    have hkMax_leD : C.kMaxOf l0 ≤ C.depth := by
      rw [kMaxOf_eq]
      have := Nat.min_le_right ((l0 / C.span + 1) * C.span) C.depth
      omega
    have hle1 : C.kMaxOf l0 * (C.fV + 4) + 2 + fNext + 1 ≤
        (remS + 1) * (C.fK + 4) + 2 + fNextL := by
      have hm : C.kMaxOf l0 * (C.fV + 4) + 1 ≤ C.fK := by
        have h1 : C.kMaxOf l0 * (C.fV + 4) ≤ (C.depth + 1) * (C.fV + 4) :=
          Nat.mul_le_mul_right _ (Nat.le_succ_of_le hkMax_leD)
        exact (Nat.add_le_add_right h1 1).trans (Nat.add_le_add_left (by decide : 1 ≤ 4) _)
      have hr : (remS + 1) * (C.fK + 4) + 2 + fNextL = (C.fK + 4) + fNext := by
        dsimp only [fNext]; ring
      rw [hr]
      calc C.kMaxOf l0 * (C.fV + 4) + 2 + fNext + 1
          = (C.kMaxOf l0 * (C.fV + 4) + 1) + 2 + fNext := by ring
        _ ≤ C.fK + 2 + fNext := Nat.add_le_add_right (Nat.add_le_add_right hm 2) fNext
        _ ≤ (C.fK + 4) + fNext := Nat.add_le_add_right (Nat.add_le_add_left (by decide) _) fNext
    refine ⟨hB1.mono_fuel hle1, ?_, ?_⟩
    · intro hall
      rw [hB1.acceptCount_eq_of_le hle1]
      simp only [StackNondetQM.acceptCount_succ, hact1, hnxt1]
      rw [hAK_good (fun k hk _ v hv => hall s hs_lt le_rfl k hk v hv)]
      let ev := C.evalAfterK l0 s 0 eh ed
      have hev_le : ev.2 ≤ C.depth * C.Wmax := by
        dsimp only [ev]; rw [evalAfterK_eq]
        split_ifs with h
        · cases hlm : layerMinDist C.G C.w l0 s (C.targetL - l0) C.targetV with
          | none => exact hed
          | some d =>
            have htd : l0 + (C.targetL - l0) ≤ C.depth := by
              have := C.kMaxOf_add_le l0 hl0.le; omega
            exact (C.wmax_path htd hs_lt h.2.2.2.2 hlm).trans
              (Nat.mul_le_mul_right C.Wmax (by omega))
        · exact hed
      have hih := (ihS (by omega) ev.1 ev.2 hev_le).2.1
      rw [← hs_succ] at hih
      rw [hih (fun s' hs' hge => hall s' hs' (by omega))]
      have hevEq : C.evalAfterS l0 (s + 1) ev.1 ev.2 = C.evalAfterS l0 s eh ed := by
        unfold evalAfterS
        dsimp only [ev]; rw [evalAfterK_eq]
        by_cases hbase : l0 = C.startL ∧ l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧
            C.targetV < C.width
        · by_cases hseq : s = C.startV
          · have hPk : l0 = C.startL ∧ s = C.startV ∧ l0 + 0 < C.targetL ∧
                C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width :=
              ⟨hbase.1, hseq, by omega, hbase.2.2.1, hbase.2.2.2⟩
            have hPs1 : ¬(l0 = C.startL ∧ s + 1 ≤ C.startV ∧ C.startV < C.width ∧
                l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) :=
              fun h => by omega
            have hPs0 : l0 = C.startL ∧ s ≤ C.startV ∧ C.startV < C.width ∧
                l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width :=
              ⟨hbase.1, by omega, hseq ▸ hs_lt, hbase.2.1, hbase.2.2.1, hbase.2.2.2⟩
            rw [ite_eq_right_iff.mpr fun h => absurd h hPs1,
              ite_eq_left_iff.mpr fun h => absurd hPk h,
              ite_eq_left_iff.mpr fun h => absurd hPs0 h, hseq]
            cases layerMinDist C.G C.w l0 C.startV (C.targetL - l0) C.targetV <;> rfl
          · have hPk : ¬(l0 = C.startL ∧ s = C.startV ∧ l0 + 0 < C.targetL ∧
                C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) :=
              fun h => hseq h.2.1
            have hiff : (l0 = C.startL ∧ s + 1 ≤ C.startV ∧ C.startV < C.width ∧
                l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) ↔
                (l0 = C.startL ∧ s ≤ C.startV ∧ C.startV < C.width ∧
                l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) := by
              constructor <;> intro h <;>
                exact ⟨h.1, by omega, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
            simp only [hPk, ↓reduceIte]
            by_cases hPs0 : l0 = C.startL ∧ s ≤ C.startV ∧ C.startV < C.width ∧
                l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width
            · have hPs1 := hiff.mpr hPs0
              simp only [hPs1, hPs0]
            · have hPs1 : ¬(l0 = C.startL ∧ s + 1 ≤ C.startV ∧ C.startV < C.width ∧
                  l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) :=
                fun h => hPs0 (hiff.mp h)
              simp only [hPs1, hPs0, ↓reduceIte]
        · have h1 : ¬(l0 = C.startL ∧ s = C.startV ∧ l0 + 0 < C.targetL ∧
              C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) :=
            fun h => hbase ⟨h.1, by omega, h.2.2.2.1, h.2.2.2.2⟩
          have h2 : ¬(l0 = C.startL ∧ s + 1 ≤ C.startV ∧ C.startV < C.width ∧
              l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) :=
            fun h => hbase ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
          have h3 : ¬(l0 = C.startL ∧ s ≤ C.startV ∧ C.startV < C.width ∧
              l0 < C.targetL ∧ C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) :=
            fun h => hbase ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
          simp only [h2, h1, h3, ↓reduceIte]
      rw [hevEq]
    · rintro ⟨sBad, hsBad, hge, kBad, hkBad, vBad, hvBad, hnot⟩
      rw [hB1.acceptCount_eq_of_le hle1]
      simp only [StackNondetQM.acceptCount_succ, hact1, hnxt1]
      by_cases hseq : sBad = s
      · subst hseq
        exact hAK_bad ⟨kBad, hkBad, Nat.zero_le _, vBad, hvBad, hnot⟩
      · by_cases hisoS : ∀ k (hk : k < C.kMaxOf l0), ∀ v (hv : v < C.width),
            IsMinIsolatingPair C.G.toLayeredDigraph C.wV
              (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs_lt⟩)
              (⟨l0 + k + 1, by
                have := C.kMaxOf_add_le l0 hl0.le; have := C.hGd; omega⟩,
                ⟨v, C.hGw ▸ hv⟩)
        · rw [hAK_good (fun k hk _ v hv => hisoS k hk v hv)]
          let ev := C.evalAfterK l0 s 0 eh ed
          have hev_le : ev.2 ≤ C.depth * C.Wmax := by
            dsimp only [ev]; rw [evalAfterK_eq]
            split_ifs with h
            · cases hlm : layerMinDist C.G C.w l0 s (C.targetL - l0) C.targetV with
              | none => exact hed
              | some d =>
                have htd : l0 + (C.targetL - l0) ≤ C.depth := by
                  have := C.kMaxOf_add_le l0 hl0.le; omega
                exact (C.wmax_path htd hs_lt h.2.2.2.2 hlm).trans
                  (Nat.mul_le_mul_right C.Wmax (by omega))
            · exact hed
          have hih := (ihS (by omega) ev.1 ev.2 hev_le).2.2
          rw [← hs_succ] at hih
          exact hih ⟨sBad, hsBad, by omega, kBad, hkBad, vBad, hvBad, hnot⟩
        · push Not at hisoS
          obtain ⟨kB, hkB, vB, hvB, hnotB⟩ := hisoS
          exact hAK_bad ⟨kB, hkB, Nat.zero_le _, vB, hvB, hnotB⟩

/-- Lemma E2: Outer `l0`-loop of Phase 1 from `l0 = depth - remL` to `depth`, entering Phase 15. -/
private theorem l0Loop (fPh15 : ℕ)
    (hPh15 : ∀ eh ed, ed ≤ C.depth * C.Wmax →
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fPh15
        (C.params, (15, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) :
    ∀ (remL : ℕ) (_ : remL ≤ C.depth) (eh : Bool) (ed : ℕ) (_ : ed ≤ C.depth * C.Wmax),
      let l0 := C.depth - remL
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
        (remL * (C.width + 1) * (C.fK + 4) + 2 + fPh15)
        (C.params, (1, l0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
      ((∀ (l : ℕ) (hl : l < C.depth), l0 ≤ l → ∀ s (hs : s < C.width),
          ∀ (k : ℕ) (hk : k < C.kMaxOf l), ∀ v (hv : v < C.width),
          IsMinIsolatingPair C.G.toLayeredDigraph C.wV
            (⟨l, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l + k + 1, by
              have := C.kMaxOf_add_le l hl.le; have := C.hGd; omega⟩,
              ⟨v, C.hGw ▸ hv⟩)) →
        C.M.acceptCount C.input (remL * (C.width + 1) * (C.fK + 4) + 2 + fPh15)
          (C.params, (1, l0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge,
            C.B.defaultWeight) [] =
          let ev := C.evalAfterL0 l0 eh ed
          C.M.acceptCount C.input fPh15
            (C.params, (15, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, ev.1, ev.2, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) ∧
      ((∃ l, ∃ hl : l < C.depth, l0 ≤ l ∧ ∃ s, ∃ hs : s < C.width, ∃ k, ∃ hk : k < C.kMaxOf l,
          ∃ v, ∃ hv : v < C.width,
          ¬ IsMinIsolatingPair C.G.toLayeredDigraph C.wV
            (⟨l, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l + k + 1, by
              have := C.kMaxOf_add_le l hl.le; have := C.hGd; omega⟩,
              ⟨v, C.hGw ▸ hv⟩)) →
        C.M.acceptCount C.input (remL * (C.width + 1) * (C.fK + 4) + 2 + fPh15)
          (C.params, (1, l0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge,
            C.B.defaultWeight) [] = 0) := by
  intro remL
  induction remL with
  | zero =>
    dsimp only
    intro _ eh ed hed
    simp only [Nat.sub_zero]
    let st1 := (C.params, (1, C.depth, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact1 : C.M.action st1 = .nop := by simp [st1, layeredDCQM_action]
    have hnxt1 : C.M.next (st1, none) =
        (C.params, (15, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp [st1, layeredDCQM_next]
    have hSz1 := C.sz 1 C.depth 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 ed 0 false true eh
      C.B.defaultEdge C.B.defaultWeight (by omega) le_rfl (Nat.zero_le _) (Nat.zero_le _) C.hw1
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) hed (Nat.zero_le _) C.hDefEd C.hDefW
    have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (fPh15 + 1) st1 [] :=
      .nop hSz1 hact1 (by rw [hnxt1]; exact hPh15 eh ed hed)
    have hle : fPh15 + 1 ≤ 0 * (C.width + 1) * (C.fK + 4) + 2 + fPh15 := by omega
    refine ⟨hB.mono_fuel hle, fun _ => ?_, fun ⟨l, hl, hge, _⟩ => by omega⟩
    rw [hB.acceptCount_eq_of_le hle]
    have hev : C.evalAfterL0 C.depth eh ed = (eh, ed) := by
      unfold evalAfterL0; split_ifs with h <;> [omega; rfl]
    simp [StackNondetQM.acceptCount_succ, hact1, hnxt1, hev]
  | succ remL ihL =>
    dsimp only
    intro hrem eh ed hed
    set l0 := C.depth - (remL + 1)
    have hl0 : l0 < C.depth := by omega
    have hl0_succ : l0 + 1 = C.depth - remL := by omega
    let fNext := remL * (C.width + 1) * (C.fK + 4) + 2 + fPh15
    have hNextL : ∀ eh' ed', ed' ≤ C.depth * C.Wmax →
        C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fNext
          (C.params, (1, l0 + 1, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, eh', ed', 0), C.B.initState, C.B.defaultEdge,
            C.B.defaultWeight) [] := by
      intro eh' ed' hed'
      have := (ihL (by omega) eh' ed' hed').1
      rwa [← hl0_succ] at this
    obtain ⟨hBS, hAS_good, hAS_bad⟩ :=
      C.sLoop l0 hl0 fNext hNextL C.width le_rfl eh ed hed
    simp only [Nat.sub_self] at hBS hAS_good hAS_bad
    have hle : C.width * (C.fK + 4) + 2 + fNext ≤
        (remL + 1) * (C.width + 1) * (C.fK + 4) + 2 + fPh15 := by
      have h1 : (remL + 1) * (C.width + 1) * (C.fK + 4) =
          remL * (C.width + 1) * (C.fK + 4) + (C.width + 1) * (C.fK + 4) := by ring
      have h2 : (C.width + 1) * (C.fK + 4) = C.width * (C.fK + 4) + (C.fK + 4) := by ring
      dsimp only [fNext]; omega
    refine ⟨hBS.mono_fuel hle, ?_, ?_⟩
    · intro hall
      rw [hBS.acceptCount_eq_of_le hle]
      rw [hAS_good (fun s hs _ k hk v hv => hall l0 hl0 le_rfl s hs k hk v hv)]
      let ev := C.evalAfterS l0 0 eh ed
      have hev_le : ev.2 ≤ C.depth * C.Wmax := by
        dsimp only [ev, evalAfterS]
        split_ifs with h
        · cases hlm : layerMinDist C.G C.w l0 C.startV (C.targetL - l0) C.targetV with
          | none => exact hed
          | some d =>
            have htd : l0 + (C.targetL - l0) ≤ C.depth := by
              have := C.kMaxOf_add_le l0 hl0.le; omega
            exact (C.wmax_path htd h.2.2.1 h.2.2.2.2.2 hlm).trans
              (Nat.mul_le_mul_right C.Wmax (by omega))
        · exact hed
      have hih := (ihL (by omega) ev.1 ev.2 hev_le).2.1
      rw [← hl0_succ] at hih
      rw [hih (fun l hl hge s hs k hk v hv => hall l hl (by omega) s hs k hk v hv)]
      have hevEq : C.evalAfterL0 (l0 + 1) ev.1 ev.2 = C.evalAfterL0 l0 eh ed := by
        unfold evalAfterL0
        dsimp only [ev, evalAfterS]
        by_cases hbase : C.startL < C.depth ∧ C.startV < C.width ∧
            C.startL < C.targetL ∧ C.targetL ≤ C.startL + C.kMaxOf C.startL ∧
            C.targetV < C.width
        · by_cases hleq : l0 = C.startL
          · rw [← hleq]
            have h1 : ¬(l0 + 1 ≤ l0) := by omega
            have hb1 : l0 < C.depth := hl0
            have hb2 : C.startV < C.width := hbase.2.1
            have hb3 : l0 < C.targetL := hleq ▸ hbase.2.2.1
            have hb4 : C.targetL ≤ l0 + C.kMaxOf l0 := hleq ▸ hbase.2.2.2.1
            have hb5 : C.targetV < C.width := hbase.2.2.2.2
            simp only [hb1, hb2, hb3, hb4, hb5, h1, le_refl, Nat.zero_le, and_self,
              false_and, ↓reduceIte]
          · have hiff : (l0 + 1 ≤ C.startL) ↔ (l0 ≤ C.startL) := by omega
            simp [hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2, hleq, hiff]
        · have h1 : ¬(l0 = C.startL ∧ 0 ≤ C.startV ∧ C.startV < C.width ∧ l0 < C.targetL ∧
              C.targetL ≤ l0 + C.kMaxOf l0 ∧ C.targetV < C.width) := by
            rintro ⟨heq, _, h2, h3, h4, h5⟩
            rw [heq] at hl0 h3 h4
            exact hbase ⟨hl0, h2, h3, h4, h5⟩
          have h2 : ¬(l0 + 1 ≤ C.startL ∧ C.startL < C.depth ∧ C.startV < C.width ∧
              C.startL < C.targetL ∧ C.targetL ≤ C.startL + C.kMaxOf C.startL ∧
              C.targetV < C.width) := fun h => hbase h.2
          have h3 : ¬(l0 ≤ C.startL ∧ C.startL < C.depth ∧ C.startV < C.width ∧
              C.startL < C.targetL ∧ C.targetL ≤ C.startL + C.kMaxOf C.startL ∧
              C.targetV < C.width) := fun h => hbase h.2
          simp only [h1, h2, h3, ↓reduceIte]
      rw [hevEq]
    · rintro ⟨lBad, hlBad, hge, sBad, hsBad, kBad, hkBad, vBad, hvBad, hnot⟩
      rw [hBS.acceptCount_eq_of_le hle]
      by_cases hleq : lBad = l0
      · subst hleq
        exact hAS_bad ⟨sBad, hsBad, Nat.zero_le _, kBad, hkBad, vBad, hvBad, hnot⟩
      · by_cases hisoL : ∀ s (hs : s < C.width), ∀ (k : ℕ) (hk : k < C.kMaxOf l0),
            ∀ v (hv : v < C.width),
            IsMinIsolatingPair C.G.toLayeredDigraph C.wV
              (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
              (⟨l0 + k + 1, by
                have := C.kMaxOf_add_le l0 hl0.le; have := C.hGd; omega⟩,
                ⟨v, C.hGw ▸ hv⟩)
        · rw [hAS_good (fun s hs _ k hk v hv => hisoL s hs k hk v hv)]
          let ev := C.evalAfterS l0 0 eh ed
          have hev_le : ev.2 ≤ C.depth * C.Wmax := by
            dsimp only [ev, evalAfterS]
            split_ifs with h
            · cases hlm : layerMinDist C.G C.w l0 C.startV (C.targetL - l0) C.targetV with
              | none => exact hed
              | some d =>
                have htd : l0 + (C.targetL - l0) ≤ C.depth := by
                  have := C.kMaxOf_add_le l0 hl0.le; omega
                exact (C.wmax_path htd h.2.2.1 h.2.2.2.2.2 hlm).trans
                  (Nat.mul_le_mul_right C.Wmax (by omega))
            · exact hed
          have hih := (ihL (by omega) ev.1 ev.2 hev_le).2.2
          rw [← hl0_succ] at hih
          exact hih ⟨lBad, hlBad, by omega, sBad, hsBad, kBad, hkBad, vBad, hvBad, hnot⟩
        · push Not at hisoL
          obtain ⟨sB, hsB, kB, hkB, vB, hvB, hnotB⟩ := hisoL
          exact hAS_bad ⟨sB, hsB, Nat.zero_le _, kB, hkB, vB, hvB, hnotB⟩

/-- Size bound helper for Phase 14/15/18/19 states where
`bestW, evalDist ≤ (depth + 1) * Wmax + 1`. -/
private theorem szFinal (ph idx cur : ℕ) (eh : Bool) (sw : SWeight)
    (hph : ph ≤ 20) (hidx : idx ≤ (C.depth + 1) * C.Wmax + 1)
    (hcur : cur ≤ (C.depth + 1) * C.Wmax) (hsw : (C.encW sw).length ≤ C.subWMax) :
    (C.encS (C.params, (ph, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, idx, true, eh, cur, 0), C.B.initState, C.B.defaultEdge, sw)).length ≤ C.Smax := by
  have hmul : (C.depth + 1) * C.Wmax ≤ (C.width + 1) * (C.depth + 1) * (C.Wmax + 1) := by
    have h1 : (C.depth + 1) * C.Wmax ≤ (C.depth + 1) * (C.Wmax + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h2 : (C.depth + 1) * (C.Wmax + 1) ≤ (C.width + 1) * ((C.depth + 1) * (C.Wmax + 1)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (C.width + 1) * ((C.depth + 1) * (C.Wmax + 1)) =
        (C.width + 1) * (C.depth + 1) * (C.Wmax + 1) := by ring
    omega
  refine C.hSbd _ _ _ C.B.defaultEdge sw ?_ C.hDefEd hsw
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Lemma F1: Phase 14 bit-extraction loop tests `idx ≤ targetW ∧ cur.testBit (targetW - idx)` in
`b + 2` steps whenever `cur < 2 ^ b`. -/
private theorem phase14 (eh : Bool) :
    ∀ (b cur idx : ℕ), cur < 2 ^ b → cur ≤ (C.depth + 1) * C.Wmax →
      idx + b ≤ (C.depth + 1) * C.Wmax + 1 →
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (b + 2)
        (C.params, (14, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, idx, true, eh, cur, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
      C.M.acceptCount C.input (b + 2)
        (C.params, (14, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, idx, true, eh, cur, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
        if idx ≤ C.targetW ∧ cur.testBit (C.targetW - idx) = true then 1 else 0 := by
  intro b
  induction b with
  | zero =>
    intro cur idx hlt _ hidx
    have hcur0 : cur = 0 := by simp only [pow_zero, Nat.lt_one_iff] at hlt; exact hlt
    subst hcur0
    let st14 := (C.params, (14, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, idx, true, eh, 0, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    let st19 := (C.params, (19, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, idx, true, eh, 0, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact14 : C.M.action st14 = .nop := by simp [st14, layeredDCQM_action]
    have hnxt14 : C.M.next (st14, none) = st19 := by
      simp [st14, st19, layeredDCQM_next]
    have hact19 : C.M.action st19 = .emitReject := by simp [st19, layeredDCQM_action]
    have hSz14 := C.szFinal 14 idx 0 eh C.B.defaultWeight (by omega) (by omega) (Nat.zero_le _)
      C.hDefW
    have hSz19 := C.szFinal 19 idx 0 eh C.B.defaultWeight (by omega) (by omega) (Nat.zero_le _)
      C.hDefW
    refine ⟨.nop hSz14 hact14 (by rw [hnxt14]; exact .emitReject hSz19 hact19), ?_⟩
    change C.M.acceptCount C.input 2 st14 [] = _
    simp [StackNondetQM.acceptCount_succ, hact14, hnxt14, hact19]
  | succ b ih =>
    intro cur idx hlt hcur hidx
    let st14 := (C.params, (14, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, idx, true, eh, cur, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact14 : C.M.action st14 = .nop := by simp [st14, layeredDCQM_action]
    have hSz14 := C.szFinal 14 idx cur eh C.B.defaultWeight (by omega) (by omega) hcur C.hDefW
    by_cases hc0 : cur = 0
    · subst hc0
      let st19 := (C.params, (19, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, idx, true, eh, 0, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
      have hnxt14 : C.M.next (st14, none) = st19 := by
        simp [st14, st19, layeredDCQM_next]
      have hact19 : C.M.action st19 = .emitReject := by simp [st19, layeredDCQM_action]
      have hSz19 := C.szFinal 19 idx 0 eh C.B.defaultWeight (by omega) (by omega) (Nat.zero_le _)
        C.hDefW
      have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false 2 st14 [] :=
        .nop hSz14 hact14 (by rw [hnxt14]; exact .emitReject hSz19 hact19)
      refine ⟨hB.mono_fuel (by omega), ?_⟩
      rw [hB.acceptCount_eq_of_le (by omega)]
      simp [StackNondetQM.acceptCount_succ, hact14, hnxt14, hact19]
    · by_cases heq : idx = C.targetW
      · subst heq
        have hnxt14 : C.M.next (st14, none) =
            (C.params, (if cur % 2 = 1 then 18 else 19, 0, 0, 0, 0, 0, 0, 0),
              (0, 0, 0, 0, 0, 0, 0, 0), (false, C.targetW, true, eh, cur, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
          simp [st14, layeredDCQM_next, hc0]
        by_cases hmod : cur % 2 = 1
        · have hact18 : C.M.action (C.params, (18, 0, 0, 0, 0, 0, 0, 0),
              (0, 0, 0, 0, 0, 0, 0, 0), (false, C.targetW, true, eh, cur, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) = .emitAccept := by
            simp [layeredDCQM_action]
          have hSz18 := C.szFinal 18 C.targetW cur eh C.B.defaultWeight
            (by omega) (by omega) hcur C.hDefW
          have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false 2 st14 [] :=
            .nop hSz14 hact14
              (by rw [hnxt14]; simp only [hmod, ↓reduceIte]; exact .emitAccept hSz18 hact18)
          refine ⟨hB.mono_fuel (by omega), ?_⟩
          rw [hB.acceptCount_eq_of_le (by omega)]
          have htb : cur.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
          simp [StackNondetQM.acceptCount_succ, hact14, hnxt14, hmod, hact18, htb]
        · have hact19 : C.M.action (C.params, (19, 0, 0, 0, 0, 0, 0, 0),
              (0, 0, 0, 0, 0, 0, 0, 0), (false, C.targetW, true, eh, cur, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) = .emitReject := by
            simp [layeredDCQM_action]
          have hSz19 := C.szFinal 19 C.targetW cur eh C.B.defaultWeight
            (by omega) (by omega) hcur C.hDefW
          have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false 2 st14 [] :=
            .nop hSz14 hact14
              (by rw [hnxt14]; simp only [hmod, ↓reduceIte]; exact .emitReject hSz19 hact19)
          refine ⟨hB.mono_fuel (by omega), ?_⟩
          rw [hB.acceptCount_eq_of_le (by omega)]
          have htb : cur.testBit 0 = false := by
            rw [Nat.testBit_zero]; exact decide_eq_false hmod
          simp [StackNondetQM.acceptCount_succ, hact14, hnxt14, hmod, hact19, htb]
      · have hnxt14 : C.M.next (st14, none) =
            (C.params, (14, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, idx + 1, true, eh, cur / 2, 0), C.B.initState, C.B.defaultEdge,
              C.B.defaultWeight) := by
          simp [st14, layeredDCQM_next, hc0, heq]
        have hlt2 : cur / 2 < 2 ^ b := by
          rw [Nat.pow_succ] at hlt; omega
        obtain ⟨hBnext, hAnext⟩ := ih (cur / 2) (idx + 1) hlt2 ((Nat.div_le_self cur 2).trans hcur)
          (by omega)
        have hfeq : b + 1 + 2 = (b + 2) + 1 := by omega
        rw [hfeq]
        refine ⟨.nop hSz14 hact14 (by rw [hnxt14]; exact hBnext), ?_⟩
        change C.M.acceptCount C.input _ st14 [] = _
        rw [StackNondetQM.acceptCount_succ, hact14]; dsimp only
        rw [hnxt14, hAnext]
        by_cases hleW : idx ≤ C.targetW
        · have hleW' : idx + 1 ≤ C.targetW := by omega
          have hsub : C.targetW - idx = (C.targetW - (idx + 1)) + 1 := by omega
          rw [hsub, Nat.testBit_succ]
          simp [hleW, hleW']
        · have hleW' : ¬(idx + 1 ≤ C.targetW) := by omega
          simp [hleW, hleW']

/-- Exact Phase 15 acceptance predicate given `(eh, ed)`. -/
private def phase15Accepts (eh : Bool) (ed : ℕ) : Bool :=
  if C.evalMode = 0 then true
  else if C.evalMode = 1 then eh
  else if C.evalMode = 2 then
    eh && decide (C.startL ≤ C.depth) && decide (C.startV < C.width) &&
      decide (C.w C.startL C.startV + ed = C.targetW)
  else
    eh && decide (C.startL ≤ C.depth) && decide (C.startV < C.width) &&
      (C.w C.startL C.startV + ed).testBit C.targetW

/-- Lemma F2: Phase 15 finishes evaluation in `tW + Nat.log2 ((depth + 1) * Wmax) + 10` steps. -/
private theorem phase15 (eh : Bool) (ed : ℕ) (hed : ed ≤ C.depth * C.Wmax) :
    let fPh15 := C.tW + Nat.log2 ((C.depth + 1) * C.Wmax) + 10
    C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fPh15
      (C.params, (15, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
    C.M.acceptCount C.input fPh15
      (C.params, (15, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
      if C.phase15Accepts eh ed then 1 else 0 := by
  let fPh15 := C.tW + Nat.log2 ((C.depth + 1) * C.Wmax) + 10
  let st15 := (C.params, (15, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
    (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
  have hact15 : C.M.action st15 = .nop := by simp [st15, layeredDCQM_action]
  have hSz15 := C.sz 15 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 ed 0 false true eh
    C.B.defaultEdge C.B.defaultWeight (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hed (Nat.zero_le _) C.hDefEd C.hDefW
  have hSz18 := C.sz 18 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 ed 0 false true eh
    C.B.defaultEdge C.B.defaultWeight (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hed (Nat.zero_le _) C.hDefEd C.hDefW
  have hSz19 := C.sz 19 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 ed 0 false true eh
    C.B.defaultEdge C.B.defaultWeight (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hed (Nat.zero_le _) C.hDefEd C.hDefW
  have hact18 : C.M.action (C.params, (18, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) =
      .emitAccept := by simp [layeredDCQM_action]
  have hact19 : C.M.action (C.params, (19, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) =
      .emitReject := by simp [layeredDCQM_action]
  by_cases hm0 : C.evalMode = 0
  · have hnxt15 : C.M.next (st15, none) =
        (C.params, (18, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp [st15, layeredDCQM_next, hm0]
    have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false 2 st15 [] :=
      .nop hSz15 hact15 (by rw [hnxt15]; exact .emitAccept hSz18 hact18)
    refine ⟨hB.mono_fuel (by omega), ?_⟩
    rw [hB.acceptCount_eq_of_le (by omega)]
    simp [StackNondetQM.acceptCount_succ, hact15, hnxt15, hact18, phase15Accepts, hm0]
  · by_cases hm1 : C.evalMode = 1
    · have hnxt15 : C.M.next (st15, none) =
          (C.params, (if eh then 18 else 19, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
        simp [st15, layeredDCQM_next, hm1]
      cases eh
      · have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false 2 st15 [] :=
          .nop hSz15 hact15 (by rw [hnxt15]; exact .emitReject hSz19 hact19)
        refine ⟨hB.mono_fuel (by omega), ?_⟩
        rw [hB.acceptCount_eq_of_le (by omega)]
        simp [StackNondetQM.acceptCount_succ, hact15, hnxt15, hact19, phase15Accepts, hm1]
      · have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false 2 st15 [] :=
          .nop hSz15 hact15 (by rw [hnxt15]; exact .emitAccept hSz18 hact18)
        refine ⟨hB.mono_fuel (by omega), ?_⟩
        rw [hB.acceptCount_eq_of_le (by omega)]
        simp [StackNondetQM.acceptCount_succ, hact15, hnxt15, hact18, phase15Accepts, hm1]
    · by_cases hok : eh = true ∧ C.startL ≤ C.depth ∧ C.startV < C.width
      · obtain ⟨rfl, hSL, hSV⟩ := hok
        have hnxt15 : C.M.next (st15, none) =
            (C.params, (17, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, true, ed, 4), C.B.initState, C.B.defaultEdge,
              C.B.startWeight (C.env, C.startL, C.startV)) := by
          simp [st15, layeredDCQM_next, hm0, hm1, hSL, hSV]
        obtain ⟨sw1, hWrun, hWans⟩ := C.hWRun C.startL hSL C.startV hSV
        have hWdone := hWrun.done_eq_true
        have hwt_le : C.w C.startL C.startV ≤ C.Wmax := C.hWle C.startL hSL C.startV hSV
        have htot_le : C.w C.startL C.startV + ed ≤ (C.depth + 1) * C.Wmax := by
          have : (C.depth + 1) * C.Wmax = C.depth * C.Wmax + C.Wmax := by ring
          omega
        by_cases hm2 : C.evalMode = 2
        · have hnxt17 : C.M.next ((C.params, (17, 0, 0, 0, 0, 0, 0, 0),
              (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, true, ed, 4),
              C.B.initState, C.B.defaultEdge, sw1), none) =
              (C.params, (if C.w C.startL C.startV + ed = C.targetW then 18 else 19,
                0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
                (false, 0, true, true, ed, 4), C.B.initState, C.B.defaultEdge,
                C.B.defaultWeight) := by
            simp [layeredDCQM_next, hWdone, hWans, hm2]
          have hSz18' := C.sz 18 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 ed 4 false true true
            C.B.defaultEdge C.B.defaultWeight (by omega) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hed (by omega)
            C.hDefEd C.hDefW
          have hSz19' := C.sz 19 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 ed 4 false true true
            C.B.defaultEdge C.B.defaultWeight (by omega) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hed (by omega)
            C.hDefEd C.hDefW
          have hcont : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false 1
              (C.M.next ((C.params, (17, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
                (false, 0, true, true, ed, 4), C.B.initState, C.B.defaultEdge, sw1), none)) [] := by
            rw [hnxt17]
            by_cases heq : C.w C.startL C.startV + ed = C.targetW
            · simp only [heq, ↓reduceIte]
              exact .emitAccept hSz18' (by simp [layeredDCQM_action])
            · simp only [heq, ↓reduceIte]
              exact .emitReject hSz19' (by simp [layeredDCQM_action])
          obtain ⟨hBW, hAW⟩ := weightSub_run C.B hWrun
            (fun sw hsw => C.sz 17 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 ed 4 false true true
              C.B.defaultEdge sw (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
              (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
              (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
              (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hed (by omega) C.hDefEd hsw)
            hcont
          have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
              (C.tW + 1 + 1 + 1) st15 [] :=
            .nop hSz15 hact15 (by rw [hnxt15]; exact hBW)
          refine ⟨hB.mono_fuel (by omega), ?_⟩
          rw [hB.acceptCount_eq_of_le (by omega)]
          rw [StackNondetQM.acceptCount_succ, hact15]; dsimp only
          rw [hnxt15, hAW, hnxt17]
          by_cases heq : C.w C.startL C.startV + ed = C.targetW
          · simp [heq, layeredDCQM_action, StackNondetQM.acceptCount_succ, phase15Accepts, hm2, hSL,
            hSV]
          · simp [heq, layeredDCQM_action, StackNondetQM.acceptCount_succ, phase15Accepts, hm2, hSL,
            hSV]
        · let b := Nat.log2 ((C.depth + 1) * C.Wmax) + 1
          have hlt2b : C.w C.startL C.startV + ed < 2 ^ b :=
            htot_le.trans_lt Nat.lt_log2_self
          have hb_le : 0 + b ≤ (C.depth + 1) * C.Wmax + 1 := by
            have := Nat.log2_le_self ((C.depth + 1) * C.Wmax); omega
          obtain ⟨hB14, hA14⟩ := C.phase14 true b (C.w C.startL C.startV + ed) 0 hlt2b htot_le hb_le
          have hnxt17 : C.M.next ((C.params, (17, 0, 0, 0, 0, 0, 0, 0),
              (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, true, ed, 4),
              C.B.initState, C.B.defaultEdge, sw1), none) =
              (C.params, (14, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
                (false, 0, true, true, C.w C.startL C.startV + ed, 0),
                C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
            simp [layeredDCQM_next, hWdone, hWans, hm2]
          obtain ⟨hBW, hAW⟩ := weightSub_run C.B hWrun
            (fun sw hsw => C.sz 17 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 ed 4 false true true
              C.B.defaultEdge sw (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
              (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
              (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
              (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hed (by omega) C.hDefEd hsw)
            (by rw [hnxt17]; exact hB14)
          have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
              (C.tW + 1 + (b + 2) + 1) st15 [] :=
            .nop hSz15 hact15 (by rw [hnxt15]; exact hBW)
          refine ⟨hB.mono_fuel (by dsimp only [fPh15, b]; omega), ?_⟩
          rw [hB.acceptCount_eq_of_le (by dsimp only [fPh15, b]; omega)]
          rw [StackNondetQM.acceptCount_succ, hact15]; dsimp only
          rw [hnxt15, hAW, hnxt17, hA14]
          simp [phase15Accepts, hm0, hm1, hm2, hSL, hSV]
      · have hnxt15 : C.M.next (st15, none) =
            (C.params, (19, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, true, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
          simp [st15, layeredDCQM_next, hm0, hm1, hok]
        have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false 2 st15 [] :=
          .nop hSz15 hact15 (by rw [hnxt15]; exact .emitReject hSz19 hact19)
        refine ⟨hB.mono_fuel (by omega), ?_⟩
        rw [hB.acceptCount_eq_of_le (by omega)]
        rw [StackNondetQM.acceptCount_succ, hact15]; dsimp only
        rw [hnxt15, StackNondetQM.acceptCount_succ, hact19]
        have hf : (eh && decide (C.startL ≤ C.depth) && decide (C.startV < C.width)) = false := by
          cases eh
          · simp
          · by_cases h1 : C.startL ≤ C.depth <;> by_cases h2 : C.startV < C.width <;> simp_all
        by_cases hm2 : C.evalMode = 2 <;> simp [phase15Accepts, hm0, hm1, hm2, hf]

end DCValidCtx

public section

/-! #### Public `layeredDCQM` Execution Specifications -/

/-- Specification of `layeredDCQM B` when initialization rejects (`initOk = false`, `width = 0`,
or `span = 0`): halts deterministically in `tI + 2` steps with `acceptCount = 0`. -/
theorem layeredDCQM_reject_init {E SInit SEdge SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool}
    {encEd : SEdge ↪ List Bool} {encW : SWeight ↪ List Bool}
    (B : LayeredDCBackend E SInit SEdge SWeight)
    {input : List Bool} {Smax PosMax subIMax tI : ℕ} {sI1 : SInit}
    (hInitRun : DetSubRun encI B.initDone B.actInit B.nextInit input subIMax PosMax tI
      B.initState sI1)
    (hRej : B.initOk sI1 = false ∨ (B.initParams sI1).1.1 = 0 ∨ (B.initParams sI1).1.2.2.1 = 0)
    (hSz0 : ∀ si : SInit, (encI si).length ≤ subIMax →
      (encDCState encE encI encEd encW
        (defaultDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, false, 0, 0), si, B.defaultEdge, B.defaultWeight)).length ≤ Smax)
    (hSz19 : (encDCState encE encI encEd encW
        (defaultDCParams B.defaultEnv, (19, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, false, 0, 0), B.initState, B.defaultEdge, B.defaultWeight)).length ≤
        Smax) :
    (layeredDCQM B).BoundedExec (encDCState encE encI encEd encW) input Smax PosMax false
      (tI + 2) (layeredDCQM B).init [] ∧
    (layeredDCQM B).acceptCount input (tI + 2) (layeredDCQM B).init [] = 0 := by
  have hIdone := hInitRun.done_eq_true
  have hnxt0 : (layeredDCQM B).next ((defaultDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
      (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, false, 0, 0),
      sI1, B.defaultEdge, B.defaultWeight), none) =
      (defaultDCParams B.defaultEnv, (19, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, false, 0, 0), B.initState, B.defaultEdge, B.defaultWeight) := by
    simp only [layeredDCQM_next, ↓reduceIte, hIdone]
    rcases hRej with hok | hw | hsp
    · simp [hok]
    · cases hok : B.initOk sI1
      · simp
      · simp [hw]
    · cases hok : B.initOk sI1
      · simp
      · simp [hsp]
  have hact19 : (layeredDCQM B).action (defaultDCParams B.defaultEnv, (19, 0, 0, 0, 0, 0, 0, 0),
      (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, false, 0, 0),
      B.initState, B.defaultEdge, B.defaultWeight) = .emitReject := by simp [layeredDCQM_action]
  obtain ⟨hBI, hAI⟩ := initSub_run B (fuel := 1) hInitRun hSz0
    (by rw [hnxt0]; exact .emitReject hSz19 hact19)
  have hfeq : tI + 2 = tI + 1 + 1 := by omega
  rw [hfeq]
  refine ⟨hBI, ?_⟩
  change (layeredDCQM B).acceptCount input (tI + 1 + 1)
    (defaultDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
      (false, 0, true, false, 0, 0), B.initState, B.defaultEdge, B.defaultWeight) [] = 0
  rw [hAI, hnxt0]; simp [StackNondetQM.acceptCount_succ, hact19]

/-- Full correctness and unconditional unambiguity (`acceptCount ≤ 1`) of `layeredDCQM B` on any
valid initialized instance. -/
theorem layeredDCQM_valid_spec {E SInit SEdge SWeight : Type}
    {encE : E ↪ List Bool} {encI : SInit ↪ List Bool}
    {encEd : SEdge ↪ List Bool} {encW : SWeight ↪ List Bool}
    (B : LayeredDCBackend E SInit SEdge SWeight)
    {input : List Bool} {Smax PosMax subIMax subEdMax subWMax tI tEd tW : ℕ}
    {sI1 : SInit} {width depth span evalMode startL startV targetL targetV targetW : ℕ}
    {env : E} {G : RectLayeredDigraph} {w : ℕ → ℕ → ℕ} {Wmax blockExp : ℕ}
    (hInitRun : DetSubRun encI B.initDone B.actInit B.nextInit input subIMax PosMax tI
      B.initState sI1)
    (hInitOk : B.initOk sI1 = true)
    (hInitParams : B.initParams sI1 =
      ((width, depth, span, evalMode, startL, startV, targetL, targetV, targetW), env))
    (hw1 : 1 ≤ width) (hsp1 : 1 ≤ span)
    (hGw : G.width = width) (hGd : G.depth = depth) (hGsp : span = 2 ^ blockExp)
    (hWle : ∀ l ≤ depth, ∀ u < width, w l u ≤ Wmax)
    (hEdRun : ∀ l < depth, ∀ u < width, ∀ v < width,
      ∃ se1, DetSubRun encEd B.edgeDone B.actEdge B.nextEdge input subEdMax PosMax tEd
        (B.startEdge (env, l, u, v)) se1 ∧ B.edgeAns se1 = G.edge l u v)
    (hWRun : ∀ l ≤ depth, ∀ u < width,
      ∃ sw1, DetSubRun encW B.weightDone B.actWeight B.nextWeight input subWMax PosMax tW
        (B.startWeight (env, l, u)) sw1 ∧ B.weightAns sw1 = w l u)
    (hSz0 : ∀ si : SInit, (encI si).length ≤ subIMax →
      (encDCState encE encI encEd encW
        (defaultDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, false, 0, 0), si, B.defaultEdge, B.defaultWeight)).length ≤ Smax)
    (hSbd : ∀ (ctrl : DCCtrl) (inn : DCInner) (flg : DCFlags) (se : SEdge) (sw : SWeight),
      (∀ x ∈ [ctrl.1, ctrl.2.1, ctrl.2.2.1, ctrl.2.2.2.1, ctrl.2.2.2.2.1, ctrl.2.2.2.2.2.1,
          ctrl.2.2.2.2.2.2.1, ctrl.2.2.2.2.2.2.2,
          inn.1, inn.2.1, inn.2.2.1, inn.2.2.2.1, inn.2.2.2.2.1, inn.2.2.2.2.2.1,
          inn.2.2.2.2.2.2.1, inn.2.2.2.2.2.2.2, flg.2.1, flg.2.2.2.2.1, flg.2.2.2.2.2],
        x ≤ (width + 1) * (depth + 1) * (Wmax + 1) + 20) →
      (encEd se).length ≤ subEdMax → (encW sw).length ≤ subWMax →
      (encDCState encE encI encEd encW
        (((width, depth, span, evalMode, startL, startV, targetL, targetV, targetW), env),
          ctrl, inn, flg, B.initState, se, sw)).length ≤ Smax)
    (hDefEd : (encEd B.defaultEdge).length ≤ subEdMax)
    (hDefW : (encW B.defaultWeight).length ≤ subWMax) :
    let fuel := tI + 1 + dcBodyFuel width depth Wmax tEd tW
    let wV : Fin (G.depth + 1) × Fin G.width → ℕ := fun x => w x.1.val x.2.val
    let acc := (layeredDCQM B).acceptCount input fuel (layeredDCQM B).init []
    (layeredDCQM B).BoundedExec (encDCState encE encI encEd encW) input Smax PosMax false
      fuel (layeredDCQM B).init [] ∧
    acc ≤ 1 ∧
    (¬ IsMinIsolatingBlocks G wV blockExp → acc = 0) ∧
    (IsMinIsolatingBlocks G wV blockExp → evalMode = 0 → acc = 1) ∧
    (∀ (hSL : startL ≤ depth) (hSV : startV < width)
        (hTL : targetL ≤ depth) (hTV : targetV < width),
      startL ≤ targetL → targetL ≤ (startL / span + 1) * span →
      let a : Fin (G.depth + 1) × Fin G.width := (⟨startL, by omega⟩, ⟨startV, hGw ▸ hSV⟩)
      let b : Fin (G.depth + 1) × Fin G.width := (⟨targetL, by omega⟩, ⟨targetV, hGw ▸ hTV⟩)
      IsMinIsolatingBlocks G wV blockExp →
        (evalMode = 1 → (acc = 1 ↔ Nonempty (G.toLayeredDigraph.Path a b))) ∧
        (evalMode = 2 → (acc = 1 ↔ ∃ p : G.toLayeredDigraph.Path a b,
          fullPathWeight wV p = targetW ∧ ∀ q : G.toLayeredDigraph.Path a b,
            fullPathWeight wV p ≤ fullPathWeight wV q)) ∧
        (3 ≤ evalMode → (acc = 1 ↔ ∃ p : G.toLayeredDigraph.Path a b,
          (∀ q : G.toLayeredDigraph.Path a b, fullPathWeight wV p ≤ fullPathWeight wV q) ∧
          (fullPathWeight wV p).testBit targetW = true))) := by
  classical
  let C : DCValidCtx E SInit SEdge SWeight :=
    { encE, encI, encEd, encW, B, input, Smax, PosMax, subEdMax, subWMax, tEd, tW,
      width, depth, span, evalMode, startL, startV, targetL, targetV, targetW, env, G, w, Wmax,
      blockExp, hw1, hsp1, hGw, hGd, hGsp, hWle, hEdRun, hWRun, hSbd, hDefEd, hDefW }
  let fPh15 := tW + Nat.log2 ((depth + 1) * Wmax) + 10
  let hit0 : Bool := decide (startL ≤ depth ∧ startV < width ∧ startL = targetL ∧ startV = targetV)
  obtain ⟨hBL, hAL_good, hAL_bad⟩ :=
    C.l0Loop fPh15 (fun eh ed hed => (C.phase15 eh ed hed).1) C.depth le_rfl hit0 0 (Nat.zero_le _)
  dsimp only at hBL hAL_good hAL_bad
  simp only [Nat.sub_self] at hBL hAL_good hAL_bad
  have hBodyLe : depth * (width + 1) * (C.fK + 4) + 2 + fPh15 ≤
      dcBodyFuel width depth Wmax tEd tW := by
    have h1 : depth * (width + 1) * (C.fK + 4) ≤ (depth + 1) * (width + 1) * (C.fK + 4) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
    have h2 : 2 + fPh15 ≤ tW + Nat.log2 ((depth + 1) * Wmax) + 25 := by
      dsimp only [fPh15]; clear h1 C hBL hAL_good hAL_bad; omega
    have hdef : dcBodyFuel width depth Wmax tEd tW =
        (depth + 1) * (width + 1) * (C.fK + 4) + (tW + Nat.log2 ((depth + 1) * Wmax) + 25) := by
      have h0 : dcBodyFuel width depth Wmax tEd tW =
          (depth + 1) * (width + 1) * (C.fK + 4) + tW + Nat.log2 ((depth + 1) * Wmax) + 25 := rfl
      rw [h0]; ring
    rw [hdef, Nat.add_assoc]
    exact Nat.add_le_add h1 h2
  have hIdone := hInitRun.done_eq_true
  have hnxt0 : (layeredDCQM B).next ((defaultDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
      (0, 0, 0, 0, 0, 0, 0, 0), (false, 0, true, false, 0, 0),
      sI1, B.defaultEdge, B.defaultWeight), none) =
      (C.params, (1, 0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, hit0, 0, 0), B.initState, B.defaultEdge, B.defaultWeight) := by
    simp [layeredDCQM_next, hIdone, hInitOk, hInitParams, hw1, hsp1, DCValidCtx.params_eq, hit0, C]
  obtain ⟨hBI, hAI⟩ := initSub_run B hInitRun hSz0 (by rw [hnxt0]; exact hBL.mono_fuel hBodyLe)
  have hIsoIff : IsMinIsolatingBlocks G C.wV blockExp ↔
      ∀ (l : ℕ) (hl : l < depth), 0 ≤ l → ∀ s (hs : s < width),
        ∀ (k : ℕ) (hk : k < C.kMaxOf l), ∀ v (hv : v < width),
          IsMinIsolatingPair G.toLayeredDigraph C.wV
            (⟨l, by omega⟩, ⟨s, hGw ▸ hs⟩)
            (⟨l + k + 1, by
              have hle : l + C.kMaxOf l ≤ depth := C.kMaxOf_add_le l hl.le
              rw [hGd]; omega⟩,
              ⟨v, hGw ▸ hv⟩) := by
    have hAll := isMinIsolatingBlocks_iff_all_layers G w blockExp
    dsimp only at hAll
    rw [hAll]
    constructor
    · intro h l hl _ s hs k hk v hv
      have h' := h l (hGd.symm ▸ hl) s (hGw.symm ▸ hs) k
        (by simp only [DCValidCtx.kMaxOf_eq, C] at hk; rwa [hGd, ← hGsp]) v (hGw.symm ▸ hv)
      exact h'
    · intro h l hl s hs k hk v hv
      exact h l (hGd ▸ hl) (Nat.zero_le _) s (hGw ▸ hs) k
        (by simp only [DCValidCtx.kMaxOf_eq, C]; rwa [← hGd, hGsp]) v (hGw ▸ hv)
  have hAccBody : (layeredDCQM B).acceptCount input (tI + 1 + dcBodyFuel width depth Wmax tEd tW)
      (layeredDCQM B).init [] =
      (layeredDCQM B).acceptCount input (depth * (width + 1) * (C.fK + 4) + 2 + fPh15)
        (C.params, (1, 0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, true, hit0, 0, 0), B.initState, B.defaultEdge, B.defaultWeight) [] := by
    change (layeredDCQM B).acceptCount input (tI + 1 + dcBodyFuel width depth Wmax tEd tW)
      (defaultDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, true, false, 0, 0), B.initState, B.defaultEdge, B.defaultWeight) [] = _
    rw [hAI, hnxt0, hBL.acceptCount_eq_of_le hBodyLe]
  have hEvLe : (C.evalAfterL0 0 hit0 0).2 ≤ depth * Wmax := by
    simp only [DCValidCtx.evalAfterL0, DCValidCtx.kMaxOf_eq, C]
    split_ifs with h
    · cases hlm : layerMinDist G w startL startV (targetL - startL) targetV with
      | none => exact Nat.zero_le _
      | some d =>
        have htd : startL + (targetL - startL) ≤ depth := by
          have := Nat.min_le_right ((startL / span + 1) * span) depth
          omega
        exact (C.wmax_path htd h.2.2.1 h.2.2.2.2.2 hlm).trans
          (Nat.mul_le_mul_right Wmax (by omega))
    · exact Nat.zero_le _
  have hAccGood : IsMinIsolatingBlocks G C.wV blockExp →
      (layeredDCQM B).acceptCount input (tI + 1 + dcBodyFuel width depth Wmax tEd tW)
        (layeredDCQM B).init [] =
        if C.phase15Accepts (C.evalAfterL0 0 hit0 0).1 (C.evalAfterL0 0 hit0 0).2 then 1 else 0 :=
    by
    intro hiso
    rw [hAccBody, hAL_good (hIsoIff.mp hiso)]
    exact (C.phase15 (C.evalAfterL0 0 hit0 0).1 (C.evalAfterL0 0 hit0 0).2 hEvLe).2
  have hAccBad : ¬ IsMinIsolatingBlocks G C.wV blockExp →
      (layeredDCQM B).acceptCount input (tI + 1 + dcBodyFuel width depth Wmax tEd tW)
        (layeredDCQM B).init [] = 0 := by
    intro hnot
    rw [hIsoIff] at hnot
    push Not at hnot
    obtain ⟨lB, hlB, _, sB, hsB, kB, hkB, vB, hvB, hbad⟩ := hnot
    rw [hAccBody]
    exact hAL_bad ⟨lB, hlB, Nat.zero_le _, sB, hsB, kB, hkB, vB, hvB, hbad⟩
  refine ⟨hBI, ?_, hAccBad, ?_, ?_⟩
  · by_cases hiso : IsMinIsolatingBlocks G C.wV blockExp
    · rw [hAccGood hiso]; split_ifs <;> omega
    · rw [hAccBad hiso]; exact Nat.zero_le 1
  · intro hiso hm0
    rw [hAccGood hiso]
    have hpa : C.phase15Accepts (C.evalAfterL0 0 hit0 0).1 (C.evalAfterL0 0 hit0 0).2 = true := by
      unfold DCValidCtx.phase15Accepts
      change (if evalMode = 0 then true else _) = true
      simp only [hm0, ↓reduceIte]
    rw [hpa]; rfl
  · intro hSL hSV hTL hTV hST hBlk a b hiso
    rw [hAccGood hiso]
    have hDistChar :
        ((C.evalAfterL0 0 hit0 0).1 = true ↔ Nonempty (G.toLayeredDigraph.Path a b)) ∧
        (∀ d, (C.evalAfterL0 0 hit0 0).1 = true ∧ (C.evalAfterL0 0 hit0 0).2 = d ↔
          (∃ p : G.toLayeredDigraph.Path a b, tailPathWeight C.wV p = d) ∧
          (∀ q : G.toLayeredDigraph.Path a b, d ≤ tailPathWeight C.wV q)) := by
      let _ := G.toLayeredDigraph.toQuiver
      by_cases hlt : startL < targetL
      · have hcond : 0 ≤ startL ∧ startL < depth ∧ startV < width ∧
            startL < targetL ∧ targetL ≤ startL + C.kMaxOf startL ∧ targetV < width := by
          simp only [DCValidCtx.kMaxOf_eq, C]
          have hmin : targetL ≤ min ((startL / span + 1) * span) depth := le_min hBlk hTL
          exact ⟨Nat.zero_le _, by omega, hSV, hlt, by omega, hTV⟩
        have hhit0 : hit0 = false := by
          dsimp only [hit0]; rw [decide_eq_false_iff_not]; omega
        have hevEq : C.evalAfterL0 0 hit0 0 =
            match layerMinDist G w startL startV (targetL - startL) targetV with
            | none => (false, 0)
            | some d => (true, d) := by
          unfold DCValidCtx.evalAfterL0
          change (if 0 ≤ startL ∧ startL < depth ∧ startV < width ∧
              startL < targetL ∧ targetL ≤ startL + C.kMaxOf startL ∧ targetV < width then
            match layerMinDist G w startL startV (targetL - startL) targetV with
            | none => (hit0, 0)
            | some d => (true, d)
            else (hit0, 0)) = _
          rw [ite_eq_left_iff.mpr fun h => absurd hcond h, hhit0]
        have hsub : startL + (targetL - startL) = targetL := by omega
        have hbEq : (⟨startL + (targetL - startL), by omega⟩, ⟨targetV, hGw ▸ hTV⟩) = b :=
          Prod.ext (Fin.ext hsub) rfl
        rw [hevEq]
        cases hlm : layerMinDist G w startL startV (targetL - startL) targetV with
        | none =>
          have hemp := (layerMinDist_eq_none_iff G w (hGw ▸ hSV) (by omega) (hGw ▸ hTV)).mp hlm
          rw [hbEq] at hemp
          refine ⟨⟨by simp, fun ⟨p⟩ => (hemp.false p).elim⟩, fun d => ?_⟩
          exact ⟨by simp, fun ⟨⟨p, _⟩, _⟩ => (hemp.false p).elim⟩
        | some d0 =>
          have hsome :=
            (layerMinDist_eq_some_iff G w (hGw ▸ hSV) (targetL - startL) (by omega)
              targetV (hGw ▸ hTV) d0).mp hlm
          rw [hbEq] at hsome
          refine ⟨⟨fun _ => ⟨hsome.1.choose⟩, fun _ => rfl⟩, fun d => ?_⟩
          constructor
          · rintro ⟨_, rfl⟩; exact hsome
          · rintro ⟨⟨p, hp⟩, hmin⟩
            refine ⟨rfl, le_antisymm (hsome.2 p |>.trans hp.le) ?_⟩
            obtain ⟨p0, hp0⟩ := hsome.1
            exact (hmin p0).trans hp0.le
      · have hLeq : startL = targetL := by omega
        have hcond : ¬(0 ≤ startL ∧ startL < depth ∧ startV < width ∧
            startL < targetL ∧ targetL ≤ startL + C.kMaxOf startL ∧ targetV < width) := by
          intro h; exact hlt h.2.2.2.1
        have hevEq : C.evalAfterL0 0 hit0 0 = (hit0, 0) := by
          unfold DCValidCtx.evalAfterL0
          change (if 0 ≤ startL ∧ startL < depth ∧ startV < width ∧
              startL < targetL ∧ targetL ≤ startL + C.kMaxOf startL ∧ targetV < width then _
            else (hit0, 0)) = _
          simp only [hcond, ↓reduceIte]
        have hhitIff : hit0 = true ↔ startV = targetV := by
          simp only [hit0, decide_eq_true_eq]
          exact ⟨fun h => h.2.2.2, fun h => ⟨hSL, hSV, hLeq, h⟩⟩
        rw [hevEq]
        constructor
        · rw [hhitIff]
          constructor
          · intro hVeq
            have hab : a = b := Prod.ext (Fin.ext hLeq) (Fin.ext hVeq)
            exact ⟨hab ▸ Quiver.Path.nil⟩
          · rintro ⟨p⟩
            have hlen := p.layer_end
            change targetL = startL + p.length at hlen
            have hp0 : p.length = 0 := by omega
            have hab := Quiver.Path.eq_of_length_zero p hp0
            exact congrArg (fun x : Fin (G.depth + 1) × Fin G.width => x.2.val) hab
        · intro d
          constructor
          · rintro ⟨hh, rfl⟩
            have hVeq := hhitIff.mp hh
            have hab : a = b := Prod.ext (Fin.ext hLeq) (Fin.ext hVeq)
            refine ⟨⟨hab ▸ Quiver.Path.nil, ?_⟩, fun _ => Nat.zero_le _⟩
            rw [tailPathWeight_cast_end _ hab, tailPathWeight_nil]
          · rintro ⟨⟨p, hp⟩, _⟩
            have hlen := p.layer_end
            change targetL = startL + p.length at hlen
            have hp0 : p.length = 0 := by omega
            have hab := Quiver.Path.eq_of_length_zero p hp0
            have hVeq : startV = targetV :=
              congrArg (fun x : Fin (G.depth + 1) × Fin G.width => x.2.val) hab
            have hnil : p = hab ▸ Quiver.Path.nil :=
              LayeredDigraph.Path.eq_of_layer_le_succ
                (by change targetL ≤ startL + 1; omega) p (hab ▸ Quiver.Path.nil)
            rw [hnil, tailPathWeight_cast_end _ hab, tailPathWeight_nil] at hp
            exact ⟨hhitIff.mpr hVeq, hp⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hm1
      have hpa : C.phase15Accepts (C.evalAfterL0 0 hit0 0).1 (C.evalAfterL0 0 hit0 0).2 =
          (C.evalAfterL0 0 hit0 0).1 := by
        unfold DCValidCtx.phase15Accepts
        change (if evalMode = 0 then _ else if evalMode = 1 then _ else _) = _
        simp only [hm1, Nat.reduceEqDiff, ↓reduceIte]
      rw [hpa]
      cases h : (C.evalAfterL0 0 hit0 0).1
      · simp [hDistChar.1.symm, h]
      · simp [hDistChar.1.symm, h]
    · intro hm2
      have hpa : C.phase15Accepts (C.evalAfterL0 0 hit0 0).1 (C.evalAfterL0 0 hit0 0).2 =
          ((C.evalAfterL0 0 hit0 0).1 &&
            decide (w startL startV + (C.evalAfterL0 0 hit0 0).2 = targetW)) := by
        unfold DCValidCtx.phase15Accepts
        change (if evalMode = 0 then _ else if evalMode = 1 then _ else
          if evalMode = 2 then
            (C.evalAfterL0 0 hit0 0).1 && decide (startL ≤ depth) && decide (startV < width) &&
              decide (w startL startV + (C.evalAfterL0 0 hit0 0).2 = targetW)
          else _) = _
        simp only [hm2, Nat.reduceEqDiff, hSL, hSV, decide_true, Bool.and_true, ↓reduceIte]
      rw [hpa]
      have hPiff : ((C.evalAfterL0 0 hit0 0).1 = true ∧
          w startL startV + (C.evalAfterL0 0 hit0 0).2 = targetW) ↔
          (∃ p : G.toLayeredDigraph.Path a b, fullPathWeight C.wV p = targetW ∧
            ∀ q : G.toLayeredDigraph.Path a b, fullPathWeight C.wV p ≤ fullPathWeight C.wV q) := by
        constructor
        · rintro ⟨hh, heq⟩
          obtain ⟨⟨p, hp⟩, hmin⟩ := (hDistChar.2 _).mp ⟨hh, rfl⟩
          refine ⟨p, ?_, fun q => ?_⟩
          · rw [fullPathWeight_eq_start_add_tail, hp]; exact heq
          · rw [fullPathWeight_eq_start_add_tail, fullPathWeight_eq_start_add_tail, hp]
            exact Nat.add_le_add_left (hmin q) _
        · rintro ⟨p, hp, hmin⟩
          have ⟨hh, hd⟩ := (hDistChar.2 (tailPathWeight C.wV p)).mpr
            ⟨⟨p, rfl⟩, fun q => by
              have hq := hmin q
              rw [fullPathWeight_eq_start_add_tail, fullPathWeight_eq_start_add_tail] at hq
              omega⟩
          rw [fullPathWeight_eq_start_add_tail] at hp
          exact ⟨hh, hd.symm ▸ hp⟩
      split_ifs with h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨fun _ => hPiff.mp h, fun _ => rfl⟩
      · exact ⟨by simp, fun hp => by
          have ⟨h1', h2'⟩ := hPiff.mpr hp
          exact h (by simp [h1', h2'])⟩
    · intro hm3
      have h0 : evalMode ≠ 0 := by omega
      have h1 : evalMode ≠ 1 := by omega
      have h2 : evalMode ≠ 2 := by omega
      have hpa : C.phase15Accepts (C.evalAfterL0 0 hit0 0).1 (C.evalAfterL0 0 hit0 0).2 =
          ((C.evalAfterL0 0 hit0 0).1 &&
            (w startL startV + (C.evalAfterL0 0 hit0 0).2).testBit targetW) := by
        unfold DCValidCtx.phase15Accepts
        change (if evalMode = 0 then _ else if evalMode = 1 then _ else
          if evalMode = 2 then _ else
            (C.evalAfterL0 0 hit0 0).1 && decide (startL ≤ depth) && decide (startV < width) &&
              (w startL startV + (C.evalAfterL0 0 hit0 0).2).testBit targetW) = _
        simp only [h0, h1, h2, hSL, hSV, decide_true, Bool.and_true, ↓reduceIte]
      rw [hpa]
      have hPiff : ((C.evalAfterL0 0 hit0 0).1 = true ∧
          (w startL startV + (C.evalAfterL0 0 hit0 0).2).testBit targetW = true) ↔
          (∃ p : G.toLayeredDigraph.Path a b,
            (∀ q : G.toLayeredDigraph.Path a b, fullPathWeight C.wV p ≤ fullPathWeight C.wV q) ∧
            (fullPathWeight C.wV p).testBit targetW = true) := by
        constructor
        · rintro ⟨hh, htb⟩
          obtain ⟨⟨p, hp⟩, hmin⟩ := (hDistChar.2 _).mp ⟨hh, rfl⟩
          refine ⟨p, fun q => ?_, ?_⟩
          · rw [fullPathWeight_eq_start_add_tail, fullPathWeight_eq_start_add_tail, hp]
            exact Nat.add_le_add_left (hmin q) _
          · rw [fullPathWeight_eq_start_add_tail, hp]; exact htb
        · rintro ⟨p, hmin, htb⟩
          have ⟨hh, hd⟩ := (hDistChar.2 (tailPathWeight C.wV p)).mpr
            ⟨⟨p, rfl⟩, fun q => by
              have hq := hmin q
              rw [fullPathWeight_eq_start_add_tail, fullPathWeight_eq_start_add_tail] at hq
              omega⟩
          rw [fullPathWeight_eq_start_add_tail] at htb
          exact ⟨hh, hd.symm ▸ htb⟩
      split_ifs with h
      · simp only [Bool.and_eq_true] at h
        exact ⟨fun _ => hPiff.mp h, fun _ => rfl⟩
      · exact ⟨by simp, fun hp => by
          have ⟨h1', h2'⟩ := hPiff.mpr hp
          exact h (by simp [h1', h2'])⟩

end

end LayeredDCProof

end Papers.arxiv_2512_09374
