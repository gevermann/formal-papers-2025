module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.SymProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Query-Packet Slide and Local Binding Comparison (`ModelCheckingPacket`)

This module implements and verifies the three local packet primitives used by Algorithm 1's
linear-slide environment lookup:

* `slidePacketLeft` / `slidePacketRight`: shift `[.qStart, uOne^x, .qEnd]` left or right by one cell
  over any symbol `g` in `O(x + 1)` steps.
* `cmpPacketWithBind`: locally compares `uOne^x` in `[.qStart, uOne^x, .qEnd]` against `uOne^y` in
  an immediately adjacent `[.bindTok, uOne^y, .valTok]` block, overwriting `.valTok` with `.valHit`
  iff `x = y`, in `O((y + 1) · (x + 1))` steps.
-/

public section

namespace Papers.arxiv_2502_12939

/-! ### Part 1: Packet Layout and Program Definitions -/

/-- Query packet `[.qStart, uOne^x, .qEnd]`. -/
@[expose] def packetList (x : ℕ) : List MCAlpha :=
  [.sym .qStart] ++ List.replicate x (.tok .uOne false) ++ [.sym .qEnd]

theorem packetList_eq (x : ℕ) :
    packetList x = [.sym .qStart] ++ List.replicate x (.tok .uOne false) ++ [.sym .qEnd] := rfl

@[simp] theorem packetList_length (x : ℕ) : (packetList x).length = x + 2 := by
  simp [packetList]

/-- Split-tape helper: patches `pref ++ packetList x ++ suf` starting at `base`. -/
@[expose] def splitTape (A : ℤ → MCAlpha) (base : ℤ) (pref suf : List MCAlpha) (x : ℕ) :
    ℤ → MCAlpha :=
  tapePatch A base (pref ++ packetList x ++ suf)

theorem splitTape_eq (A : ℤ → MCAlpha) (base : ℤ) (pref suf : List MCAlpha) (x : ℕ) :
    splitTape A base pref suf x = tapePatch A base (pref ++ packetList x ++ suf) := rfl

theorem splitTape_get {A : ℤ → MCAlpha} {base : ℤ} {pref suf : List MCAlpha} {x k : ℕ}
    (hk : k < (pref ++ packetList x ++ suf).length) :
    splitTape A base pref suf x (base + (k : ℤ)) = (pref ++ packetList x ++ suf)[k]'hk :=
  tapePatch_apply_of_mem A base (pref ++ packetList x ++ suf) hk

theorem packetList_getElem (x k : ℕ) (hk : k < x + 2) :
    (packetList x)[k]'(by rw [packetList_length]; exact hk) =
      if k = 0 then .sym .qStart else if k ≤ x then .tok .uOne false else .sym .qEnd := by
  cases k with
  | zero => simp [packetList]
  | succ k' =>
    simp only [packetList, List.cons_append, List.nil_append, List.getElem_cons_succ,
      Nat.add_one_ne_zero, ↓reduceIte]
    by_cases h1 : k' < x
    · rw [List.getElem_append_left (by simp [h1]), List.getElem_replicate]
      simp [show k' + 1 ≤ x by omega]
    · have hx : k' = x := by omega
      simp only [hx]
      simp

/-- Shift `[.qStart, uOne^x, .qEnd]` left by 1 cell over `g` at `qPos - 1`:
`g, .qStart, uOne^x, .qEnd` ↦ `.qStart, uOne^x, .qEnd, g`, head moving from `qPos` to `qPos - 1`. -/
def slidePacketLeft : SymProg MCAlpha :=
  (SymProg.move .right).seq <|
  SymProg.switch id fun g =>
    (SymProg.write (.sym .qStart) .left).seq <|
    (SymProg.move .left).seq <|
    SymProg.ite (symEq (.sym .qEnd))
      ((SymProg.write g .right).seq <|
       SymProg.write (.sym .qEnd) .right)
      ((SymProg.move .right).seq <|
       (SymProg.write (.tok .uOne false) .left).seq <|
       (SymProg.scanR (symEq (.sym .qEnd))).seq <|
       (SymProg.write g .right).seq <|
       (SymProg.write (.sym .qEnd) .right).seq <|
       SymProg.scanL (symEq (.sym .qStart)))

/-- Shift `[.qStart, uOne^x, .qEnd]` right by 1 cell over `g` at `qPos + x + 2`:
`.qStart, uOne^x, .qEnd, g` ↦ `g, .qStart, uOne^x, .qEnd`, head moving from `qPos` to `qPos + 1`. -/
def slidePacketRight : SymProg MCAlpha :=
  (SymProg.scanR (symEq (.sym .qEnd))).seq <|
  (SymProg.move .left).seq <|
  SymProg.switch id fun g =>
    (SymProg.write (.sym .qEnd) .right).seq <|
    (SymProg.move .right).seq <|
    SymProg.ite (symEq (.sym .qStart))
      ((SymProg.write g .left).seq <|
       SymProg.write (.sym .qStart) .stay)
      ((SymProg.move .left).seq <|
       (SymProg.write (.tok .uOne false) .right).seq <|
       (SymProg.scanL (symEq (.sym .qStart))).seq <|
       (SymProg.write g .left).seq <|
       SymProg.write (.sym .qStart) .stay)

/-- Local equality test of `uOne^x` in `[.qStart, uOne^x, .qEnd]` against an immediately adjacent
entry `[.bindTok, uOne^y, .valTok, ...]`, starting and ending at `.qStart`. Overwrites `.valTok`
with `.valHit` iff `x = y`, restoring all `uOne` cells. -/
def cmpPacketWithBind : SymProg MCAlpha :=
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.tok .uOne false))
    ((SymProg.write (.sym .uMark) .left).seq <|
     (SymProg.scanR (symEq (.tok .bindTok false))).seq <|
     (SymProg.move .left).seq <|
     (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
     SymProg.ite (symEq (.tok .uOne false))
       ((SymProg.write (.sym .uMark) .right).seq <|
        (SymProg.scanL (symEq (.sym .qStart))).seq <|
        (SymProg.move .left).seq <|
        SymProg.scanR (fun g => !symEq (.sym .uMark) g))
       SymProg.nop)).seq <|
  (SymProg.ite (symEq (.sym .qEnd))
    ((SymProg.scanR (symEq (.tok .bindTok false))).seq <|
     (SymProg.move .left).seq <|
     (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
     SymProg.ite (symEq (.tok .valTok false))
       (SymProg.write (.sym .valHit) .stay)
       SymProg.nop)
    SymProg.nop).seq <|
  (SymProg.scanL (symEq (.sym .qStart))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).seq <|
  (SymProg.scanR (symEq (.tok .bindTok false))).seq <|
  (SymProg.move .left).seq <|
  (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).seq <|
  SymProg.scanL (symEq (.sym .qStart))

/-! ### Part 2: Verification of `slidePacketLeft` and `slidePacketRight` -/

theorem runs_slidePacketLeft_raw {A : ℤ → MCAlpha} {qPos : ℤ} {x : ℕ} {g : MCAlpha}
    (hg : A (qPos - 1) = g)
    (hQ : ∀ k : ℕ, (hk : k < x + 2) →
      A (qPos + (k : ℤ)) = (packetList x)[k]'(by rw [packetList_length]; exact hk)) :
    let B := tapePatch A (qPos - 1) (packetList x ++ [g])
    ∃ t ≤ 2 * x + 11,
      slidePacketLeft.Runs A qPos B (qPos - 1) (qPos - 1) (qPos + (x : ℤ) + 1) t := by
  dsimp only
  set lo := qPos - 1
  set hi := qPos + (x : ℤ) + 1
  set B := tapePatch A lo (packetList x ++ [g])
  have hm1 : (SymProg.move .right).Runs A qPos A lo lo hi 1 := by
    have hr := SymProg.runs_move .right A qPos
    simp only [KTMShift.delta_right, show qPos + -1 = lo by simp [lo]; omega] at hr
    exact hr.mono_band (by omega) (by omega)
  set A1 := Function.update A lo (.sym .qStart)
  have hs1 : (SymProg.write (.sym .qStart) .left).Runs A lo A1 qPos lo hi 1 := by
    have hw := SymProg.runs_write (.sym .qStart) .left A lo
    simp only [KTMShift.delta_left, show lo + 1 = qPos by simp [lo]] at hw
    exact hw.mono_band (by omega) (by omega)
  have hs2 : (SymProg.move .left).Runs A1 qPos A1 (qPos + 1) lo hi 1 := by
    have hr := SymProg.runs_move .left A1 qPos
    simp only [KTMShift.delta_left] at hr; exact hr.mono_band (by omega) (by omega)
  cases x with
  | zero =>
    have hcellE : A1 (qPos + 1) = .sym .qEnd := by
      dsimp only [A1]; rw [Function.update_of_ne (by simp [lo]; omega),
        show qPos + 1 = qPos + ((1 : ℕ) : ℤ) by omega, hQ 1 (by omega),
        packetList_getElem 0 1 (by omega)]; rfl
    set A2 := Function.update A1 (qPos + 1) g
    have ha1 : (SymProg.write g .right).Runs A1 (qPos + 1) A2 qPos lo hi 1 := by
      have hw := SymProg.runs_write g .right A1 (qPos + 1)
      simp only [KTMShift.delta_right, show qPos + 1 + -1 = qPos by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    have hBeq : Function.update A2 qPos (.sym .qEnd) = B := by
      funext i; dsimp only [A2, A1, B]
      by_cases h1 : i = qPos
      · subst i; rw [Function.update_self, show qPos = lo + ((1 : ℕ) : ℤ) by simp [lo],
          tapePatch_apply_of_mem _ _ _ (by simp [packetList])]; rfl
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = qPos + 1
        · subst i; rw [Function.update_self,
            show qPos + 1 = lo + ((2 : ℕ) : ℤ) by simp [lo]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp [packetList])]; rfl
        · rw [Function.update_of_ne h2]
          by_cases h3 : i = lo
          · subst i; rw [Function.update_self]
            simpa [packetList] using (tapePatch_apply_of_mem A lo (packetList 0 ++ [g]) (k := 0)
              (by simp [packetList])).symm
          · rw [Function.update_of_ne h3]
            by_cases hlt : i < lo
            · rw [tapePatch_apply_of_lt _ _ _ hlt]
            · rw [tapePatch_apply_of_ge _ _ _ (by simp [packetList, lo] at h1 h2 h3 hlt ⊢; omega)]
    have ha2 : (SymProg.write (.sym .qEnd) .right).Runs A2 qPos B lo lo hi 1 := by
      have hw := SymProg.runs_write (.sym .qEnd) .right A2 qPos
      simp only [KTMShift.delta_right, hBeq, show qPos + -1 = lo by simp [lo]; omega] at hw
      exact hw.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_true (symEq (.sym .qEnd))
      ((SymProg.write g .right).seq <| SymProg.write (.sym .qEnd) .right)
      ((SymProg.move .right).seq <|
       (SymProg.write (.tok .uOne false) .left).seq <|
       (SymProg.scanR (symEq (.sym .qEnd))).seq <|
       (SymProg.write g .right).seq <|
       (SymProg.write (.sym .qEnd) .right).seq <|
       SymProg.scanL (symEq (.sym .qStart)))
      (by rw [hcellE]; simp) (ha1.seq ha2)
    have hSw := SymProg.runs_switch id
      (fun g' =>
        (SymProg.write (.sym .qStart) .left).seq <| (SymProg.move .left).seq <|
        SymProg.ite (symEq (.sym .qEnd))
          ((SymProg.write g' .right).seq <| SymProg.write (.sym .qEnd) .right)
          ((SymProg.move .right).seq <| (SymProg.write (.tok .uOne false) .left).seq <|
           (SymProg.scanR (symEq (.sym .qEnd))).seq <| (SymProg.write g' .right).seq <|
           (SymProg.write (.sym .qEnd) .right).seq <| SymProg.scanL (symEq (.sym .qStart))))
      (A := A) (h := lo)
      (by simp only [id_eq, hg]; exact hs1.seq (hs2.seq (hI.mono_band (by omega) (by omega))))
    exact ⟨_, by omega, hm1.seq (hSw.mono_band (by omega) (by omega))⟩
  | succ x' =>
    have hcellU : A1 (qPos + 1) = .tok .uOne false := by
      dsimp only [A1]; rw [Function.update_of_ne (by simp [lo]; omega),
        show qPos + 1 = qPos + ((1 : ℕ) : ℤ) by omega, hQ 1 (by omega),
        packetList_getElem (x' + 1) 1 (by omega)]; simp
    have hb1 : (SymProg.move .right).Runs A1 (qPos + 1) A1 qPos lo hi 1 := by
      have hr := SymProg.runs_move .right A1 (qPos + 1)
      simp only [KTMShift.delta_right, show qPos + 1 + -1 = qPos by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    set A2 := Function.update A1 qPos (.tok .uOne false)
    have hb2 : (SymProg.write (.tok .uOne false) .left).Runs A1 qPos A2 (qPos + 1) lo hi 1 := by
      have hw := SymProg.runs_write (.tok .uOne false) .left A1 qPos
      simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
    have hb3 : (SymProg.scanR (symEq (.sym .qEnd))).Runs A2 (qPos + 1) A2 hi lo hi (x' + 2) := by
      have hr := SymProg.runs_scanR (symEq (.sym .qEnd)) A2 (qPos + 1) (x' + 1)
        (fun q hq => by
          dsimp only [A2, A1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by simp [lo]; omega),
            show qPos + 1 + (q : ℤ) = qPos + ((q + 1 : ℕ) : ℤ) by omega,
            hQ (q + 1) (by omega), packetList_getElem (x' + 1) (q + 1) (by omega)]
          simp [show q + 1 ≤ x' + 1 by omega])
        (by dsimp only [A2, A1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by simp [lo]; omega),
              show qPos + 1 + ((x' + 1 : ℕ) : ℤ) = qPos + ((x' + 2 : ℕ) : ℤ) by omega,
              hQ (x' + 2) (by omega), packetList_getElem (x' + 1) (x' + 2) (by omega)]
            simp)
      rw [show qPos + 1 + ((x' + 1 : ℕ) : ℤ) = hi by simp [hi]; omega] at hr
      exact hr.mono_band (by omega) (by omega)
    set A3 := Function.update A2 hi g
    have hb4 : (SymProg.write g .right).Runs A2 hi A3 (hi - 1) lo hi 1 := by
      have hw := SymProg.runs_write g .right A2 hi
      simp only [KTMShift.delta_right, show hi + -1 = hi - 1 by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    have hBeq : Function.update A3 (hi - 1) (.sym .qEnd) = B := by
      funext i; dsimp only [A3, A2, A1, B]
      by_cases h1 : i = hi - 1
      · subst i; rw [Function.update_self,
          show hi - 1 = lo + ((x' + 2 : ℕ) : ℤ) by simp [hi, lo]; omega,
          tapePatch_apply_of_mem _ _ _ (by simp [packetList]),
          List.getElem_append_left (by simp [packetList]),
          packetList_getElem (x' + 1) (x' + 2) (by omega)]; simp
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = hi
        · subst i; rw [Function.update_self,
            show hi = lo + ((x' + 3 : ℕ) : ℤ) by simp [hi, lo]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp [packetList])]
          rw [List.getElem_append_right (by rw [packetList_length])]
          simp [packetList_length]
        · rw [Function.update_of_ne h2]
          by_cases h3 : i = qPos
          · subst i; rw [Function.update_self,
              show qPos = lo + ((1 : ℕ) : ℤ) by simp [lo],
              tapePatch_apply_of_mem _ _ _ (by simp [packetList]),
              List.getElem_append_left (by simp [packetList]),
              packetList_getElem (x' + 1) 1 (by omega)]; simp
          · rw [Function.update_of_ne h3]
            by_cases h4 : i = lo
            · subst i; rw [Function.update_self]
              simpa [packetList] using (tapePatch_apply_of_mem A lo
                (packetList (x' + 1) ++ [g]) (k := 0) (by simp [packetList])).symm
            · rw [Function.update_of_ne h4]
              by_cases hlt : i < lo
              · rw [tapePatch_apply_of_lt _ _ _ hlt]
              · by_cases hltH : i < hi - 1
                · set u := (i - lo).toNat
                  have hu1 : 2 ≤ u := by simp [u, lo] at h3 h4 hlt ⊢; omega
                  have hu2 : u ≤ x' + 1 := by simp [u, lo, hi] at hltH ⊢; omega
                  rw [show i = lo + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _ (by simp [packetList]; omega),
                    List.getElem_append_left (by simp [packetList]; omega),
                    packetList_getElem (x' + 1) u (by omega),
                    show lo + (u : ℤ) = qPos + ((u - 1 : ℕ) : ℤ) by simp [lo]; omega,
                    hQ (u - 1) (by omega), packetList_getElem (x' + 1) (u - 1) (by omega)]
                  simp [show ¬ (u = 0) by omega, show ¬ (u - 1 = 0) by omega, hu2,
                    show u - 1 ≤ x' + 1 by omega]
                · rw [tapePatch_apply_of_ge _ _ _
                    (by simp [packetList, lo, hi] at h1 h2 hltH ⊢; omega)]
    have hb5 : (SymProg.write (.sym .qEnd) .right).Runs A3 (hi - 1) B (hi - 2) lo hi 1 := by
      have hw := SymProg.runs_write (.sym .qEnd) .right A3 (hi - 1)
      simp only [KTMShift.delta_right, hBeq, show hi - 1 + -1 = hi - 2 by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    have hb6 : (SymProg.scanL (symEq (.sym .qStart))).Runs B (hi - 2) B lo lo hi (x' + 2) := by
      have hr := SymProg.runs_scanL (symEq (.sym .qStart)) B (hi - 2) (x' + 1)
        (fun q hq => by
          dsimp only [B]
          rw [show hi - 2 - (q : ℤ) = lo + ((x' + 1 - q : ℕ) : ℤ) by simp [hi, lo]; omega,
            tapePatch_apply_of_mem _ _ _ (by simp [packetList]; omega),
            List.getElem_append_left (by simp [packetList]; omega),
            packetList_getElem (x' + 1) (x' + 1 - q) (by omega)]
          simp [show ¬ (x' + 1 - q = 0) by omega, show x' + 1 - q ≤ x' + 1 by omega])
        (by dsimp only [B]
            rw [show hi - 2 - ((x' + 1 : ℕ) : ℤ) = lo + ((0 : ℕ) : ℤ) by simp [hi, lo]; omega,
              tapePatch_apply_of_mem _ _ _ (by simp [packetList]),
              List.getElem_append_left (by simp [packetList]),
              packetList_getElem (x' + 1) 0 (by omega)]; simp)
      rw [show hi - 2 - ((x' + 1 : ℕ) : ℤ) = lo by simp [hi, lo]; omega] at hr
      exact hr.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_false (symEq (.sym .qEnd))
      ((SymProg.write g .right).seq <| SymProg.write (.sym .qEnd) .right) _
      (by rw [hcellU]; simp) (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq hb6)))))
    have hSw := SymProg.runs_switch id
      (fun g' =>
        (SymProg.write (.sym .qStart) .left).seq <| (SymProg.move .left).seq <|
        SymProg.ite (symEq (.sym .qEnd))
          ((SymProg.write g' .right).seq <| SymProg.write (.sym .qEnd) .right)
          ((SymProg.move .right).seq <| (SymProg.write (.tok .uOne false) .left).seq <|
           (SymProg.scanR (symEq (.sym .qEnd))).seq <| (SymProg.write g' .right).seq <|
           (SymProg.write (.sym .qEnd) .right).seq <| SymProg.scanL (symEq (.sym .qStart))))
      (A := A) (h := lo)
      (by simp only [id_eq, hg]; exact hs1.seq (hs2.seq (hI.mono_band (by omega) (by omega))))
    exact ⟨_, by omega, hm1.seq (hSw.mono_band (by omega) (by omega))⟩

/-- `slidePacketLeft` applied on a `splitTape` moves one symbol `g` from `pref ++ [g]` to
`g :: suf`. -/
theorem runs_slidePacketLeft_split {A : ℤ → MCAlpha} {base : ℤ} {pref suf : List MCAlpha}
    {g : MCAlpha} {x : ℕ} :
    let qPos := base + ((pref.length + 1 : ℕ) : ℤ)
    ∃ t ≤ 2 * x + 11,
      slidePacketLeft.Runs (splitTape A base (pref ++ [g]) suf x) qPos
        (splitTape A base pref (g :: suf) x) (base + (pref.length : ℤ))
        (base + (pref.length : ℤ)) (qPos + (x : ℤ) + 1) t := by
  dsimp only
  set qPos := base + ((pref.length + 1 : ℕ) : ℤ)
  have hg : splitTape A base (pref ++ [g]) suf x (qPos - 1) = g := by
    rw [show qPos - 1 = base + (pref.length : ℤ) by simp [qPos]; omega,
      splitTape_get (by simp)]
    simp only [List.append_assoc]
    simp [List.getElem_append_right (le_refl _)]
  have hQ (k : ℕ) (hk : k < x + 2) :
      splitTape A base (pref ++ [g]) suf x (qPos + (k : ℤ)) =
        (packetList x)[k]'(by rw [packetList_length]; exact hk) := by
    rw [show qPos + (k : ℤ) = base + ((pref.length + 1 + k : ℕ) : ℤ) by simp [qPos]; omega,
      splitTape_get (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp only [List.length_append, List.length_cons, List.length_nil,
      show pref.length + 1 + k - (pref.length + 1) = k by omega]
  obtain ⟨t, ht, hr⟩ := runs_slidePacketLeft_raw hg hQ
  have hEq : tapePatch (splitTape A base (pref ++ [g]) suf x) (qPos - 1) (packetList x ++ [g]) =
      splitTape A base pref (g :: suf) x := by
    funext i
    by_cases h1 : i < base + (pref.length : ℤ)
    · rw [tapePatch_apply_of_lt _ _ _ (by simp [qPos]; omega)]
      by_cases h0 : i < base
      · dsimp only [splitTape]; rw [tapePatch_apply_of_lt _ _ _ h0, tapePatch_apply_of_lt _ _ _ h0]
      · set u := (i - base).toNat
        rw [show i = base + (u : ℤ) by omega,
          splitTape_get (by simp; omega), splitTape_get (by simp; omega)]
        simp only [List.append_assoc, List.getElem_append_left (show u < pref.length by omega)]
    · by_cases h2 : i < base + ((pref.length + x + 3 : ℕ) : ℤ)
      · set u := (i - (base + (pref.length : ℤ))).toNat
        rw [show i = qPos - 1 + (u : ℤ) by simp [qPos]; omega,
          tapePatch_apply_of_mem _ _ _ (by simp [packetList]; omega),
          show qPos - 1 + (u : ℤ) = base + ((pref.length + u : ℕ) : ℤ) by simp [qPos]; omega,
          splitTape_get (by simp; omega)]
        simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right pref.length u),
          Nat.add_sub_cancel_left]
        by_cases hu : u < x + 2
        · rw [List.getElem_append_left (by simp [packetList, hu]),
            List.getElem_append_left (by simp [packetList, hu])]
        · have huE : u = x + 2 := by omega
          simp only [huE]
          rw [List.getElem_append_right (by rw [packetList_length]),
            List.getElem_append_right (by rw [packetList_length])]
          simp [packetList_length]
      · rw [tapePatch_apply_of_ge _ _ _ (by simp [qPos, packetList]; omega)]
        by_cases h3 : i < base + (((pref ++ [g]) ++ packetList x ++ suf).length : ℤ)
        · set u := (i - base).toNat
          have huLen : ((pref ++ [g]) ++ packetList x ++ suf).length =
              (pref ++ packetList x ++ g :: suf).length := by simp; omega
          rw [show i = base + (u : ℤ) by omega,
            splitTape_get (by omega), splitTape_get (by rw [← huLen]; omega)]
          rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, packetList_length]
          have hv : u - (pref.length + (x + 2)) = (u - (pref.length + (0 + 1) + (x + 2))) + 1 := by
            omega
          simp only [hv, List.getElem_cons_succ]
        · dsimp only [splitTape]
          rw [tapePatch_apply_of_ge _ _ _ (by omega),
            tapePatch_apply_of_ge _ _ _ (by simp at h3 ⊢; omega)]
  rw [hEq, show qPos - 1 = base + (pref.length : ℤ) by simp [qPos]; omega] at hr
  exact ⟨t, ht, hr⟩

theorem runs_slidePacketRight_raw {A : ℤ → MCAlpha} {qPos : ℤ} {x : ℕ} {g : MCAlpha}
    (hQ : ∀ k : ℕ, (hk : k < x + 2) →
      A (qPos + (k : ℤ)) = (packetList x)[k]'(by rw [packetList_length]; exact hk))
    (hg : A (qPos + (x : ℤ) + 2) = g) :
    let B := tapePatch A qPos (g :: packetList x)
    ∃ t ≤ 2 * x + 12,
      slidePacketRight.Runs A qPos B (qPos + 1) qPos (qPos + (x : ℤ) + 2) t := by
  dsimp only
  set hi := qPos + (x : ℤ) + 2
  set B := tapePatch A qPos (g :: packetList x)
  have hs1 : (SymProg.scanR (symEq (.sym .qEnd))).Runs A qPos A (qPos + (x : ℤ) + 1)
      qPos hi (x + 2) := by
    have hr := SymProg.runs_scanR (symEq (.sym .qEnd)) A qPos (x + 1)
      (fun q hq => by
        rw [hQ q (by omega), packetList_getElem x q (by omega)]
        by_cases h0 : q = 0 <;> simp [h0, show q ≤ x by omega])
      (by rw [hQ (x + 1) (by omega), packetList_getElem x (x + 1) (by omega)]; simp)
    rw [show qPos + ((x + 1 : ℕ) : ℤ) = qPos + (x : ℤ) + 1 by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  have hs2 : (SymProg.move .left).Runs A (qPos + (x : ℤ) + 1) A hi qPos hi 1 := by
    have hr := SymProg.runs_move .left A (qPos + (x : ℤ) + 1)
    simp only [KTMShift.delta_left, show qPos + (x : ℤ) + 1 + 1 = hi by simp [hi]; omega] at hr
    exact hr.mono_band (by omega) (by omega)
  set A1 := Function.update A hi (.sym .qEnd)
  have hs3 : (SymProg.write (.sym .qEnd) .right).Runs A hi A1 (qPos + (x : ℤ) + 1) qPos hi 1 := by
    have hw := SymProg.runs_write (.sym .qEnd) .right A hi
    simp only [KTMShift.delta_right, show hi + -1 = qPos + (x : ℤ) + 1 by simp [hi]; omega] at hw
    exact hw.mono_band (by omega) (by omega)
  have hs4 : (SymProg.move .right).Runs A1 (qPos + (x : ℤ) + 1) A1 (qPos + (x : ℤ)) qPos hi 1 := by
    have hr := SymProg.runs_move .right A1 (qPos + (x : ℤ) + 1)
    simp only [KTMShift.delta_right, show qPos + (x : ℤ) + 1 + -1 = qPos + (x : ℤ) by omega] at hr
    exact hr.mono_band (by omega) (by omega)
  cases x with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hs1 hs2 hs3 hs4 ⊢
    have hcellS : A1 qPos = .sym .qStart := by
      dsimp only [A1]; rw [Function.update_of_ne (by simp [hi]),
        show qPos = qPos + ((0 : ℕ) : ℤ) by omega, hQ 0 (by omega)]; rfl
    set A2 := Function.update A1 qPos g
    have ha1 : (SymProg.write g .left).Runs A1 qPos A2 (qPos + 1) qPos hi 1 := by
      have hw := SymProg.runs_write g .left A1 qPos
      simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
    have hBeq : Function.update A2 (qPos + 1) (.sym .qStart) = B := by
      funext i; dsimp only [A2, A1, B]
      by_cases h1 : i = qPos + 1
      · subst i; rw [Function.update_self, show qPos + 1 = qPos + ((1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp [packetList])]; rfl
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = qPos
        · subst i; rw [Function.update_self]
          simpa [packetList] using (tapePatch_apply_of_mem A qPos (g :: packetList 0) (k := 0)
            (by simp [packetList])).symm
        · rw [Function.update_of_ne h2]
          by_cases h3 : i = hi
          · subst i; rw [Function.update_self, show hi = qPos + ((2 : ℕ) : ℤ) by simp [hi],
              tapePatch_apply_of_mem _ _ _ (by simp [packetList])]; rfl
          · rw [Function.update_of_ne h3]
            by_cases hlt : i < qPos
            · rw [tapePatch_apply_of_lt _ _ _ hlt]
            · rw [tapePatch_apply_of_ge _ _ _ (by simp [packetList, hi] at h1 h2 h3 hlt ⊢; omega)]
    have ha2 : (SymProg.write (.sym .qStart) .stay).Runs A2 (qPos + 1) B (qPos + 1) qPos hi 1 := by
      have hw := SymProg.runs_write (.sym .qStart) .stay A2 (qPos + 1)
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hBeq] at hw
      exact hw.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_true (symEq (.sym .qStart))
      ((SymProg.write g .left).seq <| SymProg.write (.sym .qStart) .stay)
      ((SymProg.move .left).seq <|
       (SymProg.write (.tok .uOne false) .right).seq <|
       (SymProg.scanL (symEq (.sym .qStart))).seq <|
       (SymProg.write g .left).seq <|
       SymProg.write (.sym .qStart) .stay)
      (by rw [hcellS]; simp) (ha1.seq ha2)
    have hSw := SymProg.runs_switch id
      (fun g' =>
        (SymProg.write (.sym .qEnd) .right).seq <| (SymProg.move .right).seq <|
        SymProg.ite (symEq (.sym .qStart))
          ((SymProg.write g' .left).seq <| SymProg.write (.sym .qStart) .stay)
          ((SymProg.move .left).seq <| (SymProg.write (.tok .uOne false) .right).seq <|
           (SymProg.scanL (symEq (.sym .qStart))).seq <| (SymProg.write g' .left).seq <|
           SymProg.write (.sym .qStart) .stay))
      (A := A) (h := hi)
      (by simp only [id_eq, show A hi = g from hg]
          exact hs3.seq (hs4.seq (hI.mono_band (by omega) (by omega))))
    exact ⟨_, by omega, hs1.seq (hs2.seq (hSw.mono_band (by omega) (by omega)))⟩
  | succ x' =>
    have hcellU : A1 (qPos + ((x' + 1 : ℕ) : ℤ)) = .tok .uOne false := by
      dsimp only [A1]; rw [Function.update_of_ne (by simp [hi]),
        hQ (x' + 1) (by omega), packetList_getElem (x' + 1) (x' + 1) (by omega)]; simp
    have hb1 : (SymProg.move .left).Runs A1 (qPos + ((x' + 1 : ℕ) : ℤ))
        A1 (qPos + ((x' + 1 : ℕ) : ℤ) + 1) qPos hi 1 := by
      have hr := SymProg.runs_move .left A1 (qPos + ((x' + 1 : ℕ) : ℤ))
      simp only [KTMShift.delta_left] at hr; exact hr.mono_band (by omega) (by omega)
    set A2 := Function.update A1 (qPos + ((x' + 1 : ℕ) : ℤ) + 1) (.tok .uOne false)
    have hb2 : (SymProg.write (.tok .uOne false) .right).Runs A1 (qPos + ((x' + 1 : ℕ) : ℤ) + 1)
        A2 (qPos + ((x' + 1 : ℕ) : ℤ)) qPos hi 1 := by
      have hw := SymProg.runs_write (.tok .uOne false) .right A1 (qPos + ((x' + 1 : ℕ) : ℤ) + 1)
      simp only [KTMShift.delta_right,
        show qPos + ((x' + 1 : ℕ) : ℤ) + 1 + -1 = qPos + ((x' + 1 : ℕ) : ℤ) by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    have hb3 : (SymProg.scanL (symEq (.sym .qStart))).Runs A2 (qPos + ((x' + 1 : ℕ) : ℤ))
        A2 qPos qPos hi (x' + 2) := by
      have hr := SymProg.runs_scanL (symEq (.sym .qStart)) A2 (qPos + ((x' + 1 : ℕ) : ℤ)) (x' + 1)
        (fun q hq => by
          dsimp only [A2, A1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by simp [hi]; omega),
            show qPos + ((x' + 1 : ℕ) : ℤ) - (q : ℤ) = qPos + ((x' + 1 - q : ℕ) : ℤ) by omega,
            hQ (x' + 1 - q) (by omega), packetList_getElem (x' + 1) (x' + 1 - q) (by omega)]
          simp [show ¬ (x' + 1 - q = 0) by omega, show x' + 1 - q ≤ x' + 1 by omega])
        (by dsimp only [A2, A1]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by simp [hi]; omega),
              show qPos + ((x' + 1 : ℕ) : ℤ) - ((x' + 1 : ℕ) : ℤ) = qPos + ((0 : ℕ) : ℤ) by omega,
              hQ 0 (by omega)]; simp [packetList])
      rw [show qPos + ((x' + 1 : ℕ) : ℤ) - ((x' + 1 : ℕ) : ℤ) = qPos by omega] at hr
      exact hr.mono_band (by omega) (by omega)
    set A3 := Function.update A2 qPos g
    have hb4 : (SymProg.write g .left).Runs A2 qPos A3 (qPos + 1) qPos hi 1 := by
      have hw := SymProg.runs_write g .left A2 qPos
      simp only [KTMShift.delta_left] at hw; exact hw.mono_band (by omega) (by omega)
    have hBeq : Function.update A3 (qPos + 1) (.sym .qStart) = B := by
      funext i; dsimp only [A3, A2, A1, B]
      by_cases h1 : i = qPos + 1
      · subst i; rw [Function.update_self, show qPos + 1 = qPos + ((1 : ℕ) : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp [packetList]),
          List.getElem_cons_succ, packetList_getElem (x' + 1) 0 (by omega)]; rfl
      · rw [Function.update_of_ne h1]
        by_cases h2 : i = qPos
        · subst i; rw [Function.update_self]
          simpa [packetList] using (tapePatch_apply_of_mem A qPos (g :: packetList (x' + 1))
            (k := 0) (by simp [packetList])).symm
        · rw [Function.update_of_ne h2]
          by_cases h3 : i = qPos + ((x' + 1 : ℕ) : ℤ) + 1
          · subst i; rw [Function.update_self,
              show qPos + ((x' + 1 : ℕ) : ℤ) + 1 = qPos + ((x' + 2 : ℕ) : ℤ) by omega,
              tapePatch_apply_of_mem _ _ _ (by simp [packetList]),
              List.getElem_cons_succ, packetList_getElem (x' + 1) (x' + 1) (by omega)]; simp
          · rw [Function.update_of_ne h3]
            by_cases h4 : i = hi
            · subst i; rw [Function.update_self,
                show hi = qPos + ((x' + 3 : ℕ) : ℤ) by simp [hi]; omega,
                tapePatch_apply_of_mem _ _ _ (by simp [packetList]),
                List.getElem_cons_succ, packetList_getElem (x' + 1) (x' + 2) (by omega)]; simp
            · rw [Function.update_of_ne h4]
              by_cases hlt : i < qPos
              · rw [tapePatch_apply_of_lt _ _ _ hlt]
              · by_cases hltH : i < hi
                · set u := (i - qPos).toNat
                  have hu1 : 2 ≤ u := by simp [u] at h1 h2 hlt ⊢; omega
                  have hu2 : u ≤ x' + 1 := by simp [u, hi] at h3 h4 hltH ⊢; omega
                  obtain ⟨v, hv⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
                  rw [show i = qPos + (u : ℤ) by omega,
                    tapePatch_apply_of_mem _ _ _ (by simp [packetList]; omega)]
                  simp only [hv, List.getElem_cons_succ]
                  rw [hQ (v + 1) (by omega), packetList_getElem (x' + 1) (v + 1) (by omega),
                    packetList_getElem (x' + 1) v (by omega)]
                  simp [show ¬ (v = 0) by omega, show v + 1 ≤ x' + 1 by omega,
                    show v ≤ x' + 1 by omega]
                · rw [tapePatch_apply_of_ge _ _ _ (by simp [packetList, hi] at h4 hltH ⊢; omega)]
    have hb5 : (SymProg.write (.sym .qStart) .stay).Runs A3 (qPos + 1) B (qPos + 1) qPos hi 1 := by
      have hw := SymProg.runs_write (.sym .qStart) .stay A3 (qPos + 1)
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hBeq] at hw
      exact hw.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_false (symEq (.sym .qStart))
      ((SymProg.write g .left).seq <| SymProg.write (.sym .qStart) .stay) _
      (by rw [hcellU]; simp) (hb1.seq (hb2.seq (hb3.seq (hb4.seq hb5))))
    have hSw := SymProg.runs_switch id
      (fun g' =>
        (SymProg.write (.sym .qEnd) .right).seq <| (SymProg.move .right).seq <|
        SymProg.ite (symEq (.sym .qStart))
          ((SymProg.write g' .left).seq <| SymProg.write (.sym .qStart) .stay)
          ((SymProg.move .left).seq <| (SymProg.write (.tok .uOne false) .right).seq <|
           (SymProg.scanL (symEq (.sym .qStart))).seq <| (SymProg.write g' .left).seq <|
           SymProg.write (.sym .qStart) .stay))
      (A := A) (h := hi)
      (by simp only [id_eq, show A hi = g from hg]
          exact hs3.seq (hs4.seq (hI.mono_band (by omega) (by omega))))
    exact ⟨_, by omega, hs1.seq (hs2.seq (hSw.mono_band (by omega) (by omega)))⟩

/-- `slidePacketRight` applied on a `splitTape` moves one symbol `g` from `g :: suf` to
`pref ++ [g]`. -/
theorem runs_slidePacketRight_split {A : ℤ → MCAlpha} {base : ℤ} {pref suf : List MCAlpha}
    {g : MCAlpha} {x : ℕ} :
    let qPos := base + (pref.length : ℤ)
    ∃ t ≤ 2 * x + 12,
      slidePacketRight.Runs (splitTape A base pref (g :: suf) x) qPos
        (splitTape A base (pref ++ [g]) suf x) (base + ((pref.length + 1 : ℕ) : ℤ))
        qPos (qPos + (x : ℤ) + 2) t := by
  dsimp only
  set qPos := base + (pref.length : ℤ)
  have hQ (k : ℕ) (hk : k < x + 2) :
      splitTape A base pref (g :: suf) x (qPos + (k : ℤ)) =
        (packetList x)[k]'(by rw [packetList_length]; exact hk) := by
    rw [show qPos + (k : ℤ) = base + ((pref.length + k : ℕ) : ℤ) by simp [qPos]; omega,
      splitTape_get (by simp; omega)]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
    simp
  have hg : splitTape A base pref (g :: suf) x (qPos + (x : ℤ) + 2) = g := by
    rw [show qPos + (x : ℤ) + 2 = base + ((pref.length + (x + 2) : ℕ) : ℤ) by simp [qPos]; omega,
      splitTape_get (by simp)]
    rw [List.getElem_append_right (by simp)]
    simp [packetList]
  obtain ⟨t, ht, hr⟩ := runs_slidePacketRight_raw hQ hg
  have hEq : tapePatch (splitTape A base pref (g :: suf) x) qPos (g :: packetList x) =
      splitTape A base (pref ++ [g]) suf x := by
    funext i
    by_cases h1 : i < qPos
    · rw [tapePatch_apply_of_lt _ _ _ h1]
      by_cases h0 : i < base
      · dsimp only [splitTape]; rw [tapePatch_apply_of_lt _ _ _ h0, tapePatch_apply_of_lt _ _ _ h0]
      · set u := (i - base).toNat
        rw [show i = base + (u : ℤ) by omega,
          splitTape_get (by simp; omega), splitTape_get (by simp; omega)]
        simp only [List.append_assoc,
          List.getElem_append_left (show u < pref.length by simp [qPos] at h1; omega)]
    · by_cases h2 : i < qPos + (x : ℤ) + 3
      · set u := (i - qPos).toNat
        rw [show i = qPos + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp [packetList]; omega),
          show qPos + (u : ℤ) = base + ((pref.length + u : ℕ) : ℤ) by simp [qPos]; omega,
          splitTape_get (by simp; omega)]
        simp only [List.append_assoc, List.getElem_append_right (Nat.le_add_right pref.length u),
          Nat.add_sub_cancel_left]
        by_cases hu0 : u = 0
        · simp only [hu0, List.cons_append, List.nil_append, List.getElem_cons_zero]
        · obtain ⟨u', hu'⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
          simp only [hu', List.cons_append, List.nil_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by simp [packetList]; omega)]
      · rw [tapePatch_apply_of_ge _ _ _ (by simp [packetList]; omega)]
        by_cases h3 : i < base + ((pref ++ packetList x ++ g :: suf).length : ℤ)
        · set u := (i - base).toNat
          have huGe : pref.length + 1 + (x + 2) ≤ u := by simp [u, qPos] at h2 ⊢; omega
          have huLen : (pref ++ packetList x ++ g :: suf).length =
              ((pref ++ [g]) ++ packetList x ++ suf).length := by simp; omega
          rw [show i = base + (u : ℤ) by omega,
            splitTape_get (by omega), splitTape_get (by rw [← huLen]; omega)]
          rw [List.getElem_append_right (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp only [List.length_append, List.length_cons, List.length_nil, packetList_length]
          have hv : u - (pref.length + (x + 2)) = (u - (pref.length + (0 + 1) + (x + 2))) + 1 := by
            omega
          simp only [hv, List.getElem_cons_succ]
        · dsimp only [splitTape]
          rw [tapePatch_apply_of_ge _ _ _ (by omega),
            tapePatch_apply_of_ge _ _ _ (by simp at h3 ⊢; omega)]
  rw [hEq, show qPos + 1 = base + ((pref.length + 1 : ℕ) : ℤ) by simp [qPos]; omega] at hr
  exact ⟨t, ht, hr⟩

/-! ### Part 3: Verification of `cmpPacketWithBind` -/

private def cmpTape (A : ℤ → MCAlpha) (qPos : ℤ) (x y d1 d2 : ℕ) (hit : Bool) : ℤ → MCAlpha :=
  let base := tapePatch (tapePatch A (qPos + 1) (List.replicate d1 (.sym .uMark)))
    (qPos + (x : ℤ) + 3) (List.replicate d2 (.sym .uMark))
  if hit then Function.update base (qPos + (x : ℤ) + 3 + (y : ℤ)) (.sym .valHit) else base

private theorem cmpTape_lt {A : ℤ → MCAlpha} {qPos : ℤ} {x y d1 d2 : ℕ} {hit : Bool} {i : ℤ}
    (h1 : i ≤ qPos) : cmpTape A qPos x y d1 d2 hit i = A i := by
  dsimp only [cmpTape]
  have hb : tapePatch (tapePatch A (qPos + 1) (List.replicate d1 (.sym .uMark)))
      (qPos + (x : ℤ) + 3) (List.replicate d2 (.sym .uMark)) i = A i := by
    rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_lt _ _ _ (by omega)]
  split_ifs
  · rw [Function.update_of_ne (by omega), hb]
  · exact hb

private theorem cmpTape_x {A : ℤ → MCAlpha} {qPos : ℤ} {x y d1 d2 : ℕ} (_hd1 : d1 ≤ x)
    (hit : Bool)
    (hQ : ∀ k : ℕ, (hk : k < x + 2) →
      A (qPos + (k : ℤ)) = (packetList x)[k]'(by rw [packetList_length]; exact hk))
    {k : ℕ} (hk : k < x) :
    cmpTape A qPos x y d1 d2 hit (qPos + 1 + (k : ℤ)) =
      if k < d1 then .sym .uMark else .tok .uOne false := by
  dsimp only [cmpTape]
  have hqK : A (qPos + 1 + (k : ℤ)) = .tok .uOne false := by
    rw [show qPos + 1 + (k : ℤ) = qPos + ((k + 1 : ℕ) : ℤ) by omega, hQ (k + 1) (by omega),
      packetList_getElem x (k + 1) (by omega)]
    simp [show k + 1 ≤ x by omega]
  have hb : tapePatch (tapePatch A (qPos + 1) (List.replicate d1 (.sym .uMark)))
      (qPos + (x : ℤ) + 3) (List.replicate d2 (.sym .uMark)) (qPos + 1 + (k : ℤ)) =
      if k < d1 then .sym .uMark else .tok .uOne false := by
    rw [tapePatch_apply_of_lt _ _ _ (by omega)]
    by_cases h1 : k < d1
    · rw [tapePatch_apply_of_mem _ _ _ (by simp [h1]), List.getElem_replicate]; simp [h1]
    · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega), hqK]; simp [h1]
  cases hit
  · exact hb
  · simp only [↓reduceIte]; rw [Function.update_of_ne (by omega), hb]

private theorem cmpTape_qE {A : ℤ → MCAlpha} {qPos : ℤ} {x y d1 d2 : ℕ} (hd1 : d1 ≤ x)
    (hit : Bool)
    (hQ : ∀ k : ℕ, (hk : k < x + 2) →
      A (qPos + (k : ℤ)) = (packetList x)[k]'(by rw [packetList_length]; exact hk)) :
    cmpTape A qPos x y d1 d2 hit (qPos + (x : ℤ) + 1) = .sym .qEnd := by
  dsimp only [cmpTape]
  have hqE : A (qPos + (x : ℤ) + 1) = .sym .qEnd := by
    rw [show qPos + (x : ℤ) + 1 = qPos + ((x + 1 : ℕ) : ℤ) by omega, hQ (x + 1) (by omega),
      packetList_getElem x (x + 1) (by omega)]; simp
  have hb : tapePatch (tapePatch A (qPos + 1) (List.replicate d1 (.sym .uMark)))
      (qPos + (x : ℤ) + 3) (List.replicate d2 (.sym .uMark)) (qPos + (x : ℤ) + 1) = .sym .qEnd := by
    rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by simp; omega), hqE]
  split_ifs
  · rw [Function.update_of_ne (by omega), hb]
  · exact hb

private theorem cmpTape_B {A : ℤ → MCAlpha} {qPos : ℤ} {x y d1 d2 : ℕ} (hd1 : d1 ≤ x)
    (hit : Bool) (hB : A (qPos + (x : ℤ) + 2) = .tok .bindTok false) :
    cmpTape A qPos x y d1 d2 hit (qPos + (x : ℤ) + 2) = .tok .bindTok false := by
  dsimp only [cmpTape]
  have hb : tapePatch (tapePatch A (qPos + 1) (List.replicate d1 (.sym .uMark)))
      (qPos + (x : ℤ) + 3) (List.replicate d2 (.sym .uMark)) (qPos + (x : ℤ) + 2) =
      .tok .bindTok false := by
    rw [tapePatch_apply_of_lt _ _ _ (by omega), tapePatch_apply_of_ge _ _ _ (by simp; omega), hB]
  split_ifs
  · rw [Function.update_of_ne (by omega), hb]
  · exact hb

private theorem cmpTape_y {A : ℤ → MCAlpha} {qPos : ℤ} {x y d1 d2 : ℕ} (_hd1 : d1 ≤ x)
    (_hd2 : d2 ≤ y) (hit : Bool)
    (hY : ∀ k : ℕ, k < y → A (qPos + (x : ℤ) + 3 + (k : ℤ)) = .tok .uOne false)
    {k : ℕ} (hk : k < y) :
    cmpTape A qPos x y d1 d2 hit (qPos + (x : ℤ) + 3 + (k : ℤ)) =
      if k < d2 then .sym .uMark else .tok .uOne false := by
  dsimp only [cmpTape]
  have hb : tapePatch (tapePatch A (qPos + 1) (List.replicate d1 (.sym .uMark)))
      (qPos + (x : ℤ) + 3) (List.replicate d2 (.sym .uMark)) (qPos + (x : ℤ) + 3 + (k : ℤ)) =
      if k < d2 then .sym .uMark else .tok .uOne false := by
    by_cases h1 : k < d2
    · rw [tapePatch_apply_of_mem _ _ _ (by simp [h1]), List.getElem_replicate]; simp [h1]
    · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
        tapePatch_apply_of_ge _ _ _ (by simp; omega), hY k hk]
      simp [h1]
  cases hit
  · exact hb
  · simp only [↓reduceIte]; rw [Function.update_of_ne (by omega), hb]

private theorem cmpTape_V {A : ℤ → MCAlpha} {qPos : ℤ} {x y d1 d2 : ℕ} (hd1 : d1 ≤ x)
    (hd2 : d2 ≤ y) (hit : Bool) (hV : A (qPos + (x : ℤ) + 3 + (y : ℤ)) = .tok .valTok false) :
    cmpTape A qPos x y d1 d2 hit (qPos + (x : ℤ) + 3 + (y : ℤ)) =
      if hit then .sym .valHit else .tok .valTok false := by
  dsimp only [cmpTape]
  split_ifs
  · exact Function.update_self _ _ _
  · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
      tapePatch_apply_of_ge _ _ _ (by simp; omega), hV]

private theorem cmpTape_updL {A : ℤ → MCAlpha} {qPos : ℤ} {x y d1 d2 : ℕ} (hd1 : d1 < x) :
    Function.update (cmpTape A qPos x y d1 d2 false) (qPos + 1 + (d1 : ℤ)) (.sym .uMark) =
      cmpTape A qPos x y (d1 + 1) d2 false := by
  funext i; dsimp only [cmpTape]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : i = qPos + 1 + (d1 : ℤ)
  · subst h1; rw [Function.update_self, tapePatch_apply_of_lt _ _ _ (by omega),
      tapePatch_apply_of_mem _ _ _ (by simp), List.getElem_replicate]
  · rw [Function.update_of_ne h1]
    by_cases hlt : i < qPos + (x : ℤ) + 3
    · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
      by_cases hlt1 : i < qPos + 1
      · rw [tapePatch_apply_of_lt _ _ _ hlt1, tapePatch_apply_of_lt _ _ _ hlt1]
      · by_cases hlt2 : i < qPos + 1 + (d1 : ℤ)
        · set u := (i - (qPos + 1)).toNat
          rw [show i = qPos + 1 + (u : ℤ) by omega,
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
            tapePatch_apply_of_mem _ _ _ (by simp; omega),
            List.getElem_replicate, List.getElem_replicate]
        · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
            tapePatch_apply_of_ge _ _ _ (by simp; omega)]
    · by_cases hmem : i < qPos + (x : ℤ) + 3 + (d2 : ℤ)
      · set u := (i - (qPos + (x : ℤ) + 3)).toNat
        rw [show i = qPos + (x : ℤ) + 3 + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega),
          tapePatch_apply_of_mem _ _ _ (by simp; omega)]
      · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
          tapePatch_apply_of_ge _ _ _ (by simp; omega),
          tapePatch_apply_of_ge _ _ _ (by simp; omega),
          tapePatch_apply_of_ge _ _ _ (by simp; omega)]

private theorem cmpTape_updR {A : ℤ → MCAlpha} {qPos : ℤ} {x y d1 d2 : ℕ} (_hd2 : d2 < y) :
    Function.update (cmpTape A qPos x y d1 d2 false) (qPos + (x : ℤ) + 3 + (d2 : ℤ)) (.sym .uMark) =
      cmpTape A qPos x y d1 (d2 + 1) false := by
  funext i; dsimp only [cmpTape]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : i = qPos + (x : ℤ) + 3 + (d2 : ℤ)
  · subst h1; rw [Function.update_self, tapePatch_apply_of_mem _ _ _ (by simp),
      List.getElem_replicate]
  · rw [Function.update_of_ne h1]
    by_cases hlt : i < qPos + (x : ℤ) + 3
    · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
    · by_cases hlt2 : i < qPos + (x : ℤ) + 3 + (d2 : ℤ)
      · set u := (i - (qPos + (x : ℤ) + 3)).toNat
        rw [show i = qPos + (x : ℤ) + 3 + (u : ℤ) by omega,
          tapePatch_apply_of_mem _ _ _ (by simp; omega),
          tapePatch_apply_of_mem _ _ _ (by simp; omega),
          List.getElem_replicate, List.getElem_replicate]
      · rw [tapePatch_apply_of_ge (l := List.replicate d2 (MCAlpha.sym .uMark)) _ _
              (by simp; omega),
          tapePatch_apply_of_ge (l := List.replicate (d2 + 1) (MCAlpha.sym .uMark)) _ _
            (by simp; omega)]

private theorem runs_cmpLoop {A : ℤ → MCAlpha} {qPos : ℤ} {x y : ℕ}
    (hQ : ∀ k : ℕ, (hk : k < x + 2) →
      A (qPos + (k : ℤ)) = (packetList x)[k]'(by rw [packetList_length]; exact hk))
    (hB : A (qPos + (x : ℤ) + 2) = .tok .bindTok false)
    (hY : ∀ k : ℕ, k < y → A (qPos + (x : ℤ) + 3 + (k : ℤ)) = .tok .uOne false)
    (hV : A (qPos + (x : ℤ) + 3 + (y : ℤ)) = .tok .valTok false) :
    let hi := qPos + (x : ℤ) + 3 + (y : ℤ)
    let mxy := min x y
    ∀ (r : ℕ), r ≤ mxy →
      let j := mxy - r
      ∃ (d1 d2 : ℕ) (hEnd : ℤ) (tL : ℕ),
        d1 ≤ x ∧ d2 ≤ y ∧ tL ≤ (r + 1) * (4 * x + 20) + 1 ∧
        (SymProg.loop (symEq (.tok .uOne false))
          ((SymProg.write (.sym .uMark) .left).seq <|
           (SymProg.scanR (symEq (.tok .bindTok false))).seq <|
           (SymProg.move .left).seq <|
           (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
           SymProg.ite (symEq (.tok .uOne false))
             ((SymProg.write (.sym .uMark) .right).seq <|
              (SymProg.scanL (symEq (.sym .qStart))).seq <|
              (SymProg.move .left).seq <|
              SymProg.scanR (fun g => !symEq (.sym .uMark) g))
             SymProg.nop)).Runs
          (cmpTape A qPos x y j j false) (qPos + 1 + (j : ℤ))
          (cmpTape A qPos x y d1 d2 false) hEnd qPos hi tL ∧
        ((x ≤ y ∧ d1 = x ∧ d2 = x ∧ hEnd = qPos + (x : ℤ) + 1) ∨
         (y < x ∧ d1 = y + 1 ∧ d2 = y ∧ hEnd = hi)) := by
  dsimp only
  set pB := qPos + (x : ℤ) + 2
  set hi := qPos + (x : ℤ) + 3 + (y : ℤ)
  set mxy := min x y
  intro r
  induction r with
  | zero =>
    intro _
    simp only [Nat.sub_zero, zero_add, one_mul]
    by_cases hle : x ≤ y
    · have hmEq : mxy = x := min_eq_left hle
      rw [hmEq, show qPos + 1 + (x : ℤ) = qPos + (x : ℤ) + 1 by omega]
      refine ⟨x, x, qPos + (x : ℤ) + 1, 1, le_refl x, hle, by omega, ?_,
        Or.inl ⟨hle, rfl, rfl, rfl⟩⟩
      exact (SymProg.runs_loop_stop (symEq (.tok .uOne false)) _ _ _
        (by rw [cmpTape_qE (le_refl x) false hQ]; simp)).mono_band (by omega) (by omega)
    · have hylt : y < x := by omega
      have hmEq : mxy = y := min_eq_right (by omega)
      rw [hmEq]
      have hcellU : cmpTape A qPos x y y y false (qPos + 1 + (y : ℤ)) = .tok .uOne false := by
        rw [cmpTape_x (by omega) false hQ hylt]; simp
      have hs1 : (SymProg.write (.sym .uMark) .left).Runs (cmpTape A qPos x y y y false)
          (qPos + 1 + (y : ℤ)) (cmpTape A qPos x y (y + 1) y false)
          (qPos + 1 + (y : ℤ) + 1) qPos hi 1 := by
        have hw := SymProg.runs_write (.sym .uMark) .left (cmpTape A qPos x y y y false)
          (qPos + 1 + (y : ℤ))
        simp only [KTMShift.delta_left, cmpTape_updL hylt] at hw
        exact hw.mono_band (by omega) (by omega)
      set dB := (pB - (qPos + 1 + (y : ℤ) + 1)).toNat
      have hdB : qPos + 1 + (y : ℤ) + 1 + (dB : ℤ) = pB := by simp [dB, pB]; omega
      have hs2 : (SymProg.scanR (symEq (.tok .bindTok false))).Runs
          (cmpTape A qPos x y (y + 1) y false) (qPos + 1 + (y : ℤ) + 1)
          (cmpTape A qPos x y (y + 1) y false) pB qPos hi (dB + 1) := by
        have hr' := SymProg.runs_scanR (symEq (.tok .bindTok false))
          (cmpTape A qPos x y (y + 1) y false) (qPos + 1 + (y : ℤ) + 1) dB
          (fun q hq => by
            set u := y + 1 + q
            by_cases hu : u < x
            · rw [show qPos + 1 + (y : ℤ) + 1 + (q : ℤ) = qPos + 1 + (u : ℤ) by simp [u]; omega,
                cmpTape_x (by omega) false hQ hu]; split_ifs <;> simp
            · rw [show qPos + 1 + (y : ℤ) + 1 + (q : ℤ) = qPos + (x : ℤ) + 1 by
                  simp [u, dB, pB] at hq hu ⊢; omega,
                cmpTape_qE (by omega) false hQ]; simp)
          (by rw [hdB, cmpTape_B (by omega) false hB]; simp)
        rw [hdB] at hr'; exact hr'.mono_band (by omega) (by omega)
      have hs3 : (SymProg.move .left).Runs (cmpTape A qPos x y (y + 1) y false) pB
          (cmpTape A qPos x y (y + 1) y false) (pB + 1) qPos hi 1 := by
        have hm := SymProg.runs_move .left (cmpTape A qPos x y (y + 1) y false) pB
        simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
      have hs4 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs
          (cmpTape A qPos x y (y + 1) y false) (pB + 1)
          (cmpTape A qPos x y (y + 1) y false) hi qPos hi (y + 1) := by
        have hr' := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g)
          (cmpTape A qPos x y (y + 1) y false) (pB + 1) y
          (fun q hq => by
            rw [show pB + 1 + (q : ℤ) = qPos + (x : ℤ) + 3 + (q : ℤ) by simp [pB]; omega,
              cmpTape_y (by omega) (le_refl y) false hY hq]; simp [hq])
          (by rw [show pB + 1 + (y : ℤ) = hi by simp [pB, hi]; omega,
                cmpTape_V (by omega) (le_refl y) false hV]; simp)
        rw [show pB + 1 + (y : ℤ) = hi by simp [pB, hi]; omega] at hr'
        exact hr'.mono_band (by omega) (by omega)
      have hI := SymProg.runs_ite_false (symEq (.tok .uOne false))
        ((SymProg.write (.sym .uMark) .right).seq <|
         (SymProg.scanL (symEq (.sym .qStart))).seq <|
         (SymProg.move .left).seq <|
         SymProg.scanR (fun g => !symEq (.sym .uMark) g))
        SymProg.nop
        (by dsimp only [hi]; rw [cmpTape_V (by omega) (le_refl y) false hV]; simp)
        (SymProg.runs_nop (cmpTape A qPos x y (y + 1) y false) hi)
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hI.mono_band (by omega) (by omega)))))
      have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
        (by rw [hcellU]; simp) hbody
        ((SymProg.runs_loop_stop (symEq (.tok .uOne false)) _
          (cmpTape A qPos x y (y + 1) y false) hi
          (by dsimp only [hi]; rw [cmpTape_V (by omega) (le_refl y) false hV]
              simp)).mono_band (lo' := qPos) (hi' := hi) (by simp [hi]; omega) (by omega))
      have hdB_le : dB ≤ x := by simp [dB, pB]; omega
      exact ⟨y + 1, y, hi, _, by omega, le_refl y, by omega,
        hcomb.mono_band (by omega) (by omega), Or.inr ⟨hylt, rfl, rfl, rfl⟩⟩
  | succ r ih =>
    intro hr
    set j := mxy - (r + 1)
    have hjx : j < x := by omega
    have hjy : j < y := by omega
    have hcellU : cmpTape A qPos x y j j false (qPos + 1 + (j : ℤ)) = .tok .uOne false := by
      rw [cmpTape_x (by omega) false hQ hjx]; simp
    have hs1 : (SymProg.write (.sym .uMark) .left).Runs (cmpTape A qPos x y j j false)
        (qPos + 1 + (j : ℤ)) (cmpTape A qPos x y (j + 1) j false)
        (qPos + 1 + (j : ℤ) + 1) qPos hi 1 := by
      have hw := SymProg.runs_write (.sym .uMark) .left (cmpTape A qPos x y j j false)
        (qPos + 1 + (j : ℤ))
      simp only [KTMShift.delta_left, cmpTape_updL hjx] at hw
      exact hw.mono_band (by omega) (by omega)
    set dB := (pB - (qPos + 1 + (j : ℤ) + 1)).toNat
    have hdB : qPos + 1 + (j : ℤ) + 1 + (dB : ℤ) = pB := by simp [dB, pB]; omega
    have hs2 : (SymProg.scanR (symEq (.tok .bindTok false))).Runs
        (cmpTape A qPos x y (j + 1) j false) (qPos + 1 + (j : ℤ) + 1)
        (cmpTape A qPos x y (j + 1) j false) pB qPos hi (dB + 1) := by
      have hr' := SymProg.runs_scanR (symEq (.tok .bindTok false))
        (cmpTape A qPos x y (j + 1) j false) (qPos + 1 + (j : ℤ) + 1) dB
        (fun q hq => by
          set u := j + 1 + q
          by_cases hu : u < x
          · rw [show qPos + 1 + (j : ℤ) + 1 + (q : ℤ) = qPos + 1 + (u : ℤ) by simp [u]; omega,
              cmpTape_x (by omega) false hQ hu]; split_ifs <;> simp
          · rw [show qPos + 1 + (j : ℤ) + 1 + (q : ℤ) = qPos + (x : ℤ) + 1 by
                simp [u, dB, pB] at hq hu ⊢; omega,
              cmpTape_qE (by omega) false hQ]; simp)
        (by rw [hdB, cmpTape_B (by omega) false hB]; simp)
      rw [hdB] at hr'; exact hr'.mono_band (by omega) (by omega)
    have hs3 : (SymProg.move .left).Runs (cmpTape A qPos x y (j + 1) j false) pB
        (cmpTape A qPos x y (j + 1) j false) (pB + 1) qPos hi 1 := by
      have hm := SymProg.runs_move .left (cmpTape A qPos x y (j + 1) j false) pB
      simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
    have hs4 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs
        (cmpTape A qPos x y (j + 1) j false) (pB + 1)
        (cmpTape A qPos x y (j + 1) j false) (pB + 1 + (j : ℤ)) qPos hi (j + 1) := by
      have hr' := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g)
        (cmpTape A qPos x y (j + 1) j false) (pB + 1) j
        (fun q hq => by
          rw [show pB + 1 + (q : ℤ) = qPos + (x : ℤ) + 3 + (q : ℤ) by simp [pB]; omega,
            cmpTape_y (by omega) (by omega) false hY (by omega)]; simp [hq])
        (by rw [show pB + 1 + (j : ℤ) = qPos + (x : ℤ) + 3 + (j : ℤ) by simp [pB]; omega,
              cmpTape_y (by omega) (by omega) false hY hjy]; simp)
      exact hr'.mono_band (by omega) (by omega)
    have hcellYR : cmpTape A qPos x y (j + 1) j false (pB + 1 + (j : ℤ)) = .tok .uOne false := by
      rw [show pB + 1 + (j : ℤ) = qPos + (x : ℤ) + 3 + (j : ℤ) by simp [pB]; omega,
        cmpTape_y (by omega) (by omega) false hY hjy]; simp
    have ha1 : (SymProg.write (.sym .uMark) .right).Runs (cmpTape A qPos x y (j + 1) j false)
        (pB + 1 + (j : ℤ)) (cmpTape A qPos x y (j + 1) (j + 1) false) (pB + (j : ℤ)) qPos hi 1 := by
      have hw := SymProg.runs_write (.sym .uMark) .right (cmpTape A qPos x y (j + 1) j false)
        (pB + 1 + (j : ℤ))
      rw [show pB + 1 + (j : ℤ) = qPos + (x : ℤ) + 3 + (j : ℤ) by simp [pB]; omega] at hw
      simp only [KTMShift.delta_right, cmpTape_updR hjy] at hw
      rw [show qPos + (x : ℤ) + 3 + (j : ℤ) = pB + 1 + (j : ℤ) by simp [pB]; omega,
        show pB + 1 + (j : ℤ) + -1 = pB + (j : ℤ) by omega] at hw
      exact hw.mono_band (by omega) (by omega)
    set dL := (pB + (j : ℤ) - qPos).toNat
    have hdL : pB + (j : ℤ) - (dL : ℤ) = qPos := by simp [dL, pB]; omega
    have ha2 : (SymProg.scanL (symEq (.sym .qStart))).Runs
        (cmpTape A qPos x y (j + 1) (j + 1) false) (pB + (j : ℤ))
        (cmpTape A qPos x y (j + 1) (j + 1) false) qPos qPos hi (dL + 1) := by
      have hr' := SymProg.runs_scanL (symEq (.sym .qStart))
        (cmpTape A qPos x y (j + 1) (j + 1) false) (pB + (j : ℤ)) dL
        (fun q hq => by
          set i := pB + (j : ℤ) - (q : ℤ)
          by_cases hi1 : pB < i
          · set u := (i - (pB + 1)).toNat
            rw [show i = qPos + (x : ℤ) + 3 + (u : ℤ) by simp [u, pB]; omega,
              cmpTape_y (by omega) (by omega) false hY (by simp [u, i] at hi1 ⊢; omega)]
            split_ifs <;> simp
          · by_cases hi2 : i = pB
            · rw [hi2, cmpTape_B (by omega) false hB]; simp
            · by_cases hi3 : i = qPos + (x : ℤ) + 1
              · rw [hi3, cmpTape_qE (by omega) false hQ]; simp
              · set u := (i - (qPos + 1)).toNat
                rw [show i = qPos + 1 + (u : ℤ) by simp [u, i, pB, dL] at hq hi1 hi2 hi3 ⊢; omega,
                  cmpTape_x (by omega) false hQ (by simp [u, i, pB] at hi1 hi2 hi3 ⊢; omega)]
                split_ifs <;> simp)
        (by rw [hdL, cmpTape_lt (le_refl qPos),
              show qPos = qPos + ((0 : ℕ) : ℤ) by omega, hQ 0 (by omega)]; simp [packetList])
      rw [hdL] at hr'; exact hr'.mono_band (by omega) (by omega)
    have ha3 : (SymProg.move .left).Runs (cmpTape A qPos x y (j + 1) (j + 1) false) qPos
        (cmpTape A qPos x y (j + 1) (j + 1) false) (qPos + 1) qPos hi 1 := by
      have hm := SymProg.runs_move .left (cmpTape A qPos x y (j + 1) (j + 1) false) qPos
      simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
    have ha4 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs
        (cmpTape A qPos x y (j + 1) (j + 1) false) (qPos + 1)
        (cmpTape A qPos x y (j + 1) (j + 1) false) (qPos + 1 + ((j + 1 : ℕ) : ℤ)) qPos hi
        (j + 2) := by
      have hr' := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g)
        (cmpTape A qPos x y (j + 1) (j + 1) false) (qPos + 1) (j + 1)
        (fun q hq => by rw [cmpTape_x (by omega) false hQ (by omega)]; simp [hq])
        (by by_cases hlt : j + 1 < x
            · rw [cmpTape_x (by omega) false hQ hlt]; simp
            · rw [show qPos + 1 + ((j + 1 : ℕ) : ℤ) = qPos + (x : ℤ) + 1 by omega,
                cmpTape_qE (by omega) false hQ]; simp)
      exact hr'.mono_band (by omega) (by omega)
    have hI := SymProg.runs_ite_true (symEq (.tok .uOne false)) _ SymProg.nop
      (by rw [hcellYR]; simp) (ha1.seq (ha2.seq (ha3.seq ha4)))
    have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hI.mono_band (by omega) (by omega)))))
    obtain ⟨d1, d2, hEnd, tR, hd1, hd2, htR, hRest, hres⟩ := ih (by omega)
    rw [show mxy - r = j + 1 by omega] at hRest
    have hcomb := SymProg.runs_loop_step (symEq (.tok .uOne false)) _
      (by rw [hcellU]; simp) hbody hRest
    have hdB_le : dB ≤ x := by simp [dB, pB]; omega
    have hdL_le : dL ≤ 2 * x + 2 := by simp [dL, pB]; omega
    have hj_le : j ≤ x := by omega
    have hmul : (r + 1 + 1) * (4 * x + 20) + 1 = (r + 1) * (4 * x + 20) + 1 + (4 * x + 20) := by
      ring
    exact ⟨d1, d2, hEnd, _, hd1, hd2, by omega, hcomb.mono_band (by omega) (by omega), hres⟩

private theorem runs_cmpUnmarkL {A : ℤ → MCAlpha} {qPos : ℤ} {x y d1 d2 : ℕ}
    (hd1 : d1 ≤ x) (hit : Bool)
    (hQ : ∀ k : ℕ, (hk : k < x + 2) →
      A (qPos + (k : ℤ)) = (packetList x)[k]'(by rw [packetList_length]; exact hk)) :
    let hi := qPos + (x : ℤ) + 3 + (y : ℤ)
    ∀ (a : ℕ), a ≤ d1 →
      let Tstart := fun i => if qPos + 1 ≤ i ∧ i < qPos + 1 + ((d1 - a : ℕ) : ℤ) then
        .tok .uOne false else cmpTape A qPos x y d1 d2 hit i
      (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).Runs
        Tstart (qPos + 1 + ((d1 - a : ℕ) : ℤ)) (cmpTape A qPos x y 0 d2 hit)
        (qPos + 1 + (d1 : ℤ)) qPos hi (2 * a + 1) := by
  dsimp only
  set pB := qPos + (x : ℤ) + 2
  set hi := qPos + (x : ℤ) + 3 + (y : ℤ)
  intro a
  induction a with
  | zero =>
    intro _
    simp only [Nat.sub_zero, mul_zero, zero_add]
    have hTeq : (fun i => if qPos + 1 ≤ i ∧ i < qPos + 1 + (d1 : ℤ) then
        .tok .uOne false else cmpTape A qPos x y d1 d2 hit i) = cmpTape A qPos x y 0 d2 hit := by
      funext i
      split_ifs with h1
      · set u := (i - (qPos + 1)).toNat
        rw [show i = qPos + 1 + (u : ℤ) by omega,
          cmpTape_x (Nat.zero_le x) hit hQ (by omega)]; simp
      · dsimp only [cmpTape]
        have hb : tapePatch (tapePatch A (qPos + 1) (List.replicate d1 (.sym .uMark)))
            (qPos + (x : ℤ) + 3) (List.replicate d2 (.sym .uMark)) i =
            tapePatch (tapePatch A (qPos + 1) (List.replicate 0 (.sym .uMark)))
            (qPos + (x : ℤ) + 3) (List.replicate d2 (.sym .uMark)) i := by
          by_cases hlt : i < qPos + (x : ℤ) + 3
          · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
            by_cases hlt1 : i < qPos + 1
            · rw [tapePatch_apply_of_lt _ _ _ hlt1, tapePatch_apply_of_lt _ _ _ hlt1]
            · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                tapePatch_apply_of_ge _ _ _ (by simp; omega)]
          · by_cases hmem : i < qPos + (x : ℤ) + 3 + (d2 : ℤ)
            · set u := (i - (qPos + (x : ℤ) + 3)).toNat
              rw [show i = qPos + (x : ℤ) + 3 + (u : ℤ) by omega,
                tapePatch_apply_of_mem _ _ _ (by simp; omega),
                tapePatch_apply_of_mem _ _ _ (by simp; omega)]
            · rw [tapePatch_apply_of_ge _ _ _ (by simp; omega),
                tapePatch_apply_of_ge _ _ _ (by simp; omega),
                tapePatch_apply_of_ge _ _ _ (by simp; omega),
                tapePatch_apply_of_ge _ _ _ (by simp; omega)]
        cases hit
        · exact hb
        · simp only [↓reduceIte]
          by_cases hi' : i = qPos + (x : ℤ) + 3 + (y : ℤ)
          · subst i; simp
          · rw [Function.update_of_ne hi', Function.update_of_ne hi', hb]
    rw [hTeq]
    have hne : cmpTape A qPos x y 0 d2 hit (qPos + 1 + (d1 : ℤ)) ≠ .sym .uMark := by
      by_cases hlt : d1 < x
      · rw [cmpTape_x (Nat.zero_le x) hit hQ hlt]; simp
      · rw [show qPos + 1 + (d1 : ℤ) = qPos + (x : ℤ) + 1 by omega,
          cmpTape_qE (Nat.zero_le x) hit hQ]; simp
    exact (SymProg.runs_loop_stop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)
      _ _ (symEq_of_ne hne)).mono_band (by omega) (by omega)
  | succ a ih =>
    intro ha
    set j := d1 - (a + 1)
    set Ts := fun i => if qPos + 1 ≤ i ∧ i < qPos + 1 + (j : ℤ) then
      .tok .uOne false else cmpTape A qPos x y d1 d2 hit i
    have hcellM : Ts (qPos + 1 + (j : ℤ)) = .sym .uMark := by
      dsimp only [Ts]
      simp only [lt_self_iff_false, and_false, ↓reduceIte,
        cmpTape_x hd1 hit hQ (show j < x by simp [j]; omega), show j < d1 by simp [j]; omega]
    have hUpd : Function.update Ts (qPos + 1 + (j : ℤ)) (.tok .uOne false) =
        (fun i => if qPos + 1 ≤ i ∧ i < qPos + 1 + ((d1 - a : ℕ) : ℤ) then
          .tok .uOne false else cmpTape A qPos x y d1 d2 hit i) := by
      funext i; dsimp only [Ts]
      by_cases h1 : i = qPos + 1 + (j : ℤ)
      · subst i; rw [Function.update_self]; split_ifs <;> first | rfl | omega
      · rw [Function.update_of_ne h1]; split_ifs <;> first | rfl | omega
    have hw := SymProg.runs_write (.tok .uOne false) .left Ts (qPos + 1 + (j : ℤ))
    simp only [KTMShift.delta_left, hUpd,
      show qPos + 1 + (j : ℤ) + 1 = qPos + 1 + ((d1 - a : ℕ) : ℤ) by simp [j]; omega] at hw
    have hcomb := SymProg.runs_loop_step (symEq (.sym .uMark))
      (SymProg.write (.tok .uOne false) .left)
      (by rw [hcellM]; simp) (hw.mono_band (by omega) (by omega)) (ih (by omega))
    rw [show 1 + (2 * a + 1) + 1 = 2 * (a + 1) + 1 by omega] at hcomb
    exact hcomb.mono_band (by omega) (by omega)

private theorem runs_cmpUnmarkR {A : ℤ → MCAlpha} {qPos : ℤ} {x y d2 : ℕ}
    (hd2 : d2 ≤ y) (hit : Bool)
    (hY : ∀ k : ℕ, k < y → A (qPos + (x : ℤ) + 3 + (k : ℤ)) = .tok .uOne false)
    (hV : A (qPos + (x : ℤ) + 3 + (y : ℤ)) = .tok .valTok false) :
    let pB := qPos + (x : ℤ) + 2
    let hi := qPos + (x : ℤ) + 3 + (y : ℤ)
    ∀ (a : ℕ), a ≤ d2 →
      let Tstart := fun i => if pB + 1 ≤ i ∧ i < pB + 1 + ((d2 - a : ℕ) : ℤ) then
        .tok .uOne false else cmpTape A qPos x y 0 d2 hit i
      (SymProg.loop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)).Runs
        Tstart (pB + 1 + ((d2 - a : ℕ) : ℤ)) (cmpTape A qPos x y 0 0 hit)
        (pB + 1 + (d2 : ℤ)) qPos hi (2 * a + 1) := by
  dsimp only
  set pB := qPos + (x : ℤ) + 2
  set hi := qPos + (x : ℤ) + 3 + (y : ℤ)
  intro a
  induction a with
  | zero =>
    intro _
    simp only [Nat.sub_zero, mul_zero, zero_add]
    have hTeq : (fun i => if pB + 1 ≤ i ∧ i < pB + 1 + (d2 : ℤ) then
        .tok .uOne false else cmpTape A qPos x y 0 d2 hit i) = cmpTape A qPos x y 0 0 hit := by
      funext i
      split_ifs with h1
      · set u := (i - (pB + 1)).toNat
        rw [show i = qPos + (x : ℤ) + 3 + (u : ℤ) by simp [u, pB]; omega,
          cmpTape_y (Nat.zero_le x) (Nat.zero_le y) hit hY (by omega)]; simp
      · dsimp only [cmpTape]
        have hb : tapePatch (tapePatch A (qPos + 1) (List.replicate 0 (.sym .uMark)))
            (qPos + (x : ℤ) + 3) (List.replicate d2 (.sym .uMark)) i =
            tapePatch (tapePatch A (qPos + 1) (List.replicate 0 (.sym .uMark)))
            (qPos + (x : ℤ) + 3) (List.replicate 0 (.sym .uMark)) i := by
          by_cases hlt : i < qPos + (x : ℤ) + 3
          · rw [tapePatch_apply_of_lt _ _ _ hlt, tapePatch_apply_of_lt _ _ _ hlt]
          · rw [tapePatch_apply_of_ge (p := qPos + (x : ℤ) + 3)
                  (l := List.replicate d2 (MCAlpha.sym .uMark)) _
                  (by simp only [pB] at h1; simp; omega),
              tapePatch_apply_of_ge (p := qPos + (x : ℤ) + 3)
                  (l := List.replicate 0 (MCAlpha.sym .uMark)) _
                  (by simp only [pB] at h1; simp; omega)]
        cases hit
        · exact hb
        · simp only [↓reduceIte]
          by_cases hi' : i = qPos + (x : ℤ) + 3 + (y : ℤ)
          · subst i; simp
          · rw [Function.update_of_ne hi', Function.update_of_ne hi', hb]
    rw [hTeq]
    have hne : cmpTape A qPos x y 0 0 hit (pB + 1 + (d2 : ℤ)) ≠ .sym .uMark := by
      by_cases hlt : d2 < y
      · rw [show pB + 1 + (d2 : ℤ) = qPos + (x : ℤ) + 3 + (d2 : ℤ) by simp [pB]; omega,
          cmpTape_y (Nat.zero_le x) (Nat.zero_le y) hit hY hlt]; simp
      · rw [show pB + 1 + (d2 : ℤ) = qPos + (x : ℤ) + 3 + (y : ℤ) by simp [pB]; omega,
          cmpTape_V (Nat.zero_le x) (Nat.zero_le y) hit hV]; split_ifs <;> simp
    exact (SymProg.runs_loop_stop (symEq (.sym .uMark)) (SymProg.write (.tok .uOne false) .left)
      _ _ (symEq_of_ne hne)).mono_band (by omega) (by omega)
  | succ a ih =>
    intro ha
    set j := d2 - (a + 1)
    set Ts := fun i => if pB + 1 ≤ i ∧ i < pB + 1 + (j : ℤ) then
      .tok .uOne false else cmpTape A qPos x y 0 d2 hit i
    have hcellM : Ts (pB + 1 + (j : ℤ)) = .sym .uMark := by
      dsimp only [Ts]
      simp only [lt_self_iff_false, and_false, ↓reduceIte]
      rw [show pB + 1 + (j : ℤ) = qPos + (x : ℤ) + 3 + (j : ℤ) by simp [pB]; omega,
        cmpTape_y (Nat.zero_le x) hd2 hit hY (by omega)]
      simp [show j < d2 by omega]
    have hUpd : Function.update Ts (pB + 1 + (j : ℤ)) (.tok .uOne false) =
        (fun i => if pB + 1 ≤ i ∧ i < pB + 1 + ((d2 - a : ℕ) : ℤ) then
          .tok .uOne false else cmpTape A qPos x y 0 d2 hit i) := by
      funext i; dsimp only [Ts]
      by_cases h1 : i = pB + 1 + (j : ℤ)
      · subst i; rw [Function.update_self]; split_ifs <;> first | rfl | omega
      · rw [Function.update_of_ne h1]; split_ifs <;> first | rfl | omega
    have hw := SymProg.runs_write (.tok .uOne false) .left Ts (pB + 1 + (j : ℤ))
    simp only [KTMShift.delta_left, hUpd,
      show pB + 1 + (j : ℤ) + 1 = pB + 1 + ((d2 - a : ℕ) : ℤ) by simp [j]; omega] at hw
    have hcomb := SymProg.runs_loop_step (symEq (.sym .uMark))
      (SymProg.write (.tok .uOne false) .left)
      (by rw [hcellM]; simp) (hw.mono_band (by omega) (by omega)) (ih (by omega))
    rw [show 1 + (2 * a + 1) + 1 = 2 * (a + 1) + 1 by omega] at hcomb
    exact hcomb.mono_band (by omega) (by omega)

/-- Verification of `cmpPacketWithBind`: locally compares `uOne^x` in `packetList x` against
`uOne^y` in an immediately adjacent `[.bindTok, uOne^y, .valTok]` block, turning `.valTok` into
`.valHit` iff `x = y`, in `O((y + 1) · (x + 1))` steps. -/
theorem runs_cmpPacketWithBind {A : ℤ → MCAlpha} {qPos : ℤ} {x y : ℕ}
    (hQ : ∀ k : ℕ, (hk : k < x + 2) →
      A (qPos + (k : ℤ)) = (packetList x)[k]'(by rw [packetList_length]; exact hk))
    (hB : A (qPos + (x : ℤ) + 2) = .tok .bindTok false)
    (hY : ∀ k : ℕ, k < y → A (qPos + (x : ℤ) + 3 + (k : ℤ)) = .tok .uOne false)
    (hV : A (qPos + (x : ℤ) + 3 + (y : ℤ)) = .tok .valTok false) :
    let hi := qPos + (x : ℤ) + 3 + (y : ℤ)
    let AFin := if x = y then Function.update A hi (.sym .valHit) else A
    ∃ t ≤ (y + 1) * (4 * x + 24) + 10 * x + 28,
      cmpPacketWithBind.Runs A qPos AFin qPos qPos hi t := by
  dsimp only
  set pB := qPos + (x : ℤ) + 2
  set hi := qPos + (x : ℤ) + 3 + (y : ℤ)
  set AFin := if x = y then Function.update A hi (.sym .valHit) else A
  have htp0 (B : ℤ → MCAlpha) (p : ℤ) : tapePatch B p [] = B := by
    funext i
    by_cases h : i < p
    · exact tapePatch_apply_of_lt B p [] h
    · exact tapePatch_apply_of_ge B p [] (by simp; omega)
  have hmkT0 : cmpTape A qPos x y 0 0 false = A := by
    simp [cmpTape, htp0]
  have hmkTFin : cmpTape A qPos x y 0 0 (decide (x = y)) = AFin := by
    dsimp only [cmpTape, AFin]; simp only [List.replicate_zero, htp0]
    by_cases hxy : x = y <;> simp [hxy, hi]
  have hm0 : (SymProg.move .left).Runs A qPos A (qPos + 1) qPos hi 1 := by
    have hm := SymProg.runs_move .left A qPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  set mxy := min x y
  obtain ⟨d1, d2, hEnd, tL, hd1, hd2, htL, hL, hres⟩ := runs_cmpLoop hQ hB hY hV mxy (le_refl mxy)
  simp only [mxy, Nat.sub_self, Nat.cast_zero, add_zero] at hL
  rw [hmkT0] at hL
  have hCheck : ∃ (hMid : ℤ) (tC : ℕ),
      qPos ≤ hMid ∧ hMid ≤ hi ∧ tC ≤ x + 7 ∧
      (SymProg.ite (symEq (.sym .qEnd))
        ((SymProg.scanR (symEq (.tok .bindTok false))).seq <|
         (SymProg.move .left).seq <|
         (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
         SymProg.ite (symEq (.tok .valTok false))
           (SymProg.write (.sym .valHit) .stay)
           SymProg.nop)
        SymProg.nop).Runs
        (cmpTape A qPos x y d1 d2 false) hEnd
        (cmpTape A qPos x y d1 d2 (decide (x = y))) hMid qPos hi tC := by
    rcases hres with ⟨hle, hd1Eq, hd2Eq, hhEnd⟩ | ⟨hylt, hd1Eq, hd2Eq, hhEnd⟩
    · subst d1 d2 hEnd
      have h1 : (SymProg.scanR (symEq (.tok .bindTok false))).Runs (cmpTape A qPos x y x x false)
          (qPos + (x : ℤ) + 1) (cmpTape A qPos x y x x false) pB qPos hi 2 := by
        have hr := SymProg.runs_scanR (symEq (.tok .bindTok false)) (cmpTape A qPos x y x x false)
          (qPos + (x : ℤ) + 1) 1
          (fun q hq => by
            have hq0 : q = 0 := by omega
            subst hq0; simp only [Nat.cast_zero, add_zero, cmpTape_qE (le_refl x) false hQ]
            simp)
          (by rw [show qPos + (x : ℤ) + 1 + ((1 : ℕ) : ℤ) = pB by simp [pB]; omega,
                cmpTape_B (le_refl x) false hB]; simp)
        rw [show qPos + (x : ℤ) + 1 + ((1 : ℕ) : ℤ) = pB by simp [pB]; omega] at hr
        exact hr.mono_band (by omega) (by omega)
      have h2 : (SymProg.move .left).Runs (cmpTape A qPos x y x x false) pB
          (cmpTape A qPos x y x x false) (pB + 1) qPos hi 1 := by
        have hm := SymProg.runs_move .left (cmpTape A qPos x y x x false) pB
        simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
      have h3 : (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).Runs
          (cmpTape A qPos x y x x false) (pB + 1) (cmpTape A qPos x y x x false)
          (pB + 1 + (x : ℤ)) qPos hi (x + 1) := by
        have hr := SymProg.runs_scanR (fun g => !symEq (.sym .uMark) g)
          (cmpTape A qPos x y x x false) (pB + 1) x
          (fun q hq => by
            rw [show pB + 1 + (q : ℤ) = qPos + (x : ℤ) + 3 + (q : ℤ) by simp [pB]; omega,
              cmpTape_y (le_refl x) hle false hY (by omega)]; simp [hq])
          (by by_cases hlt : x < y
              · rw [show pB + 1 + (x : ℤ) = qPos + (x : ℤ) + 3 + (x : ℤ) by simp [pB]; omega,
                  cmpTape_y (le_refl x) hle false hY hlt]; simp
              · rw [show pB + 1 + (x : ℤ) = hi by simp [pB, hi]; omega,
                  cmpTape_V (le_refl x) hle false hV]; simp)
        exact hr.mono_band (by omega) (by omega)
      by_cases hxy : x = y
      · have hpEq : pB + 1 + (x : ℤ) = hi := by simp [pB, hi, hxy]; omega
        have hw := SymProg.runs_write (.sym .valHit) .stay (cmpTape A qPos x y x x false) hi
        have hUpd : Function.update (cmpTape A qPos x y x x false) hi (.sym .valHit) =
            cmpTape A qPos x y x x (decide (x = y)) := by simp [cmpTape, hxy, hi]
        simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hUpd] at hw
        have hw' : (SymProg.write (.sym .valHit) .stay).Runs (cmpTape A qPos x y x x false)
            (pB + 1 + (x : ℤ)) (cmpTape A qPos x y x x (decide (x = y)))
            (pB + 1 + (x : ℤ)) qPos hi 1 := by
          rw [hpEq]; exact hw.mono_band (lo' := qPos) (hi' := hi) (by simp [hi]; omega) (le_refl _)
        have hI2 := SymProg.runs_ite_true (symEq (.tok .valTok false))
          (SymProg.write (.sym .valHit) .stay) SymProg.nop
          (A := cmpTape A qPos x y x x false) (h := pB + 1 + (x : ℤ))
          (by rw [hpEq, cmpTape_V (le_refl x) hle false hV]; simp) hw'
        have hI1 := SymProg.runs_ite_true (symEq (.sym .qEnd)) _ SymProg.nop
          (by rw [cmpTape_qE (le_refl x) false hQ]; simp)
          (h1.seq (h2.seq (h3.seq (hI2.mono_band (lo' := qPos) (hi' := hi)
            (by simp [pB]; omega) (by simp [pB, hi]; omega)))))
        exact ⟨pB + 1 + (x : ℤ), _, by simp [pB]; omega, by simp [pB, hi]; omega, by omega,
          hI1.mono_band (lo' := qPos) (hi' := hi) (by omega) (by simp [hi]; omega)⟩
      · have hxlt : x < y := by omega
        have hdec : decide (x = y) = false := by simp [hxy]
        rw [hdec]
        have hI2 := SymProg.runs_ite_false (symEq (.tok .valTok false))
          (SymProg.write (.sym .valHit) .stay) SymProg.nop
          (A := cmpTape A qPos x y x x false) (h := pB + 1 + (x : ℤ))
          (by rw [show pB + 1 + (x : ℤ) = qPos + (x : ℤ) + 3 + (x : ℤ) by simp [pB]; omega,
                cmpTape_y (le_refl x) hle false hY hxlt]; simp)
          (SymProg.runs_nop _ _)
        have hI1 := SymProg.runs_ite_true (symEq (.sym .qEnd)) _ SymProg.nop
          (by rw [cmpTape_qE (le_refl x) false hQ]; simp)
          (h1.seq (h2.seq (h3.seq (hI2.mono_band (by omega) (by omega)))))
        exact ⟨pB + 1 + (x : ℤ), _, by simp [pB]; omega, by simp [pB, hi]; omega, by omega,
          hI1.mono_band (by omega) (by omega)⟩
    · subst d1 d2 hEnd
      have hne : x ≠ y := by omega
      have hdec : decide (x = y) = false := by simp [hne]
      rw [hdec]
      have hI1 := SymProg.runs_ite_false (symEq (.sym .qEnd))
        ((SymProg.scanR (symEq (.tok .bindTok false))).seq <|
         (SymProg.move .left).seq <|
         (SymProg.scanR (fun g => !symEq (.sym .uMark) g)).seq <|
         SymProg.ite (symEq (.tok .valTok false))
           (SymProg.write (.sym .valHit) .stay)
           SymProg.nop)
        SymProg.nop (A := cmpTape A qPos x y (y + 1) y false) (h := hi)
        (by rw [cmpTape_V (by omega) (le_refl y) false hV]; simp)
        (SymProg.runs_nop (cmpTape A qPos x y (y + 1) y false) hi)
      exact ⟨hi, 1, by simp [hi]; omega, le_refl hi, by omega, hI1.mono_band (by omega) (by omega)⟩
  obtain ⟨hMid, tC, hMidLo, hMidHi, htC, hC⟩ := hCheck
  set hit := decide (x = y)
  have hScanQ (h : ℤ) (h1 : qPos ≤ h) (h2 : h ≤ hi) (a1 a2 : ℕ) (ha1 : a1 ≤ x) (ha2 : a2 ≤ y) :
      let d := (h - qPos).toNat
      (SymProg.scanL (symEq (.sym .qStart))).Runs (cmpTape A qPos x y a1 a2 hit) h
        (cmpTape A qPos x y a1 a2 hit) qPos qPos hi (d + 1) := by
    dsimp only
    set d := (h - qPos).toNat
    have hd : h - (d : ℤ) = qPos := by simp [d]; omega
    have hr := SymProg.runs_scanL (symEq (.sym .qStart)) (cmpTape A qPos x y a1 a2 hit) h d
      (fun q hq => by
        set i := h - (q : ℤ)
        by_cases hi1 : i = hi
        · rw [hi1, cmpTape_V ha1 ha2 hit hV]; split_ifs <;> simp
        · by_cases hi2 : pB < i
          · set u := (i - (pB + 1)).toNat
            rw [show i = qPos + (x : ℤ) + 3 + (u : ℤ) by simp [u, pB]; omega,
              cmpTape_y ha1 ha2 hit hY (by simp [u, i, pB, hi] at hi1 hi2 ⊢; omega)]
            split_ifs <;> simp
          · by_cases hi3 : i = pB
            · rw [hi3, cmpTape_B ha1 hit hB]; simp
            · by_cases hi4 : i = qPos + (x : ℤ) + 1
              · rw [hi4, cmpTape_qE ha1 hit hQ]; simp
              · set u := (i - (qPos + 1)).toNat
                rw [show i = qPos + 1 + (u : ℤ) by simp [u, i, d] at hq ⊢; omega,
                  cmpTape_x ha1 hit hQ (by simp [u, i, pB] at hi2 hi3 hi4 ⊢; omega)]
                split_ifs <;> simp)
      (by rw [hd, cmpTape_lt (le_refl qPos), show qPos = qPos + ((0 : ℕ) : ℤ) by omega,
            hQ 0 (by omega)]; simp [packetList])
    rw [hd] at hr; exact hr.mono_band (by omega) (by omega)
  have hR1 := hScanQ hMid hMidLo hMidHi d1 d2 hd1 hd2
  have hR2 : (SymProg.move .left).Runs (cmpTape A qPos x y d1 d2 hit) qPos
      (cmpTape A qPos x y d1 d2 hit) (qPos + 1) qPos hi 1 := by
    have hm := SymProg.runs_move .left (cmpTape A qPos x y d1 d2 hit) qPos
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  have hR3 := runs_cmpUnmarkL (y := y) (d2 := d2) hd1 hit hQ d1 (le_refl d1)
  have hTstartL : (fun i => if qPos + 1 ≤ i ∧ i < qPos + 1 then
      .tok .uOne false else cmpTape A qPos x y d1 d2 hit i) = cmpTape A qPos x y d1 d2 hit := by
    funext i; simp
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hR3
  rw [hTstartL] at hR3
  set dB2 := (pB - (qPos + 1 + (d1 : ℤ))).toNat
  have hdB2 : qPos + 1 + (d1 : ℤ) + (dB2 : ℤ) = pB := by simp [dB2, pB]; omega
  have hR4 : (SymProg.scanR (symEq (.tok .bindTok false))).Runs (cmpTape A qPos x y 0 d2 hit)
      (qPos + 1 + (d1 : ℤ)) (cmpTape A qPos x y 0 d2 hit) pB qPos hi (dB2 + 1) := by
    have hr := SymProg.runs_scanR (symEq (.tok .bindTok false)) (cmpTape A qPos x y 0 d2 hit)
      (qPos + 1 + (d1 : ℤ)) dB2
      (fun q hq => by
        set u := d1 + q
        by_cases hu : u < x
        · rw [show qPos + 1 + (d1 : ℤ) + (q : ℤ) = qPos + 1 + (u : ℤ) by simp [u]; omega,
            cmpTape_x (Nat.zero_le x) hit hQ hu]; simp
        · rw [show qPos + 1 + (d1 : ℤ) + (q : ℤ) = qPos + (x : ℤ) + 1 by
              simp [u, dB2, pB] at hq hu ⊢; omega,
            cmpTape_qE (Nat.zero_le x) hit hQ]; simp)
      (by rw [hdB2, cmpTape_B (Nat.zero_le x) hit hB]; simp)
    rw [hdB2] at hr; exact hr.mono_band (by omega) (by omega)
  have hR5 : (SymProg.move .left).Runs (cmpTape A qPos x y 0 d2 hit) pB
      (cmpTape A qPos x y 0 d2 hit) (pB + 1) qPos hi 1 := by
    have hm := SymProg.runs_move .left (cmpTape A qPos x y 0 d2 hit) pB
    simp only [KTMShift.delta_left] at hm; exact hm.mono_band (by omega) (by omega)
  have hR6 := runs_cmpUnmarkR (x := x) hd2 hit hY hV d2 (le_refl d2)
  have hTstartR : (fun i => if pB + 1 ≤ i ∧ i < pB + 1 then
      .tok .uOne false else cmpTape A qPos x y 0 d2 hit i) = cmpTape A qPos x y 0 d2 hit := by
    funext i; simp
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hR6
  rw [hTstartR] at hR6
  have hR7 := hScanQ (pB + 1 + (d2 : ℤ)) (by simp [pB]; omega) (by simp [pB, hi]; omega)
    0 0 (Nat.zero_le x) (Nat.zero_le y)
  rw [hmkTFin] at hR6 hR7
  have htot :=
    hm0.seq (hL.seq (hC.seq (hR1.seq (hR2.seq (hR3.seq (hR4.seq (hR5.seq (hR6.seq hR7))))))))
  refine ⟨_, ?_, htot⟩
  have hmxy_le : mxy ≤ y := min_le_right x y
  have hd2_le : d2 ≤ x := by rcases hres with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> omega
  have hMid_le : (hMid - qPos).toNat ≤ x + y + 3 := by simp [hi] at hMidHi; omega
  have hdB2_le : dB2 ≤ x + 1 := by simp [dB2, pB]; omega
  have hR7_le : (pB + 1 + (d2 : ℤ) - qPos).toNat ≤ 2 * x + 3 := by simp [pB]; omega
  have hm1 : (mxy + 1) * (4 * x + 20) ≤ (y + 1) * (4 * x + 20) :=
    Nat.mul_le_mul_right (4 * x + 20) (by omega)
  have hm2 : (y + 1) * (4 * x + 24) = (y + 1) * (4 * x + 20) + 4 * y + 4 := by ring
  omega

end Papers.arxiv_2502_12939
