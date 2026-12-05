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

public import Papers.arxiv_2502_12939.GapNormalForm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse Gap Normal Form (`prop:gap`) and Comparisons (`remark:comparisons`)

This module completes Proposition `prop:gap` (`main.tex:400-403`, Fig. 2 `main.tex:1410-1482`) and
Remark `remark:comparisons` (`main.tex:428-430`) uniformly for all nontrivial semirings `K` and
both unordered and ordered branching modes `bo : BranchOrder K`:

* `initInvFlow` & `runsTo_initInvFlow`: quadratic-time, linear-space `BSSFlow` converting
  `gapNormalForm xs` back into `inputMap xs` for every `xs : List K` (including `xs = []`).
* `prop_gap_reverse`: full `BSSMachine` statement of the reverse direction of
  Proposition `prop:gap`.
* `gapBranchEq`, `gapBranchEqConst`, `runsTo_gapBranchEq`, `runsTo_gapBranchEqConst`: constant-time
  simulation of arbitrary `x_i = x_j` and `x_i = c` branching on gap-normal-form tapes
  (Remark `remark:comparisons`).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

open BSSFlow

/-! ### Reverse `Init⁻¹` Subroutine (`gapNormalForm xs → inputMap xs`) -/

section ReverseInit

variable {K : Type u} [Semiring K] (bo : BranchOrder K)

/-- Tape configuration at outer iteration `r` (`0 ≤ r ≤ xs.length`, `k = xs.length - r` pairs
remaining) of `Init⁻¹`:
`[-2k .. -1]` holds `(xs[0], 1), ..., (xs[k-1], 1)`, `[0]` holds `0`, `[1 .. r]` holds `1^r`,
`[r + 1]` holds `0`, and `[r + 2 .. n + 1]` holds `xs[k], ..., xs[n - 1]`. -/
noncomputable def invOuterTape (xs : List K) (r : ℕ) : Tape K :=
  tapeOfBounded (min (-2 * ((xs.length : ℤ) - (r : ℤ))) 1)
    (max (2 * (r : ℤ) + 1) (max (r : ℤ) (-1)))
    (fun i =>
      if h1 : -2 * ((xs.length : ℤ) - (r : ℤ)) ≤ i ∧ i ≤ -1 then
        let off := i - (-2 * ((xs.length : ℤ) - (r : ℤ)))
        if off % 2 = 0 then
          if hlt : (off / 2).toNat < xs.length then xs[(off / 2).toNat]'hlt else 0
        else 1
      else if 1 ≤ i ∧ i ≤ (r : ℤ) then 1
      else if h3 : (r : ℤ) + 2 ≤ i ∧ i ≤ 2 * (r : ℤ) + 1 then
        let idx := (xs.length - r) + (i - ((r : ℤ) + 2)).toNat
        if hlt : idx < xs.length then xs[idx]'hlt else 0
      else 0)
    (fun i hi => by
      have hn1 : ¬ (-2 * ((xs.length : ℤ) - (r : ℤ)) ≤ i ∧ i ≤ -1) := by omega
      have hn2 : ¬ (1 ≤ i ∧ i ≤ (r : ℤ)) := by omega
      have hn3 : ¬ ((r : ℤ) + 2 ≤ i ∧ i ≤ 2 * (r : ℤ) + 1) := by omega
      simp only [hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte])

/-- Helper tape during the right-carry walk of `Init⁻¹` (`0 ≤ j ≤ r`, relative to head `j - 1`). -/
noncomputable def invCarryTape (xs : List K) (r j : ℕ) : Tape K :=
  let xk : K := if hlt : (xs.length - r) - 1 < xs.length then xs[(xs.length - r) - 1]'hlt else 0
  tapeOfBounded
    (min (min (-2 * ((xs.length : ℤ) - (r : ℤ))) (-2)) ((j : ℤ) - 1) - (j : ℤ) + 1)
    (max (max (2 * (r : ℤ) + 1) (max (r : ℤ) (-1))) (j : ℤ) - (j : ℤ) + 1)
    (fun i =>
      if i + (j : ℤ) - 1 = -2 then 0
      else if -1 ≤ i + (j : ℤ) - 1 ∧ i + (j : ℤ) - 1 ≤ (j : ℤ) - 2 then 1
      else if i + (j : ℤ) - 1 = (j : ℤ) - 1 then xk
      else if i + (j : ℤ) - 1 = (j : ℤ) then 0
      else invOuterTape xs r (i + (j : ℤ) - 1))
    (fun i hi => by
      have h1 : ¬ (i + (j : ℤ) - 1 = -2) := by omega
      have h2 : ¬ (-1 ≤ i + (j : ℤ) - 1 ∧ i + (j : ℤ) - 1 ≤ (j : ℤ) - 2) := by omega
      have h3 : ¬ (i + (j : ℤ) - 1 = (j : ℤ) - 1) := by omega
      have h4 : ¬ (i + (j : ℤ) - 1 = (j : ℤ)) := by omega
      have h5 : invOuterTape xs r (i + (j : ℤ) - 1) = 0 := by
        have hn1 : ¬ (-2 * ((xs.length : ℤ) - (r : ℤ)) ≤ i + (j : ℤ) - 1 ∧
            i + (j : ℤ) - 1 ≤ -1) := by omega
        have hn2 : ¬ (1 ≤ i + (j : ℤ) - 1 ∧ i + (j : ℤ) - 1 ≤ (r : ℤ)) := by omega
        have hn3 : ¬ ((r : ℤ) + 2 ≤ i + (j : ℤ) - 1 ∧
            i + (j : ℤ) - 1 ≤ 2 * (r : ℤ) + 1) := by omega
        simp only [invOuterTape, tapeOfBounded_apply, hn1, hn2, hn3, ↓reduceDIte, ↓reduceIte]
      simp only [h1, h2, h3, h4, h5, ↓reduceIte])

/-- State type of `invFindEnd`. -/
abbrev InvFindEndState : Type :=
  ((Unit ⊕ Unit) ⊕ Unit) ⊕ IteEqZeroAt1State ((Unit ⊕ Unit) ⊕ Unit)
    (((Unit ⊕ Unit) ⊕ Unit) ⊕
      (Fin 2 ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕
        ((WhileZeroCtrl ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕ (Fin 2 ⊕ ((Unit ⊕ Unit) ⊕ Unit)))) ⊕
          (((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit)))))

/-- Clean Phase 1 of `Init⁻¹`: starting at `gapNormalForm xs` (`pos = 0`), shifts head right by
`2n + 1` to reach `invOuterTape xs 0` (leaving `0` unchanged when `xs = []`). -/
def invFindEnd : BSSFlow K bo InvFindEndState :=
  let save10 := (copy (K := K) (bo := bo) 0 1).seq (compute (.const 1 (0 : K)))
  let rest10One := (copy (K := K) (bo := bo) 1 0).seq (compute (.const 0 (1 : K)))
  let rest10Zero := (copy (K := K) (bo := bo) 1 0).seq (compute (.const 0 (0 : K)))
  let walkLoop :=
    (shiftLeftN 2).seq
      (save10.seq
        ((whileNeZeroAt2 (rest10One.seq ((shiftLeftN 2).seq save10))).seq
          (rest10One.seq (shift .left))))
  save10.seq (iteEqZeroAt2 rest10Zero (rest10Zero.seq walkLoop))

/-- State type of `invCarryStep`. -/
abbrev InvCarryStepState : Type := (Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Unit))

/-- One inner right-carry step of `Init⁻¹`: copy `0 → 1`, set `0 ← 1`, set `2 ← 0`, shift left. -/
def invCarryStep : BSSFlow K bo InvCarryStepState :=
  (copy (K := K) (bo := bo) 1 0).seq
    ((compute (.const 0 (1 : K))).seq
      ((compute (.const 2 (0 : K))).seq (shift .left)))

/-- State type of `invWalkLeft`. -/
abbrev InvWalkLeftState : Type := Unit ⊕ ((WhileZeroCtrl ⊕ (Unit ⊕ (Unit ⊕ Unit))) ⊕ (Unit ⊕ Unit))

/-- Walk left across `1^{r + 1}` while `cell 2 = 1` until `cell 1 = 0`, then step right once. -/
def invWalkLeft : BSSFlow K bo InvWalkLeftState :=
  (compute (bo := bo) (.const 2 (0 : K))).seq
    ((whileNeZeroAt1 ((compute (.const 2 (1 : K))).seq
        ((shift .right).seq (compute (.const 2 (0 : K)))))).seq
      ((compute (.const 2 (1 : K))).seq (shift .left)))

/-- State type of `invOuterBody`. -/
abbrev InvOuterBodyState : Type :=
  Unit ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ ((WhileZeroCtrl ⊕ InvCarryStepState) ⊕
    ((Unit ⊕ Unit) ⊕ (Unit ⊕ (Fin 2 ⊕ (InvWalkLeftState ⊕ Fin 2)))))))

/-- One outer iteration of `Init⁻¹` (called from `pos_rel = -2` where `cell 1 = old[-1] = 1`,
`cell 2 = old[0] = 0`), returning to the next `pos_rel = -2` (i.e., old `-4`). -/
def invOuterBody : BSSFlow K bo InvOuterBodyState :=
  (shift .left).seq
    ((copy (K := K) (bo := bo) 0 (-1)).seq
      ((compute (.const (-1) (0 : K))).seq
        ((whileNeZeroAt2 (invCarryStep bo)).seq
          ((copy (K := K) (bo := bo) 2 0).seq
            ((compute (.const 0 (1 : K))).seq
              ((shiftRightN 2).seq
                ((invWalkLeft bo).seq (shiftRightN 2))))))))

/-- State type of `invFinishClean`. -/
abbrev InvFinishCleanState : Type :=
  Unit ⊕ IteEqZeroAt1State Unit (Unit ⊕ (InitWalkRightState ⊕ Fin 2))

/-- Clean Phase 3 of `Init⁻¹`: from `shiftRightN 2 (invOuterTape xs n)`, shifts head to
`inputMap xs`. -/
def invFinishClean : BSSFlow K bo InvFinishCleanState :=
  (shift .left).seq
    (iteEqZeroAt2 (shift .left) ((shift .left).seq ((initWalkRight bo).seq (shiftLeftN 2))))

/-- State type of `initInvFlow`. -/
abbrev InitInvFlowState : Type :=
  InvFindEndState ⊕ (Fin 2 ⊕ ((WhileZeroCtrl ⊕ InvOuterBodyState) ⊕ InvFinishCleanState))

/-- Complete `Init⁻¹` subroutine converting `gapNormalForm xs` into `inputMap xs`. -/
def initInvFlow : BSSFlow K bo InitInvFlowState :=
  (invFindEnd bo).seq
    ((shiftRightN 2).seq
      ((whileNeZeroAt1 (invOuterBody bo)).seq (invFinishClean bo)))

private theorem invCarryTape_step (xs : List K) {r j : ℕ}
    (hr : r < xs.length) (_hjr : j < r) :
    let t0 := invCarryTape xs r j
    shiftLeft (tapeSet (tapeSet (tapeSet t0 1 (t0 0)) 0 1) 2 0) =
      invCarryTape xs r (j + 1) := by
  intro t0
  have hxk : t0 0 = xs[xs.length - r - 1]'(by omega) := by
    simp only [t0, invCarryTape, tapeOfBounded_apply]
    have hlt : xs.length - r - 1 < xs.length := by omega
    have h0 : (0 : ℤ) + (j : ℤ) - 1 = (j : ℤ) - 1 := by omega
    have hn1 : ¬ ((j : ℤ) - 1 = -2) := by omega
    have hn2 : ¬ (-1 ≤ (j : ℤ) - 1 ∧ (j : ℤ) - 1 ≤ (j : ℤ) - 2) := by omega
    simp only [h0, hn1, hn2, hlt, ↓reduceIte, ↓reduceDIte]
  ext i
  rw [shiftLeft_apply, tapeSet_apply, tapeSet_apply, tapeSet_apply, hxk]
  simp only [invCarryTape, tapeOfBounded_apply]
  split_ifs <;> first
    | omega
    | rfl
    | (simp only [t0, invCarryTape, tapeOfBounded_apply]; split_ifs <;> first
        | omega | rfl | (congr 1; omega))

private theorem runsTo_invCarryLoop [Nontrivial K] (xs : List K) {r : ℕ}
    (hr : r < xs.length) (pos0 lo hi : ℤ)
    (hlo : lo ≤ pos0 - 2) (hhi : pos0 + (r : ℤ) + 3 ≤ hi) :
    ∀ j : ℕ, j ≤ r →
      ∃ t ≤ 13 * (r - j) + 6,
        (whileNeZeroAt2 (invCarryStep bo)).RunsTo
          (invCarryTape xs r j) (invCarryTape xs r r)
          (pos0 + (j : ℤ) - 1) (pos0 + (r : ℤ) - 1) lo hi t := by
  intro j hjle
  induction hd : r - j generalizing j with
  | zero =>
    have hjeq : j = r := by omega
    subst j
    refine ⟨6, by omega, ?_⟩
    have hx1 : invCarryTape xs r r 1 = 0 := by
      simp only [invCarryTape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
    have hx2 : invCarryTape xs r r 2 = 0 := by
      simp only [invCarryTape, tapeOfBounded_apply, invOuterTape]
      split_ifs <;> first | omega | rfl
    exact runsTo_whileNeZeroAt2_exit (invCarryStep bo) hx1 hx2 (by omega)
  | succ d ih =>
    have hjr : j < r := by omega
    have hx1 : invCarryTape xs r j 1 = 0 := by
      simp only [invCarryTape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
    have hx2 : invCarryTape xs r j 2 = 1 := by
      simp only [invCarryTape, tapeOfBounded_apply, invOuterTape]
      split_ifs <;> first | omega | rfl
    have hstep : (invCarryStep bo).RunsTo (invCarryTape xs r j) (invCarryTape xs r (j + 1))
        (pos0 + (j : ℤ) - 1) (pos0 + ((j + 1 : ℕ) : ℤ) - 1) lo hi 5 := by
      have c1 := runsTo_copy (K := K) (bo := bo) (by decide : (1 : ℤ) ≠ 0)
        (invCarryTape xs r j) (pos0 + (j : ℤ) - 1) lo hi (by omega) (by omega)
      have c2 : (compute (bo := bo) (.const 0 (1 : K))).RunsTo
          (tapeSet (invCarryTape xs r j) 1 (invCarryTape xs r j 0))
          (tapeSet (tapeSet (invCarryTape xs r j) 1 (invCarryTape xs r j 0)) 0 1)
          (pos0 + (j : ℤ) - 1) (pos0 + (j : ℤ) - 1) lo hi 1 := by
        simpa only [BSSCompOp.apply_const] using
          runsTo_compute (K := K) (bo := bo) (.const 0 (1 : K))
            (tapeSet (invCarryTape xs r j) 1 (invCarryTape xs r j 0)) (pos0 + (j : ℤ) - 1) lo hi
            (fun c hc => by simp only [BSSCompOp.coords_const,
              Finset.mem_singleton] at hc; subst hc; omega)
      have c3 : (compute (bo := bo) (.const 2 (0 : K))).RunsTo
          (tapeSet (tapeSet (invCarryTape xs r j) 1 (invCarryTape xs r j 0)) 0 1)
          (tapeSet (tapeSet (tapeSet (invCarryTape xs r j) 1 (invCarryTape xs r j 0)) 0 1) 2 0)
          (pos0 + (j : ℤ) - 1) (pos0 + (j : ℤ) - 1) lo hi 1 := by
        simpa only [BSSCompOp.apply_const] using
          runsTo_compute (K := K) (bo := bo) (.const 2 (0 : K))
            (tapeSet (tapeSet (invCarryTape xs r j) 1 (invCarryTape xs r j 0)) 0 1)
            (pos0 + (j : ℤ) - 1) lo hi
            (fun c hc => by simp only [BSSCompOp.coords_const,
              Finset.mem_singleton] at hc; subst hc; omega)
      have c4 := runsTo_shift (K := K) (bo := bo) .left
        (tapeSet (tapeSet (tapeSet (invCarryTape xs r j) 1 (invCarryTape xs r j 0)) 0 1) 2 0)
        (pos0 + (j : ℤ) - 1) lo hi (by omega)
      have hpos : pos0 + (j : ℤ) - 1 + BSSShiftDir.left.delta = pos0 + ((j + 1 : ℕ) : ℤ) - 1 := by
        simp [BSSShiftDir.delta_left]; omega
      rw [BSSShiftDir.apply_left, invCarryTape_step xs hr hjr, hpos] at c4
      exact c1.seq (c2.seq (c3.seq c4))
    obtain ⟨t₂, ht₂, hrec⟩ := ih (j + 1) (by omega) (by omega)
    obtain ⟨t', ht', hrun⟩ :=
      runsTo_whileNeZeroAt2_step (invCarryStep bo) hx1 (hx2 ▸ one_ne_zero) (by omega) hstep hrec
    exact ⟨t', by omega, hrun⟩

private theorem runsTo_invWalkLeft [Nontrivial K] (x : Tape K) (pos lo hi : ℤ) (len : ℕ)
    (hones : ∀ i : ℤ, 2 - (len : ℤ) ≤ i → i ≤ 2 → x i = 1)
    (hzero : x (1 - (len : ℤ)) = 0)
    (hlo : lo ≤ pos - (len : ℤ)) (hhi : pos + 2 ≤ hi) :
    ∃ t ≤ 11 * len + 9,
      (invWalkLeft bo).RunsTo x (shiftBy (-(len : ℤ) + 1) x) pos (pos - (len : ℤ) + 1) lo hi t := by
  have hz0 : (compute (bo := bo) (.const 2 (0 : K))).RunsTo x (tapeSet x 2 0) pos pos lo hi 1 := by
    simpa only [BSSCompOp.apply_const] using
      runsTo_compute (K := K) (bo := bo) (.const 2 (0 : K)) x pos lo hi
        (fun c hc => by simp only [BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega)
  have hloop : ∀ (d : ℕ) (p : ℤ) (y : Tape K),
      (∀ i : ℤ, 2 - (d : ℤ) ≤ i → i ≤ 2 → y i = 1) →
      y (1 - (d : ℤ)) = 0 →
      lo ≤ p - (d : ℤ) → p + 2 ≤ hi →
      ∃ t ≤ 11 * d + 6,
        (whileNeZeroAt1 ((compute (bo := bo) (.const 2 (1 : K))).seq
            ((shift .right).seq (compute (.const 2 (0 : K)))))).RunsTo
          (tapeSet y 2 0) (tapeSet (shiftBy (-(d : ℤ)) y) 2 0) p (p - (d : ℤ)) lo hi t := by
    intro d
    induction d with
    | zero =>
      intro p y _ hy0 hp1 hp2
      refine ⟨6, by omega, ?_⟩
      have h1 : tapeSet y 2 0 1 = 0 := by simpa [tapeSet_apply] using hy0
      have h2 : tapeSet y 2 0 2 = 0 := by simp
      simpa using runsTo_whileNeZeroAt1_exit _ h1 h2 (by omega)
    | succ d ih =>
      intro p y hy1 hy0 hp1 hp2
      have h1 : tapeSet y 2 0 1 = 1 := by
        rw [tapeSet_apply_ne _ (by decide)]
        exact hy1 1 (by omega) (by omega)
      have h2 : tapeSet y 2 0 2 = 0 := by simp
      have hrest2 : tapeSet (tapeSet y 2 0) 2 1 = y := by
        ext i; simp only [tapeSet_apply]; split_ifs with h
        · subst h; exact (hy1 2 (by omega) (by omega)).symm
        · rfl
      have c1 : (compute (bo := bo) (.const 2 (1 : K))).RunsTo (tapeSet y 2 0) y p p lo hi 1 := by
        have hc := runsTo_compute (K := K) (bo := bo) (.const 2 (1 : K)) (tapeSet y 2 0) p lo hi
          (fun c hc => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega)
        rw [BSSCompOp.apply_const, hrest2] at hc
        exact hc
      have c2 := runsTo_shift (K := K) (bo := bo) .right y p lo hi (by omega)
      rw [BSSShiftDir.apply_right, BSSShiftDir.delta_right] at c2
      have c3 : (compute (bo := bo) (.const 2 (0 : K))).RunsTo (shiftRight y)
          (tapeSet (shiftRight y) 2 0) (p - 1) (p - 1) lo hi 1 := by
        simpa only [BSSCompOp.apply_const] using
          runsTo_compute (K := K) (bo := bo) (.const 2 (0 : K)) (shiftRight y) (p - 1) lo hi
            (fun c hc => by simp only [BSSCompOp.coords_const,
              Finset.mem_singleton] at hc; subst hc; omega)
      have hy1' : ∀ i : ℤ, 2 - (d : ℤ) ≤ i → i ≤ 2 → shiftRight y i = 1 := fun i hi1 hi2 => by
        rw [shiftRight_apply]; exact hy1 (i - 1) (by omega) (by omega)
      have hy0' : shiftRight y (1 - (d : ℤ)) = 0 := by
        rw [shiftRight_apply]
        have heq : 1 - (d : ℤ) - 1 = 1 - ((d + 1 : ℕ) : ℤ) := by omega
        rw [heq]; exact hy0
      obtain ⟨t₂, ht₂, hrec⟩ := ih (p - 1) (shiftRight y) hy1' hy0' (by omega) (by omega)
      have hsh : shiftBy (-(d : ℤ)) (shiftRight y) = shiftBy (-((d + 1 : ℕ) : ℤ)) y := by
        ext i; simp [shiftBy_apply, shiftRight_apply]; congr 1; omega
      have hpos : p - 1 - (d : ℤ) = p - ((d + 1 : ℕ) : ℤ) := by omega
      rw [hsh, hpos] at hrec
      obtain ⟨t', ht', hrun⟩ :=
        runsTo_whileNeZeroAt1_step _ (h1 ▸ one_ne_zero) h2 (by omega) (c1.seq (c2.seq c3)) hrec
      exact ⟨t', by omega, hrun⟩
  obtain ⟨t₁, ht₁, hl⟩ := hloop len pos x hones hzero hlo hhi
  have hfin : tapeSet (tapeSet (shiftBy (-(len : ℤ)) x) 2 0) 2 1 = shiftBy (-(len : ℤ)) x := by
    ext i; simp only [tapeSet_apply]; split_ifs with h
    · subst h; rw [shiftBy_apply]; exact (hones (2 + -(len : ℤ)) (by omega) (by omega)).symm
    · rfl
  have cend1 : (compute (bo := bo) (.const 2 (1 : K))).RunsTo (tapeSet (shiftBy (-(len : ℤ)) x) 2 0)
      (shiftBy (-(len : ℤ)) x) (pos - (len : ℤ)) (pos - (len : ℤ)) lo hi 1 := by
    have hc := runsTo_compute (K := K) (bo := bo) (.const 2 (1 : K))
      (tapeSet (shiftBy (-(len : ℤ)) x) 2 0) (pos - (len : ℤ)) lo hi
      (fun c hc => by simp only [BSSCompOp.coords_const,
        Finset.mem_singleton] at hc; subst hc; omega)
    rw [BSSCompOp.apply_const, hfin] at hc
    exact hc
  have cend2 := runsTo_shift (K := K) (bo := bo) .left (shiftBy (-(len : ℤ)) x)
    (pos - (len : ℤ)) lo hi (by omega)
  have hshL : shiftLeft (shiftBy (-(len : ℤ)) x) = shiftBy (-(len : ℤ) + 1) x := by
    ext i; simp [shiftLeft_apply, shiftBy_apply]; congr 1; omega
  rw [BSSShiftDir.apply_left, BSSShiftDir.delta_left, hshL] at cend2
  exact ⟨1 + (t₁ + (1 + 1)), by omega, hz0.seq (hl.seq (cend1.seq cend2))⟩

private theorem runsTo_invOuterBody [Nontrivial K] (xs : List K) {r : ℕ}
    (hr : r < xs.length) (pos lo hi : ℤ)
    (hlo : lo ≤ pos - 3) (hhi : pos + (r : ℤ) + 5 ≤ hi) :
    ∃ t ≤ 24 * r + 35,
      (invOuterBody bo).RunsTo (shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs r))
        (shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs (r + 1))) pos (pos - 2) lo hi t := by
  have c0 := runsTo_shift (K := K) (bo := bo) .left (shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs r))
    pos lo hi (by omega)
  set y0 := shiftLeft (shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs r))
  rw [BSSShiftDir.apply_left, BSSShiftDir.delta_left] at c0
  have c1 := runsTo_copy (K := K) (bo := bo) (by decide : (0 : ℤ) ≠ -1) y0 (pos + 1) lo hi
    (by omega) (by omega)
  have c2 : (compute (bo := bo) (.const (-1) (0 : K))).RunsTo (tapeSet y0 0 (y0 (-1)))
      (tapeSet (tapeSet y0 0 (y0 (-1))) (-1) 0) (pos + 1) (pos + 1) lo hi 1 := by
    simpa only [BSSCompOp.apply_const] using
      runsTo_compute (K := K) (bo := bo) (.const (-1) (0 : K)) (tapeSet y0 0 (y0 (-1)))
        (pos + 1) lo hi
        (fun c hc => by simp only [BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega)
  have hinitC : tapeSet (tapeSet y0 0 (y0 (-1))) (-1) 0 = invCarryTape xs r 0 := by
    have hym1 : y0 (-1) = xs[xs.length - r - 1]'(by omega) := by
      simp only [y0, shiftLeft_apply, shiftBy_apply, invOuterTape, tapeOfBounded_apply]
      split_ifs <;> try omega
      congr 1; omega
    ext i
    rw [tapeSet_apply, tapeSet_apply, hym1]
    simp only [y0, shiftLeft_apply, shiftBy_apply, invCarryTape, tapeOfBounded_apply]
    split_ifs <;> first
      | omega
      | rfl
      | (simp only [invOuterTape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl)
      | (congr 1; omega)
  rw [hinitC] at c2
  have hpos0 : pos + 1 = (pos + 2) + (0 : ℕ) - 1 := by omega
  obtain ⟨tC, htC, hcarry⟩ :=
    runsTo_invCarryLoop bo xs hr (pos + 2) lo hi (by omega) (by omega) 0 (Nat.zero_le r)
  rw [← hpos0] at hcarry
  set tc := invCarryTape xs r r
  have c3 := runsTo_copy (K := K) (bo := bo) (by decide : (2 : ℤ) ≠ 0) tc
    ((pos + 2) + (r : ℤ) - 1) lo hi (by omega) (by omega)
  have c4 : (compute (bo := bo) (.const 0 (1 : K))).RunsTo (tapeSet tc 2 (tc 0))
      (tapeSet (tapeSet tc 2 (tc 0)) 0 1)
      ((pos + 2) + (r : ℤ) - 1) ((pos + 2) + (r : ℤ) - 1) lo hi 1 := by
    simpa only [BSSCompOp.apply_const] using
      runsTo_compute (K := K) (bo := bo) (.const 0 (1 : K)) (tapeSet tc 2 (tc 0))
        ((pos + 2) + (r : ℤ) - 1) lo hi
        (fun c hc => by simp only [BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega)
  have c5 := runsTo_shiftRightN (K := K) (bo := bo) 2 (tapeSet (tapeSet tc 2 (tc 0)) 0 1)
    ((pos + 2) + (r : ℤ) - 1) lo hi (by omega)
  set tw := shiftBy (-(2 : ℕ) : ℤ) (tapeSet (tapeSet tc 2 (tc 0)) 0 1)
  have htc0 : tc 0 = xs[xs.length - r - 1]'(by omega) := by
    simp only [tc, invCarryTape, tapeOfBounded_apply]
    have hlt : xs.length - r - 1 < xs.length := by omega
    have h0 : (0 : ℤ) + (r : ℤ) - 1 = (r : ℤ) - 1 := by omega
    have hn1 : ¬ ((r : ℤ) - 1 = -2) := by omega
    have hn2 : ¬ (-1 ≤ (r : ℤ) - 1 ∧ (r : ℤ) - 1 ≤ (r : ℤ) - 2) := by omega
    simp only [h0, hn1, hn2, hlt, ↓reduceIte, ↓reduceDIte]
  have htw_ones : ∀ i : ℤ, 2 - (r : ℤ) ≤ i → i ≤ 2 → tw i = 1 := by
    intro i hi1 hi2
    simp only [tw, shiftBy_apply, tapeSet_apply, tc, invCarryTape, tapeOfBounded_apply]
    split_ifs <;> first | omega | rfl
  have htw_zero : tw (1 - (r : ℤ)) = 0 := by
    simp only [tw, shiftBy_apply, tapeSet_apply, tc, invCarryTape, tapeOfBounded_apply]
    split_ifs <;> first | omega | rfl
  obtain ⟨tW, htW, hwalk⟩ := runsTo_invWalkLeft bo tw ((pos + 2) + (r : ℤ) - 1 - (2 : ℕ)) lo hi r
    htw_ones htw_zero (by omega) (by omega)
  have c6 := runsTo_shiftRightN (K := K) (bo := bo) 2 (shiftBy (-(r : ℤ) + 1) tw)
    ((pos + 2) + (r : ℤ) - 1 - (2 : ℕ) - (r : ℤ) + 1) lo hi (by omega)
  have hfin : shiftBy (-(2 : ℕ) : ℤ) (shiftBy (-(r : ℤ) + 1) tw) =
      shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs (r + 1)) := by
    ext i
    simp only [shiftBy_apply, tw, tapeSet_apply]
    set j : ℤ := i + -(2 : ℕ) + (-(r : ℤ) + 1) + -(2 : ℕ)
    by_cases hj0 : j = 0
    · simp only [hj0, ↓reduceIte]
      simp only [invOuterTape, tapeOfBounded_apply]
      split_ifs <;> first | omega | rfl
    · by_cases hj2 : j = 2
      · simp only [hj2, ↓reduceIte, htc0]
        simp only [invOuterTape, tapeOfBounded_apply]
        split_ifs <;> try omega
        congr 1; omega
      · have hlt' : (xs.length - r) - 1 < xs.length := by omega
        simp only [hj0, hj2, ↓reduceIte, tc, invCarryTape, tapeOfBounded_apply, hlt', ↓reduceDIte]
        split_ifs with ha hb hc hd
        · simp only [invOuterTape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
        · simp only [invOuterTape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
        · omega
        · simp only [invOuterTape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
        · have hjr_eq : j + (r : ℤ) - 1 = i - 4 := by omega
          have hi2_eq : i + -(2 : ℕ) = i - 2 := by omega
          rw [hjr_eq, hi2_eq]
          have hgap : i ≤ 1 ∨ (r : ℤ) + 6 ≤ i := by omega
          simp only [invOuterTape, tapeOfBounded_apply]
          rcases hgap with hleft | hright
          · have h2a : ¬ (1 ≤ i - 4 ∧ i - 4 ≤ (r : ℤ)) := by omega
            have h3a : ¬ ((r : ℤ) + 2 ≤ i - 4 ∧ i - 4 ≤ 2 * (r : ℤ) + 1) := by omega
            have h2b : ¬ (1 ≤ i - 2 ∧ i - 2 ≤ ((r + 1 : ℕ) : ℤ)) := by omega
            have h3b : ¬ (((r + 1 : ℕ) : ℤ) + 2 ≤ i - 2 ∧
                i - 2 ≤ 2 * ((r + 1 : ℕ) : ℤ) + 1) := by omega
            simp only [h2a, h3a, h2b, h3b, ↓reduceIte, ↓reduceDIte]
            split_ifs <;> first | omega | rfl | (congr 1; omega)
          · have h1a : ¬ (-2 * ((xs.length : ℤ) - (r : ℤ)) ≤ i - 4 ∧ i - 4 ≤ -1) := by omega
            have h2a : ¬ (1 ≤ i - 4 ∧ i - 4 ≤ (r : ℤ)) := by omega
            have h1b : ¬ (-2 * ((xs.length : ℤ) - ((r + 1 : ℕ) : ℤ)) ≤ i - 2 ∧
                i - 2 ≤ -1) := by omega
            have h2b : ¬ (1 ≤ i - 2 ∧ i - 2 ≤ ((r + 1 : ℕ) : ℤ)) := by omega
            simp only [h1a, h2a, h1b, h2b, ↓reduceIte, ↓reduceDIte]
            split_ifs <;> first | omega | rfl | (congr 1; omega)
  have hposFin : (pos + 2) + (r : ℤ) - 1 - (2 : ℕ) - (r : ℤ) + 1 - (2 : ℕ) = pos - 2 := by omega
  rw [hfin, hposFin] at c6
  exact ⟨1 + (2 + (1 + (tC + (2 + (1 + (2 + (tW + 2))))))), by omega,
    c0.seq (c1.seq (c2.seq (hcarry.seq (c3.seq (c4.seq (c5.seq (hwalk.seq c6)))))))⟩

/-- Running `initInvFlow` on `gapNormalForm xs` yields `inputMap xs` in quadratic time and linear
space (`prop:gap`, reverse direction). -/
theorem runsTo_initInvFlow [Nontrivial K] (xs : List K) :
    ∃ t ≤ 32 * xs.length * xs.length + 80 * xs.length + 60,
      (initInvFlow bo).RunsTo (gapNormalForm xs) (inputMap xs)
        0 (if xs.length = 0 then 0 else (xs.length : ℤ) + 2) (-6) (2 * (xs.length : ℤ) + 6) t := by
  set n := xs.length
  set lo : ℤ := -6
  set hi : ℤ := 2 * (n : ℤ) + 6
  -- Phase 1: `invFindEnd` moves from `gapNormalForm xs` (pos 0) to `invOuterTape xs 0`
  have hphase1 : ∃ t ≤ 19 * n + 26,
      (invFindEnd bo).RunsTo (gapNormalForm xs) (invOuterTape xs 0)
        0 (if n = 0 then 0 else 2 * (n : ℤ) + 1) lo hi t := by
    let save10 : BSSFlow K bo _ := (copy (K := K) (bo := bo) 0 1).seq (compute (.const 1 (0 : K)))
    let rest10One : BSSFlow K bo _ := (copy (K := K) (bo :=
      bo) 1 0).seq (compute (.const 0 (1 : K)))
    let rest10Zero : BSSFlow K bo _ := (copy (K := K) (bo :=
      bo) 1 0).seq (compute (.const 0 (0 : K)))
    have hsave (x : Tape K) (p : ℤ) (hp1 : lo ≤ p) (hp2 : p + 1 ≤ hi) :
        save10.RunsTo x (tapeSet (tapeSet x 0 (x 1)) 1 0) p p lo hi 3 := by
      have c1 := runsTo_copy (K := K) (bo := bo) (by decide : (0 : ℤ) ≠ 1) x p lo hi
        (by omega) (by omega)
      have c2 : (compute (bo := bo) (.const 1 (0 : K))).RunsTo (tapeSet x 0 (x 1))
          (tapeSet (tapeSet x 0 (x 1)) 1 0) p p lo hi 1 := by
        simpa only [BSSCompOp.apply_const] using
          runsTo_compute (K := K) (bo := bo) (.const 1 (0 : K)) (tapeSet x 0 (x 1)) p lo hi
            (fun c hc => by simp only [BSSCompOp.coords_const,
              Finset.mem_singleton] at hc; subst hc; omega)
      exact c1.seq c2
    have hrest (x : Tape K) (p : ℤ) (c0 : K) (hx0 : x 0 = c0) (hp1 : lo ≤ p) (hp2 : p + 1 ≤ hi) :
        ((copy (K := K) (bo := bo) 1 0).seq (compute (.const 0 c0))).RunsTo
          (tapeSet (tapeSet x 0 (x 1)) 1 0) x p p lo hi 3 := by
      have c1 := runsTo_copy (K := K) (bo := bo) (by decide : (1 : ℤ) ≠ 0)
        (tapeSet (tapeSet x 0 (x 1)) 1 0) p lo hi (by omega) (by omega)
      have hv0 : tapeSet (tapeSet x 0 (x 1)) 1 0 0 = x 1 := by simp [tapeSet_apply]
      rw [hv0] at c1
      have hfin : tapeSet (tapeSet (tapeSet (tapeSet x 0 (x 1)) 1 0) 1 (x 1)) 0 c0 = x := by
        ext i; simp only [tapeSet_apply]; split_ifs with h0 h1
        · subst h0; exact hx0.symm
        · subst h1; rfl
        · rfl
      have c2 : (compute (bo := bo) (.const 0 c0)).RunsTo
          (tapeSet (tapeSet (tapeSet x 0 (x 1)) 1 0) 1 (x 1)) x p p lo hi 1 := by
        have hc := runsTo_compute (K := K) (bo := bo) (.const 0 c0)
          (tapeSet (tapeSet (tapeSet x 0 (x 1)) 1 0) 1 (x 1)) p lo hi
          (fun c hc => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega)
        rw [BSSCompOp.apply_const, hfin] at hc
        exact hc
      exact c1.seq c2
    have hs0 := hsave (gapNormalForm xs) 0 (by omega) (by omega)
    set g := tapeSet (tapeSet (gapNormalForm xs) 0 (gapNormalForm xs 1)) 1 0
    have hg1 : g 1 = 0 := by simp [g]
    have hg0_orig : gapNormalForm xs 0 = 0 := gapNormalForm_apply_le_zero xs (le_refl 0)
    rcases hn0 : n with _ | n'
    · have hxs : xs = [] := List.eq_nil_of_length_eq_zero hn0
      subst hxs
      have hg2 : g 2 = 0 := by simp [g, tapeSet_apply]
      have hrz := hrest (gapNormalForm ([] : List K)) 0 0 hg0_orig (by omega) (by omega)
      have hinv0 : gapNormalForm ([] : List K) = invOuterTape ([] : List K) 0 := by
        ext i
        simp only [gapNormalForm_nil, invOuterTape, tapeOfBounded_apply, List.length_nil,
          Nat.cast_zero, sub_zero, mul_zero, Finsupp.coe_zero, Pi.zero_apply]
        split_ifs <;> first | omega | rfl
      have hrz' : rest10Zero.RunsTo g (invOuterTape ([] : List K) 0) 0 0 lo hi 3 := by
        rw [← hinv0]; exact hrz
      obtain ⟨t', ht', hbr⟩ := runsTo_iteEqZeroAt2 (bo := bo) rest10Zero _ hg1 (by omega)
        (fun _ => hrz') (fun hne => False.elim (hne hg2))
      exact ⟨3 + t', by omega, hs0.seq hbr⟩
    · have hlen : xs.length = n' + 1 := hn0
      have hg2 : g 2 = 1 := by
        rw [tapeSet_apply_ne _ (by decide), tapeSet_apply_ne _ (by decide)]
        exact gapNormalForm_apply_even xs (k := 0) (by omega)
      have hrz := hrest (gapNormalForm xs) 0 0 hg0_orig (by omega) (by omega)
      have hloop : ∀ (rem : ℕ), rem ≤ n' →
          ∃ t ≤ 16 * rem + 6,
            (whileNeZeroAt2 (rest10One.seq ((shiftLeftN 2).seq save10))).RunsTo
              (tapeSet (tapeSet (shiftBy (2 * ((n' - rem + 1 : ℕ) : ℤ)) (gapNormalForm xs)) 0
                (shiftBy (2 * ((n' - rem + 1 : ℕ) : ℤ)) (gapNormalForm xs) 1)) 1 0)
              (tapeSet (tapeSet (shiftBy (2 * ((n' + 1 : ℕ) : ℤ)) (gapNormalForm xs)) 0
                (shiftBy (2 * ((n' + 1 : ℕ) : ℤ)) (gapNormalForm xs) 1)) 1 0)
              (2 * ((n' - rem + 1 : ℕ) : ℤ))
              (2 * ((n' + 1 : ℕ) : ℤ)) lo hi t := by
        intro rem
        induction rem with
        | zero =>
          intro _
          refine ⟨6, by omega, ?_⟩
          have hx1 : tapeSet (tapeSet (shiftBy (2 * ((n' - 0 + 1 : ℕ) : ℤ)) (gapNormalForm xs)) 0
              (shiftBy (2 * ((n' - 0 + 1 : ℕ) : ℤ)) (gapNormalForm xs) 1)) 1 0 1 = 0 := by simp
          have hx2 : tapeSet (tapeSet (shiftBy (2 * ((n' - 0 + 1 : ℕ) : ℤ)) (gapNormalForm xs)) 0
              (shiftBy (2 * ((n' - 0 + 1 : ℕ) : ℤ)) (gapNormalForm xs) 1)) 1 0 2 = 0 := by
            rw [tapeSet_apply_ne _ (by decide), tapeSet_apply_ne _ (by decide), shiftBy_apply]
            exact gapNormalForm_apply_gt xs (by omega)
          simpa using runsTo_whileNeZeroAt2_exit _ hx1 hx2 (by omega)
        | succ rem ih =>
          intro hrem
          set stepIdx := n' - (rem + 1) + 1
          set cur := shiftBy (2 * (stepIdx : ℤ)) (gapNormalForm xs)
          set p := 2 * (stepIdx : ℤ)
          have hcur0 : cur 0 = 1 := by
            rw [shiftBy_apply]
            have hidx : (0 : ℤ) + 2 * (stepIdx : ℤ) = 2 * ((n' - (rem + 1) : ℕ) : ℤ) + 2 := by
              omega
            rw [hidx]
            exact gapNormalForm_apply_even xs (k := n' - (rem + 1)) (by omega)
          have hcur2 : cur 2 = 1 := by
            rw [shiftBy_apply]
            have hidx : (2 : ℤ) + 2 * (stepIdx : ℤ) = 2 * (stepIdx : ℤ) + 2 := by omega
            rw [hidx]
            exact gapNormalForm_apply_even xs (k := stepIdx) (by omega)
          have hx1 : tapeSet (tapeSet cur 0 (cur 1)) 1 0 1 = 0 := by simp
          have hx2 : tapeSet (tapeSet cur 0 (cur 1)) 1 0 2 = 1 := by
            rw [tapeSet_apply_ne _ (by decide), tapeSet_apply_ne _ (by decide)]; exact hcur2
          have hb1 := hrest cur p 1 hcur0 (by omega) (by omega)
          have hb2 := runsTo_shiftLeftN (K := K) (bo := bo) 2 cur p lo hi (by omega)
          have hsh : shiftBy (2 : ℕ) cur =
            shiftBy (2 * ((n' - rem + 1 : ℕ) : ℤ)) (gapNormalForm xs) := by
            ext i; simp only [cur, shiftBy_apply]; congr 1; omega
          have hpnext : p + (2 : ℕ) = 2 * ((n' - rem + 1 : ℕ) : ℤ) := by omega
          rw [hsh, hpnext] at hb2
          have hb3 := hsave (shiftBy (2 * ((n' - rem + 1 : ℕ) : ℤ)) (gapNormalForm xs))
            (2 * ((n' - rem + 1 : ℕ) : ℤ)) (by omega) (by omega)
          obtain ⟨t₂, ht₂, hrec⟩ := ih (by omega)
          obtain ⟨t', ht', hrun⟩ := runsTo_whileNeZeroAt2_step _ hx1 (hx2 ▸ one_ne_zero) (by omega)
            (hb1.seq (hb2.seq hb3)) hrec
          exact ⟨t', by omega, hrun⟩
      have s0 := runsTo_shiftLeftN (K := K) (bo := bo) 2 (gapNormalForm xs) 0 lo hi (by omega)
      have hsh0' : shiftBy (2 : ℕ) (gapNormalForm xs) =
          shiftBy (2 * ((n' - n' + 1 : ℕ) : ℤ)) (gapNormalForm xs) := by
        ext i; simp [shiftBy_apply]
      have hp0' : (0 : ℤ) + (2 : ℕ) = 2 * ((n' - n' + 1 : ℕ) : ℤ) := by omega
      rw [hsh0', hp0'] at s0
      have s1 := hsave (shiftBy (2 * ((n' - n' + 1 : ℕ) : ℤ)) (gapNormalForm xs))
        (2 * ((n' - n' + 1 : ℕ) : ℤ)) (by omega) (by omega)
      obtain ⟨tL, htL, hL⟩ := hloop n' (le_refl n')
      set zEnd := shiftBy (2 * ((n' + 1 : ℕ) : ℤ)) (gapNormalForm xs)
      have hzEnd0 : zEnd 0 = 1 := by
        rw [shiftBy_apply]
        have hidx : (0 : ℤ) + 2 * ((n' + 1 : ℕ) : ℤ) = 2 * (n' : ℤ) + 2 := by omega
        rw [hidx]
        exact gapNormalForm_apply_even xs (k := n') (by omega)
      have s2 := hrest zEnd (2 * ((n' + 1 : ℕ) : ℤ)) 1 hzEnd0 (by omega) (by omega)
      have s3 := runsTo_shift (K := K) (bo := bo) .left zEnd (2 * ((n' + 1 : ℕ) : ℤ)) lo hi
        (by omega)
      have hfin : shiftLeft zEnd = invOuterTape xs 0 := by
        ext i
        rw [shiftLeft_apply, show zEnd (i + 1) = gapNormalForm xs (i + 1 + 2 * ((n' + 1 : ℕ) : ℤ))
          from shiftBy_apply _ _ _]
        simp only [invOuterTape, tapeOfBounded_apply]
        split_ifs with h1 hmod hlt h2 h3 hlt3
        · have hidx : i + 1 + 2 * ((n' + 1 : ℕ) : ℤ) =
              2 * (((i - -2 * ((xs.length : ℤ) - (0 : ℕ))) / 2).toNat : ℤ) + 1 := by omega
          rw [hidx]
          exact gapNormalForm_apply_odd xs hlt
        · omega
        · have hlt2 : ((i - -2 * ((xs.length : ℤ) - (0 : ℕ))) / 2).toNat < xs.length := by omega
          have hidx : i + 1 + 2 * ((n' + 1 : ℕ) : ℤ) =
              2 * (((i - -2 * ((xs.length : ℤ) - (0 : ℕ))) / 2).toNat : ℤ) + 2 := by omega
          rw [hidx]
          exact gapNormalForm_apply_even xs hlt2
        · omega
        · omega
        · omega
        · by_cases hlt' : i + 1 + 2 * ((n' + 1 : ℕ) : ℤ) ≤ 0
          · exact gapNormalForm_apply_le_zero xs hlt'
          · exact gapNormalForm_apply_gt xs (by omega)
      have hposEnd : 2 * ((n' + 1 : ℕ) : ℤ) + BSSShiftDir.left.delta =
          if n' + 1 = 0 then 0 else 2 * ((n' + 1 : ℕ) : ℤ) + 1 := by
        simp [BSSShiftDir.delta_left]
      rw [BSSShiftDir.apply_left, hfin, hposEnd] at s3
      have hwalkLoop := s0.seq (s1.seq (hL.seq (s2.seq s3)))
      obtain ⟨t', ht', hbr⟩ := runsTo_iteEqZeroAt2 (bo := bo) rest10Zero (rest10Zero.seq _) hg1
        (by omega) (fun heq => False.elim (one_ne_zero (hg2.symm.trans heq)))
        (fun _ => hrz.seq hwalkLoop)
      exact ⟨3 + t', by omega, hs0.seq hbr⟩
  obtain ⟨t1, ht1, hP1⟩ := hphase1
  set p1 : ℤ := if n = 0 then 0 else 2 * (n : ℤ) + 1
  have hsh2 := runsTo_shiftRightN (K := K) (bo := bo) 2 (invOuterTape xs 0) p1 lo hi (by omega)
  -- Phase 2: outer loop `r` from `0` to `n`
  have houter : ∀ (rem : ℕ), rem ≤ n →
      ∃ t ≤ (24 * n + 44) * rem + 6,
        (whileNeZeroAt1 (invOuterBody bo)).RunsTo
          (shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs (n - rem)))
          (shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs n))
          (p1 - 2 - 2 * ((n - rem : ℕ) : ℤ))
          (p1 - 2 - 2 * (n : ℤ)) lo hi t := by
    intro rem
    induction rem with
    | zero =>
      intro _
      refine ⟨6, by omega, ?_⟩
      have hx1 : shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs n) 1 = 0 := by
        simp only [shiftBy_apply, invOuterTape, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      have hx2 : shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs n) 2 = 0 := by
        simp only [shiftBy_apply, invOuterTape, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      simpa using runsTo_whileNeZeroAt1_exit (invOuterBody bo) hx1 hx2 (by omega)
    | succ rem ih =>
      intro hrem
      set r := n - (rem + 1)
      have hr : r < xs.length := by omega
      have hx1 : shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs r) 1 = 1 := by
        simp only [shiftBy_apply, invOuterTape, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      have hx2 : shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs r) 2 = 0 := by
        simp only [shiftBy_apply, invOuterTape, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      obtain ⟨tB, htB, hB⟩ := runsTo_invOuterBody bo xs hr (p1 - 2 - 2 * (r : ℤ)) lo hi
        (by omega) (by omega)
      obtain ⟨t₂, ht₂, hrec⟩ := ih (by omega)
      have hr1 : r + 1 = n - rem := by omega
      have hp1 : p1 - 2 - 2 * (r : ℤ) - 2 = p1 - 2 - 2 * ((n - rem : ℕ) : ℤ) := by omega
      rw [hr1, hp1] at hB
      obtain ⟨t', ht', hrun⟩ :=
        runsTo_whileNeZeroAt1_step (invOuterBody bo) (hx1 ▸ one_ne_zero) hx2 (by omega) hB hrec
      refine ⟨t', ?_, hrun⟩
      have hrle : r ≤ n := by omega
      nlinarith
  obtain ⟨t2, ht2, hP2⟩ := houter n (le_refl n)
  rw [Nat.sub_self] at hP2
  have hp1_eq : p1 - (2 : ℕ) = p1 - 2 - 2 * ((0 : ℕ) : ℤ) := by omega
  rw [hp1_eq] at hsh2
  -- Phase 3: `invFinishClean` shifts from `shiftRightN 2 (invOuterTape xs n)` to `inputMap xs`
  set p2 : ℤ := p1 - 2 - 2 * (n : ℤ)
  have hf0 := runsTo_shift (K := K) (bo := bo) .left
    (shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs n)) p2 lo hi (by omega)
  set w := shiftLeft (shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs n))
  rw [BSSShiftDir.apply_left, BSSShiftDir.delta_left] at hf0
  have hw1 : w 1 = 0 := by
    simp only [w, shiftLeft_apply, shiftBy_apply, invOuterTape, tapeOfBounded_apply]
    split_ifs <;> first | omega | rfl
  have hphase3 : ∃ t ≤ 11 * n + 20,
      (invFinishClean bo).RunsTo (shiftBy (-(2 : ℕ) : ℤ) (invOuterTape xs n)) (inputMap xs)
        p2 (if xs.length = 0 then 0 else (xs.length : ℤ) + 2) lo hi t := by
    rcases hn0 : n with _ | n'
    · have hxs : xs = [] := List.eq_nil_of_length_eq_zero hn0
      subst hxs
      have hw2 : w 2 = 0 := by
        simp only [w, shiftLeft_apply, shiftBy_apply, invOuterTape, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      have hsL := runsTo_shift (K := K) (bo := bo) .left w (p2 + 1) lo hi (by omega)
      have hfin : shiftLeft w = inputMap ([] : List K) := by
        ext i
        simp only [w, shiftLeft_apply, shiftBy_apply, invOuterTape, tapeOfBounded_apply,
          List.length_nil, Nat.cast_zero]
        have hzero : inputMap ([] : List K) i = 0 := by
          rcases lt_trichotomy i 0 with hlt | rfl | hgt
          · exact inputMap_apply_lt [] (by simpa using hlt)
          · exact inputMap_apply_zero []
          · exact inputMap_apply_gt [] (by simpa using hgt)
        rw [hzero]
        split_ifs <;> first | omega | rfl
      rw [BSSShiftDir.apply_left, BSSShiftDir.delta_left, hfin] at hsL
      obtain ⟨t', ht', hbr⟩ := runsTo_iteEqZeroAt2 (bo := bo) (shift .left) _ hw1 (by omega)
        (fun _ => hsL) (fun hne => False.elim (hne hw2))
      have hpf : p2 + 1 + 1 = (if ([] : List K).length =
        0 then 0 else (([] : List K).length : ℤ) + 2) := by
        simp only [p2, p1, List.length_nil, ↓reduceIte]; omega
      rw [hpf] at hbr
      exact ⟨1 + t', by omega, hf0.seq hbr⟩
    · have hlen : xs.length = n' + 1 := hn0
      have hw2 : w 2 = 1 := by
        simp only [w, shiftLeft_apply, shiftBy_apply, invOuterTape, tapeOfBounded_apply]
        split_ifs <;> first | omega | rfl
      have hsL := runsTo_shift (K := K) (bo := bo) .left w (p2 + 1) lo hi (by omega)
      have hshW : shiftLeft w = invOuterTape xs (n' + 1) := by
        ext i
        simp only [w, hn0, shiftLeft_apply, shiftBy_apply]
        congr 1; omega
      rw [BSSShiftDir.apply_left, BSSShiftDir.delta_left, hshW] at hsL
      have hones : ∀ i : ℤ, 1 ≤ i → i ≤ (n' : ℤ) + 1 → invOuterTape xs (n' + 1) i = 1 := by
        intro i hi1 hi2
        simp only [invOuterTape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      have hzero : invOuterTape xs (n' + 1) ((n' : ℤ) + 2) = 0 := by
        simp only [invOuterTape, tapeOfBounded_apply]; split_ifs <;> first | omega | rfl
      obtain ⟨tW, htW, hwalk⟩ := runsTo_initWalkRight bo (invOuterTape xs (n' + 1)) (p2 + 1 + 1)
        lo hi n' hones hzero (by omega) (by omega)
      have hsL2 := runsTo_shiftLeftN (K := K) (bo := bo) 2
        (shiftBy (n' : ℤ) (invOuterTape xs (n' + 1))) (p2 + 1 + 1 + (n' : ℤ)) lo hi (by omega)
      have hfin : shiftBy (2 : ℕ) (shiftBy (n' : ℤ) (invOuterTape xs (n' + 1))) = inputMap xs := by
        ext i
        rw [shiftBy_apply, shiftBy_apply]
        simp only [invOuterTape, tapeOfBounded_apply]
        have hn1 : ¬ (-2 * ((xs.length : ℤ) - ((n' + 1 : ℕ) : ℤ)) ≤ i + (2 : ℕ) + (n' : ℤ) ∧
            i + (2 : ℕ) + (n' : ℤ) ≤ -1) := by omega
        simp only [hn1, ↓reduceDIte]
        split_ifs with h2 h3 hlt
        · exact (inputMap_apply_neg xs (by omega) (by omega)).symm
        · have hidx : (xs.length - (n' + 1)) +
              (i + (2 : ℕ) + (n' : ℤ) - (((n' + 1 : ℕ) : ℤ) + 2)).toNat = (i - 1).toNat := by
            omega
          have hi : i = (((i - 1).toNat : ℕ) + 1 : ℤ) := by omega
          conv_rhs => rw [hi]
          rw [inputMap_apply_pos xs (by omega)]
          simp only [hidx]
        · omega
        · by_cases hlt' : i < -(xs.length : ℤ)
          · exact (inputMap_apply_lt xs hlt').symm
          · by_cases hz : i = 0
            · subst hz; exact (inputMap_apply_zero xs).symm
            · exact (inputMap_apply_gt xs (by omega)).symm
      rw [hfin] at hsL2
      obtain ⟨t', ht', hbr⟩ := runsTo_iteEqZeroAt2 (bo := bo) (shift .left)
        ((shift .left).seq ((initWalkRight bo).seq (shiftLeftN 2))) hw1 (by omega)
        (fun heq => False.elim (one_ne_zero (hw2.symm.trans heq)))
        (fun _ => hsL.seq (hwalk.seq hsL2))
      have hres := hf0.seq hbr
      have hpf : p2 + 1 + 1 + (n' : ℤ) + (2 : ℕ) =
          (if xs.length = 0 then 0 else (xs.length : ℤ) + 2) := by
        simp only [p2, p1, show xs.length = n' + 1 from hlen, show n = n' + 1 from hn0,
          Nat.succ_ne_zero, ↓reduceIte]
        omega
      rw [hn0, hpf] at hres
      exact ⟨1 + t', by omega, hres⟩
  obtain ⟨t3, ht3, hP3⟩ := hphase3
  refine ⟨t1 + (2 + (t2 + t3)), ?_, hP1.seq (hsh2.seq (hP2.seq hP3))⟩
  nlinarith

@[instance_reducible]
private def fintypeIteEqZeroAt1Inv {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂] :
    Fintype (IteEqZeroAt1State S₁ S₂) :=
  @instFintypeSum _ _ _ (@instFintypeSum _ _
    (@instFintypeSum _ _ (@instFintypeSum _ _ _ _)
      (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
        (@instFintypeSum _ _ (@instFintypeSum _ _ _ _)
          (@instFintypeSum _ _ (@instFintypeSum _ _ (@instFintypeSum _ _ _ _) _) _)))))
    _)

@[instance_reducible]
private def fintypeInvFindEnd : Fintype InvFindEndState :=
  @instFintypeSum _ _ _ (@fintypeIteEqZeroAt1Inv
    ((Unit ⊕ Unit) ⊕ Unit)
    (((Unit ⊕ Unit) ⊕ Unit) ⊕
      (Fin 2 ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕
        ((WhileZeroCtrl ⊕ (((Unit ⊕ Unit) ⊕ Unit) ⊕ (Fin 2 ⊕ ((Unit ⊕ Unit) ⊕ Unit)))) ⊕
          (((Unit ⊕ Unit) ⊕ Unit) ⊕ Unit))))) _ _)

@[instance_reducible]
private def fintypeInvOuterBody : Fintype InvOuterBodyState :=
  let instC : Fintype InvCarryStepState := inferInstance
  let instW : Fintype InvWalkLeftState := inferInstance
  @instFintypeSum _ _ _ (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
    (@instFintypeSum _ _ (@instFintypeSum _ _ _ instC)
      (@instFintypeSum _ _ _ (@instFintypeSum _ _ _
        (@instFintypeSum _ _ _ (@instFintypeSum _ _ instW _)))))))

@[instance_reducible]
private def fintypeInvFinishClean : Fintype InvFinishCleanState :=
  let instW : Fintype InitWalkRightState := inferInstance
  @instFintypeSum _ _ _ (@fintypeIteEqZeroAt1Inv Unit (Unit ⊕ (InitWalkRightState ⊕ Fin 2)) _
    (@instFintypeSum _ _ _ (@instFintypeSum _ _ instW _)))

@[instance_reducible]
private def fintypeInitInvFlow : Fintype InitInvFlowState :=
  @instFintypeSum _ _ fintypeInvFindEnd (@instFintypeSum _ _ _
    (@instFintypeSum _ _ (@instFintypeSum _ _ _ fintypeInvOuterBody) fintypeInvFinishClean))

/-- **Proposition `prop:gap` (reverse direction, `main.tex:400-403`)**: there is a `BSS_K` machine
converting `gapNormalForm xs` back into `inputMap xs` (and hence outputting `xs`) in
`O(|xs|² + 1)` steps and `O(|xs| + 1)` space. -/
theorem prop_gap_reverse [Nontrivial K] :
    ∃ (M : BSSMachine K bo) (c : ℕ),
      ∀ xs : List K,
        ∃ t ≤ c * (xs.length * xs.length + 1),
          M.run t ⟨M.startNode, gapNormalForm xs⟩ = ⟨M.haltNode, inputMap xs⟩ ∧
          (M.traceCoords t ⟨M.startNode, gapNormalForm xs⟩ 0).card ≤ c * (xs.length + 1) := by
  let _ : Fintype InitInvFlowState := fintypeInitInvFlow
  refine ⟨(initInvFlow bo).toMachine, 150, fun xs => ?_⟩
  obtain ⟨t, ht, hrun⟩ := runsTo_initInvFlow bo xs
  obtain ⟨hfinal, hspace⟩ :=
    (initInvFlow bo).toMachine_run_from_tape (gapNormalForm xs) (inputMap xs)
    (if xs.length = 0 then 0 else (xs.length : ℤ) + 2) (-6) (2 * (xs.length : ℤ) + 6) t hrun.toExecs
  refine ⟨t + 1, ?_, hfinal, ?_⟩
  · have hlin : xs.length ≤ xs.length * xs.length + 1 := by nlinarith
    nlinarith
  · have hnat : ((2 * (xs.length : ℤ) + 6) - (-6) + 1).toNat =
        2 * xs.length + 13 := by omega
    rw [hnat] at hspace
    omega

end ReverseInit

/-! ### Proposition `prop:gap` (`main.tex:400-403`) & Remark `remark:comparisons` -/

section GapComparisons

variable {K : Type u} [Semiring K] {bo : BranchOrder K}
variable {S₁ S₂ : Type}

/-- Redirect coordinate `1` to `-1` and `2` to `0` while saving cells `1, 2` into `(-1, 0)`. -/
def gapRedirect (i : ℤ) : ℤ :=
  if i = 1 then -1 else if i = 2 then 0 else i

theorem gapRedirect_ne_one (i : ℤ) : gapRedirect i ≠ 1 := by
  unfold gapRedirect; split_ifs <;> omega

theorem gapRedirect_ne_two (i : ℤ) : gapRedirect i ≠ 2 := by
  unfold gapRedirect; split_ifs <;> omega

/-- State type of `gapBranchEq`. -/
abbrev GapBranchEqState (S₁ S₂ : Type) : Type :=
  ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕
    IteEqScratchState
      (((Unit ⊕ Unit) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))) ⊕ S₁)
      (((Unit ⊕ Unit) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))) ⊕ S₂)

/-- State type of `gapBranchEqConst`. -/
abbrev GapBranchEqConstState (S₁ S₂ : Type) : Type :=
  ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕
    IteEqConstScratchState
      (((Unit ⊕ Unit) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))) ⊕ S₁)
      (((Unit ⊕ Unit) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))) ⊕ S₂)

/-- Constant-time branching on `x i = x j` on any gap-normal-form tape (more generally, any tape
with `x (-1) = 0 ∧ x 0 = 0`), preserving the entire tape identically (`remark:comparisons`). -/
def gapBranchEq (i j : ℤ) (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂) :
    BSSFlow K bo (GapBranchEqState S₁ S₂) :=
  let save := (copy (K := K) (bo := bo) (-1) 1).seq (copy (K := K) (bo := bo) 0 2)
  let restore :=
    (copy (K := K) (bo := bo) 1 (-1)).seq
      ((copy (K := K) (bo := bo) 2 0).seq
        ((compute (.const (-1) (0 : K))).seq (compute (.const 0 (0 : K)))))
  save.seq (iteEqScratch (gapRedirect i) (gapRedirect j) (restore.seq Ftrue) (restore.seq Ffalse))

/-- Constant-time branching on `x i = c` on any gap-normal-form tape (more generally, any tape
with `x (-1) = 0 ∧ x 0 = 0`), preserving the entire tape identically (`remark:comparisons`). -/
def gapBranchEqConst (i : ℤ) (c : K) (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂) :
    BSSFlow K bo (GapBranchEqConstState S₁ S₂) :=
  let save := (copy (K := K) (bo := bo) (-1) 1).seq (copy (K := K) (bo := bo) 0 2)
  let restore :=
    (copy (K := K) (bo := bo) 1 (-1)).seq
      ((copy (K := K) (bo := bo) 2 0).seq
        ((compute (.const (-1) (0 : K))).seq (compute (.const 0 (0 : K)))))
  save.seq (iteEqConstScratch (gapRedirect i) c (restore.seq Ftrue) (restore.seq Ffalse))

theorem runsTo_gapBranchEq (i j : ℤ) (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂)
    {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (hm1 : x (-1) = 0) (h0 : x 0 = 0)
    (him1 : i ≠ -1) (hi0 : i ≠ 0) (hjm1 : j ≠ -1) (hj0 : j ≠ 0)
    (hwin : lo ≤ pos - 1 ∧ pos + 2 ≤ hi)
    (hiB : lo ≤ pos + i ∧ pos + i ≤ hi) (hjB : lo ≤ pos + j ∧ pos + j ≤ hi)
    (htrue : x i = x j → Ftrue.RunsTo x x' pos pos' lo hi t)
    (hfalse : x i ≠ x j → Ffalse.RunsTo x x' pos pos' lo hi t) :
    ∃ t' ≤ t + 24, (gapBranchEq i j Ftrue Ffalse).RunsTo x x' pos pos' lo hi t' := by
  have hs1 := runsTo_copy (K := K) (bo := bo) (by decide : (-1 : ℤ) ≠ 1) x pos lo hi
    (by omega) (by omega)
  have hs2 := runsTo_copy (K := K) (bo := bo) (by decide : (0 : ℤ) ≠ 2) (tapeSet x (-1) (x 1))
    pos lo hi (by omega) (by omega)
  have hx2 : tapeSet x (-1) (x 1) 2 = x 2 := tapeSet_apply_ne x (by decide) (x 1)
  rw [hx2] at hs2
  set y := tapeSet (tapeSet x (-1) (x 1)) 0 (x 2)
  have hyi : y (gapRedirect i) = x i := by
    unfold gapRedirect; split_ifs with h1 h2
    · subst h1; simp [y, tapeSet_apply]
    · subst h2; simp [y]
    · simp [y, tapeSet_apply, him1, hi0]
  have hyj : y (gapRedirect j) = x j := by
    unfold gapRedirect; split_ifs with h1 h2
    · subst h1; simp [y, tapeSet_apply]
    · subst h2; simp [y]
    · simp [y, tapeSet_apply, hjm1, hj0]
  have hrestore : ((copy (K := K) (bo := bo) 1 (-1)).seq
      ((copy (K := K) (bo := bo) 2 0).seq
        ((compute (.const (-1) (0 : K))).seq (compute (.const 0 (0 : K)))))).RunsTo
      (tapeSet (tapeSet y 1 0) 2 0) x pos pos lo hi 6 := by
    set z := tapeSet (tapeSet y 1 0) 2 0
    have r1 := runsTo_copy (K := K) (bo := bo) (by decide : (1 : ℤ) ≠ -1) z pos lo hi
      (by omega) (by omega)
    have hzm1 : z (-1) = x 1 := by simp [z, y, tapeSet_apply]
    rw [hzm1] at r1
    have r2 := runsTo_copy (K := K) (bo := bo) (by decide : (2 : ℤ) ≠ 0) (tapeSet z 1 (x 1))
      pos lo hi (by omega) (by omega)
    have hz0 : tapeSet z 1 (x 1) 0 = x 2 := by simp [z, y, tapeSet_apply]
    rw [hz0] at r2
    have r3 : (compute (bo := bo) (.const (-1) (0 : K))).RunsTo
        (tapeSet (tapeSet z 1 (x 1)) 2 (x 2))
        (tapeSet (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) (-1) 0) pos pos lo hi 1 := by
      simpa only [BSSCompOp.apply_const] using
        runsTo_compute (K := K) (bo := bo) (.const (-1) (0 : K))
          (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) pos lo hi
          (fun c hc => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega)
    have hback : tapeSet (tapeSet (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) (-1) 0) 0 0 = x := by
      ext d; simp only [z, y, tapeSet_apply]
      split_ifs with h0' hm1' h2' h1'
      · subst h0'; exact h0.symm
      · subst hm1'; exact hm1.symm
      · subst h2'; rfl
      · subst h1'; rfl
      · rfl
    have r4 : (compute (bo := bo) (.const 0 (0 : K))).RunsTo
        (tapeSet (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) (-1) 0) x pos pos lo hi 1 := by
      have hc := runsTo_compute (K := K) (bo := bo) (.const 0 (0 : K))
        (tapeSet (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) (-1) 0) pos lo hi
        (fun c hc => by simp only [BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega)
      rw [BSSCompOp.apply_const, hback] at hc
      exact hc
    exact r1.seq (r2.seq (r3.seq r4))
  have hiR : lo ≤ pos + gapRedirect i ∧ pos + gapRedirect i ≤ hi := by
    unfold gapRedirect; split_ifs <;> omega
  have hjR : lo ≤ pos + gapRedirect j ∧ pos + gapRedirect j ≤ hi := by
    unfold gapRedirect; split_ifs <;> omega
  obtain ⟨t', ht', hbr⟩ := runsTo_iteEqScratch (gapRedirect_ne_one i) (gapRedirect_ne_two i)
    (gapRedirect_ne_one j) (gapRedirect_ne_two j) _ _ (x := y) (by omega) hiR hjR
    (fun heq => hrestore.seq (htrue (by rwa [hyi, hyj] at heq)))
    (fun hne => hrestore.seq (hfalse (by rwa [hyi, hyj] at hne)))
  exact ⟨4 + t', by omega, (hs1.seq hs2).seq hbr⟩

theorem runsTo_gapBranchEqConst (i : ℤ) (c : K) (Ftrue : BSSFlow K bo S₁) (Ffalse : BSSFlow K bo S₂)
    {x x' : Tape K} {pos pos' lo hi : ℤ} {t : ℕ}
    (hm1 : x (-1) = 0) (h0 : x 0 = 0) (him1 : i ≠ -1) (hi0 : i ≠ 0)
    (hwin : lo ≤ pos - 1 ∧ pos + 2 ≤ hi)
    (hiB : lo ≤ pos + i ∧ pos + i ≤ hi)
    (htrue : x i = c → Ftrue.RunsTo x x' pos pos' lo hi t)
    (hfalse : x i ≠ c → Ffalse.RunsTo x x' pos pos' lo hi t) :
    ∃ t' ≤ t + 22, (gapBranchEqConst i c Ftrue Ffalse).RunsTo x x' pos pos' lo hi t' := by
  have hs1 := runsTo_copy (K := K) (bo := bo) (by decide : (-1 : ℤ) ≠ 1) x pos lo hi
    (by omega) (by omega)
  have hs2 := runsTo_copy (K := K) (bo := bo) (by decide : (0 : ℤ) ≠ 2) (tapeSet x (-1) (x 1))
    pos lo hi (by omega) (by omega)
  have hx2 : tapeSet x (-1) (x 1) 2 = x 2 := tapeSet_apply_ne x (by decide) (x 1)
  rw [hx2] at hs2
  set y := tapeSet (tapeSet x (-1) (x 1)) 0 (x 2)
  have hyi : y (gapRedirect i) = x i := by
    unfold gapRedirect; split_ifs with h1 h2
    · subst h1; simp [y, tapeSet_apply]
    · subst h2; simp [y]
    · simp [y, tapeSet_apply, him1, hi0]
  have hrestore : ((copy (K := K) (bo := bo) 1 (-1)).seq
      ((copy (K := K) (bo := bo) 2 0).seq
        ((compute (.const (-1) (0 : K))).seq (compute (.const 0 (0 : K)))))).RunsTo
      (tapeSet (tapeSet y 1 0) 2 0) x pos pos lo hi 6 := by
    set z := tapeSet (tapeSet y 1 0) 2 0
    have r1 := runsTo_copy (K := K) (bo := bo) (by decide : (1 : ℤ) ≠ -1) z pos lo hi
      (by omega) (by omega)
    have hzm1 : z (-1) = x 1 := by simp [z, y, tapeSet_apply]
    rw [hzm1] at r1
    have r2 := runsTo_copy (K := K) (bo := bo) (by decide : (2 : ℤ) ≠ 0) (tapeSet z 1 (x 1))
      pos lo hi (by omega) (by omega)
    have hz0 : tapeSet z 1 (x 1) 0 = x 2 := by simp [z, y, tapeSet_apply]
    rw [hz0] at r2
    have r3 : (compute (bo := bo) (.const (-1) (0 : K))).RunsTo
        (tapeSet (tapeSet z 1 (x 1)) 2 (x 2))
        (tapeSet (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) (-1) 0) pos pos lo hi 1 := by
      simpa only [BSSCompOp.apply_const] using
        runsTo_compute (K := K) (bo := bo) (.const (-1) (0 : K))
          (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) pos lo hi
          (fun d hd => by simp only [BSSCompOp.coords_const,
            Finset.mem_singleton] at hd; subst hd; omega)
    have hback : tapeSet (tapeSet (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) (-1) 0) 0 0 = x := by
      ext d; simp only [z, y, tapeSet_apply]
      split_ifs with h0' hm1' h2' h1'
      · subst h0'; exact h0.symm
      · subst hm1'; exact hm1.symm
      · subst h2'; rfl
      · subst h1'; rfl
      · rfl
    have r4 : (compute (bo := bo) (.const 0 (0 : K))).RunsTo
        (tapeSet (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) (-1) 0) x pos pos lo hi 1 := by
      have hc := runsTo_compute (K := K) (bo := bo) (.const 0 (0 : K))
        (tapeSet (tapeSet (tapeSet z 1 (x 1)) 2 (x 2)) (-1) 0) pos lo hi
        (fun d hd => by simp only [BSSCompOp.coords_const,
          Finset.mem_singleton] at hd; subst hd; omega)
      rw [BSSCompOp.apply_const, hback] at hc
      exact hc
    exact r1.seq (r2.seq (r3.seq r4))
  have hiR : lo ≤ pos + gapRedirect i ∧ pos + gapRedirect i ≤ hi := by
    unfold gapRedirect; split_ifs <;> omega
  obtain ⟨t', ht', hbr⟩ := runsTo_iteEqConstScratch (gapRedirect_ne_one i) (gapRedirect_ne_two i)
    c _ _ (x := y) (by omega) hiR
    (fun heq => hrestore.seq (htrue (by rwa [hyi] at heq)))
    (fun hne => hrestore.seq (hfalse (by rwa [hyi] at hne)))
  exact ⟨4 + t', by omega, (hs1.seq hs2).seq hbr⟩

end GapComparisons

end Papers.arxiv_2502_12939
