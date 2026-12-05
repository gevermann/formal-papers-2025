module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02715.CycleClauseSystem

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Piece-Level Bounding-Box Geometry Engine for Theorem 4.4

Provides a fast, kernel-friendly `ℕ × ℕ` rectilinear piece representation (`LoopPiece`) with `O(1)`
bounding boxes for straight step-40 segments and small (`≤ 15`-point) clause-arm lists, together
with sound computable checkers for:

- **Cycle adjacency (`checkLoopCycle`, `checkLoopCycle_sound`)**: verifies that a list of
  `LoopPiece`s flattens to an even-length alternating green/blue cycle in `(ℕ × ℕ, L_∞)` at
  threshold `40 = 2 * δ` (`δ = 20`).
- **Loop disjointness (`checkTwoLoopsDisjoint`, `checkTwoLoopsDisjoint_sound`)**: verifies that
  every point of loop `A` is at $L_\infty$-distance `> 40` from every point of loop `B`.
- **Clause orange-square isolation (`checkOrangeHitsOnly`, `checkOrangeHitsOnly_sound`)**: verifies
  that an orange square `o` hits no green-blue adjacent pair outside a specified index list.
- **Local clause matching (`checkClause2Local`, `checkClause3Local`)**: verifies `B-O`, `G-O`, and
  all `2^k - 1` satisfying 3-way local permutations on a 2-arm or 3-arm clause gadget.
-/

public section

namespace Papers.arxiv_2503_02715

section NatLInftyBasics

/-- Kernel-fast Boolean test for $L_\infty$-distance `≤ 40` between points in `ℕ × ℕ`. -/
@[expose]
def nClose (p q : ℕ × ℕ) : Bool :=
  decide (p.1 ≤ q.1 + 40) && decide (q.1 ≤ p.1 + 40) &&
    decide (p.2 ≤ q.2 + 40) && decide (q.2 ≤ p.2 + 40)

/-- Bridge from `nClose` on `ℕ × ℕ` to `zLinf ≤ 40` on `ℤ × ℤ`. -/
theorem nClose_eq_true_iff (p q : ℕ × ℕ) :
    nClose p q = true ↔ zLinf ((p.1 : ℤ), (p.2 : ℤ)) ((q.1 : ℤ), (q.2 : ℤ)) ≤ 40 := by
  simp only [nClose, Bool.and_eq_true, decide_eq_true_eq, zLinf_le_iff, abs_le]
  omega

/-- Symmetry of `nClose`. -/
theorem nClose_symm (p q : ℕ × ℕ) : nClose p q = nClose q p := by
  rw [Bool.eq_iff_iff, nClose_eq_true_iff, nClose_eq_true_iff]
  simp only [zLinf_le_iff, abs_le]
  omega

/-- Translation invariance of `nClose` in `ℕ × ℕ`. -/
theorem nClose_shift (dx dy : ℕ) (p q : ℕ × ℕ) :
    nClose (p.1 + dx, p.2 + dy) (q.1 + dx, q.2 + dy) = nClose p q := by
  rw [Bool.eq_iff_iff, nClose_eq_true_iff, nClose_eq_true_iff]
  simp only [zLinf_le_iff, abs_le]
  omega

/-- Axis-aligned bounding box `[xmin, xmax] × [ymin, ymax]` in `ℕ × ℕ`. -/
@[ext] structure NBox where
  /-- Minimum `x`-coordinate. -/
  xmin : ℕ
  /-- Maximum `x`-coordinate. -/
  xmax : ℕ
  /-- Minimum `y`-coordinate. -/
  ymin : ℕ
  /-- Maximum `y`-coordinate. -/
  ymax : ℕ
  deriving DecidableEq

/-- Membership of a point `p : ℕ × ℕ` inside an `NBox`. -/
@[expose]
def NBox.contains (b : NBox) (p : ℕ × ℕ) : Prop :=
  b.xmin ≤ p.1 ∧ p.1 ≤ b.xmax ∧ b.ymin ≤ p.2 ∧ p.2 ≤ b.ymax

/-- Two bounding boxes are strictly separated by more than `40` in `x` or `y`. -/
@[expose]
def boxesFar (b₁ b₂ : NBox) : Bool :=
  decide (b₁.xmax + 40 < b₂.xmin) || decide (b₂.xmax + 40 < b₁.xmin) ||
    decide (b₁.ymax + 40 < b₂.ymin) || decide (b₂.ymax + 40 < b₁.ymin)

/-- A point `o` is strictly separated by more than `40` from a bounding box `b`. -/
@[expose]
def pointFarFromBox (o : ℕ × ℕ) (b : NBox) : Bool :=
  decide (o.1 + 40 < b.xmin) || decide (b.xmax + 40 < o.1) ||
    decide (o.2 + 40 < b.ymin) || decide (b.ymax + 40 < o.2)

/-- Soundness of `boxesFar`: points in far boxes satisfy `nClose p q = false`. -/
theorem nClose_false_of_boxesFar {b₁ b₂ : NBox} (hfar : boxesFar b₁ b₂ = true)
    {p q : ℕ × ℕ} (hp : b₁.contains p) (hq : b₂.contains q) :
    nClose p q = false := by
  simp only [boxesFar, Bool.or_eq_true, decide_eq_true_eq] at hfar
  rcases hp with ⟨h1, h2, h3, h4⟩
  rcases hq with ⟨h5, h6, h7, h8⟩
  rw [Bool.eq_false_iff]; intro hcl
  rw [nClose_eq_true_iff] at hcl
  simp only [zLinf_le_iff, abs_le] at hcl
  rcases hfar with ((hf | hf) | hf) | hf <;> omega

/-- Soundness of `pointFarFromBox`: a point far from box `b` is not within `40` of any point
in `b`. -/
theorem nClose_false_of_pointFarFromBox {o : ℕ × ℕ} {b : NBox}
    (hfar : pointFarFromBox o b = true) {p : ℕ × ℕ} (hp : b.contains p) :
    nClose p o = false := by
  have hb : boxesFar b ⟨o.1, o.1, o.2, o.2⟩ = true := by
    simp only [pointFarFromBox, boxesFar, Bool.or_eq_true, decide_eq_true_eq] at hfar ⊢
    tauto
  exact nClose_false_of_boxesFar hb hp ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

/-- Shift an `NBox` by `(dx, dy)`. -/
@[expose]
def NBox.shift (b : NBox) (dx dy : ℕ) : NBox :=
  ⟨b.xmin + dx, b.xmax + dx, b.ymin + dy, b.ymax + dy⟩

/-- Translation preserves `NBox.contains`. -/
theorem NBox.contains_shift {b : NBox} {p : ℕ × ℕ} (h : b.contains p) (dx dy : ℕ) :
    (b.shift dx dy).contains (p.1 + dx, p.2 + dy) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  dsimp only [NBox.contains, NBox.shift]
  exact ⟨by omega, by omega, by omega, by omega⟩

end NatLInftyBasics

section LoopPieces

/-- Cardinal axis direction for straight step-40 segments. -/
inductive SegDir where
  /-- Positive `x` (`+40, 0`). -/
  | east
  /-- Negative `x` (`-40, 0`). -/
  | west
  /-- Positive `y` (`0, +40`). -/
  | north
  /-- Negative `y` (`0, -40`). -/
  | south
  deriving DecidableEq

/-- Step `k` positions of length `40` from `(x0, y0)` along direction `dir`. -/
@[expose]
def segPoint (x0 y0 : ℕ) (dir : SegDir) (k : ℕ) : ℕ × ℕ :=
  match dir with
  | .east => (x0 + 40 * k, y0)
  | .west => (x0 - 40 * k, y0)
  | .north => (x0, y0 + 40 * k)
  | .south => (x0, y0 - 40 * k)

/-- A structured piece of a variable cycle: either a straight step-40 segment of length `n` or an
explicit small point list (`≤ 15` points, e.g. a clause arm). -/
inductive LoopPiece where
  /-- Straight step-40 segment starting at `(x0, y0)` in direction `dir` of `n` points. -/
  | seg (x0 y0 : ℕ) (dir : SegDir) (n : ℕ)
  /-- Explicit finite point list (for clause arms). -/
  | pts (L : List (ℕ × ℕ))
  deriving DecidableEq

/-- Number of points in a `LoopPiece`. -/
@[expose]
def LoopPiece.len : LoopPiece → ℕ
  | .seg _ _ _ n => n
  | .pts L => L.length

/-- Point at local index `k` of a `LoopPiece`. -/
@[expose]
def LoopPiece.getPt : LoopPiece → ℕ → ℕ × ℕ
  | .seg x0 y0 dir _, k => segPoint x0 y0 dir k
  | .pts L, k => L.getD k (0, 0)

/-- Expand a `LoopPiece` into its list of points in `ℕ × ℕ`. -/
@[expose]
def LoopPiece.toList : LoopPiece → List (ℕ × ℕ)
  | .seg x0 y0 dir n => (List.range n).map (segPoint x0 y0 dir)
  | .pts L => L

private lemma length_toList (P : LoopPiece) : P.toList.length = P.len := by
  cases P <;> simp [LoopPiece.toList, LoopPiece.len]

private lemma getElem_toList (P : LoopPiece) (k : ℕ) (hk : k < P.len) :
    P.toList[k]'(by rw [length_toList]; exact hk) = P.getPt k := by
  cases P with
  | seg x0 y0 dir n =>
    simp [LoopPiece.toList, LoopPiece.getPt, LoopPiece.len] at hk ⊢
  | pts L =>
    simp only [LoopPiece.toList, LoopPiece.getPt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
    rfl

/-- Compute the bounding box of a nonempty point list. -/
@[expose]
def ptsBBox : List (ℕ × ℕ) → NBox
  | [] => ⟨0, 0, 0, 0⟩
  | [p] => ⟨p.1, p.1, p.2, p.2⟩
  | p :: t =>
    let b := ptsBBox t
    ⟨min p.1 b.xmin, max p.1 b.xmax, min p.2 b.ymin, max p.2 b.ymax⟩

private lemma mem_ptsBBox : ∀ (L : List (ℕ × ℕ)) (p : ℕ × ℕ), p ∈ L → (ptsBBox L).contains p := by
  intro L
  induction L with
  | nil => intro p hp; cases hp
  | cons a t ih =>
    intro p hp
    cases t with
    | nil =>
      simp only [List.mem_singleton] at hp; subst hp
      exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    | cons b t' =>
      rcases List.mem_cons.mp hp with rfl | hmem
      · refine ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih p hmem
        exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _),
          le_trans (min_le_right _ _) h3, le_trans h4 (le_max_right _ _)⟩

/-- `O(1)` bounding box for a `LoopPiece` (assuming `40 * (n - 1) ≤ x0` for `.west` and
`40 * (n - 1) ≤ y0` for `.south`, checked by `checkPieceValid`). -/
@[expose]
def LoopPiece.bbox : LoopPiece → NBox
  | .seg x0 y0 .east n => ⟨x0, x0 + 40 * (n - 1), y0, y0⟩
  | .seg x0 y0 .west n => ⟨x0 - 40 * (n - 1), x0, y0, y0⟩
  | .seg x0 y0 .north n => ⟨x0, x0, y0, y0 + 40 * (n - 1)⟩
  | .seg x0 y0 .south n => ⟨x0, x0, y0 - 40 * (n - 1), y0⟩
  | .pts L => ptsBBox L

/-- Check that a `LoopPiece` is nonempty, does not underflow `ℕ` on `.west`/`.south`, and satisfies
the intra-piece alternating path condition. -/
@[expose]
def checkPieceValid : LoopPiece → Bool
  | .seg x0 y0 dir n =>
    decide (1 ≤ n) &&
    match dir with
    | .west => decide (40 * (n - 1) ≤ x0)
    | .south => decide (40 * (n - 1) ≤ y0)
    | _ => true
  | .pts L =>
    decide (1 ≤ L.length) &&
    (List.range L.length).all fun i ↦
      (List.range L.length).all fun j ↦
        if decide (i < j) && (j - i) % 2 == 1 then
          nClose (L.getD i (0, 0)) (L.getD j (0, 0)) == decide (i + 1 = j)
        else true

/-- Every point of a valid `LoopPiece` lies in `P.bbox`. -/
theorem LoopPiece.mem_bbox {P : LoopPiece} (hv : checkPieceValid P =
    true) {k : ℕ} (hk : k < P.len) :
    P.bbox.contains (P.getPt k) := by
  cases P with
  | seg x0 y0 dir n =>
    simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [LoopPiece.len] at hk
    cases dir <;> simp only [LoopPiece.bbox, LoopPiece.getPt, segPoint, NBox.contains] at hv ⊢ <;>
      omega
  | pts L =>
    have hmem : L.getD k (0, 0) ∈ L := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.getElem_mem hk
    exact mem_ptsBBox L _ hmem

/-- Intra-piece soundness of `checkPieceValid`: for opposite-parity indices `i < j < P.len`,
`nClose (P.getPt i) (P.getPt j) = true ↔ i + 1 = j`. -/
theorem checkPieceValid_intra {P : LoopPiece} (hv : checkPieceValid P = true)
    {i j : ℕ} (hi : i < P.len) (hj : j < P.len) (hij : i < j) (hpar : (j - i) % 2 = 1) :
    nClose (P.getPt i) (P.getPt j) = true ↔ i + 1 = j := by
  cases P with
  | seg x0 y0 dir n =>
    simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [LoopPiece.len] at hi hj
    rw [nClose_eq_true_iff]
    cases dir <;>
      simp only [LoopPiece.getPt, segPoint, zLinf_le_iff, abs_le, decide_eq_true_eq] at hv ⊢ <;>
      omega
  | pts L =>
    simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hv
    have h := hv.2 i hi j hj
    simp only [hij, hpar, beq_self_eq_true, and_self, ↓reduceIte, beq_iff_eq] at h
    simp only [LoopPiece.getPt, h, decide_eq_true_eq]

/-- Drop the last `3` points of a `.seg` piece (empty `Option.none` if `n ≤ 3`). -/
@[expose]
def segTrimEnd3 (x0 y0 : ℕ) (dir : SegDir) (n : ℕ) : Option NBox :=
  if n ≤ 3 then none else some (LoopPiece.seg x0 y0 dir (n - 3)).bbox

/-- Drop the first `3` points of a `.seg` piece (empty `Option.none` if `n ≤ 3`). -/
@[expose]
def segTrimStart3 (x0 y0 : ℕ) (dir : SegDir) (n : ℕ) : Option NBox :=
  if n ≤ 3 then none
  else
    let p3 := segPoint x0 y0 dir 3
    some (LoopPiece.seg p3.1 p3.2 dir (n - 3)).bbox

/-- Return `true` if `ob` is `none` or strictly separated from `b` by `boxesFar`. -/
@[expose]
def optBoxFar (ob : Option NBox) (b : NBox) : Bool :=
  match ob with
  | none => true
  | some b₁ => boxesFar b₁ b

/-- Check boundary adjacency between consecutive pieces `P` followed by `Q` along a cycle.
For any `seg` piece, trims the core away via `optBoxFar` and checks only the last/first 3 points;
for a `pts` piece (length `≤ 15`), checks all its points against the boundary window of the
neighbor. -/
@[expose]
def checkAdjPair (P Q : LoopPiece) : Bool :=
  let coreOk : Bool :=
    match P, Q with
    | .seg x0 y0 dir n, .seg x1 y1 dir1 n1 =>
      optBoxFar (segTrimEnd3 x0 y0 dir n) Q.bbox &&
      optBoxFar (segTrimStart3 x1 y1 dir1 n1) P.bbox
    | .seg x0 y0 dir n, .pts _ =>
      optBoxFar (segTrimEnd3 x0 y0 dir n) Q.bbox
    | .pts _, .seg x1 y1 dir1 n1 =>
      optBoxFar (segTrimStart3 x1 y1 dir1 n1) P.bbox
    | .pts _, .pts _ => true
  let iStart := match P with | .seg _ _ _ n => n - 3 | .pts _ => 0
  let jBound := match Q with | .seg _ _ _ n => min 3 n | .pts L => L.length
  let winOk : Bool :=
    (List.range (P.len - iStart)).all fun di ↦
      let i := iStart + di
      (List.range jBound).all fun j ↦
        if (P.len - 1 - i + j) % 2 == 0 then
          nClose (P.getPt i) (Q.getPt j) == decide (i + 1 = P.len ∧ j = 0)
        else true
  coreOk && winOk

/-- Soundness of `checkAdjPair`: for opposite-parity indices `(i, j)` across consecutive pieces
`P` followed by `Q` (meaning `(P.len - 1 - i + j) % 2 = 0`), `nClose (P.getPt i) (Q.getPt j) = true`
iff `i + 1 = P.len ∧ j = 0`. -/
theorem checkAdjPair_sound {P Q : LoopPiece} (hvP : checkPieceValid P = true)
    (hvQ : checkPieceValid Q = true) (hadj : checkAdjPair P Q = true)
    {i j : ℕ} (hi : i < P.len) (hj : j < Q.len) (hpar : (P.len - 1 - i + j) % 2 = 0) :
    nClose (P.getPt i) (Q.getPt j) = true ↔ i + 1 = P.len ∧ j = 0 := by
  simp only [checkAdjPair, Bool.and_eq_true] at hadj
  obtain ⟨hcore, hwin⟩ := hadj
  have hmemP := LoopPiece.mem_bbox hvP hi
  have hmemQ := LoopPiece.mem_bbox hvQ hj
  have hwin' : ∀ (iStart jBound : ℕ),
      iStart = (match (generalizing := false) P with | .seg _ _ _ n => n - 3 | .pts _ => 0) →
      jBound = (match (generalizing := false) Q with
        | .seg _ _ _ n => min 3 n | .pts L => L.length) →
      iStart ≤ i → j < jBound →
      (nClose (P.getPt i) (Q.getPt j) = true ↔ i + 1 = P.len ∧ j = 0) := by
    intro iStart jBound hiS hjB hleI hltJ
    simp only [List.all_eq_true, List.mem_range] at hwin
    have h := hwin (i - iStart) (by omega) j (by rw [← hjB]; exact hltJ)
    have hiEq :
        (match (generalizing := false) P with | .seg _ _ _ n => n - 3 | .pts _ => 0) +
          (i - iStart) = i := by omega
    rw [hiEq] at h
    simp only [hpar, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
    simp only [h, decide_eq_true_eq]
  cases P with
  | pts L₁ =>
    cases Q with
    | pts L₂ =>
      exact hwin' 0 L₂.length rfl rfl (Nat.zero_le _) hj
    | seg x1 y1 dir1 n1 =>
      by_cases hj3 : j < min 3 n1
      · exact hwin' 0 (min 3 n1) rfl rfl (Nat.zero_le _) hj3
      · have hn3 : ¬ (n1 ≤ 3) := by simp [LoopPiece.len] at hj; omega
        have hbox : boxesFar (LoopPiece.seg (segPoint x1 y1 dir1 3).1 (segPoint x1 y1 dir1 3).2
            dir1 (n1 - 3)).bbox (LoopPiece.pts L₁).bbox = true := by
          simpa [segTrimStart3, optBoxFar, hn3] using hcore
        have hj_ge : 3 ≤ j := by simp [LoopPiece.len] at hj; omega
        have hQ_sub : (LoopPiece.seg (segPoint x1 y1 dir1 3).1 (segPoint x1 y1 dir1 3).2
            dir1 (n1 - 3)).bbox.contains (segPoint x1 y1 dir1 j) := by
          simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvQ
          simp only [LoopPiece.len] at hj
          cases dir1 <;>
            simp only [LoopPiece.bbox, segPoint, NBox.contains, decide_eq_true_eq] at hvQ ⊢ <;>
            omega
        have hf := nClose_false_of_boxesFar hbox hQ_sub hmemP
        rw [nClose_symm] at hf
        change nClose ((LoopPiece.pts L₁).getPt i) (segPoint x1 y1 dir1 j) = true ↔ _
        rw [hf]
        simp only [Bool.false_eq_true, false_iff]
        intro h; omega
  | seg x0 y0 dir0 n0 =>
    by_cases hi3 : n0 - 3 ≤ i
    · cases Q with
      | pts L₂ =>
        exact hwin' (n0 - 3) L₂.length rfl rfl hi3 hj
      | seg x1 y1 dir1 n1 =>
        by_cases hj3 : j < min 3 n1
        · exact hwin' (n0 - 3) (min 3 n1) rfl rfl hi3 hj3
        · have hn3 : ¬ (n1 ≤ 3) := by simp [LoopPiece.len] at hj; omega
          have hbox : boxesFar (LoopPiece.seg (segPoint x1 y1 dir1 3).1 (segPoint x1 y1 dir1 3).2
              dir1 (n1 - 3)).bbox (LoopPiece.seg x0 y0 dir0 n0).bbox = true := by
            simp only [Bool.and_eq_true, segTrimStart3, optBoxFar, hn3, ↓reduceIte] at hcore
            exact hcore.2
          have hj_ge : 3 ≤ j := by simp [LoopPiece.len] at hj; omega
          have hQ_sub : (LoopPiece.seg (segPoint x1 y1 dir1 3).1 (segPoint x1 y1 dir1 3).2
              dir1 (n1 - 3)).bbox.contains (segPoint x1 y1 dir1 j) := by
            simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvQ
            simp only [LoopPiece.len] at hj
            cases dir1 <;>
              simp only [LoopPiece.bbox, segPoint, NBox.contains, decide_eq_true_eq] at hvQ ⊢ <;>
              omega
          have hf := nClose_false_of_boxesFar hbox hQ_sub hmemP
          rw [nClose_symm] at hf
          change nClose ((LoopPiece.seg x0 y0 dir0 n0).getPt i) (segPoint x1 y1 dir1 j) = true ↔ _
          rw [hf]
          simp only [Bool.false_eq_true, false_iff]
          intro h; omega
    · have hn3 : ¬ (n0 ≤ 3) := by omega
      have hbox : boxesFar (LoopPiece.seg x0 y0 dir0 (n0 - 3)).bbox Q.bbox = true := by
        cases Q <;> simp only [Bool.and_eq_true, segTrimEnd3, optBoxFar, hn3, ↓reduceIte] at hcore
        · exact hcore.1
        · exact hcore
      have hP_sub : (LoopPiece.seg x0 y0 dir0 (n0 - 3)).bbox.contains (segPoint x0 y0 dir0 i) := by
        simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvP
        cases dir0 <;>
          simp only [LoopPiece.bbox, segPoint, NBox.contains, decide_eq_true_eq] at hvP ⊢ <;>
          omega
      have hf := nClose_false_of_boxesFar hbox hP_sub hmemQ
      change nClose (segPoint x0 y0 dir0 i) (Q.getPt j) = true ↔ _
      rw [hf]
      simp only [Bool.false_eq_true, false_iff, LoopPiece.len]
      intro h; omega

/-- Full cycle checker for a list `ps : List LoopPiece` of length `≥ 3`: checks every piece is
valid, total length is even (`≥ 4`), non-adjacent pieces satisfy `boxesFar`, and adjacent pieces
(including wrap-around) satisfy `checkAdjPair`. -/
@[expose]
def checkLoopCycle (ps : List LoopPiece) : Bool :=
  let total := (ps.map LoopPiece.len).sum
  decide (3 ≤ ps.length) && decide (4 ≤ total) && decide (total % 2 = 0) &&
  ps.all checkPieceValid &&
  (List.range ps.length).all fun i ↦
    (List.range ps.length).all fun j ↦
      if i < j then
        if j = i + 1 then
          checkAdjPair (ps.getD i (.pts [])) (ps.getD j (.pts []))
        else if i = 0 ∧ j + 1 = ps.length then
          checkAdjPair (ps.getD j (.pts [])) (ps.getD i (.pts []))
        else
          boxesFar (ps.getD i (.pts [])).bbox (ps.getD j (.pts [])).bbox
      else true

/-- Flatten a list of `LoopPiece`s into its point list. -/
@[expose]
def flattenPieces (ps : List LoopPiece) : List (ℕ × ℕ) :=
  ps.flatMap LoopPiece.toList

/-- Total length of `flattenPieces ps`. -/
theorem length_flattenPieces (ps : List LoopPiece) :
    (flattenPieces ps).length = (ps.map LoopPiece.len).sum := by
  rw [flattenPieces, List.length_flatMap]
  congr 1
  exact List.map_congr_left fun P _ ↦ length_toList P

/-- Starting global offset of piece `i` inside `flattenPieces ps`. -/
@[expose]
def pieceOffset (ps : List LoopPiece) (i : ℕ) : ℕ :=
  ((ps.take i).map LoopPiece.len).sum

private lemma pieceOffset_succ (ps : List LoopPiece) {i : ℕ} (hi : i < ps.length) :
    pieceOffset ps (i + 1) = pieceOffset ps i + (ps[i]'hi).len := by
  simp only [pieceOffset, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

private lemma pieceOffset_mono (ps : List LoopPiece) {i j : ℕ} (hij : i ≤ j) :
    pieceOffset ps i ≤ pieceOffset ps j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    by_cases hlt : i + d < ps.length
    · rw [← Nat.add_assoc, pieceOffset_succ ps hlt]; omega
    · have hge : ps.length ≤ i + d := by omega
      have heq : pieceOffset ps (i + (d + 1)) = pieceOffset ps (i + d) := by
        simp only [pieceOffset, List.take_of_length_le hge,
          List.take_of_length_le (by omega : ps.length ≤ i + (d + 1))]
      rw [heq]; exact ih (Nat.le_add_right i d)

private lemma decompose_flattenPieces :
    ∀ (ps : List LoopPiece) (idx : ℕ) (hidx : idx < (flattenPieces ps).length),
      ∃ (i : ℕ) (hi : i < ps.length) (l : ℕ) (_ : l < (ps[i]'hi).len),
        idx = pieceOffset ps i + l ∧
        (flattenPieces ps)[idx]'hidx = (ps[i]'hi).getPt l := by
  intro ps
  induction ps with
  | nil => intro idx hidx; simp [flattenPieces] at hidx
  | cons P t ih =>
    intro idx hidx
    simp only [flattenPieces, List.flatMap_cons] at hidx ⊢
    by_cases hlt : idx < P.toList.length
    · refine ⟨0, Nat.zero_lt_succ _, idx, by rwa [length_toList] at hlt, by simp [pieceOffset], ?_⟩
      rw [List.getElem_append_left hlt]
      exact getElem_toList P idx (by rwa [length_toList] at hlt)
    · have hge : P.toList.length ≤ idx := by omega
      have hsub : idx - P.toList.length < (flattenPieces t).length := by
        simp only [List.length_append] at hidx
        rw [flattenPieces]; omega
      obtain ⟨i, hi, l, hl, hoff, hget⟩ := ih (idx - P.toList.length) hsub
      refine ⟨i + 1, Nat.succ_lt_succ hi, l, hl, ?_, ?_⟩
      · simp only [pieceOffset, List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [length_toList] at hge hoff
        dsimp only [pieceOffset] at hoff
        omega
      · rw [List.getElem_append_right hge]
        simpa [flattenPieces] using hget

/-- **Main cycle soundness theorem**: if `checkLoopCycle ps = true`, then `L := flattenPieces ps`
has even length `2 * m` (`m ≥ 2`), and opposite-parity indices `(2*r₁, 2*r₂ + 1)` satisfy
`nClose L[2*r₁] L[2*r₂+1] = true` iff `r₁ = r₂ ∨ r₁ = (r₂ + 1) % m`. -/
theorem checkLoopCycle_sound {ps : List LoopPiece} (hchk : checkLoopCycle ps = true) :
    let L := flattenPieces ps
    4 ≤ L.length ∧ L.length % 2 = 0 ∧
    ∀ (r₁ r₂ : ℕ) (h1 : 2 * r₁ < L.length) (h2 : 2 * r₂ + 1 < L.length),
      nClose (L[2 * r₁]'h1) (L[2 * r₂ + 1]'h2) = true ↔
        r₁ = r₂ ∨ r₁ = (r₂ + 1) % (L.length / 2) := by
  simp only [checkLoopCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  rcases hchk with ⟨⟨⟨⟨hlen3, htot4⟩, htotEven⟩, hallV⟩, hallPairs⟩
  have hLlen : (flattenPieces ps).length = (ps.map LoopPiece.len).sum := length_flattenPieces ps
  refine ⟨by omega, by omega, fun r₁ r₂ h1 h2 ↦ ?_⟩
  have hmain : ∀ (a b : ℕ) (ha : a < (flattenPieces ps).length)
    (hb : b < (flattenPieces ps).length),
      a < b → (b - a) % 2 = 1 →
      (nClose ((flattenPieces ps)[a]'ha) ((flattenPieces ps)[b]'hb) = true ↔
        a + 1 = b ∨ (a = 0 ∧ b + 1 = (flattenPieces ps).length)) := by
    intro a b ha hb hab hpar
    obtain ⟨i₁, hi₁, l₁, hl₁, ha_eq, ha_pt⟩ := decompose_flattenPieces ps a ha
    obtain ⟨i₂, hi₂, l₂, hl₂, hb_eq, hb_pt⟩ := decompose_flattenPieces ps b hb
    rw [ha_pt, hb_pt]
    have hv1 : checkPieceValid (ps[i₁]'hi₁) = true := hallV _ (List.getElem_mem hi₁)
    have hv2 : checkPieceValid (ps[i₂]'hi₂) = true := hallV _ (List.getElem_mem hi₂)
    have hi_le : i₁ ≤ i₂ := by
      by_contra hgt
      have hsucc : i₂ + 1 ≤ i₁ := by omega
      have hmo := pieceOffset_mono ps hsucc
      rw [pieceOffset_succ ps hi₂] at hmo
      omega
    have hgetD : ∀ (k : ℕ) (hk : k < ps.length), ps.getD k (.pts []) = ps[k]'hk := fun k hk ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    by_cases heq : i₁ = i₂
    · subst heq
      have hl12 : l₁ < l₂ := by omega
      have hlpar : (l₂ - l₁) % 2 = 1 := by omega
      rw [checkPieceValid_intra hv1 hl₁ hl₂ hl12 hlpar]
      have hnot_wrap : ¬ (a = 0 ∧ b + 1 = (flattenPieces ps).length) := by
        rintro ⟨ha0, hb_end⟩
        have hlen_ge : pieceOffset ps (i₁ + 1) ≤ (flattenPieces ps).length := by
          have := pieceOffset_mono ps (Nat.succ_le_of_lt hi₁)
          simpa [pieceOffset, hLlen] using this
        have hpos_other : 1 ≤ (flattenPieces ps).length - (ps[i₁]'hi₁).len := by
          -- since ps.length ≥ 3 and every piece has len ≥ 1
          have h0 : 0 < ps.length := by omega
          have h_all1 : ∀ P ∈ ps, 1 ≤ P.len := fun P hP ↦ by
            have hvP := hallV P hP
            cases P with
            | seg _ _ _ n =>
              simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvP; exact hvP.1
            | pts L =>
              simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvP; exact hvP.1
          have hsum_ge : ps.length ≤ (ps.map LoopPiece.len).sum := by
            clear * - h_all1
            induction ps with
            | nil => simp
            | cons x xs ih =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have hx := h_all1 x List.mem_cons_self
              have hxs := ih fun y hy ↦ h_all1 y (List.mem_cons_of_mem x hy)
              omega
          have hother : ∃ j : ℕ, ∃ hj : j < ps.length, j ≠ i₁ := by
            by_cases h0i : i₁ = 0
            · exact ⟨1, by omega, by omega⟩
            · exact ⟨0, by omega, by omega⟩
          obtain ⟨j, hj, hji⟩ := hother
          have hsum_split : (ps[i₁]'hi₁).len + (ps[j]'hj).len ≤ (ps.map LoopPiece.len).sum := by
            have hnodup : ({i₁, j} : Finset ℕ).sum
                (fun k ↦ if hk : k < ps.length then (ps[k]'hk).len else 0) ≤
                (Finset.range ps.length).sum
                  (fun k ↦ if hk : k < ps.length then (ps[k]'hk).len else 0) :=
              Finset.sum_le_sum_of_subset fun k hk ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
                rcases hk with rfl | rfl <;> assumption
            rw [Finset.sum_pair hji.symm] at hnodup
            have hrange_sum : (Finset.range ps.length).sum
                (fun k ↦ if hk : k < ps.length then (ps[k]'hk).len else 0) =
                (ps.map LoopPiece.len).sum := by
              clear * -
              induction ps with
              | nil => simp
              | cons x xs ih =>
                conv_lhs =>
                  rw [show Finset.range (x :: xs).length = Finset.range (xs.length + 1) from rfl,
                    Finset.sum_range_succ']
                simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
                  Nat.succ_lt_succ_iff, List.getElem_cons_succ, List.map_cons, List.sum_cons,
                  ih, add_comm]
            rw [hrange_sum] at hnodup
            simpa [hi₁, hj] using hnodup
          have hj1 := h_all1 (ps[j]'hj) (List.getElem_mem hj)
          omega
        have h1 : b + 1 ≤ pieceOffset ps i₁ + (ps[i₁]'hi₁).len := by omega
        have h0 : pieceOffset ps i₁ = 0 := by omega
        omega
      simp only [hnot_wrap, or_false]
      omega
    · have hilt : i₁ < i₂ := by omega
      have hpair := hallPairs i₁ hi₁ i₂ hi₂
      simp only [hilt, ↓reduceIte, hgetD i₁ hi₁, hgetD i₂ hi₂] at hpair
      by_cases hconsec : i₂ = i₁ + 1
      · subst hconsec
        simp only [↓reduceIte] at hpair
        have hb_off : pieceOffset ps (i₁ + 1) = pieceOffset ps i₁ + (ps[i₁]'hi₁).len :=
          pieceOffset_succ ps hi₁
        have hlpar : ((ps[i₁]'hi₁).len - 1 - l₁ + l₂) % 2 = 0 := by omega
        rw [checkAdjPair_sound hv1 hv2 hpair hl₁ hl₂ hlpar]
        have hnot_wrap : ¬ (a = 0 ∧ b + 1 = (flattenPieces ps).length) := by
          rintro ⟨ha0, hb_end⟩
          have hlast : i₁ + 2 < ps.length ∨ 0 < i₁ := by omega
          have h_all1 : ∀ P ∈ ps, 1 ≤ P.len := fun P hP ↦ by
            have hvP := hallV P hP
            cases P with
            | seg _ _ _ n =>
              simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvP; exact hvP.1
            | pts L =>
              simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvP; exact hvP.1
          rcases hlast with hlt2 | hgt0
          · have h1 := pieceOffset_succ ps hi₂
            rw [show i₁ + 1 + 1 = i₁ + 2 from rfl] at h1
            have h3 := pieceOffset_succ ps hlt2
            rw [show i₁ + 2 + 1 = i₁ + 3 from rfl] at h3
            have h4 : pieceOffset ps (i₁ + 3) ≤ (flattenPieces ps).length := by
              simpa [pieceOffset, hLlen] using pieceOffset_mono ps (by omega : i₁ + 3 ≤ ps.length)
            have hlen3' := h_all1 (ps[i₁ + 2]'hlt2) (List.getElem_mem hlt2)
            omega
          · have h0 := pieceOffset_mono ps (by omega : 1 ≤ i₁)
            have h1 := pieceOffset_succ ps (by omega : 0 < ps.length)
            have hlen0 := h_all1 (ps[0]'(by omega)) (List.getElem_mem (by omega))
            have h0_eq : pieceOffset ps 0 = 0 := rfl
            rw [h0_eq, zero_add] at h1
            omega
        simp only [hnot_wrap, or_false]
        omega
      · simp only [hconsec, ↓reduceIte] at hpair
        have hnot_consec_idx : a + 1 ≠ b := by
          have h1 := pieceOffset_succ ps hi₁
          have h3 := pieceOffset_succ ps (by omega : i₁ + 1 < ps.length)
          rw [show i₁ + 1 + 1 = i₁ + 2 from rfl] at h3
          have h4 := pieceOffset_mono ps (by omega : i₁ + 2 ≤ i₂)
          have hv_mid := hallV (ps[i₁ + 1]'(by omega)) (List.getElem_mem (by omega))
          have hmid1 : 1 ≤ (ps[i₁ + 1]'(by omega)).len := by
            cases hpm : ps[i₁ + 1]'(by omega) with
            | seg _ _ _ n =>
              rw [hpm] at hv_mid
              simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hv_mid
              exact hv_mid.1
            | pts L =>
              rw [hpm] at hv_mid
              simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hv_mid
              exact hv_mid.1
          omega
        by_cases hwrap : i₁ = 0 ∧ i₂ + 1 = ps.length
        · obtain ⟨hi1_eq, hi2_eq⟩ := hwrap
          subst hi1_eq
          simp only [hi2_eq, and_self, ↓reduceIte] at hpair
          have hoff0 : pieceOffset ps 0 = 0 := rfl
          have hoff_last : pieceOffset ps i₂ + (ps[i₂]'hi₂).len = (flattenPieces ps).length := by
            have := pieceOffset_succ ps hi₂
            rw [hi2_eq] at this
            simpa [pieceOffset, hLlen] using this.symm
          have hlpar : ((ps[i₂]'hi₂).len - 1 - l₂ + l₁) % 2 = 0 := by omega
          rw [nClose_symm, checkAdjPair_sound hv2 hv1 hpair hl₂ hl₁ hlpar]
          simp only [hnot_consec_idx, false_or]
          omega
        · simp only [hwrap, ↓reduceIte] at hpair
          have hf := nClose_false_of_boxesFar hpair (LoopPiece.mem_bbox hv1 hl₁)
            (LoopPiece.mem_bbox hv2 hl₂)
          rw [hf]
          have hnot_wrap : ¬ (a = 0 ∧ b + 1 = (flattenPieces ps).length) := by
            rintro ⟨ha0, hb_end⟩
            have h_all1 : ∀ P ∈ ps, 1 ≤ P.len := fun P hP ↦ by
              have hvP := hallV P hP
              cases P with
              | seg _ _ _ n =>
                simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvP
                exact hvP.1
              | pts L =>
                simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvP
                exact hvP.1
            have hi1_0 : i₁ = 0 := by
              by_contra hne0
              have h0 := pieceOffset_mono ps (by omega : 1 ≤ i₁)
              have h1 := pieceOffset_succ ps (by omega : 0 < ps.length)
              have hlen0 := h_all1 (ps[0]'(by omega)) (List.getElem_mem (by omega))
              have h0_eq : pieceOffset ps 0 = 0 := rfl
              rw [h0_eq, zero_add] at h1
              omega
            have hi2_last : i₂ + 1 = ps.length := by
              by_contra hnel
              have h1 := pieceOffset_succ ps hi₂
              have h2 := pieceOffset_succ ps (by omega : i₂ + 1 < ps.length)
              rw [show i₂ + 1 + 1 = i₂ + 2 from rfl] at h2
              have h3 : pieceOffset ps (i₂ + 2) ≤ (flattenPieces ps).length := by
                simpa [pieceOffset, hLlen] using
                  pieceOffset_mono ps (by omega : i₂ + 2 ≤ ps.length)
              have hlen_n := h_all1 (ps[i₂ + 1]'(by omega)) (List.getElem_mem (by omega))
              omega
            exact hwrap ⟨hi1_0, hi2_last⟩
          simp [hnot_consec_idx, hnot_wrap]
  by_cases hle : 2 * r₁ < 2 * r₂ + 1
  · rw [hmain (2 * r₁) (2 * r₂ + 1) h1 h2 hle (by omega)]
    have hm : 2 ≤ (flattenPieces ps).length / 2 := by omega
    have hr1 : r₁ < (flattenPieces ps).length / 2 := by omega
    have hr2 : r₂ < (flattenPieces ps).length / 2 := by omega
    constructor
    · rintro (h | ⟨h0, hend⟩)
      · left; omega
      · right
        have hr2_end : r₂ + 1 = (flattenPieces ps).length / 2 := by omega
        rw [hr2_end, Nat.mod_self]; omega
    · rintro (rfl | hmod)
      · left; omega
      · right
        rcases lt_or_eq_of_le (show r₂ + 1 ≤ (flattenPieces ps).length / 2 by omega) with
            hlt' | heq'
        · rw [Nat.mod_eq_of_lt hlt'] at hmod; omega
        · rw [heq', Nat.mod_self] at hmod; omega
  · have hgt : 2 * r₂ + 1 < 2 * r₁ := by omega
    rw [nClose_symm, hmain (2 * r₂ + 1) (2 * r₁) h2 h1 hgt (by omega)]
    have hr2 : r₂ < (flattenPieces ps).length / 2 := by omega
    constructor
    · rintro (h | ⟨h0, _⟩)
      · right
        have hlt' : r₂ + 1 < (flattenPieces ps).length / 2 := by omega
        rw [Nat.mod_eq_of_lt hlt']; omega
      · omega
    · rintro (rfl | hmod)
      · omega
      · left
        rcases lt_or_eq_of_le (show r₂ + 1 ≤ (flattenPieces ps).length / 2 by omega) with
            hlt' | heq'
        · rw [Nat.mod_eq_of_lt hlt'] at hmod; omega
        · rw [heq', Nat.mod_self] at hmod; omega

/-- Compute the global bounding box of a list of `LoopPiece`s. -/
@[expose]
def loopBBox : List LoopPiece → NBox
  | [] => ⟨0, 0, 0, 0⟩
  | [P] => P.bbox
  | P :: t =>
    let b := loopBBox t
    ⟨min P.bbox.xmin b.xmin, max P.bbox.xmax b.xmax,
     min P.bbox.ymin b.ymin, max P.bbox.ymax b.ymax⟩

/-- Every point in `flattenPieces ps` (with valid pieces) lies in `loopBBox ps`. -/
theorem mem_loopBBox {ps : List LoopPiece} (hv : ps.all checkPieceValid = true)
    {i : ℕ} (hi : i < (flattenPieces ps).length) :
    (loopBBox ps).contains ((flattenPieces ps)[i]'hi) := by
  obtain ⟨pi, hpi, l, hl, _, heq⟩ := decompose_flattenPieces ps i hi
  rw [heq]
  simp only [List.all_eq_true] at hv
  have hmem := LoopPiece.mem_bbox (hv _ (List.getElem_mem hpi)) hl
  have hsub : ∀ (L : List LoopPiece) (P : LoopPiece), P ∈ L →
      ∀ q, P.bbox.contains q → (loopBBox L).contains q := by
    intro L
    induction L with
    | nil => intro _ h; cases h
    | cons a t ih =>
      intro P hP q hq
      cases t with
      | nil =>
        simp only [List.mem_singleton] at hP; subst hP; exact hq
      | cons b t' =>
        rcases List.mem_cons.mp hP with rfl | hmem'
        · rcases hq with ⟨h1, h2, h3, h4⟩
          exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_left _ _),
            le_trans (min_le_left _ _) h3, le_trans h4 (le_max_left _ _)⟩
        · obtain ⟨h1, h2, h3, h4⟩ := ih P hmem' q hq
          exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _),
            le_trans (min_le_right _ _) h3, le_trans h4 (le_max_right _ _)⟩
  exact hsub ps (ps[pi]'hpi) (List.getElem_mem hpi) _ hmem

/-- Check that two lists of `LoopPiece`s are pairwise disjoint at threshold `40`: either their
global bounding boxes are far, or every pair `(P, Q)` satisfies `boxesFar` or both are small
`.pts` lists with pairwise `nClose = false`. -/
@[expose]
def checkTwoLoopsDisjoint (ps₁ ps₂ : List LoopPiece) : Bool :=
  boxesFar (loopBBox ps₁) (loopBBox ps₂) ||
  ps₁.all fun P ↦
    ps₂.all fun Q ↦
      boxesFar P.bbox Q.bbox ||
      match P, Q with
      | .pts L₁, .pts L₂ => L₁.all fun p ↦ L₂.all fun q ↦ !nClose p q
      | _, _ => false

/-- Soundness of `checkTwoLoopsDisjoint`: if both loops have valid pieces and
`checkTwoLoopsDisjoint ps₁ ps₂ = true`, then no point of `flattenPieces ps₁` is within `40` of any
point of `flattenPieces ps₂`. -/
theorem checkTwoLoopsDisjoint_sound {ps₁ ps₂ : List LoopPiece}
    (hv₁ : ps₁.all checkPieceValid = true) (hv₂ : ps₂.all checkPieceValid = true)
    (hdisj : checkTwoLoopsDisjoint ps₁ ps₂ = true)
    {i₁ i₂ : ℕ} (h1 : i₁ < (flattenPieces ps₁).length) (h2 : i₂ < (flattenPieces ps₂).length) :
    nClose ((flattenPieces ps₁)[i₁]'h1) ((flattenPieces ps₂)[i₂]'h2) = false := by
  dsimp only [checkTwoLoopsDisjoint] at hdisj
  rw [Bool.or_eq_true] at hdisj
  rcases hdisj with hglobal | hdisj
  · exact nClose_false_of_boxesFar hglobal (mem_loopBBox hv₁ h1) (mem_loopBBox hv₂ h2)
  · obtain ⟨p₁, hp₁, l₁, hl₁, _, heq₁⟩ := decompose_flattenPieces ps₁ i₁ h1
    obtain ⟨p₂, hp₂, l₂, hl₂, _, heq₂⟩ := decompose_flattenPieces ps₂ i₂ h2
    rw [heq₁, heq₂]
    simp only [List.all_eq_true] at hv₁ hv₂ hdisj
    have hvp₁ := hv₁ _ (List.getElem_mem hp₁)
    have hvp₂ := hv₂ _ (List.getElem_mem hp₂)
    have hpq := hdisj _ (List.getElem_mem hp₁) _ (List.getElem_mem hp₂)
    rw [Bool.or_eq_true] at hpq
    rcases hpq with hfar | hpts
    · exact nClose_false_of_boxesFar hfar (LoopPiece.mem_bbox hvp₁ hl₁)
        (LoopPiece.mem_bbox hvp₂ hl₂)
    · cases hP : ps₁[p₁]'hp₁ <;> cases hQ : ps₂[p₂]'hp₂ <;> rw [hP, hQ] at hpts <;> try cases hpts
      rename_i L₁ L₂
      simp only [List.all_eq_true, Bool.not_eq_true'] at hpts
      have hl₁' : l₁ < L₁.length := by simpa [hP, LoopPiece.len] using hl₁
      have hl₂' : l₂ < L₂.length := by simpa [hQ, LoopPiece.len] using hl₂
      have hm1 : (LoopPiece.pts L₁).getPt l₁ ∈ L₁ := by
        simp only [LoopPiece.getPt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hl₁', Option.getD_some]; exact List.getElem_mem hl₁'
      have hm2 : (LoopPiece.pts L₂).getPt l₂ ∈ L₂ := by
        simp only [LoopPiece.getPt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hl₂', Option.getD_some]; exact List.getElem_mem hl₂'
      exact hpts _ hm1 _ hm2

/-- Check that an orange square `o : ℕ × ℕ` is NOT within `40` of ANY point of a piece list `ps`.
-/
@[expose]
def checkOrangeDisjointLoop (o : ℕ × ℕ) (ps : List LoopPiece) : Bool :=
  pointFarFromBox o (loopBBox ps) ||
  ps.all fun P ↦
    pointFarFromBox o P.bbox ||
    match P with
    | .pts L => L.all fun p ↦ !nClose p o
    | .seg _ _ _ _ => false

/-- Soundness of `checkOrangeDisjointLoop`: no point of `flattenPieces ps` is within `40` of `o`.
-/
theorem checkOrangeDisjointLoop_sound {o : ℕ × ℕ} {ps : List LoopPiece}
    (hv : ps.all checkPieceValid = true) (hdisj : checkOrangeDisjointLoop o ps = true)
    {i : ℕ} (hi : i < (flattenPieces ps).length) :
    nClose ((flattenPieces ps)[i]'hi) o = false := by
  dsimp only [checkOrangeDisjointLoop] at hdisj
  rw [Bool.or_eq_true] at hdisj
  rcases hdisj with hglobal | hdisj
  · exact nClose_false_of_pointFarFromBox hglobal (mem_loopBBox hv hi)
  · obtain ⟨p, hp, l, hl, _, heq⟩ := decompose_flattenPieces ps i hi
    rw [heq]
    simp only [List.all_eq_true] at hv hdisj
    have hvp := hv _ (List.getElem_mem hp)
    have hP := hdisj _ (List.getElem_mem hp)
    rw [Bool.or_eq_true] at hP
    rcases hP with hfar | hpts
    · exact nClose_false_of_pointFarFromBox hfar (LoopPiece.mem_bbox hvp hl)
    · cases hPe : ps[p]'hp with
      | seg _ _ _ _ => rw [hPe] at hpts; cases hpts
      | pts L =>
        rw [hPe] at hpts
        simp only [List.all_eq_true, Bool.not_eq_true'] at hpts
        have hl' : l < L.length := by simpa [hPe, LoopPiece.len] using hl
        have hm : (LoopPiece.pts L).getPt l ∈ L := by
          simp only [LoopPiece.getPt, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hl', Option.getD_some]; exact List.getElem_mem hl'
        exact hpts _ hm

/-- Check that an orange square `o` hits NO adjacent pair `(L[idx], L[(idx+1)%len])` on `ps`
EXCEPT possibly `idx = targetIdx` (where the piece containing `targetIdx` is a small `.pts` piece
and all other pieces satisfy `pointFarFromBox`). -/
@[expose]
def checkOrangeHitsUnique (o : ℕ × ℕ) (ps : List LoopPiece) (targetIdx : ℕ) : Bool :=
  (List.range ps.length).all fun pi ↦
    let P := ps.getD pi (.pts [])
    if pointFarFromBox o P.bbox then true
    else
      match P with
      | .seg _ _ _ _ => false
      | .pts L =>
        let off := pieceOffset ps pi
        (List.range L.length).all fun l ↦
          if nClose (L.getD l (0, 0)) o then
            decide (off + l = targetIdx ∨ off + l = targetIdx + 1)
          else true

/-- Soundness of `checkOrangeHitsUnique`: if `o` is within `40` of BOTH `L[a]` and `L[b]` with
`a + 1 = b` (or wrap-around), then `a = targetIdx`! -/
theorem checkOrangeHitsUnique_sound {o : ℕ × ℕ} {ps : List LoopPiece} {targetIdx : ℕ}
    (hv : ps.all checkPieceValid = true) (hchk : checkOrangeHitsUnique o ps targetIdx = true)
    {a b : ℕ} (ha : a < (flattenPieces ps).length) (hb : b < (flattenPieces ps).length)
    (hne : a ≠ b)
    (hclA : nClose ((flattenPieces ps)[a]'ha) o = true)
    (hclB : nClose ((flattenPieces ps)[b]'hb) o = true) :
    (a = targetIdx ∧ b = targetIdx + 1) ∨ (b = targetIdx ∧ a = targetIdx + 1) := by
  have hone : ∀ (x : ℕ) (hx : x < (flattenPieces ps).length),
      nClose ((flattenPieces ps)[x]'hx) o = true → x = targetIdx ∨ x = targetIdx + 1 := by
    intro x hx hclx
    obtain ⟨pi, hpi, l, hl, hoff, hget⟩ := decompose_flattenPieces ps x hx
    rw [hget] at hclx
    simp only [List.all_eq_true] at hv
    have hvp := hv _ (List.getElem_mem hpi)
    simp only [checkOrangeHitsUnique, List.all_eq_true, List.mem_range] at hchk
    have hpi_ok := hchk pi hpi
    have hgetD : ps.getD pi (.pts []) = ps[pi]'hpi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpi, Option.getD_some]
    rw [hgetD] at hpi_ok
    by_cases hfar : pointFarFromBox o (ps[pi]'hpi).bbox = true
    · have hf := nClose_false_of_pointFarFromBox hfar (LoopPiece.mem_bbox hvp hl)
      rw [hf] at hclx; cases hclx
    · simp only [Bool.not_eq_true] at hfar
      simp only [hfar, Bool.false_eq_true, ↓reduceIte] at hpi_ok
      cases hPe : ps[pi]'hpi with
      | seg _ _ _ _ => rw [hPe] at hpi_ok; cases hpi_ok
      | pts L =>
        rw [hPe] at hpi_ok
        simp only [List.all_eq_true, List.mem_range] at hpi_ok
        have hl' : l < L.length := by simpa [hPe, LoopPiece.len] using hl
        have hl_ok := hpi_ok l hl'
        have hclx' : nClose (L.getD l (0, 0)) o = true := by simpa [hPe, LoopPiece.getPt] using hclx
        simp only [hclx', ↓reduceIte, decide_eq_true_eq] at hl_ok
        omega
  rcases hone a ha hclA with rfl | rfl <;> rcases hone b hb hclB with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

/-- Shift every piece of `ps` by `(dx, dy)` in `ℕ × ℕ`. -/
@[expose]
def LoopPiece.shift (dx dy : ℕ) : LoopPiece → LoopPiece
  | .seg x0 y0 dir n => .seg (x0 + dx) (y0 + dy) dir n
  | .pts L => .pts (L.map fun p ↦ (p.1 + dx, p.2 + dy))

/-- Direct `O(ps.length)` lookup of index `idx` inside `flattenPieces ps` without materializing the
flattened list. -/
@[expose]
def getPtAt : List LoopPiece → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | P :: t, idx => if idx < P.len then P.getPt idx else getPtAt t (idx - P.len)

/-- `getPtAt ps idx` agrees with `(flattenPieces ps)[idx]`. -/
theorem getPtAt_eq_getElem : ∀ (ps : List LoopPiece) (idx : ℕ)
    (hi : idx < (flattenPieces ps).length),
    getPtAt ps idx = (flattenPieces ps)[idx]'hi := by
  intro ps
  induction ps with
  | nil => intro idx hi; simp [flattenPieces] at hi
  | cons P t ih =>
    intro idx hi
    simp only [flattenPieces, List.flatMap_cons] at hi ⊢
    dsimp only [getPtAt]
    by_cases hlt : idx < P.len
    · simp only [hlt, ↓reduceIte]
      have hlt' : idx < P.toList.length := by rwa [length_toList]
      rw [List.getElem_append_left hlt', getElem_toList P idx hlt]
    · simp only [hlt, ↓reduceIte]
      have hge : P.toList.length ≤ idx := by rw [length_toList]; omega
      rw [List.getElem_append_right hge]
      have hsub : idx - P.len < (flattenPieces t).length := by
        simp only [List.length_append, length_toList] at hi
        rw [flattenPieces]; omega
      have heq := ih (idx - P.len) hsub
      simpa [flattenPieces, length_toList] using heq

/-- Corollary of `checkOrangeHitsUnique_sound`: if `o` hits both `green r'` and `blue r` where
`r' = if val then r else (r + 1) % L` on a loop of half-length `L ≥ 2`, then the literal at
`litIdx` evaluates to `true` under `val`. -/
theorem checkOrangeHitsUnique_forces_lit {o : ℕ × ℕ} {ps : List LoopPiece} {litIdx : ℕ}
    (hv : ps.all checkPieceValid = true) (hchk : checkOrangeHitsUnique o ps litIdx = true)
    (heven : (flattenPieces ps).length % 2 = 0) (hL2 : 2 ≤ (flattenPieces ps).length / 2)
    {r : ℕ} (hr : r < (flattenPieces ps).length / 2) (val : Bool)
    (hclG : nClose (getPtAt ps (2 * (if val then r else (r + 1) % ((flattenPieces ps).length / 2))))
      o = true)
    (hclB : nClose (getPtAt ps (2 * r + 1)) o = true) :
    (if litIdx % 2 = 0 then val else !val) = true := by
  let L := (flattenPieces ps).length / 2
  let gIdx := if val then r else (r + 1) % L
  have hg_lt : gIdx < L := by
    dsimp only [gIdx]; cases val
    · exact Nat.mod_lt _ (by omega)
    · exact hr
  have ha : 2 * gIdx < (flattenPieces ps).length := by omega
  have hb : 2 * r + 1 < (flattenPieces ps).length := by omega
  rw [getPtAt_eq_getElem ps (2 * gIdx) ha] at hclG
  rw [getPtAt_eq_getElem ps (2 * r + 1) hb] at hclB
  have hres := checkOrangeHitsUnique_sound hv hchk ha hb (by omega) hclG hclB
  have hne_mod : (r + 1) % L ≠ r := by
    rcases lt_or_eq_of_le (show r + 1 ≤ L by omega) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [heq, Nat.mod_self]; omega
  rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpar : litIdx % 2 = 0 := by omega
    have hgr : gIdx = r := by omega
    simp only [hpar, ↓reduceIte]
    cases hval : val
    · dsimp only [gIdx] at hgr; rw [hval] at hgr
      simp only [Bool.false_eq_true, ↓reduceIte] at hgr
      exact absurd hgr hne_mod
    · rfl
  · have hpar : litIdx % 2 ≠ 0 := by omega
    have hgr : gIdx ≠ r := by omega
    simp only [hpar, ↓reduceIte]
    cases hval : val
    · rfl
    · dsimp only [gIdx] at hgr; rw [hval] at hgr; simp only [↓reduceIte] at hgr
      exact absurd rfl hgr

/-- Shifting a valid loop preserves its flattened coordinates by `(+dx, +dy)`. -/
theorem getElem_flattenPieces_shift {ps : List LoopPiece} (hv : ps.all checkPieceValid = true)
    (dx dy : ℕ) (i : ℕ) (hi : i < (flattenPieces ps).length) :
    (flattenPieces (ps.map (LoopPiece.shift dx dy)))[i]'(by
      have hlen : (flattenPieces (ps.map (LoopPiece.shift dx dy))).length =
          (flattenPieces ps).length := by
        rw [length_flattenPieces, length_flattenPieces, List.map_map]
        congr 1; exact List.map_congr_left fun P _ ↦ by cases P <;> simp [LoopPiece.shift,
          LoopPiece.len]
      omega) =
      (((flattenPieces ps)[i]'hi).1 + dx, ((flattenPieces ps)[i]'hi).2 + dy) := by
  have hmap : flattenPieces (ps.map (LoopPiece.shift dx dy)) =
      (flattenPieces ps).map fun p ↦ (p.1 + dx, p.2 + dy) := by
    rw [flattenPieces, flattenPieces, List.flatMap_map, List.map_flatMap]
    simp only [List.all_eq_true] at hv
    refine List.flatMap_congr fun P hP ↦ ?_
    have hvP := hv P hP
    cases P with
    | seg x0 y0 dir n =>
      simp only [checkPieceValid, Bool.and_eq_true, decide_eq_true_eq] at hvP
      simp only [LoopPiece.shift, LoopPiece.toList, List.map_map]
      refine List.map_congr_left fun k hk ↦ ?_
      simp only [List.mem_range] at hk
      cases dir <;> simp only [Function.comp_apply, segPoint, decide_eq_true_eq] at hvP ⊢ <;>
        exact Prod.ext (by omega) (by omega)
    | pts L => simp [LoopPiece.shift, LoopPiece.toList]
  have heq : (flattenPieces (ps.map (LoopPiece.shift dx dy)))[i]'(by
      rw [hmap, List.length_map]; exact hi) =
      ((flattenPieces ps).map fun p ↦ (p.1 + dx, p.2 +
        dy))[i]'(by rw [List.length_map]; exact hi) := by
    congr 1
  rw [heq, List.getElem_map]

end LoopPieces


section PieceEngineAPI

/-- Componentwise characterization of `boxesFar b₁ b₂ = true`. -/
theorem boxesFar_eq_true_iff (b₁ b₂ : NBox) :
    boxesFar b₁ b₂ = true ↔
      b₁.xmax + 40 < b₂.xmin ∨ b₂.xmax + 40 < b₁.xmin ∨
      b₁.ymax + 40 < b₂.ymin ∨ b₂.ymax + 40 < b₁.ymin := by
  simp only [boxesFar, Bool.or_eq_true, decide_eq_true_eq]
  tauto

/-- Componentwise characterization of `pointFarFromBox o b = true`. -/
theorem pointFarFromBox_eq_true_iff (o : ℕ × ℕ) (b : NBox) :
    pointFarFromBox o b = true ↔
      o.1 + 40 < b.xmin ∨ b.xmax + 40 < o.1 ∨
      o.2 + 40 < b.ymin ∨ b.ymax + 40 < o.2 := by
  simp only [pointFarFromBox, Bool.or_eq_true, decide_eq_true_eq]
  tauto

/-- Coordinate projection lemmas for `NBox.shift`. -/
theorem NBox.shift_xmin (b : NBox) (dx dy : ℕ) : (b.shift dx dy).xmin = b.xmin + dx := rfl
/-- Maximum `x`-coordinate of `NBox.shift`. -/
theorem NBox.shift_xmax (b : NBox) (dx dy : ℕ) : (b.shift dx dy).xmax = b.xmax + dx := rfl
/-- Minimum `y`-coordinate of `NBox.shift`. -/
theorem NBox.shift_ymin (b : NBox) (dx dy : ℕ) : (b.shift dx dy).ymin = b.ymin + dy := rfl
/-- Maximum `y`-coordinate of `NBox.shift`. -/
theorem NBox.shift_ymax (b : NBox) (dx dy : ℕ) : (b.shift dx dy).ymax = b.ymax + dy := rfl

/-- Shifting a `LoopPiece` preserves its point count. -/
theorem LoopPiece.len_shift (dx dy : ℕ) (P : LoopPiece) : (P.shift dx dy).len = P.len := by
  cases P <;> simp [LoopPiece.shift, LoopPiece.len]

/-- Shifting a valid `LoopPiece` preserves `checkPieceValid`. -/
theorem checkPieceValid_shift (dx dy : ℕ) {P : LoopPiece} (hv : checkPieceValid P = true) :
    checkPieceValid (P.shift dx dy) = true := by
  cases P with
  | seg x0 y0 dir n =>
    simp only [checkPieceValid, LoopPiece.shift, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    refine ⟨hv.1, ?_⟩
    cases dir <;> simp only [decide_eq_true_eq] at hv ⊢ <;> omega
  | pts L =>
    simp only [checkPieceValid, LoopPiece.shift, List.length_map, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv ⊢
    refine ⟨hv.1, fun i hi j hj ↦ ?_⟩
    have h := hv.2 i hi j hj
    split_ifs at h ⊢ with hc
    · have hi' : (L.map fun p ↦ (p.1 + dx, p.2 + dy)).getD i (0, 0) =
          ((L.getD i (0, 0)).1 + dx, (L.getD i (0, 0)).2 + dy) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
          Option.map_some, Option.getD_some]
      have hj' : (L.map fun p ↦ (p.1 + dx, p.2 + dy)).getD j (0, 0) =
          ((L.getD j (0, 0)).1 + dx, (L.getD j (0, 0)).2 + dy) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
          Option.map_some, Option.getD_some]
      rw [hi', hj', nClose_shift]; exact h
    · rfl

end PieceEngineAPI

end Papers.arxiv_2503_02715
