module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16872.CyclePetrieMotzkin

import Mathlib.Tactic.IntervalCases

/-!
# Billiard Ray-Shooting Characterization of Cycle Petrie Motzkin Paths

Formalizes Section 8.1.4 ("Combinatorial test for being a Motzkin path of `\mathcal{CP}(n)`") of
Wu--Eu--Ku--Shih (`arXiv:2509.16872v2`): candidate matrix reconstruction (`matrixOfMotzkinPath`),
enclosed pushed-outward Motzkin polygon (`extMotzkinPath`, `motzkinOutwardSegments`,
`motzkinRegionSegments`), $45^\circ$ billiard ray-shooting (`rayStep`, `rayState`) in doubled
coordinates `(2x, 2y)`, and the equivalence `exists_isCyclePetrieMatrix_eq_iff_rayTouchesAll`.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):
* §8.1.4 (Ray-shooting proposition, `L2382--2551`): `matrixOfMotzkinPath`, `extMotzkinPath`,
  `motzkinOutwardSegments`, `motzkinRegionSegments`, `rayStep`, `rayState`,
  `RayTouchesAllOutwardSegments`, `RayTouchesAllRegionSegments`,
  `exists_isCyclePetrieMatrix_eq_iff_rayTouchesAll`.
-/

public section

namespace Papers.arxiv_2509_16872

open Finset

section MotzkinRayShooting
/-! ### Candidate Matrix Reconstruction and Extended Motzkin Region -/

open Combinatorics

private theorem eq_of_nextHeight?_eq_some {y z : ℕ} {s₁ s₂ : MotzkinStep}
    (h₁ : s₁.nextHeight? y = some z) (h₂ : s₂.nextHeight? y = some z) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> cases y <;> simp at h₁ h₂ <;> first | rfl | omega

private theorem motzkin_height_step_bounds {p j l : ℕ} (ω : MotzkinPath p j l) (t : Fin p) :
    ω.height t.succ ≤ ω.height t.castSucc + 1 ∧ ω.height t.castSucc ≤ ω.height t.succ + 1 := by
  have h := ω.nextHeight?_height_castSucc t; cases hs : ω.step t <;> rw [hs] at h
  · simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at h; omega
  · simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at h; omega
  · cases hc : ω.height t.castSucc <;> rw [hc] at h
    · simp at h
    · simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at h; omega

private theorem motzkin_height_le_index {m : ℕ} (ω : MotzkinPath m 0 0) (j : Fin (m + 1)) :
    ω.height j ≤ j.1 ∧ ω.height j ≤ m - j.1 := by
  refine ⟨Fin.induction (by simp) (fun t ih ↦ ?_) j,
    Fin.reverseInduction (by simp) (fun t ih ↦ ?_) j⟩
  · have := (motzkin_height_step_bounds ω t).1
    simp only [Fin.val_succ, Fin.val_castSucc] at *; omega
  · have := (motzkin_height_step_bounds ω t).2; have := t.2
    simp only [Fin.val_succ, Fin.val_castSucc] at *; omega

/-- Candidate `(m + 2) × (m + 1)` matrix reconstructed from `ω : MotzkinPath m 0 0`. -/
def matrixOfMotzkinPath {m : ℕ} (ω : MotzkinPath m 0 0) : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j ↦ if j.1 - ω.height j ≤ i.1 ∧ i.1 < j.1 + ω.height j + 2 then 1 else 0

/-- Entry formula for `matrixOfMotzkinPath`. -/
@[simp] theorem matrixOfMotzkinPath_apply {m : ℕ} (ω : MotzkinPath m 0 0)
    (i : Fin (m + 2)) (j : Fin (m + 1)) :
    matrixOfMotzkinPath ω i j =
      if j.1 - ω.height j ≤ i.1 ∧ i.1 < j.1 + ω.height j + 2 then 1 else 0 := (rfl)

private theorem colStart_mono_motzkin {m : ℕ} (ω : MotzkinPath m 0 0) :
    Monotone (fun j : Fin (m + 1) ↦ j.1 - ω.height j) :=
  Fin.monotone_iff_le_succ.mpr fun t ↦ by
    have := (motzkin_height_step_bounds ω t).1; simp only [Fin.val_castSucc, Fin.val_succ]; omega

private theorem colEnd_mono_motzkin {m : ℕ} (ω : MotzkinPath m 0 0) :
    Monotone (fun j : Fin (m + 1) ↦ j.1 + ω.height j + 2) :=
  Fin.monotone_iff_le_succ.mpr fun t ↦ by
    have := (motzkin_height_step_bounds ω t).2; simp only [Fin.val_castSucc, Fin.val_succ]; omega

/-- `matrixOfMotzkinPath ω` is always totally Petrie. -/
theorem isTotallyPetrie_matrixOfMotzkinPath {m : ℕ} (ω : MotzkinPath m 0 0) :
    IsTotallyPetrie (matrixOfMotzkinPath ω) := by
  rw [isTotallyPetrie_iff]
  refine ⟨fun i j ↦ by simp only [matrixOfMotzkinPath_apply]; split_ifs <;> simp, fun i j h0 ↦ ?_⟩
  simp only [matrixOfMotzkinPath_apply, ite_eq_right_iff, one_ne_zero, imp_false,
    not_and, not_lt] at h0
  by_cases hlt : i.1 < j.1 - ω.height j
  · left; intro i' hi' j' hj'; have hm := colStart_mono_motzkin ω hj'; dsimp only at hm
    have : i'.1 ≤ i.1 := hi'; simp only [matrixOfMotzkinPath_apply, ite_eq_right_iff]; intro; omega
  · right; intro i' hi' j' hj'; have := h0 (not_lt.mp hlt); have hm := colEnd_mono_motzkin ω hj'
    dsimp only at hm; have : i.1 ≤ i'.1 := hi'
    simp only [matrixOfMotzkinPath_apply, ite_eq_right_iff]; intro; omega

/-- Every cycle Petrie matrix `A` is uniquely recovered from `cyclePetrieMotzkinPath hA`. -/
theorem eq_matrixOfMotzkinPath {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) : A = matrixOfMotzkinPath (cyclePetrieMotzkinPath hA) := by
  ext i j; rw [congrFun (col_eq_intervalVec hA j) i, intervalVec_of_le (colStart_le_colEnd A j),
    matrixOfMotzkinPath_apply, cyclePetrieMotzkinPath_height]
  have := val_add_two_le_colEnd hA j; have := colStart_add_colEnd hA j
  rw [show j.1 + ((colEnd A j : ℕ) - j.1 - 2) + 2 = (colEnd A j : ℕ) by omega,
    show j.1 - ((colEnd A j : ℕ) - j.1 - 2) = (colStart A j : ℕ) by omega]

/-- `cyclePetrieMotzkinPath` is injective on `(m + 2) × (m + 1)` cycle Petrie matrices. -/
theorem eq_of_cyclePetrieMotzkinPath_eq {m : ℕ} {A B : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ}
    (hA : IsCyclePetrieMatrix A) (hB : IsCyclePetrieMatrix B)
    (heq : cyclePetrieMotzkinPath hA = cyclePetrieMotzkinPath hB) : A = B := by
  rw [eq_matrixOfMotzkinPath hA, eq_matrixOfMotzkinPath hB, heq]

/-- A Motzkin path `ω` arises from a cycle Petrie matrix iff `matrixOfMotzkinPath ω` is one. -/
theorem exists_isCyclePetrieMatrix_eq_iff {m : ℕ} (ω : MotzkinPath m 0 0) :
    (∃ A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ,
      ∃ hA : IsCyclePetrieMatrix A, cyclePetrieMotzkinPath hA = ω) ↔
      IsCyclePetrieMatrix (matrixOfMotzkinPath ω) := by
  refine ⟨fun ⟨A, hA, heq⟩ ↦ heq ▸ eq_matrixOfMotzkinPath hA ▸ hA, fun hM ↦ ⟨_, hM, ?_⟩⟩
  apply MotzkinPath.step_injective; funext t
  have hh : ∀ j : Fin (m + 1), (cyclePetrieMotzkinPath hM).height j = ω.height j := fun j ↦ by
    rw [cyclePetrieMotzkinPath_height]; have hbd := motzkin_height_le_index ω j
    let a : Fin (m + 3) := ⟨j.1 - ω.height j, by omega⟩
    let b : Fin (m + 3) := ⟨j.1 + ω.height j + 2, by omega⟩
    have hab : a < b := Fin.mk_lt_mk.mpr (by omega)
    have hvec : (fun i ↦ (matrixOfMotzkinPath ω).transpose j i) = intervalVec a b := by
      funext i; rw [Matrix.transpose_apply, matrixOfMotzkinPath_apply, intervalVec_of_le hab.le]
    have hep := petrieMatrixEndpoints_eq_of_lt (matrixOfMotzkinPath ω).transpose j hab hvec
    rw [colEnd_def, hep]; dsimp [b]; omega
  have h1 := (cyclePetrieMotzkinPath hM).nextHeight?_height_castSucc t
  rw [hh t.castSucc, hh t.succ] at h1
  exact eq_of_nextHeight?_eq_some h1 (ω.nextHeight?_height_castSucc t)

private def shiftMotzkinPath (d : ℕ) {p j l : ℕ} : MotzkinPath p j l → MotzkinPath p (j + d) (l + d)
  | .nil j => .nil (j + d)
  | .cons (j := j) s hs tail => .cons s (by
      cases s
      · simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hs ⊢; omega
      · simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at hs ⊢; omega
      · cases j
        · simp at hs
        · rw [Nat.add_right_comm]
          simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hs ⊢; omega)
      (shiftMotzkinPath d tail)

private theorem height_shiftMotzkinPath (d : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l)
    (x : Fin (p + 1)) : (shiftMotzkinPath d ω).height x = ω.height x + d := by
  induction ω with
  | nil _ => rfl
  | cons _ _ _ ih => refine Fin.cases rfl (fun y ↦ ?_) x; simp [shiftMotzkinPath, ih]

private theorem step_shiftMotzkinPath (d : ℕ) {p j l : ℕ} (ω : MotzkinPath p j l) (t : Fin p) :
    (shiftMotzkinPath d ω).step t = ω.step t := by
  induction ω with
  | nil _ => exact t.elim0
  | cons _ _ _ ih => refine Fin.cases rfl (fun y ↦ ?_) t; simp [shiftMotzkinPath, ih]

/-- **Step 1 (§8.1.4)**: Extended Motzkin path of length `m + 2` with `.up` prepended and `.down`
appended. -/
def extMotzkinPath {m : ℕ} (ω : MotzkinPath m 0 0) : MotzkinPath (m + 2) 0 0 :=
  MotzkinPath.cons .up (MotzkinStep.nextHeight?_up 0)
    ((shiftMotzkinPath 1 ω).snoc .down (MotzkinStep.nextHeight?_down_succ 0))

/-- **Step 2 (§8.1.4)**: Unit axis-aligned lattice segments pushed outward from step `s` at
`(x, y)`. -/
def pushStepSegments (x y : ℤ) : MotzkinStep → List ((ℤ × ℤ) × (ℤ × ℤ))
  | .up => [((x, y), (x, y + 1)), ((x, y + 1), (x + 1, y + 1))]
  | .level => [((x, y), (x + 1, y))]
  | .down => [((x, y), (x + 1, y)), ((x + 1, y), (x + 1, y - 1))]

/-- All pushed-outward unit segments of `extMotzkinPath ω` (Steps 1--2 of §8.1.4). -/
def motzkinOutwardSegments {m : ℕ} (ω : MotzkinPath m 0 0) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  univ.biUnion fun v : Fin (m + 2) ↦ (pushStepSegments v.1
    ((extMotzkinPath ω).height v.castSucc) ((extMotzkinPath ω).step v)).toFinset

/-- **Step 3 (§8.1.4)**: Unit horizontal bottom segments connecting `(0, 0)` to `(m + 2, 0)`. -/
def motzkinBottomSegments (m : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  univ.image fun v : Fin (m + 2) ↦ (((v.1 : ℤ), (0 : ℤ)), ((v.1 : ℤ) + 1, (0 : ℤ)))

/-- Full enclosed region boundary segments (Steps 1--3 of §8.1.4). -/
def motzkinRegionSegments {m : ℕ} (ω : MotzkinPath m 0 0) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  motzkinOutwardSegments ω ∪ motzkinBottomSegments m

/-- Midpoint of a lattice segment in doubled coordinates `(2x, 2y) = (x₁ + x₂, y₁ + y₂)`. -/
def segMidpoint2 (seg : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ := (seg.1.1 + seg.2.1, seg.1.2 + seg.2.2)

/-- Reflection of velocity `d = (dx, dy)` upon reaching doubled midpoint `p` on the boundary of
`motzkinRegionSegments ω`: horizontal segments flip `dy`, vertical segments flip `dx`. -/
def reflectVelocity {m : ℕ} (ω : MotzkinPath m 0 0) (p d : ℤ × ℤ) : ℤ × ℤ :=
  if ∃ seg ∈ motzkinRegionSegments ω, seg.1.2 = seg.2.2 ∧ segMidpoint2 seg = p then (d.1, -d.2)
  else if ∃ seg ∈ motzkinRegionSegments ω, seg.1.1 = seg.2.1 ∧ segMidpoint2 seg = p then
    (-d.1, d.2)
  else d

/-- Single half-unit step of the $45^\circ$ billiard ray in doubled coordinates `(2x, 2y)`. -/
def rayStep {m : ℕ} (ω : MotzkinPath m 0 0) (st : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  let p' : ℤ × ℤ := (st.1.1 + st.2.1, st.1.2 + st.2.2)
  (p', reflectVelocity ω p' st.2)

/-- Trajectory of the $45^\circ$ billiard ray from `(1/2, 0)` (doubled `(1, 0)`) in direction
`(1, 1)`. -/
def rayState {m : ℕ} (ω : MotzkinPath m 0 0) (t : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  (rayStep ω)^[t] ((1, 0), (1, 1))

/-- Predicate that the $45^\circ$ ray from `(1/2, 0)` reaches `(0, 1/2)` and touches every
pushed-outward Motzkin segment. -/
def RayTouchesAllOutwardSegments {m : ℕ} (ω : MotzkinPath m 0 0) : Prop :=
  ∃ N : ℕ, (rayState ω N).1 = (0, 1) ∧ (∀ t < N, (rayState ω t).1 ≠ (0, 1)) ∧
    ∀ seg ∈ motzkinOutwardSegments ω, ∃ t ≤ N, (rayState ω t).1 = segMidpoint2 seg

/-- Predicate that the $45^\circ$ ray from `(1/2, 0)` reaches `(0, 1/2)` and touches every boundary
segment of the enclosed region. -/
def RayTouchesAllRegionSegments {m : ℕ} (ω : MotzkinPath m 0 0) : Prop :=
  ∃ N : ℕ, (rayState ω N).1 = (0, 1) ∧ (∀ t < N, (rayState ω t).1 ≠ (0, 1)) ∧
    ∀ seg ∈ motzkinRegionSegments ω, ∃ t ≤ N, (rayState ω t).1 = segMidpoint2 seg

/-! ### Segment Midpoints and Vertex-Incidence Structure of `matrixOfMotzkinPath` -/

private theorem height_snoc_castSucc {p j k l : ℕ} (α : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) (x : Fin (p + 1)) :
    (α.snoc s hs).height x.castSucc = α.height x := by
  induction α with
  | nil _ => rw [Fin.eq_zero x]; rfl
  | cons _ _ _ ih =>
    refine Fin.cases rfl (fun y ↦ ?_) x; simp [MotzkinPath.snoc_cons, ih]

private theorem step_snoc_castSucc {p j k l : ℕ} (α : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) (t : Fin p) : (α.snoc s hs).step t.castSucc = α.step t := by
  induction α with
  | nil _ => exact t.elim0
  | cons _ _ _ ih => refine Fin.cases rfl (fun y ↦ ?_) t; simp [MotzkinPath.snoc_cons, ih]

private theorem step_snoc_last {p j k l : ℕ} (α : MotzkinPath p j k) (s : MotzkinStep)
    (hs : s.nextHeight? k = some l) : (α.snoc s hs).step (Fin.last p) = s := by
  induction α with
  | nil _ => rfl
  | cons s₀ hs₀ tail ih =>
    change (MotzkinPath.cons s₀ hs₀ (tail.snoc s hs)).step (Fin.last _).succ = s
    rw [MotzkinPath.step_cons_succ, ih]

private theorem extMotzkinPath_height_middle {m : ℕ} (ω : MotzkinPath m 0 0) (j : Fin (m + 1)) :
    (extMotzkinPath ω).height j.castSucc.succ = ω.height j + 1 := by
  rw [extMotzkinPath, MotzkinPath.height_cons_succ, height_snoc_castSucc, height_shiftMotzkinPath]

private theorem extMotzkinPath_step_zero {m : ℕ} (ω : MotzkinPath m 0 0) :
    (extMotzkinPath ω).step 0 = .up := rfl

private theorem extMotzkinPath_step_last {m : ℕ} (ω : MotzkinPath m 0 0) :
    (extMotzkinPath ω).step (Fin.last (m + 1)) = .down := by
  change (extMotzkinPath ω).step (Fin.last m).succ = .down
  rw [extMotzkinPath, MotzkinPath.step_cons_succ, step_snoc_last]

private theorem extMotzkinPath_step_middle {m : ℕ} (ω : MotzkinPath m 0 0) (t : Fin m) :
    (extMotzkinPath ω).step t.castSucc.succ = ω.step t := by
  rw [extMotzkinPath, MotzkinPath.step_cons_succ, step_snoc_castSucc, step_shiftMotzkinPath]

private def topHeight {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) : ℕ :=
  max ((extMotzkinPath ω).height v.castSucc) ((extMotzkinPath ω).height v.succ)

private theorem one_le_topHeight {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) :
    1 ≤ topHeight ω v := by
  refine Fin.cases ?_ (fun j ↦ le_trans ?_ (le_max_left _ _)) v
  · have h0 := extMotzkinPath_height_middle ω 0; rw [Fin.castSucc_zero] at h0
    exact le_trans (by omega) (le_max_right _ _)
  · rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext (by simp), extMotzkinPath_height_middle]
    omega

private theorem topSeg_mem_outward {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) :
    (((v.1 : ℤ), (topHeight ω v : ℤ)), ((v.1 : ℤ) + 1, (topHeight ω v : ℤ))) ∈
      motzkinOutwardSegments ω := by
  refine mem_biUnion.mpr ⟨v, mem_univ v, List.mem_toFinset.mpr ?_⟩
  have hn := (extMotzkinPath ω).nextHeight?_height_castSucc v; dsimp [topHeight]
  cases hs : (extMotzkinPath ω).step v <;> rw [hs] at hn
  · simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hn
    rw [← hn, max_eq_right (Nat.le_succ _)]; simp [pushStepSegments]
  · simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at hn
    rw [← hn, max_self]; simp [pushStepSegments]
  · cases hc : (extMotzkinPath ω).height v.castSucc <;> rw [hc] at hn
    · simp at hn
    · simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hn
      rw [← hn, max_eq_left (Nat.le_succ _)]; simp [pushStepSegments]

private theorem exists_horiz_seg_iff {m : ℕ} (ω : MotzkinPath m 0 0) (p : ℤ × ℤ) :
    (∃ seg ∈ motzkinRegionSegments ω, seg.1.2 = seg.2.2 ∧ segMidpoint2 seg = p) ↔
      ∃ v : Fin (m + 2),
        p = (2 * (v.1 : ℤ) + 1, 0) ∨ p = (2 * (v.1 : ℤ) + 1, 2 * (topHeight ω v : ℤ)) := by
  refine ⟨fun ⟨seg, hmem, hy, hmp⟩ ↦ ?_, ?_⟩
  · subst hmp; rcases mem_union.mp hmem with hout | hbot
    · obtain ⟨v, _, hv⟩ := mem_biUnion.mp hout; rw [List.mem_toFinset] at hv
      have hn := (extMotzkinPath ω).nextHeight?_height_castSucc v
      refine ⟨v, Or.inr ?_⟩; dsimp [topHeight]
      cases hs : (extMotzkinPath ω).step v <;> rw [hs] at hn hv
      · simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hn
        rw [← hn, max_eq_right (Nat.le_succ _)]
        rcases (by simpa [pushStepSegments] using hv) with rfl | rfl
        · dsimp at hy; omega
        · exact Prod.ext (by dsimp [segMidpoint2]; omega) (by dsimp [segMidpoint2]; omega)
      · simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at hn
        rw [← hn, max_self]; obtain rfl := (by simpa [pushStepSegments] using hv)
        exact Prod.ext (by dsimp [segMidpoint2]; omega) (by dsimp [segMidpoint2]; omega)
      · cases hc : (extMotzkinPath ω).height v.castSucc <;> rw [hc] at hn hv
        · simp at hn
        · simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hn
          rw [← hn, max_eq_left (Nat.le_succ _)]
          rcases (by simpa [pushStepSegments] using hv) with rfl | rfl
          · exact Prod.ext (by dsimp [segMidpoint2]; omega) (by dsimp [segMidpoint2]; omega)
          · dsimp at hy; omega
    · obtain ⟨v, _, rfl⟩ := mem_image.mp hbot
      exact ⟨v, Or.inl (Prod.ext (by dsimp [segMidpoint2]; omega) rfl)⟩
  · rintro ⟨v, rfl | rfl⟩
    · exact ⟨(((v.1 : ℤ), 0), ((v.1 : ℤ) + 1, 0)),
        mem_union_right _ (mem_image.mpr ⟨v, mem_univ v, rfl⟩), rfl,
        Prod.ext (by dsimp [segMidpoint2]; omega) rfl⟩
    · exact ⟨(((v.1 : ℤ), (topHeight ω v : ℤ)), ((v.1 : ℤ) + 1, (topHeight ω v : ℤ))),
        mem_union_left _ (topSeg_mem_outward ω v), rfl,
        Prod.ext (by dsimp [segMidpoint2]; omega) (by dsimp [segMidpoint2]; omega)⟩

private theorem vert_seg_midpoint_middle {m : ℕ} (ω : MotzkinPath m 0 0) (k : Fin (m + 1)) (y : ℤ)
    (h : ∃ seg ∈ motzkinRegionSegments ω,
      seg.1.1 = seg.2.1 ∧ segMidpoint2 seg = (2 * (k.1 : ℤ) + 2, y)) :
    y = 2 * (ω.height k : ℤ) + 3 := by
  obtain ⟨seg, hmem, hx, hp⟩ := h
  have hp1 := congrArg Prod.fst hp; have hp2 := congrArg Prod.snd hp
  rcases mem_union.mp hmem with hout | hbot
  · obtain ⟨v, _, hv⟩ := mem_biUnion.mp hout; rw [List.mem_toFinset] at hv
    have hn := (extMotzkinPath ω).nextHeight?_height_castSucc v
    cases hs : (extMotzkinPath ω).step v <;> rw [hs] at hn hv
    · rcases (by simpa [pushStepSegments] using hv) with rfl | rfl
      · dsimp [segMidpoint2] at hp1 hp2
        rw [show v.castSucc = k.castSucc.succ from Fin.ext (by simp; omega),
          extMotzkinPath_height_middle] at hp2; omega
      · dsimp at hx; omega
    · obtain rfl := (by simpa [pushStepSegments] using hv); dsimp at hx; omega
    · rcases (by simpa [pushStepSegments] using hv) with rfl | rfl
      · dsimp at hx; omega
      · dsimp [segMidpoint2] at hp1 hp2
        cases hc : (extMotzkinPath ω).height v.castSucc <;> rw [hc] at hn hp2
        · simp at hn
        · simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hn
          have hh' := extMotzkinPath_height_middle ω k
          rw [← show v.succ = k.castSucc.succ from Fin.ext (by simp; omega)] at hh'; omega
  · obtain ⟨v, _, rfl⟩ := mem_image.mp hbot; dsimp at hx; omega

private theorem matrixOfMotzkinPath_row_endpoints {m : ℕ} (ω : MotzkinPath m 0 0)
    (i : Fin (m + 2)) :
    let ep := petrieMatrixEndpoints (matrixOfMotzkinPath ω) i
    ep.1 < ep.2 ∧ ep.1.1 ≤ i.1 ∧ i.1 ≤ ep.2.1 ∧
      (∀ j : Fin (m + 1), matrixOfMotzkinPath ω i j = 1 ↔ ep.1.1 ≤ j.1 ∧ j.1 < ep.2.1) := by
  dsimp only
  have hrow :=
    (isTotallyPetrie_matrixOfMotzkinPath ω).isPetrieMatrix.intervalVec_petrieMatrixEndpoints i
  have hle := petrieMatrixEndpoints_fst_le_snd (matrixOfMotzkinPath ω) i
  have h1_iff : ∀ j : Fin (m + 1), matrixOfMotzkinPath ω i j = 1 ↔
      (petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).1.1 ≤ j.1 ∧
        j.1 < (petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).2.1 := fun j ↦ by
    rw [← congrFun hrow j, intervalVec_of_le hle]; split_ifs with hm
    · exact ⟨fun _ ↦ hm, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ (hm h).elim⟩
  by_cases hi0 : i.1 = 0
  · have hm0' := (h1_iff 0).mp (by simp [matrixOfMotzkinPath_apply, hi0])
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod] at hm0'
    exact ⟨Fin.lt_def.mpr (by omega), by omega, by omega, h1_iff⟩
  · let j₀ : Fin (m + 1) := ⟨i.1 - 1, by omega⟩
    have hmj₀ : matrixOfMotzkinPath ω i j₀ = 1 := by
      simp only [matrixOfMotzkinPath_apply, ite_eq_left_iff, not_and, not_lt]
      intro h; dsimp [j₀] at h; omega
    have hmj₀' := (h1_iff j₀).mp hmj₀; dsimp [j₀] at hmj₀'
    exact ⟨Fin.lt_def.mpr (by omega), by omega, by omega, h1_iff⟩

private theorem extMotzkinPath_index_bounds {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) :
    (extMotzkinPath ω).height v.castSucc ≤ v.1 ∧ (extMotzkinPath ω).height v.succ ≤ v.1 + 1 ∧
      v.1 + (extMotzkinPath ω).height v.castSucc ≤ m + 2 ∧
      v.1 + (extMotzkinPath ω).height v.succ < m + 2 := by
  refine Fin.cases ?_ (fun j ↦ ?_) v
  · have h0 : (extMotzkinPath ω).height 0 = 0 := (extMotzkinPath ω).height_zero
    have h1 := extMotzkinPath_height_middle ω 0; rw [Fin.castSucc_zero, ω.height_zero] at h1
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.castSucc_zero]; omega
  · have hjc : j.succ.castSucc = j.castSucc.succ := Fin.ext (by simp)
    have hL : (extMotzkinPath ω).height j.succ.castSucc = ω.height j + 1 := by
      rw [hjc, extMotzkinPath_height_middle]
    have hbdL := motzkin_height_le_index ω j
    by_cases hlast : j.1 + 1 = m + 1
    · have hl : j.succ.succ = Fin.last (m + 2) := Fin.ext (by simp; omega)
      rw [hL, hl, (extMotzkinPath ω).height_last]; simp only [Fin.val_succ]; omega
    · let j' : Fin (m + 1) := ⟨j.1 + 1, by omega⟩
      have hj' : j.succ.succ = j'.castSucc.succ := Fin.ext (by simp [j'])
      have hbdR := motzkin_height_le_index ω j'; dsimp only [j'] at hbdR
      rw [hL, hj', extMotzkinPath_height_middle]; simp only [Fin.val_succ, j']; omega

private def incRowLow {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) : Fin (m + 2) :=
  if hs : (extMotzkinPath ω).step v = .up then ⟨v.1 + (extMotzkinPath ω).height v.castSucc, by
    have hn := (extMotzkinPath ω).nextHeight?_height_castSucc v
    have := (extMotzkinPath_index_bounds ω v).2.2.2
    rw [hs, MotzkinStep.nextHeight?_up, Option.some.injEq] at hn; omega⟩
  else ⟨v.1 - (extMotzkinPath ω).height v.castSucc, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.2⟩

private def incRowHigh {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) : Fin (m + 2) :=
  if (extMotzkinPath ω).step v = .down then
    ⟨v.1 - (extMotzkinPath ω).height v.succ, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.2⟩
  else ⟨v.1 + (extMotzkinPath ω).height v.succ, (extMotzkinPath_index_bounds ω v).2.2.2⟩

private theorem val_incRowLow {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) :
    (incRowLow ω v).1 = if (extMotzkinPath ω).step v = .up then
      v.1 + (extMotzkinPath ω).height v.castSucc
    else v.1 - (extMotzkinPath ω).height v.castSucc := by dsimp [incRowLow]; split_ifs <;> rfl

private theorem val_incRowHigh {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) :
    (incRowHigh ω v).1 = if (extMotzkinPath ω).step v = .down then
      v.1 - (extMotzkinPath ω).height v.succ
    else v.1 + (extMotzkinPath ω).height v.succ := by dsimp [incRowHigh]; split_ifs <;> rfl

private theorem incRow_characterization {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) :
    incRowLow ω v < incRowHigh ω v ∧ ∀ i : Fin (m + 2),
      ((petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).1 = v ↔
        ((extMotzkinPath ω).step v = .up ∧ (i = incRowLow ω v ∨ i = incRowHigh ω v)) ∨
        ((extMotzkinPath ω).step v = .level ∧ i = incRowHigh ω v)) ∧
      ((petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).2 = v ↔
        ((extMotzkinPath ω).step v = .level ∧ i = incRowLow ω v) ∨
        ((extMotzkinPath ω).step v = .down ∧ (i = incRowLow ω v ∨ i = incRowHigh ω v))) := by
  have hbd := extMotzkinPath_index_bounds ω v; have h1h := one_le_topHeight ω v
  have hn := (extMotzkinPath ω).nextHeight?_height_castSucc v
  have hlt_lh : incRowLow ω v < incRowHigh ω v := by
    rw [Fin.lt_def, val_incRowLow, val_incRowHigh]
    cases hs : (extMotzkinPath ω).step v <;> rw [hs] at hn
    · simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hn; simp; omega
    · simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at hn
      dsimp [topHeight] at h1h; rw [hn, max_self] at h1h; simp; omega
    · cases hc : (extMotzkinPath ω).height v.castSucc <;> rw [hc] at hn
      · simp at hn
      · simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hn; simp; omega
  refine ⟨hlt_lh, fun i ↦ ?_⟩
  obtain ⟨hep_lt, _, _, hM_iff⟩ := matrixOfMotzkinPath_row_endpoints ω i
  let ep := petrieMatrixEndpoints (matrixOfMotzkinPath ω) i
  have hmem_iff : ∀ j : Fin (m + 1), (ep.1.1 ≤ j.1 ∧ j.1 < ep.2.1) ↔
      (j.1 - ω.height j ≤ i.1 ∧ i.1 < j.1 + ω.height j + 2) := fun j ↦ by
    rw [← hM_iff j, matrixOfMotzkinPath_apply, ite_eq_left_iff]
    exact ⟨fun h ↦ by by_contra hnot; exact absurd (h hnot) zero_ne_one, fun h hnot ↦ (hnot h).elim⟩
  have hep_lt_val : ep.1.1 < ep.2.1 := hep_lt
  by_cases hv0 : v.1 = 0
  · have hv_eq : v = 0 := Fin.ext hv0; subst hv_eq; have hs0 := extMotzkinPath_step_zero ω
    have hh0 : (extMotzkinPath ω).height (Fin.castSucc 0) = 0 := (extMotzkinPath ω).height_zero
    have hh1 : (extMotzkinPath ω).height (Fin.succ 0) = 1 := by
      simpa [ω.height_zero] using extMotzkinPath_height_middle ω 0
    have h0_mem := hmem_iff 0
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, ω.height_zero, Nat.sub_zero, zero_add] at h0_mem
    have ha_iff : ep.1 = 0 ↔ i.1 < 2 := by
      rw [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.zero_mod]
      exact ⟨fun ha ↦ (h0_mem.mp ⟨by omega, by omega⟩).2,
        fun hi2 ↦ Nat.eq_zero_of_le_zero (h0_mem.mpr ⟨Nat.zero_le _, hi2⟩).1⟩
    have hb_iff : ep.2 = 0 ↔ False := ⟨fun hb ↦ Fin.not_lt_zero _ (hb ▸ hep_lt), False.elim⟩
    rw [ha_iff, hb_iff, hs0, Fin.ext_iff, Fin.ext_iff, val_incRowLow, val_incRowHigh, hs0, hh0, hh1]
    simp; omega
  · by_cases hvm : v.1 = m + 1
    · have hv_eq : v = Fin.last (m + 1) := Fin.ext hvm; subst hv_eq
      have hsl := extMotzkinPath_step_last ω
      have hhL : (extMotzkinPath ω).height (Fin.last (m + 1)).castSucc = 1 := by
        rw [show (Fin.last (m + 1)).castSucc = (Fin.last m).castSucc.succ from Fin.ext (by simp),
          extMotzkinPath_height_middle, ω.height_last]
      have hhR : (extMotzkinPath ω).height (Fin.last (m + 1)).succ = 0 :=
        (extMotzkinPath ω).height_last
      have hl_mem := hmem_iff (Fin.last m)
      simp only [Fin.val_last, ω.height_last, Nat.sub_zero] at hl_mem
      have ha_iff : ep.1 = Fin.last (m + 1) ↔ False :=
        ⟨fun ha ↦ absurd (ha ▸ hep_lt) (not_lt_of_ge (Fin.le_last _)), False.elim⟩
      have hb_iff : ep.2 = Fin.last (m + 1) ↔ m ≤ i.1 := by
        rw [Fin.ext_iff, Fin.val_last]
        exact ⟨fun hb ↦ (hl_mem.mp ⟨by omega, by omega⟩).1,
          fun him ↦ by have := (hl_mem.mpr ⟨him, i.2⟩).2; have := ep.2.2; omega⟩
      rw [ha_iff, hb_iff, hsl, Fin.ext_iff, Fin.ext_iff, val_incRowLow, val_incRowHigh, hsl,
        hhL, hhR]; simp; have := i.2; omega
    · let t : Fin m := ⟨v.1 - 1, by have := v.2; omega⟩
      have hvt : v = t.castSucc.succ := Fin.ext (by dsimp [t]; omega)
      have hs_eq : (extMotzkinPath ω).step v = ω.step t := by rw [hvt, extMotzkinPath_step_middle]
      have hhL : (extMotzkinPath ω).height v.castSucc = ω.height t.castSucc + 1 := by
        rw [show v.castSucc = t.castSucc.castSucc.succ from Fin.ext (by dsimp [t]; omega),
          extMotzkinPath_height_middle]
      have hhR : (extMotzkinPath ω).height v.succ = ω.height t.succ + 1 := by
        rw [show v.succ = t.succ.castSucc.succ from Fin.ext (by dsimp [t]; omega),
          extMotzkinPath_height_middle]
      have hnv : v.1 = t.1 + 1 := by simp [hvt]
      have hm_t := hmem_iff t.castSucc; have hm_s := hmem_iff t.succ
      have := colEnd_mono_motzkin ω (Fin.castSucc_le_succ t)
      have := colStart_mono_motzkin ω (Fin.castSucc_le_succ t)
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      have ha_iff : ep.1 = v ↔ t.1 + ω.height t.castSucc + 2 ≤ i.1 ∧
          i.1 < t.1 + 1 + ω.height t.succ + 2 := by
        rw [Fin.ext_iff, hnv]; refine ⟨fun ha ↦ ?_, fun ⟨hge, hlt⟩ ↦ ?_⟩
        · have : ¬ (t.1 - ω.height t.castSucc ≤ i.1 ∧ i.1 < t.1 + ω.height t.castSucc + 2) :=
            fun h ↦ by have := (hm_t.mpr h).1; omega
          have := hm_s.mp ⟨by omega, by omega⟩; omega
        · have : ¬ (ep.1.1 ≤ t.1 ∧ t.1 < ep.2.1) := fun h ↦ Nat.not_lt_of_ge hge (hm_t.mp h).2
          have := hm_s.mpr ⟨by omega, hlt⟩; omega
      have hb_iff : ep.2 = v ↔ t.1 - ω.height t.castSucc ≤ i.1 ∧
          i.1 < t.1 + 1 - ω.height t.succ := by
        rw [Fin.ext_iff, hnv]; refine ⟨fun hb ↦ ?_, fun ⟨hge, hlt⟩ ↦ ?_⟩
        · have := hm_t.mp ⟨by omega, by omega⟩
          have : ¬ (t.1 + 1 - ω.height t.succ ≤ i.1 ∧ i.1 < t.1 + 1 + ω.height t.succ + 2) :=
            fun h ↦ by have := (hm_s.mpr h).2; omega
          omega
        · have := hm_t.mpr ⟨hge, by omega⟩
          have : ¬ (ep.1.1 ≤ t.1 + 1 ∧ t.1 + 1 < ep.2.1) :=
            fun h ↦ Nat.not_le_of_gt hlt (hm_s.mp h).1
          omega
      have hn_t := ω.nextHeight?_height_castSucc t
      rw [ha_iff, hb_iff, Fin.ext_iff, Fin.ext_iff, val_incRowLow, val_incRowHigh]
      cases hst : (extMotzkinPath ω).step v <;>
        have hst' : ω.step t = _ := hs_eq.symm.trans hst <;>
        rw [hst'] at hn_t <;> rw [hhL, hhR, hnv]
      · simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hn_t; simp; omega
      · simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at hn_t; simp; omega
      · cases hc : ω.height t.castSucc <;> rw [hc] at hn_t
        · simp at hn_t
        · simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hn_t; simp; omega

/-! ### Time-Reversal Involution and Diagonal Half-Chord Lemmas -/

private theorem reflectVelocity_involutive {m : ℕ} (ω : MotzkinPath m 0 0) (p d : ℤ × ℤ) :
    reflectVelocity ω p (reflectVelocity ω p d) = d := by
  dsimp [reflectVelocity]; split_ifs <;> simp

private theorem reflectVelocity_neg {m : ℕ} (ω : MotzkinPath m 0 0) (p d : ℤ × ℤ) :
    reflectVelocity ω p (-d.1, -d.2) =
      (-(reflectVelocity ω p d).1, -(reflectVelocity ω p d).2) := by
  dsimp [reflectVelocity]; split_ifs <;> simp

private def revRayState {m : ℕ} (ω : MotzkinPath m 0 0) (st : (ℤ × ℤ) × (ℤ × ℤ)) :
    (ℤ × ℤ) × (ℤ × ℤ) :=
  (st.1, (-(reflectVelocity ω st.1 st.2).1, -(reflectVelocity ω st.1 st.2).2))

private theorem revRayState_fst {m : ℕ} (ω : MotzkinPath m 0 0) (st : (ℤ × ℤ) × (ℤ × ℤ)) :
    (revRayState ω st).1 = st.1 := rfl

private theorem rayStep_revRayState {m : ℕ} (ω : MotzkinPath m 0 0) (st : (ℤ × ℤ) × (ℤ × ℤ)) :
    rayStep ω (revRayState ω (rayStep ω st)) = revRayState ω st := by
  rcases st with ⟨⟨x, y⟩, ⟨dx, dy⟩⟩; dsimp [rayStep, revRayState]; rw [reflectVelocity_involutive,
    show (x + dx + -dx, y + dy + -dy) = (x, y) from Prod.ext (by omega) (by omega),
    reflectVelocity_neg]

private theorem iterate_rayStep_revRayState {m : ℕ} (ω : MotzkinPath m 0 0)
    (st : (ℤ × ℤ) × (ℤ × ℤ)) {t k : ℕ} (hk : k ≤ t) :
    (rayStep ω)^[k] (revRayState ω ((rayStep ω)^[t] st)) =
      revRayState ω ((rayStep ω)^[t - k] st) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk),
      show t - k = (t - (k + 1)) + 1 by omega, Function.iterate_succ_apply', rayStep_revRayState]

private theorem reflectVelocity_of_horiz {m : ℕ} (ω : MotzkinPath m 0 0) {p : ℤ × ℤ} (d : ℤ × ℤ)
    (h : ∃ v : Fin (m + 2),
      p = (2 * (v.1 : ℤ) + 1, 0) ∨ p = (2 * (v.1 : ℤ) + 1, 2 * (topHeight ω v : ℤ))) :
    reflectVelocity ω p d = (d.1, -d.2) := by
  dsimp [reflectVelocity]; rw [ite_eq_left ((exists_horiz_seg_iff ω p).mpr h)]

private theorem reflectVelocity_of_vert {m : ℕ} (ω : MotzkinPath m 0 0) {p : ℤ × ℤ} (d : ℤ × ℤ)
    (hnh : ¬ ∃ v : Fin (m + 2),
      p = (2 * (v.1 : ℤ) + 1, 0) ∨ p = (2 * (v.1 : ℤ) + 1, 2 * (topHeight ω v : ℤ)))
    (hv : ∃ seg ∈ motzkinRegionSegments ω, seg.1.1 = seg.2.1 ∧ segMidpoint2 seg = p) :
    reflectVelocity ω p d = (-d.1, d.2) := by
  dsimp [reflectVelocity]; rw [ite_eq_right (mt (exists_horiz_seg_iff ω p).mp hnh), ite_eq_left hv]

private theorem iterate_rayStep_straight {m : ℕ} (ω : MotzkinPath m 0 0) (p₀ d : ℤ × ℤ) (S : ℕ)
    (hint : ∀ r : ℕ, 1 ≤ r → r ≤ S →
      let p : ℤ × ℤ := (p₀.1 + r * d.1, p₀.2 + r * d.2)
      (¬ ∃ v : Fin (m + 2),
        p = (2 * (v.1 : ℤ) + 1, 0) ∨ p = (2 * (v.1 : ℤ) + 1, 2 * (topHeight ω v : ℤ))) ∧
      (¬ ∃ seg ∈ motzkinRegionSegments ω, seg.1.1 = seg.2.1 ∧ segMidpoint2 seg = p)) :
    ∀ r ≤ S, (rayStep ω)^[r] (p₀, d) = ((p₀.1 + r * d.1, p₀.2 + r * d.2), d) := by
  intro r hr; induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hr)]
    obtain ⟨hnh, hnv⟩ := hint (r + 1) (Nat.succ_pos r) hr
    have href : reflectVelocity ω (p₀.1 + ((r + 1 : ℕ) : ℤ) * d.1,
        p₀.2 + ((r + 1 : ℕ) : ℤ) * d.2) d = d := by
      unfold reflectVelocity
      rw [ite_eq_right (mt (exists_horiz_seg_iff ω _).mp hnh), ite_eq_right hnv]
    unfold rayStep; dsimp only; rw [show (p₀.1 + (r : ℤ) * d.1 + d.1, p₀.2 + (r : ℤ) * d.2 + d.2) =
      (p₀.1 + ((r + 1 : ℕ) : ℤ) * d.1, p₀.2 + ((r + 1 : ℕ) : ℤ) * d.2) from
      Prod.ext (by push_cast; ring) (by push_cast; ring), href]

private def bottomState {m : ℕ} (i : Fin (m + 2)) (dir : Bool) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((2 * (i.1 : ℤ) + 1, 0), if dir then (-1, 1) else (1, 1))

private def topState {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2)) (fromHigh : Bool) :
    (ℤ × ℤ) × (ℤ × ℤ) :=
  ((2 * (v.1 : ℤ) + 1, 2 * (topHeight ω v : ℤ)), if fromHigh then (-1, -1) else (1, -1))

private theorem revRayState_bottomState {m : ℕ} (ω : MotzkinPath m 0 0) (i : Fin (m + 2))
    (dir : Bool) : revRayState ω (bottomState i dir) = bottomState i (!dir) := by
  dsimp [revRayState, bottomState]; rw [reflectVelocity_of_horiz ω _ ⟨i, Or.inl rfl⟩]
  cases dir <;> simp

private theorem revRayState_topState {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2))
    (fromHigh : Bool) : revRayState ω (topState ω v fromHigh) = topState ω v (!fromHigh) := by
  dsimp [revRayState, topState]; rw [reflectVelocity_of_horiz ω _ ⟨v, Or.inr rfl⟩]
  cases fromHigh <;> simp

private theorem vertSeg_down_mem_outward {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2))
    (hs : (extMotzkinPath ω).step v = .down) :
    (((v.1 : ℤ) + 1, ((extMotzkinPath ω).height v.castSucc : ℤ)),
      ((v.1 : ℤ) + 1, ((extMotzkinPath ω).height v.castSucc : ℤ) - 1)) ∈
      motzkinOutwardSegments ω :=
  mem_biUnion.mpr ⟨v, mem_univ v, List.mem_toFinset.mpr (by rw [hs]; simp [pushStepSegments])⟩

private theorem vertSeg_up_mem_outward {m : ℕ} (ω : MotzkinPath m 0 0) (v : Fin (m + 2))
    (hs : (extMotzkinPath ω).step v = .up) :
    (((v.1 : ℤ), ((extMotzkinPath ω).height v.castSucc : ℤ)),
      ((v.1 : ℤ), ((extMotzkinPath ω).height v.castSucc : ℤ) + 1)) ∈ motzkinOutwardSegments ω :=
  mem_biUnion.mpr ⟨v, mem_univ v, List.mem_toFinset.mpr (by rw [hs]; simp [pushStepSegments])⟩

private theorem chord_up_right {m : ℕ} (ω : MotzkinPath m 0 0) (i : Fin (m + 2)) :
    let v := (petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).2
    ∃ T : ℕ, 2 ≤ T ∧
      (rayStep ω)^[T] (bottomState i false) = topState ω v (decide (i = incRowHigh ω v)) ∧
      (∀ r : ℕ, 0 < r → r < T → ((rayStep ω)^[r] (bottomState i false)).1 ≠ (0, 1) ∧
        ∀ u : Fin (m + 2), ((rayStep ω)^[r] (bottomState i false)).1 ≠
          (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ))) ∧
      ((extMotzkinPath ω).step v = .down → i = incRowHigh ω v →
        ∃ r < T, ((rayStep ω)^[r] (bottomState i false)).1 =
          (2 * (v.1 : ℤ) + 2, 2 * ((extMotzkinPath ω).height v.succ : ℤ) + 1)) := by
  dsimp only; let v := (petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).2
  obtain ⟨_, hep_le_i, hi_le_v, hM_iff⟩ := matrixOfMotzkinPath_row_endpoints ω i
  obtain ⟨hlt_lh, hinc⟩ := incRow_characterization ω v
  have hv_case := (hinc i).2.mp rfl; have hn := (extMotzkinPath ω).nextHeight?_height_castSucc v
  have hstr_all : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * (v.1 - i.1) - 1 →
      let p : ℤ × ℤ := (2 * (i.1 : ℤ) + 1 + r, r)
      (¬ ∃ u : Fin (m + 2),
        p = (2 * (u.1 : ℤ) + 1, 0) ∨ p = (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ))) ∧
      (¬ ∃ seg ∈ motzkinRegionSegments ω, seg.1.1 = seg.2.1 ∧ segMidpoint2 seg = p) := by
    intro r hr1 hr2; dsimp only; refine ⟨?_, ?_⟩
    · rintro ⟨u, h0 | htop⟩
      · have := congrArg Prod.snd h0; dsimp at this; omega
      · have hx := congrArg Prod.fst htop; have hy := congrArg Prod.snd htop; dsimp at hx hy
        have hu_lt : i.1 < u.1 ∧ u.1 < v.1 := by omega
        let j : Fin (m + 1) := ⟨u.1, Nat.lt_of_lt_of_le hu_lt.2 (Nat.lt_succ_iff.mp v.2)⟩
        have hMj : matrixOfMotzkinPath ω i j = 1 := (hM_iff j).mpr ⟨by dsimp [j]; omega, hu_lt.2⟩
        simp only [matrixOfMotzkinPath_apply, ite_eq_left_iff, not_and, not_lt] at hMj
        have hle_i : u.1 - ω.height j ≤ i.1 := by
          by_contra hc; exact absurd (hMj fun h ↦ absurd h hc) zero_ne_one
        have hut : topHeight ω u ≥ ω.height j + 1 := by
          dsimp [topHeight]; rw [show u.succ = j.castSucc.succ from Fin.ext (by simp [j]),
            extMotzkinPath_height_middle]; exact le_max_right _ _
        omega
    · intro hvseg; rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨seg, _, _, hp⟩ := hvseg; have := congrArg Prod.fst hp; dsimp [segMidpoint2] at this
        omega
      · let j : Fin (m + 1) := ⟨i.1 + k, by have := v.2; omega⟩
        rw [show ((2 * (i.1 : ℤ) + 1 + ((2 * k + 1 : ℕ) : ℤ), ((2 * k + 1 : ℕ) : ℤ))) =
          (2 * (j.1 : ℤ) + 2, ((2 * k + 1 : ℕ) : ℤ)) from Prod.ext (by dsimp [j]; omega) rfl]
          at hvseg
        have hy := vert_seg_midpoint_middle ω j _ hvseg
        have hMj := (hM_iff j).mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
        simp only [matrixOfMotzkinPath_apply, ite_eq_left_iff, not_and, not_lt] at hMj
        have hle_i : j.1 - ω.height j ≤ i.1 := by
          by_contra hc; exact absurd (hMj fun h ↦ absurd h hc) zero_ne_one
        dsimp [j] at hy hle_i; omega
  have hl_or : (((extMotzkinPath ω).step v = .level ∨ (extMotzkinPath ω).step v = .down) ∧
      i = incRowLow ω v) ∨ ((extMotzkinPath ω).step v = .down ∧ i = incRowHigh ω v) := by
    rcases hv_case with ⟨hs, h1⟩ | ⟨hs, h1 | h2⟩ <;>
      [exact Or.inl ⟨Or.inl hs, h1⟩; exact Or.inl ⟨Or.inr hs, h1⟩; exact Or.inr ⟨hs, h2⟩]
  have hbf : bottomState i false = ((2 * (i.1 : ℤ) + 1, 0), (1, 1)) := rfl
  rcases hl_or with ⟨hs_or, hi_eq⟩ | ⟨hs, hi_eq⟩
  · have htop_eq : topHeight ω v = (extMotzkinPath ω).height v.castSucc := by
      dsimp [topHeight]; rcases hs_or with hs | hs <;> rw [hs] at hn
      · simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at hn; rw [← hn, max_self]
      · cases hc : (extMotzkinPath ω).height v.castSucc <;> rw [hc] at hn
        · simp at hn
        · simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hn
          rw [← hn, max_eq_left (Nat.le_succ _)]
    have hi_val : i.1 = v.1 - (extMotzkinPath ω).height v.castSucc := by
      rw [hi_eq, val_incRowLow]; rcases hs_or with hs | hs <;> simp [hs]
    have h1h := one_le_topHeight ω v
    have hdiff : v.1 - i.1 = topHeight ω v := by have := (extMotzkinPath_index_bounds ω v).1; omega
    let S := 2 * topHeight ω v - 1
    have hstr := iterate_rayStep_straight ω (2 * (i.1 : ℤ) + 1, 0) (1, 1) S
      (fun r hr1 hr2 ↦ by simpa [S, hdiff, mul_one, zero_add] using hstr_all r hr1 (by omega))
    have hne_high : i ≠ incRowHigh ω v := hi_eq ▸ hlt_lh.ne
    refine ⟨2 * topHeight ω v, by omega, ?_, ?_, fun _ hhigh ↦ absurd hhigh hne_high⟩
    · rw [show 2 * topHeight ω v = S + 1 by omega, Function.iterate_succ_apply', hbf, hstr S le_rfl]
      dsimp [rayStep]
      rw [show (2 * (i.1 : ℤ) + 1 + (S : ℤ) * 1 + 1, 0 + (S : ℤ) * 1 + 1) =
        (2 * (v.1 : ℤ) + 1, 2 * (topHeight ω v : ℤ)) from Prod.ext (by omega) (by omega),
        reflectVelocity_of_horiz ω _ ⟨v, Or.inr rfl⟩, decide_eq_false hne_high]; rfl
    · intro r hr0 hrlt; rw [hbf, hstr r (by omega)]
      refine ⟨fun h01 ↦ by have := congrArg Prod.fst h01; dsimp at this; omega, fun u hu ↦ ?_⟩
      exact (hstr_all r hr0 (by omega)).1 ⟨u, Or.inr (by simpa using hu)⟩
  · have hi_val : i.1 = v.1 - (extMotzkinPath ω).height v.succ := by
      rw [hi_eq, val_incRowHigh]; simp [hs]
    cases hc : (extMotzkinPath ω).height v.castSucc <;> rw [hs, hc] at hn
    · simp at hn
    · simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hn
      have htop_eq : topHeight ω v = (extMotzkinPath ω).height v.succ + 1 := by
        dsimp [topHeight]; rw [hc, ← hn, max_eq_left (Nat.le_succ _)]
      have hbd := extMotzkinPath_index_bounds ω v; let hR := (extMotzkinPath ω).height v.succ
      have hdiff : v.1 - i.1 = hR := by
        have : hR ≤ v.1 := by dsimp [hR]; rw [← hn]; omega
        omega
      let S := 2 * hR
      have hstr := iterate_rayStep_straight ω (2 * (i.1 : ℤ) + 1, 0) (1, 1) S (fun r hr1 hr2 ↦ by
        rcases lt_or_eq_of_le hr2 with hlt | rfl
        · simpa [S, hdiff, mul_one, zero_add] using hstr_all r hr1 (by omega)
        · refine ⟨?_, fun ⟨seg, _, _, hp⟩ ↦ ?_⟩
          · rintro ⟨u, h0 | htop⟩
            · have := congrArg Prod.snd h0; dsimp [S] at this; omega
            · have hx := congrArg Prod.fst htop; have hy := congrArg Prod.snd htop
              dsimp [S] at hx hy; have huv : u = v := Fin.ext (by omega); subst huv; omega
          · have hp1 := congrArg Prod.fst hp; dsimp [segMidpoint2, S] at hp1; omega)
      have hstep1 : (rayStep ω)^[S + 1] (bottomState i false) =
          ((2 * (v.1 : ℤ) + 2, 2 * (hR : ℤ) + 1), (-1, 1)) := by
        rw [Function.iterate_succ_apply', hbf, hstr S le_rfl]; dsimp [rayStep]
        rw [show (2 * (i.1 : ℤ) + 1 + (S : ℤ) * 1 + 1, 0 + (S : ℤ) * 1 + 1) =
          (2 * (v.1 : ℤ) + 2, 2 * (hR : ℤ) + 1) from Prod.ext (by omega) (by omega),
          reflectVelocity_of_vert ω (1, 1)
            (by rintro ⟨u, h0 | htop⟩ <;> (have := congrArg Prod.fst ‹_›; dsimp at this; omega))
            ⟨_, mem_union_left _ (vertSeg_down_mem_outward ω v hs), rfl,
              Prod.ext (by dsimp [segMidpoint2]; omega)
                (by dsimp [segMidpoint2, hR]; rw [hc, ← hn]; omega)⟩]
      have hstep2 : (rayStep ω)^[S + 2] (bottomState i false) = topState ω v true := by
        rw [show S + 2 = (S + 1) + 1 from rfl, Function.iterate_succ_apply', hstep1]
        dsimp [rayStep]; rw [show (2 * (v.1 : ℤ) + 2 + -1, 2 * (hR : ℤ) + 1 + 1) =
          (2 * (v.1 : ℤ) + 1, 2 * (topHeight ω v : ℤ)) from Prod.ext (by omega) (by omega),
          reflectVelocity_of_horiz ω _ ⟨v, Or.inr rfl⟩]; rfl
      refine ⟨S + 2, by omega, by rw [decide_eq_true hi_eq]; exact hstep2, ?_,
        fun _ _ ↦ ⟨S + 1, by omega, by rw [hstep1]⟩⟩
      intro r hr0 hrlt; rcases lt_or_eq_of_le (Nat.le_of_lt_succ hrlt) with hrS | rfl
      · rw [hbf, hstr r (Nat.le_of_lt_succ hrS)]
        refine ⟨fun h01 ↦ by have := congrArg Prod.fst h01; dsimp at this; omega, fun u hu ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hrS) with hlt' | rfl
        · exact (hstr_all r hr0 (by omega)).1 ⟨u, Or.inr (by simpa using hu)⟩
        · have hx := congrArg Prod.fst hu; have hy := congrArg Prod.snd hu
          dsimp [S] at hx hy; have huv : u = v := Fin.ext (by omega); subst huv; omega
      · rw [hstep1]
        refine ⟨fun h01 ↦ by have := congrArg Prod.fst h01; dsimp at this; omega, fun u hu ↦ ?_⟩
        have hx := congrArg Prod.fst hu; dsimp at hx; omega

private theorem chord_up_left {m : ℕ} (ω : MotzkinPath m 0 0) (i : Fin (m + 2))
    (hne0 : ¬ ((petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).1 = 0 ∧ i = 0)) :
    let v := (petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).1
    ∃ T : ℕ, 2 ≤ T ∧
      (rayStep ω)^[T] (bottomState i true) = topState ω v (decide (i = incRowHigh ω v)) ∧
      (∀ r : ℕ, 0 < r → r < T → ((rayStep ω)^[r] (bottomState i true)).1 ≠ (0, 1) ∧
        ∀ u : Fin (m + 2), ((rayStep ω)^[r] (bottomState i true)).1 ≠
          (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ))) ∧
      ((extMotzkinPath ω).step v = .up → i = incRowLow ω v →
        ∃ r < T, ((rayStep ω)^[r] (bottomState i true)).1 =
          (2 * (v.1 : ℤ), 2 * ((extMotzkinPath ω).height v.castSucc : ℤ) + 1)) := by
  dsimp only; let v := (petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).1
  obtain ⟨hep_lt, hv_le_i, hi_le_b, hM_iff⟩ := matrixOfMotzkinPath_row_endpoints ω i
  change v < _ at hep_lt; change v.1 ≤ i.1 at hv_le_i
  obtain ⟨hlt_lh, hinc⟩ := incRow_characterization ω v
  have hv_case := (hinc i).1.mp rfl; have hn := (extMotzkinPath ω).nextHeight?_height_castSucc v
  have hstr_all : ∀ r : ℕ, 1 ≤ r → r ≤ 2 * (i.1 - v.1) - 1 →
      let p : ℤ × ℤ := (2 * (i.1 : ℤ) + 1 - r, r)
      (¬ ∃ u : Fin (m + 2),
        p = (2 * (u.1 : ℤ) + 1, 0) ∨ p = (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ))) ∧
      (¬ ∃ seg ∈ motzkinRegionSegments ω, seg.1.1 = seg.2.1 ∧ segMidpoint2 seg = p) := by
    intro r hr1 hr2; dsimp only; refine ⟨?_, ?_⟩
    · rintro ⟨u, h0 | htop⟩
      · have := congrArg Prod.snd h0; dsimp at this; omega
      · have hx := congrArg Prod.fst htop; have hy := congrArg Prod.snd htop; dsimp at hx hy
        have hu_lt : v.1 < u.1 ∧ u.1 < i.1 := by omega
        let j : Fin (m + 1) := ⟨u.1 - 1, by have := i.2; omega⟩
        have hMj := (hM_iff j).mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
        simp only [matrixOfMotzkinPath_apply, ite_eq_left_iff, not_and, not_lt] at hMj
        have hlt_i : i.1 < j.1 + ω.height j + 2 := by
          by_contra hc; exact absurd (hMj fun _ ↦ Nat.not_lt.mp hc) zero_ne_one
        have hut : topHeight ω u ≥ ω.height j + 1 := by
          dsimp [topHeight]
          rw [show u.castSucc = j.castSucc.succ from Fin.ext (by dsimp [j]; omega),
            extMotzkinPath_height_middle]; exact le_max_left _ _
        dsimp [j] at hut hlt_i; omega
    · intro hvseg; rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨seg, _, _, hp⟩ := hvseg; have := congrArg Prod.fst hp; dsimp [segMidpoint2] at this
        omega
      · let j : Fin (m + 1) := ⟨i.1 - 1 - k, by have := i.2; omega⟩
        rw [show ((2 * (i.1 : ℤ) + 1 - ((2 * k + 1 : ℕ) : ℤ), ((2 * k + 1 : ℕ) : ℤ))) =
          (2 * (j.1 : ℤ) + 2, ((2 * k + 1 : ℕ) : ℤ)) from Prod.ext (by dsimp [j]; omega) rfl]
          at hvseg
        have hy := vert_seg_midpoint_middle ω j _ hvseg
        have hMj := (hM_iff j).mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
        simp only [matrixOfMotzkinPath_apply, ite_eq_left_iff, not_and, not_lt] at hMj
        have hlt_i : i.1 < j.1 + ω.height j + 2 := by
          by_contra hc; exact absurd (hMj fun _ ↦ Nat.not_lt.mp hc) zero_ne_one
        dsimp [j] at hy hlt_i; omega
  have hh_or : ((extMotzkinPath ω).step v = .up ∧ i = incRowLow ω v) ∨
      (((extMotzkinPath ω).step v = .up ∨ (extMotzkinPath ω).step v = .level) ∧
        i = incRowHigh ω v) := by
    rcases hv_case with ⟨hs, h1 | h2⟩ | ⟨hs, h2⟩ <;>
      [exact Or.inl ⟨hs, h1⟩; exact Or.inr ⟨Or.inl hs, h2⟩; exact Or.inr ⟨Or.inr hs, h2⟩]
  have hbt : bottomState i true = ((2 * (i.1 : ℤ) + 1, 0), (-1, 1)) := rfl
  rcases hh_or with ⟨hs, hi_eq⟩ | ⟨hs_or, hi_eq⟩
  · have hv_ne0 : v.1 ≠ 0 := fun hv0 ↦ hne0 ⟨Fin.ext hv0, by
      rw [hi_eq]; apply Fin.ext
      rw [val_incRowLow, show v = 0 from Fin.ext hv0, extMotzkinPath_step_zero]
      simp [(extMotzkinPath ω).height_zero]⟩
    have hi_val : i.1 = v.1 + (extMotzkinPath ω).height v.castSucc := by
      rw [hi_eq, val_incRowLow]; simp [hs]
    rw [hs, MotzkinStep.nextHeight?_up, Option.some.injEq] at hn
    have htop_eq : topHeight ω v = (extMotzkinPath ω).height v.castSucc + 1 := by
      dsimp [topHeight]; rw [← hn, max_eq_right (Nat.le_succ _)]
    let hL := (extMotzkinPath ω).height v.castSucc; have hdiff : i.1 - v.1 = hL := by omega
    let S := 2 * hL
    have hstr := iterate_rayStep_straight ω (2 * (i.1 : ℤ) + 1, 0) (-1, 1) S (fun r hr1 hr2 ↦ by
      rw [show (2 * (i.1 : ℤ) + 1 + (r : ℤ) * -1, 0 + (r : ℤ) * 1) =
        (2 * (i.1 : ℤ) + 1 - r, (r : ℤ)) from Prod.ext (by omega) (by omega)]
      rcases lt_or_eq_of_le hr2 with hlt | rfl
      · exact hstr_all r hr1 (by omega)
      · refine ⟨?_, fun ⟨seg, _, _, hp⟩ ↦ ?_⟩
        · rintro ⟨u, h0 | htop⟩
          · have := congrArg Prod.snd h0; dsimp [S] at this; omega
          · have hx := congrArg Prod.fst htop; have hy := congrArg Prod.snd htop
            dsimp [S] at hx hy; have huv : u = v := Fin.ext (by omega); subst huv; omega
        · have hp1 := congrArg Prod.fst hp; dsimp [segMidpoint2, S] at hp1; omega)
    have hstep1 : (rayStep ω)^[S + 1] (bottomState i true) =
        ((2 * (v.1 : ℤ), 2 * (hL : ℤ) + 1), (1, 1)) := by
      rw [Function.iterate_succ_apply', hbt, hstr S le_rfl]; dsimp [rayStep]
      rw [show (2 * (i.1 : ℤ) + 1 + (S : ℤ) * -1 + -1, 0 + (S : ℤ) * 1 + 1) =
        (2 * (v.1 : ℤ), 2 * (hL : ℤ) + 1) from Prod.ext (by omega) (by omega),
        reflectVelocity_of_vert ω (-1, 1)
          (by rintro ⟨u, h0 | htop⟩ <;> (have := congrArg Prod.fst ‹_›; dsimp at this; omega))
          ⟨_, mem_union_left _ (vertSeg_up_mem_outward ω v hs), rfl,
            Prod.ext (by dsimp [segMidpoint2]; omega) (by dsimp [segMidpoint2, hL]; omega)⟩]; simp
    have hstep2 : (rayStep ω)^[S + 2] (bottomState i true) = topState ω v false := by
      rw [show S + 2 = (S + 1) + 1 from rfl, Function.iterate_succ_apply', hstep1]; dsimp [rayStep]
      rw [show (2 * (v.1 : ℤ) + 1, 2 * (hL : ℤ) + 1 + 1) =
        (2 * (v.1 : ℤ) + 1, 2 * (topHeight ω v : ℤ)) from Prod.ext rfl (by omega),
        reflectVelocity_of_horiz ω _ ⟨v, Or.inr rfl⟩]; rfl
    have hne_high : i ≠ incRowHigh ω v := hi_eq ▸ hlt_lh.ne
    refine ⟨S + 2, by omega, by rw [decide_eq_false hne_high]; exact hstep2, ?_,
      fun _ _ ↦ ⟨S + 1, by omega, by rw [hstep1]⟩⟩
    intro r hr0 hrlt; rcases lt_or_eq_of_le (Nat.le_of_lt_succ hrlt) with hrS | rfl
    · rw [hbt, hstr r (Nat.le_of_lt_succ hrS)]
      refine ⟨fun h01 ↦ by have := congrArg Prod.fst h01; dsimp [S] at this; omega, fun u hu ↦ ?_⟩
      rw [show (2 * (i.1 : ℤ) + 1 + (r : ℤ) * -1, 0 + (r : ℤ) * 1) =
        (2 * (i.1 : ℤ) + 1 - r, (r : ℤ)) from Prod.ext (by omega) (by omega)] at hu
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hrS) with hlt' | rfl
      · exact (hstr_all r hr0 (by omega)).1 ⟨u, Or.inr hu⟩
      · have hx := congrArg Prod.fst hu; have hy := congrArg Prod.snd hu
        dsimp [S] at hx hy; have huv : u = v := Fin.ext (by omega); subst huv; omega
    · rw [hstep1]
      refine ⟨fun h01 ↦ by have := congrArg Prod.fst h01; dsimp at this; omega, fun u hu ↦ ?_⟩
      have hx := congrArg Prod.fst hu; dsimp at hx; omega
  · have htop_eq : topHeight ω v = (extMotzkinPath ω).height v.succ := by
      dsimp [topHeight]; rcases hs_or with hs | hs <;> rw [hs] at hn
      · simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hn
        rw [← hn, max_eq_right (Nat.le_succ _)]
      · simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at hn; rw [← hn, max_self]
    have hi_val : i.1 = v.1 + (extMotzkinPath ω).height v.succ := by
      rw [hi_eq, val_incRowHigh]; rcases hs_or with hs | hs <;> simp [hs]
    have h1h := one_le_topHeight ω v; have hdiff : i.1 - v.1 = topHeight ω v := by omega
    let S := 2 * topHeight ω v - 1
    have hstr := iterate_rayStep_straight ω (2 * (i.1 : ℤ) + 1, 0) (-1, 1) S (fun r hr1 hr2 ↦ by
      rw [show (2 * (i.1 : ℤ) + 1 + (r : ℤ) * -1, 0 + (r : ℤ) * 1) =
        (2 * (i.1 : ℤ) + 1 - r, (r : ℤ)) from Prod.ext (by omega) (by omega)]
      exact hstr_all r hr1 (by omega))
    refine ⟨2 * topHeight ω v, by omega, ?_, ?_,
      fun _ hlow ↦ absurd (hlow.symm.trans hi_eq) hlt_lh.ne⟩
    · rw [show 2 * topHeight ω v = S + 1 by omega, Function.iterate_succ_apply', hbt, hstr S le_rfl]
      dsimp [rayStep]; rw [show (2 * (i.1 : ℤ) + 1 + (S : ℤ) * -1 + -1, 0 + (S : ℤ) * 1 + 1) =
        (2 * (v.1 : ℤ) + 1, 2 * (topHeight ω v : ℤ)) from Prod.ext (by omega) (by omega),
        reflectVelocity_of_horiz ω _ ⟨v, Or.inr rfl⟩, decide_eq_true hi_eq]; rfl
    · intro r hr0 hrlt; rw [hbt, hstr r (by omega)]
      refine ⟨fun h01 ↦ by have := congrArg Prod.fst h01; dsimp [S] at this; omega, fun u hu ↦ ?_⟩
      rw [show (2 * (i.1 : ℤ) + 1 + (r : ℤ) * -1, 0 + (r : ℤ) * 1) =
        (2 * (i.1 : ℤ) + 1 - r, (r : ℤ)) from Prod.ext (by omega) (by omega)] at hu
      exact (hstr_all r hr0 (by omega)).1 ⟨u, Or.inr hu⟩

/-! ### Directed-Edge Orbit, Full Vertex Bounce, and Proof of Ray-Shooting Proposition -/

private def dirEdgeSrc {m : ℕ} (ω : MotzkinPath m 0 0) (e : Fin (m + 2) × Bool) : Fin (m + 2) :=
  if e.2 then (petrieMatrixEndpoints (matrixOfMotzkinPath ω) e.1).2
  else (petrieMatrixEndpoints (matrixOfMotzkinPath ω) e.1).1

private def dirEdgeDst {m : ℕ} (ω : MotzkinPath m 0 0) (e : Fin (m + 2) × Bool) : Fin (m + 2) :=
  if e.2 then (petrieMatrixEndpoints (matrixOfMotzkinPath ω) e.1).1
  else (petrieMatrixEndpoints (matrixOfMotzkinPath ω) e.1).2

private def flipDirEdge {m : ℕ} (e : Fin (m + 2) × Bool) : Fin (m + 2) × Bool := (e.1, !e.2)

private def nextDirEdge {m : ℕ} (ω : MotzkinPath m 0 0) (e : Fin (m + 2) × Bool) :
    Fin (m + 2) × Bool :=
  let v := dirEdgeDst ω e
  let i' := if e.1 = incRowHigh ω v then incRowLow ω v else incRowHigh ω v
  (i', decide ((petrieMatrixEndpoints (matrixOfMotzkinPath ω) i').2 = v))

private theorem flipDirEdge_involutive {m : ℕ} (e : Fin (m + 2) × Bool) :
    flipDirEdge (flipDirEdge e) = e := by rcases e with ⟨i, b⟩; simp [flipDirEdge]

private theorem dirEdgeDst_flipDirEdge {m : ℕ} (ω : MotzkinPath m 0 0) (e : Fin (m + 2) × Bool) :
    dirEdgeDst ω (flipDirEdge e) = dirEdgeSrc ω e := by rcases e with ⟨i, (_ | _)⟩ <;> rfl

private theorem dirEdgeSrc_ne_dst {m : ℕ} (ω : MotzkinPath m 0 0) (e : Fin (m + 2) × Bool) :
    dirEdgeSrc ω e ≠ dirEdgeDst ω e := by
  have hlt := (matrixOfMotzkinPath_row_endpoints ω e.1).1
  rcases e with ⟨i, (_ | _)⟩ <;> [exact hlt.ne; exact hlt.ne']

private theorem row_incident_iff {m : ℕ} (ω : MotzkinPath m 0 0) (v i : Fin (m + 2)) :
    ((petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).1 = v ∨
      (petrieMatrixEndpoints (matrixOfMotzkinPath ω) i).2 = v) ↔
      (i = incRowLow ω v ∨ i = incRowHigh ω v) := by
  obtain ⟨_, hinc⟩ := incRow_characterization ω v; rw [(hinc i).1, (hinc i).2]
  cases (extMotzkinPath ω).step v <;> simp; tauto

private theorem nextDirEdge_props {m : ℕ} (ω : MotzkinPath m 0 0) (e : Fin (m + 2) × Bool) :
    (nextDirEdge ω e).1 ≠ e.1 ∧ dirEdgeSrc ω (nextDirEdge ω e) = dirEdgeDst ω e ∧
      nextDirEdge ω (flipDirEdge (nextDirEdge ω e)) = flipDirEdge e := by
  rcases e with ⟨i, dir⟩; let v := dirEdgeDst ω (i, dir)
  have hinc_i : i = incRowLow ω v ∨ i = incRowHigh ω v := (row_incident_iff ω v i).mp
    (by cases dir <;> [exact Or.inr rfl; exact Or.inl rfl])
  have hlt_lh := (incRow_characterization ω v).1
  let i' := if i = incRowHigh ω v then incRowLow ω v else incRowHigh ω v
  have hi'_ne : i' ≠ i := by dsimp [i']; split_ifs with h <;>
    [exact h ▸ hlt_lh.ne; exact (hinc_i.resolve_right h) ▸ hlt_lh.ne']
  have hi'_inc : i' = incRowLow ω v ∨ i' = incRowHigh ω v := by
    dsimp [i']; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hi'_back : (if i' = incRowHigh ω v then incRowLow ω v else incRowHigh ω v) = i := by
    dsimp [i']; split_ifs <;> simp_all [hlt_lh.ne]
  have hep' := (row_incident_iff ω v i').mpr hi'_inc
  have hsrc : dirEdgeSrc ω (nextDirEdge ω (i, dir)) = v := by
    change dirEdgeSrc ω (i', decide ((petrieMatrixEndpoints (matrixOfMotzkinPath ω) i').2 = v)) = v
    by_cases hb : (petrieMatrixEndpoints (matrixOfMotzkinPath ω) i').2 = v <;>
      [simp [dirEdgeSrc, hb]; simp [dirEdgeSrc, hb, hep'.resolve_right hb]]
  refine ⟨hi'_ne, hsrc, ?_⟩; generalize hx : flipDirEdge (nextDirEdge ω (i, dir)) = x
  have hdst_x : dirEdgeDst ω x = v := by rw [← hx, dirEdgeDst_flipDirEdge, hsrc]
  have hfst_x : x.1 = i' := by rw [← hx]; rfl
  dsimp only [nextDirEdge]; rw [hdst_x, hfst_x, hi'_back]; congr 1
  have hlt_i := (matrixOfMotzkinPath_row_endpoints ω i).1
  cases dir <;> [exact decide_eq_true rfl; exact decide_eq_false hlt_i.ne']

private theorem nextDirEdge_injective {m : ℕ} (ω : MotzkinPath m 0 0) :
    Function.Injective (nextDirEdge ω) := fun e₁ e₂ h ↦ by
  have h₁ := congrArg flipDirEdge (nextDirEdge_props ω e₁).2.2
  have h₂ := congrArg flipDirEdge (nextDirEdge_props ω e₂).2.2
  rw [flipDirEdge_involutive] at h₁ h₂; rw [← h₁, h, h₂]

private theorem iterate_nextDirEdge_flip {m : ℕ} (ω : MotzkinPath m 0 0) (d : ℕ)
    (e : Fin (m + 2) × Bool) :
    (nextDirEdge ω)^[d] (flipDirEdge ((nextDirEdge ω)^[d] e)) = flipDirEdge e := by
  induction d with | zero => rfl | succ d ih => rw [Function.iterate_succ_apply,
    Function.iterate_succ_apply' (nextDirEdge ω) d e, (nextDirEdge_props ω _).2.2, ih]

private theorem iterate_nextDirEdge_ne_flip {m : ℕ} (ω : MotzkinPath m 0 0) (d : ℕ)
    (e : Fin (m + 2) × Bool) : (nextDirEdge ω)^[d] e ≠ flipDirEdge e := by
  intro h; rcases Nat.even_or_odd d with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [Function.iterate_add_apply] at h
    have heq := (nextDirEdge_injective ω).iterate q (h.trans (iterate_nextDirEdge_flip ω q e).symm)
    rcases hq : (nextDirEdge ω)^[q] e with ⟨i, (_ | _)⟩ <;> simp [hq, flipDirEdge] at heq
  · rw [show 2 * q + 1 = q + (q + 1) by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply'] at h
    have heq := (nextDirEdge_injective ω).iterate q (h.trans (iterate_nextDirEdge_flip ω q e).symm)
    exact (nextDirEdge_props ω _).1 (by simpa [flipDirEdge] using congrArg Prod.fst heq)

private theorem exists_iterate_nextDirEdge_eq {m : ℕ} (ω : MotzkinPath m 0 0)
    (e : Fin (m + 2) × Bool) : ∃ d : ℕ, 0 < d ∧ (nextDirEdge ω)^[d] e = e := by
  let N := Fintype.card (Fin (m + 2) × Bool)
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 1) ↦ (nextDirEdge ω)^[k.1] e) (by simp [N])
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hab.symm))
  refine ⟨b.1 - a.1, by omega, (nextDirEdge_injective ω).iterate a.1 ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact heq.symm

private def orbitLen {m : ℕ} (ω : MotzkinPath m 0 0) : ℕ :=
  Nat.find (exists_iterate_nextDirEdge_eq ω (0, false))

private def orbEdge {m : ℕ} (ω : MotzkinPath m 0 0) (k : ℕ) : Fin (m + 2) × Bool :=
  (nextDirEdge ω)^[k] (0, false)

private theorem orbit_structure {m : ℕ} (ω : MotzkinPath m 0 0) :
    2 ≤ orbitLen ω ∧ orbitLen ω ≤ m + 2 ∧ orbEdge ω (orbitLen ω) = (0, false) ∧
      orbEdge ω (orbitLen ω - 1) = (incRowHigh ω 0, true) ∧
      Function.Injective (fun k : Fin (orbitLen ω) ↦ (orbEdge ω k.1).1) ∧
      Function.Injective (fun k : Fin (orbitLen ω) ↦ dirEdgeDst ω (orbEdge ω k.1)) ∧
      (∀ k < orbitLen ω - 1, dirEdgeDst ω (orbEdge ω k) ≠ 0) := by
  obtain ⟨hpos, hper⟩ := Nat.find_spec (exists_iterate_nextDirEdge_eq ω (0, false))
  change 0 < orbitLen ω at hpos; change orbEdge ω (orbitLen ω) = (0, false) at hper
  have horb_succ : ∀ n, orbEdge ω (n + 1) = nextDirEdge ω (orbEdge ω n) := fun n ↦
    Function.iterate_succ_apply' (nextDirEdge ω) n (0, false)
  have hfst_lt : ∀ a b : Fin (orbitLen ω), a.1 < b.1 → (orbEdge ω a.1).1 ≠ (orbEdge ω b.1).1 := by
    intro a b hlt hab
    have hshift : orbEdge ω b.1 = (nextDirEdge ω)^[b.1 - a.1] (orbEdge ω a.1) := by
      dsimp [orbEdge]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    by_cases hdir : (orbEdge ω b.1).2 = (orbEdge ω a.1).2
    · have heq : orbEdge ω b.1 = orbEdge ω a.1 := Prod.ext hab.symm hdir; rw [hshift] at heq
      have hsub : orbEdge ω (b.1 - a.1) = (0, false) := (nextDirEdge_injective ω).iterate a.1
        (by dsimp [orbEdge]; rw [← Function.iterate_add_apply, Nat.add_comm a.1 (b.1 - a.1),
          Function.iterate_add_apply]; exact heq)
      have hlt_find : b.1 - a.1 < Nat.find (exists_iterate_nextDirEdge_eq ω (0, false)) := by
        change b.1 - a.1 < orbitLen ω; have := b.2; omega
      exact Nat.find_min (exists_iterate_nextDirEdge_eq ω (0, false)) hlt_find ⟨by omega, hsub⟩
    · have hfl : orbEdge ω b.1 = flipDirEdge (orbEdge ω a.1) := Prod.ext hab.symm (by
        cases h1 : (orbEdge ω a.1).2 <;> cases h2 : (orbEdge ω b.1).2 <;> simp_all [flipDirEdge])
      exact iterate_nextDirEdge_ne_flip ω (b.1 - a.1) (orbEdge ω a.1) (hshift ▸ hfl)
  have hfst_inj : Function.Injective (fun k : Fin (orbitLen ω) ↦ (orbEdge ω k.1).1) :=
    fun a b h ↦ by by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt <;>
      [exact hfst_lt a b hlt h; exact hfst_lt b a hlt h.symm]
  have hle_m2 : orbitLen ω ≤ m + 2 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hfst_inj
  have hdst_lt : ∀ a b : Fin (orbitLen ω), a.1 < b.1 →
      dirEdgeDst ω (orbEdge ω a.1) ≠ dirEdgeDst ω (orbEdge ω b.1) := by
    intro a b hlt hab; let v := dirEdgeDst ω (orbEdge ω a.1)
    have ha_inc : (orbEdge ω a.1).1 = incRowLow ω v ∨ (orbEdge ω a.1).1 = incRowHigh ω v :=
      (row_incident_iff ω v _).mp (by
        cases h : (orbEdge ω a.1).2 <;>
          [exact Or.inr (by simp [v, dirEdgeDst, h]); exact Or.inl (by simp [v, dirEdgeDst, h])])
    have hb_inc : (orbEdge ω b.1).1 = incRowLow ω v ∨ (orbEdge ω b.1).1 = incRowHigh ω v :=
      (row_incident_iff ω v _).mp (by
        have hv : dirEdgeDst ω (orbEdge ω b.1) = v := hab.symm; cases h : (orbEdge ω b.1).2 <;>
          [exact Or.inr (by simpa [dirEdgeDst, h] using hv);
           exact Or.inl (by simpa [dirEdgeDst, h] using hv)])
    have hne_ab := hfst_lt a b hlt; have hlt_lh := (incRow_characterization ω v).1
    have hnxt_eq : (orbEdge ω (a.1 + 1)).1 = (orbEdge ω b.1).1 := by
      rw [horb_succ]
      change (if (orbEdge ω a.1).1 = incRowHigh ω v then incRowLow ω v else incRowHigh ω v) = _
      rcases ha_inc with ha1 | ha2 <;> rcases hb_inc with hb1 | hb2
      · exact (hne_ab (ha1.trans hb1.symm)).elim
      · rw [ite_eq_right (ha1 ▸ hlt_lh.ne), hb2]
      · rw [ite_eq_left ha2, hb1]
      · exact (hne_ab (ha2.trans hb2.symm)).elim
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq
    · exact hfst_lt ⟨a.1 + 1, hlt'.trans b.2⟩ b hlt' hnxt_eq
    · have hstep : orbEdge ω b.1 = nextDirEdge ω (orbEdge ω a.1) := by rw [← heq, horb_succ]
      exact dirEdgeSrc_ne_dst ω (orbEdge ω b.1)
        (by rw [hstep, (nextDirEdge_props ω _).2.1, ← hstep, hab])
  have hdst_inj : Function.Injective (fun k : Fin (orbitLen ω) ↦ dirEdgeDst ω (orbEdge ω k.1)) :=
    fun a b h ↦ by by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt <;>
      [exact hdst_lt a b hlt h; exact hdst_lt b a hlt h.symm]
  have hlow0 : incRowLow ω 0 = 0 := Fin.ext (by
    rw [val_incRowLow, extMotzkinPath_step_zero]; simp [(extMotzkinPath ω).height_zero])
  have h1_0 : (extMotzkinPath ω).height (0 : Fin (m + 2)).succ = 1 := by
    simpa [ω.height_zero] using extMotzkinPath_height_middle ω 0
  have hhigh0_val : (incRowHigh ω 0).1 = 1 := by
    rw [val_incRowHigh, ite_eq_right (by rw [extMotzkinPath_step_zero]; decide), h1_0]; simp
  have hdst_high0 : dirEdgeDst ω (incRowHigh ω 0, true) = 0 :=
    ((incRow_characterization ω 0).2 (incRowHigh ω 0)).1.mpr
      (Or.inl ⟨extMotzkinPath_step_zero ω, Or.inr rfl⟩)
  have hpre0 : nextDirEdge ω (incRowHigh ω 0, true) = (0, false) := by
    dsimp [nextDirEdge]; rw [hdst_high0, ite_eq_left rfl, hlow0]
    exact Prod.ext rfl (decide_eq_false fun h ↦
      Fin.not_lt_zero _ (h ▸ (matrixOfMotzkinPath_row_endpoints ω 0).1))
  have hlast : orbEdge ω (orbitLen ω - 1) = (incRowHigh ω 0, true) :=
    nextDirEdge_injective ω (by rw [← horb_succ, Nat.sub_add_cancel hpos, hper, hpre0])
  have hge2 : 2 ≤ orbitLen ω := by
    by_contra hlt2; rw [show orbitLen ω - 1 = 0 by omega] at hlast
    have hv := congrArg (fun x ↦ x.1.1) hlast; dsimp [orbEdge] at hv; rw [hhigh0_val] at hv
    simp at hv
  exact ⟨hge2, hle_m2, hper, hlast, hfst_inj, hdst_inj, fun k hk hk0 ↦
    hdst_lt ⟨k, by omega⟩ ⟨orbitLen ω - 1, by omega⟩ hk
      (by rw [hk0]; dsimp; rw [hlast, hdst_high0])⟩

private theorem half_chord_up {m : ℕ} (ω : MotzkinPath m 0 0) (e : Fin (m + 2) × Bool)
    (hv0 : dirEdgeDst ω e ≠ 0) :
    let v := dirEdgeDst ω e
    ∃ T : ℕ, 2 ≤ T ∧
      (rayStep ω)^[T] (bottomState e.1 e.2) = topState ω v (decide (e.1 = incRowHigh ω v)) ∧
      (∀ r : ℕ, 0 < r → r < T → ((rayStep ω)^[r] (bottomState e.1 e.2)).1 ≠ (0, 1) ∧
        ∀ u : Fin (m + 2), ((rayStep ω)^[r] (bottomState e.1 e.2)).1 ≠
          (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ))) ∧
      ((extMotzkinPath ω).step v = .down → e.1 = incRowHigh ω v →
        ∃ r < T, ((rayStep ω)^[r] (bottomState e.1 e.2)).1 =
          (2 * (v.1 : ℤ) + 2, 2 * ((extMotzkinPath ω).height v.succ : ℤ) + 1)) ∧
      ((extMotzkinPath ω).step v = .up → e.1 = incRowLow ω v →
        ∃ r < T, ((rayStep ω)^[r] (bottomState e.1 e.2)).1 =
          (2 * (v.1 : ℤ), 2 * ((extMotzkinPath ω).height v.castSucc : ℤ) + 1)) := by
  rcases e with ⟨i, (_ | _)⟩
  · simp only [dirEdgeDst, Bool.false_eq_true, ite_false] at hv0 ⊢
    obtain ⟨T, hT2, htop, hint, hdown⟩ := chord_up_right ω i
    refine ⟨T, hT2, htop, hint, hdown, fun hup _ ↦ ?_⟩
    rcases ((incRow_characterization ω _).2 i).2.mp rfl with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
      rw [hup] at hs <;> cases hs
  · simp only [dirEdgeDst, ite_true] at hv0 ⊢
    obtain ⟨T, hT2, htop, hint, hup⟩ := chord_up_left ω i (fun h ↦ hv0 h.1)
    refine ⟨T, hT2, htop, hint, fun hdown _ ↦ ?_, hup⟩
    rcases ((incRow_characterization ω _).2 i).1.mp rfl with ⟨hs, _⟩ | ⟨hs, _⟩ <;>
      rw [hdown] at hs <;> cases hs

private theorem bounce_at_vertex {m : ℕ} (ω : MotzkinPath m 0 0) (e : Fin (m + 2) × Bool)
    (hv0 : dirEdgeDst ω e ≠ 0) :
    let v := dirEdgeDst ω e
    ∃ T : ℕ, 0 < T ∧
      (rayStep ω)^[T] (bottomState e.1 e.2) =
        bottomState (nextDirEdge ω e).1 (nextDirEdge ω e).2 ∧
      (∀ r : ℕ, 0 < r → r ≤ T → ((rayStep ω)^[r] (bottomState e.1 e.2)).1 ≠ (0, 1)) ∧
      (∀ u : Fin (m + 2), (∃ r : ℕ, 0 < r ∧ r ≤ T ∧
        ((rayStep ω)^[r] (bottomState e.1 e.2)).1 =
          (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ))) ↔ u = v) ∧
      (∀ seg ∈ (pushStepSegments v.1 ((extMotzkinPath ω).height v.castSucc)
          ((extMotzkinPath ω).step v)).toFinset,
        ∃ r ≤ T, ((rayStep ω)^[r] (bottomState e.1 e.2)).1 = segMidpoint2 seg) := by
  dsimp only; set v := dirEdgeDst ω e; let e₂ := flipDirEdge (nextDirEdge ω e)
  have hv₂ : dirEdgeDst ω e₂ = v := by rw [dirEdgeDst_flipDirEdge, (nextDirEdge_props ω e).2.1]
  obtain ⟨T₁, hT₁, htop₁, hint₁, hdown₁, hup₁⟩ := half_chord_up ω e hv0
  obtain ⟨T₂, hT₂, htop₂, hint₂, hdown₂, hup₂⟩ := half_chord_up ω e₂ (hv₂ ▸ hv0)
  rw [hv₂] at htop₂ hdown₂ hup₂
  have he_inc : e.1 = incRowLow ω v ∨ e.1 = incRowHigh ω v := (row_incident_iff ω v e.1).mp
    (by rcases e with ⟨i, (_ | _)⟩ <;> [exact Or.inr rfl; exact Or.inl rfl])
  have hlt_lh := (incRow_characterization ω v).1
  have hb_flip : decide (e₂.1 = incRowHigh ω v) = !decide (e.1 = incRowHigh ω v) := by
    change decide ((if e.1 = incRowHigh ω v then incRowLow ω v else incRowHigh ω v) =
      incRowHigh ω v) = !decide (e.1 = incRowHigh ω v); split_ifs with h <;> simp [h, hlt_lh.ne]
  have htail : ∀ k ≤ T₂, (rayStep ω)^[k + T₁] (bottomState e.1 e.2) =
      revRayState ω ((rayStep ω)^[T₂ - k] (bottomState e₂.1 e₂.2)) := fun k hk ↦ by
    rw [Function.iterate_add_apply, htop₁, show topState ω v (decide (e.1 = incRowHigh ω v)) =
      revRayState ω ((rayStep ω)^[T₂] (bottomState e₂.1 e₂.2)) by
      rw [htop₂, revRayState_topState, hb_flip, Bool.not_not], iterate_rayStep_revRayState ω _ hk]
  have hend : (rayStep ω)^[T₂ + T₁] (bottomState e.1 e.2) =
      bottomState (nextDirEdge ω e).1 (nextDirEdge ω e).2 := by
    rw [htail T₂ le_rfl, Nat.sub_self, Function.iterate_zero_apply, revRayState_bottomState]
    simp [e₂, flipDirEdge]
  refine ⟨T₂ + T₁, by omega, hend, ?_, ?_, ?_⟩
  · intro r hr0 hrle; rcases lt_trichotomy r T₁ with hlt | rfl | hgt
    · exact (hint₁ r hr0 hlt).1
    · rw [htop₁]; intro hc; have hy := congrArg Prod.snd hc; have := one_le_topHeight ω v
      dsimp [topState] at hy; omega
    · rcases eq_or_lt_of_le hrle with rfl | hlt'
      · rw [hend]; intro hc; have hy := congrArg Prod.snd hc; dsimp [bottomState] at hy; omega
      · have hpos := htail (r - T₁) (by omega); rw [Nat.sub_add_cancel hgt.le] at hpos
        rw [hpos, revRayState_fst]; exact (hint₂ (T₂ - (r - T₁)) (by omega) (by omega)).1
  · intro u; refine ⟨?_, by rintro rfl; exact ⟨T₁, by omega, by omega, by rw [htop₁]; rfl⟩⟩
    rintro ⟨r, hr0, hrle, hu⟩; rcases lt_trichotomy r T₁ with hlt | rfl | hgt
    · exact ((hint₁ r hr0 hlt).2 u hu).elim
    · rw [htop₁] at hu; have hx := congrArg Prod.fst hu; dsimp [topState] at hx
      exact Fin.ext (by omega)
    · rcases eq_or_lt_of_le hrle with rfl | hlt'
      · rw [hend] at hu; have hy := congrArg Prod.snd hu; have := one_le_topHeight ω u
        dsimp [bottomState] at hy; omega
      · have hpos := htail (r - T₁) (by omega); rw [Nat.sub_add_cancel hgt.le] at hpos
        rw [hpos, revRayState_fst] at hu
        exact ((hint₂ (T₂ - (r - T₁)) (by omega) (by omega)).2 u hu).elim
  · intro seg hseg; rw [List.mem_toFinset] at hseg
    have hn := (extMotzkinPath ω).nextHeight?_height_castSucc v
    cases hs : (extMotzkinPath ω).step v <;> rw [hs] at hseg hn
    · simp only [MotzkinStep.nextHeight?_up, Option.some.injEq] at hn
      have htop_eq : topHeight ω v = (extMotzkinPath ω).height v.castSucc + 1 := by
        dsimp [topHeight]; rw [← hn, max_eq_right (Nat.le_succ _)]
      rcases (by simpa [pushStepSegments] using hseg) with rfl | rfl
      · rw [show segMidpoint2 (((v.1 : ℤ), ((extMotzkinPath ω).height v.castSucc : ℤ)),
          ((v.1 : ℤ), ((extMotzkinPath ω).height v.castSucc : ℤ) + 1)) =
          (2 * (v.1 : ℤ), 2 * ((extMotzkinPath ω).height v.castSucc : ℤ) + 1) from
          Prod.ext (by dsimp [segMidpoint2]; omega) (by dsimp [segMidpoint2]; omega)]
        rcases he_inc with hlow | hhigh
        · obtain ⟨r, hr, hpos⟩ := hup₁ hs hlow; exact ⟨r, by omega, hpos⟩
        · have he₂_low : e₂.1 = incRowLow ω v := by
            change (if e.1 = incRowHigh ω v then incRowLow ω v else incRowHigh ω v) = _
            rw [ite_eq_left hhigh]
          obtain ⟨r, hr, hpos⟩ := hup₂ hs he₂_low; exact ⟨(T₂ - r) + T₁, by omega,
            by rw [htail (T₂ - r) (by omega), Nat.sub_sub_self hr.le, revRayState_fst, hpos]⟩
      · refine ⟨T₁, by omega, ?_⟩; rw [htop₁]; dsimp [topState, segMidpoint2]; rw [htop_eq]
        exact Prod.ext (by omega) (by omega)
    · simp only [MotzkinStep.nextHeight?_level, Option.some.injEq] at hn
      have htop_eq : topHeight ω v = (extMotzkinPath ω).height v.castSucc := by
        dsimp [topHeight]; rw [← hn, max_self]
      obtain rfl := (by simpa [pushStepSegments] using hseg)
      refine ⟨T₁, by omega, ?_⟩; rw [htop₁]; dsimp [topState, segMidpoint2]; rw [htop_eq]
      exact Prod.ext (by omega) (by omega)
    · obtain ⟨h', hc⟩ : ∃ h', (extMotzkinPath ω).height v.castSucc = h' + 1 := by
        cases hc : (extMotzkinPath ω).height v.castSucc <;> [simp [hc] at hn; exact ⟨_, rfl⟩]
      rw [hc] at hn; simp only [MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hn
      have htop_eq : topHeight ω v = (extMotzkinPath ω).height v.castSucc := by
        dsimp [topHeight]; rw [hc, ← hn, max_eq_left (Nat.le_succ _)]
      rcases (by simpa [pushStepSegments] using hseg) with rfl | rfl
      · refine ⟨T₁, by omega, ?_⟩; rw [htop₁]; dsimp [topState, segMidpoint2]; rw [htop_eq]
        exact Prod.ext (by omega) (by omega)
      · rw [show segMidpoint2 (((v.1 : ℤ) + 1, ((extMotzkinPath ω).height v.castSucc : ℤ)),
          ((v.1 : ℤ) + 1, ((extMotzkinPath ω).height v.castSucc : ℤ) - 1)) =
          (2 * (v.1 : ℤ) + 2, 2 * ((extMotzkinPath ω).height v.succ : ℤ) + 1) from
          Prod.ext (by dsimp [segMidpoint2]; omega)
            (by dsimp [segMidpoint2]; rw [hc, ← hn]; omega)]
        rcases he_inc with hlow | hhigh
        · have he₂_high : e₂.1 = incRowHigh ω v := by
            change (if e.1 = incRowHigh ω v then incRowLow ω v else incRowHigh ω v) = _
            rw [ite_eq_right (hlow ▸ hlt_lh.ne)]
          obtain ⟨r, hr, hpos⟩ := hdown₂ hs he₂_high; exact ⟨(T₂ - r) + T₁, by omega,
            by rw [htail (T₂ - r) (by omega), Nat.sub_sub_self hr.le, revRayState_fst, hpos]⟩
        · obtain ⟨r, hr, hpos⟩ := hdown₁ hs hhigh; exact ⟨r, by omega, hpos⟩

private theorem final_chord_at_zero {m : ℕ} (ω : MotzkinPath m 0 0) :
    let st₀ := bottomState (incRowHigh ω 0) true
    ((rayStep ω)^[3] st₀).1 = (0, 1) ∧ (∀ r < 3, ((rayStep ω)^[r] st₀).1 ≠ (0, 1)) ∧
      (∀ u : Fin (m + 2), (∃ r : ℕ, 0 < r ∧ r ≤ 3 ∧
        ((rayStep ω)^[r] st₀).1 = (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ))) ↔ u = 0) ∧
      (∀ seg ∈ (pushStepSegments (0 : Fin (m + 2)).1
          ((extMotzkinPath ω).height (0 : Fin (m + 2)).castSucc)
          ((extMotzkinPath ω).step 0)).toFinset,
        ∃ r ≤ 3, ((rayStep ω)^[r] st₀).1 = segMidpoint2 seg) := by
  dsimp only
  have h0 : (extMotzkinPath ω).height (0 : Fin (m + 2)).castSucc = 0 :=
    (extMotzkinPath ω).height_zero
  have h1 : (extMotzkinPath ω).height (0 : Fin (m + 2)).succ = 1 := by
    simpa [ω.height_zero] using extMotzkinPath_height_middle ω 0
  have hhigh0_val : (incRowHigh ω 0).1 = 1 := by
    rw [val_incRowHigh, ite_eq_right (by rw [extMotzkinPath_step_zero]; decide), h1]; simp
  have htop0 : topHeight ω 0 = 1 := by unfold topHeight; rw [h0, h1]; rfl
  have hst0 : bottomState (incRowHigh ω 0) true = ((3, 0), (-1, 1)) := by
    dsimp [bottomState]; rw [hhigh0_val]; rfl
  have hst1 : rayStep ω (bottomState (incRowHigh ω 0) true) = ((2, 1), (-1, 1)) := by
    rw [hst0]; dsimp [rayStep]; unfold reflectVelocity
    have hnh : ¬ ∃ u : Fin (m + 2), ((2 : ℤ), (1 : ℤ)) = (2 * (u.1 : ℤ) + 1, 0) ∨
        ((2 : ℤ), (1 : ℤ)) = (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ)) := by
      rintro ⟨u, h0' | htop⟩ <;> (have := congrArg Prod.fst ‹_›; dsimp at this; omega)
    have hnv : ¬ ∃ seg ∈ motzkinRegionSegments ω, seg.1.1 = seg.2.1 ∧
        segMidpoint2 seg = (2, 1) := fun hv ↦ by
      have hy := vert_seg_midpoint_middle ω 0 1 (by simpa using hv); rw [ω.height_zero] at hy; omega
    rw [ite_eq_right (mt (exists_horiz_seg_iff ω _).mp hnh), ite_eq_right hnv]
  have hst2 : (rayStep ω)^[2] (bottomState (incRowHigh ω 0) true) = ((1, 2), (-1, -1)) := by
    change rayStep ω (rayStep ω _) = _; rw [hst1]; dsimp [rayStep]
    rw [reflectVelocity_of_horiz ω (-1, 1) ⟨0, Or.inr (by rw [htop0]; simp)⟩]
  have hst3 : ((rayStep ω)^[3] (bottomState (incRowHigh ω 0) true)).1 = (0, 1) := by
    change (rayStep ω ((rayStep ω)^[2] _)).1 = _; rw [hst2]; rfl
  refine ⟨hst3, fun r hr ↦ ?_, fun u ↦ ⟨?_, by
    rintro rfl; exact ⟨2, by omega, by omega, by rw [hst2, htop0]; simp⟩⟩, ?_⟩
  · interval_cases r <;> [rw [Function.iterate_zero_apply, hst0]; rw [Function.iterate_one, hst1];
      rw [hst2]] <;> decide
  · rintro ⟨r, hr0, hrle, hu⟩; interval_cases r
    · rw [Function.iterate_one, hst1] at hu; have := congrArg Prod.fst hu; dsimp at this; omega
    · rw [hst2] at hu; have hx := congrArg Prod.fst hu; dsimp at hx
      exact Fin.ext (by simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod]; omega)
    · rw [hst3] at hu; have := congrArg Prod.fst hu; dsimp at this; omega
  · intro seg hseg; rw [extMotzkinPath_step_zero, h0, List.mem_toFinset] at hseg
    rcases (by simpa [pushStepSegments] using hseg) with rfl | rfl <;>
      [exact ⟨3, le_rfl, by rw [hst3]; rfl⟩; exact ⟨2, by omega, by rw [hst2]; rfl⟩]

private theorem full_ray_trajectory {m : ℕ} (ω : MotzkinPath m 0 0) :
    ∃ N : ℕ, (rayState ω N).1 = (0, 1) ∧ (∀ t < N, (rayState ω t).1 ≠ (0, 1)) ∧
      (∀ u : Fin (m + 2),
        (∃ t ≤ N, (rayState ω t).1 = (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ))) ↔
          ∃ k : Fin (orbitLen ω), dirEdgeDst ω (orbEdge ω k.1) = u) ∧
      (orbitLen ω = m + 2 →
        ∀ seg ∈ motzkinRegionSegments ω, ∃ t ≤ N, (rayState ω t).1 = segMidpoint2 seg) := by
  obtain ⟨hge2, _, _, hlast, hfst_inj, hdst_inj, hne0⟩ := orbit_structure ω
  have hchain : ∀ K ≤ orbitLen ω - 1,
      ∃ tK : ℕ, rayState ω tK = bottomState (orbEdge ω K).1 (orbEdge ω K).2 ∧
        (∀ t < tK, (rayState ω t).1 ≠ (0, 1)) ∧
        (∀ u : Fin (m + 2),
          (∃ t ≤ tK, (rayState ω t).1 = (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ))) ↔
            ∃ k < K, dirEdgeDst ω (orbEdge ω k) = u) ∧
        (∀ k < K, ∀ seg ∈ (pushStepSegments (dirEdgeDst ω (orbEdge ω k)).1
            ((extMotzkinPath ω).height (dirEdgeDst ω (orbEdge ω k)).castSucc)
            ((extMotzkinPath ω).step (dirEdgeDst ω (orbEdge ω k)))).toFinset,
          ∃ t ≤ tK, (rayState ω t).1 = segMidpoint2 seg) ∧
        (∀ k ≤ K, ∃ t ≤ tK, (rayState ω t).1 = (2 * (((orbEdge ω k).1.1 : ℤ)) + 1, 0)) := by
    intro K; induction K with
    | zero =>
      refine fun _ ↦ ⟨0, rfl, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, fun u ↦ ?_,
        fun _ hk ↦ (Nat.not_lt_zero _ hk).elim,
        fun k hk ↦ ⟨0, le_rfl, by rw [Nat.le_zero.mp hk]; rfl⟩⟩
      simp only [Nat.le_zero, exists_eq_left, Nat.not_lt_zero, false_and, exists_false, iff_false]
      intro hc; have := congrArg Prod.snd hc; have := one_le_topHeight ω u
      dsimp [rayState] at *; omega
    | succ K ih =>
      intro hK; obtain ⟨tK, hstK, hno01, htopK, hpushK, hbotK⟩ := ih (Nat.le_of_succ_le hK)
      obtain ⟨T, hTpos, hTst, hTno01, hTtop, hTpush⟩ :=
        bounce_at_vertex ω (orbEdge ω K) (hne0 K (Nat.lt_of_succ_le hK))
      have hshift : ∀ r, rayState ω (tK + r) =
          (rayStep ω)^[r] (bottomState (orbEdge ω K).1 (orbEdge ω K).2) := fun r ↦ by
        rw [rayState, Nat.add_comm, Function.iterate_add_apply, ← rayState, hstK]
      have hnxt : nextDirEdge ω (orbEdge ω K) = orbEdge ω (K + 1) :=
        (Function.iterate_succ_apply' (nextDirEdge ω) K (0, false)).symm
      refine ⟨tK + T, by rw [hshift, hTst, hnxt], ?_, ?_, ?_, ?_⟩
      · intro t ht; rcases lt_or_ge t tK with hlt | hge
        · exact hno01 t hlt
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
          rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
          · rw [Nat.add_zero, hstK]; intro hc; have := congrArg Prod.snd hc
            dsimp [bottomState] at this; omega
          · rw [hshift]; exact hTno01 r hrpos (by omega)
      · intro u; refine ⟨?_, ?_⟩
        · rintro ⟨t, htle, hu⟩; rcases le_or_gt t tK with hle | hgt
          · obtain ⟨k, hk, rfl⟩ := (htopK u).mp ⟨t, hle, hu⟩; exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
          · rw [show t = tK + (t - tK) by omega, hshift] at hu
            exact ⟨K, Nat.lt_succ_self K, ((hTtop u).mp ⟨t - tK, by omega, by omega, hu⟩).symm⟩
        · rintro ⟨k, hk, rfl⟩; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
          · obtain ⟨t, htle, ht⟩ := (htopK _).mpr ⟨k, hlt, rfl⟩; exact ⟨t, by omega, ht⟩
          · obtain ⟨r, _, hrle, hr⟩ := (hTtop _).mpr rfl
            exact ⟨tK + r, by omega, by rw [hshift, hr]⟩
      · intro k hk seg hseg; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · obtain ⟨t, htle, ht⟩ := hpushK k hlt seg hseg; exact ⟨t, by omega, ht⟩
        · obtain ⟨r, hrle, hr⟩ := hTpush seg hseg; exact ⟨tK + r, by omega, by rw [hshift, hr]⟩
      · intro k hk; rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · obtain ⟨t, htle, ht⟩ := hbotK k (Nat.lt_succ_iff.mp hlt); exact ⟨t, by omega, ht⟩
        · exact ⟨tK + T, le_rfl, by rw [hshift, hTst, hnxt]; rfl⟩
  obtain ⟨tL, hstL, hno01L, htopL, hpushL, hbotL⟩ := hchain (orbitLen ω - 1) le_rfl
  rw [hlast] at hstL; obtain ⟨hf3, hfno01, hftop, hfpush⟩ := final_chord_at_zero ω
  have hshiftL : ∀ r, rayState ω (tL + r) =
      (rayStep ω)^[r] (bottomState (incRowHigh ω 0) true) := fun r ↦ by
    rw [rayState, Nat.add_comm, Function.iterate_add_apply, ← rayState, hstL]
  have hdst_last : dirEdgeDst ω (orbEdge ω (orbitLen ω - 1)) = 0 := by
    rw [hlast]; exact ((incRow_characterization ω 0).2 (incRowHigh ω 0)).1.mpr
      (Or.inl ⟨extMotzkinPath_step_zero ω, Or.inr rfl⟩)
  refine ⟨tL + 3, by rw [hshiftL, hf3], ?_, ?_, ?_⟩
  · intro t ht; rcases lt_or_ge t tL with hlt | hge
    · exact hno01L t hlt
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge; rw [hshiftL]; exact hfno01 r (by omega)
  · intro u; refine ⟨?_, ?_⟩
    · rintro ⟨t, htle, hu⟩; rcases le_or_gt t tL with hle | hgt
      · obtain ⟨k, hk, rfl⟩ := (htopL u).mp ⟨t, hle, hu⟩; exact ⟨⟨k, by omega⟩, rfl⟩
      · rw [show t = tL + (t - tL) by omega, hshiftL] at hu
        exact ⟨⟨orbitLen ω - 1, by omega⟩,
          ((hftop u).mp ⟨t - tL, by omega, by omega, hu⟩) ▸ hdst_last⟩
    · rintro ⟨k, rfl⟩; rcases lt_or_eq_of_le (show k.1 ≤ orbitLen ω - 1 by omega) with hlt | heq
      · obtain ⟨t, htle, ht⟩ := (htopL _).mpr ⟨k.1, hlt, rfl⟩; exact ⟨t, by omega, ht⟩
      · obtain ⟨r, _, hrle, hr⟩ := (hftop 0).mpr rfl
        exact ⟨tL + r, by omega, by rw [heq, hdst_last, hshiftL, hr]⟩
  · intro hL_full seg hseg; rcases mem_union.mp hseg with hout | hbot
    · obtain ⟨v, _, hv⟩ := mem_biUnion.mp hout
      have hbij_dst :
          Function.Bijective (fun k : Fin (orbitLen ω) ↦ dirEdgeDst ω (orbEdge ω k.1)) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨hdst_inj, by simp [hL_full]⟩
      obtain ⟨k, hk⟩ := hbij_dst.2 v; dsimp only at hk; subst hk
      rcases lt_or_eq_of_le (show k.1 ≤ orbitLen ω - 1 by omega) with hlt | heq
      · obtain ⟨t, htle, ht⟩ := hpushL k.1 hlt seg hv; exact ⟨t, by omega, ht⟩
      · rw [heq, hdst_last] at hv; obtain ⟨r, hrle, hr⟩ := hfpush seg hv
        exact ⟨tL + r, by omega, by rw [hshiftL, hr]⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hbot
      have hbij_fst : Function.Bijective (fun k : Fin (orbitLen ω) ↦ (orbEdge ω k.1).1) :=
        (Fintype.bijective_iff_injective_and_card _).mpr ⟨hfst_inj, by simp [hL_full]⟩
      obtain ⟨k, rfl⟩ := hbij_fst.2 i; obtain ⟨t, htle, ht⟩ := hbotL k.1 (by omega)
      exact ⟨t, by omega, by rw [ht]; exact Prod.ext (by dsimp [segMidpoint2]; omega) rfl⟩

private theorem isCyclePetrieMatrix_matrixOfMotzkinPath_iff_orbitLen {m : ℕ}
    (ω : MotzkinPath m 0 0) :
    IsCyclePetrieMatrix (matrixOfMotzkinPath ω) ↔ orbitLen ω = m + 2 := by
  obtain ⟨hge2, hle_m2, hper, _, hfst_inj, hdst_inj, _⟩ := orbit_structure ω
  refine ⟨fun hM ↦ ?_, fun hL ↦ ?_⟩
  · obtain ⟨k, hk, es, vs, hes, hvs, hlast_v, hcov, hlink⟩ :=
      (isCycleEdgeSet_iff _ _).mp ((isCyclePetrieMatrix_iff _).mp hM).2
    have hkeq : k = m + 2 := by
      have hsub := Fintype.card_le_of_injective es hes
      have hsup := Fintype.card_le_of_surjective es fun x ↦ (hcov x).mp (mem_univ x)
      simp only [Fintype.card_fin] at hsub hsup; omega
    subst hkeq; let vs' : Fin (m + 2) → Fin (m + 2) := fun s ↦
      ⟨(vs s).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (vs s).2) fun h ↦ hlast_v s (Fin.ext h)⟩
    have hvs'_cast : ∀ s, (vs' s).castSucc = vs s := fun _ ↦ Fin.ext rfl
    let nxt (s : Fin (m + 2)) : Fin (m + 2) := ⟨(s.1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
    have hne_nxt : ∀ s : Fin (m + 2), s ≠ nxt s := fun s h ↦ by
      have hv := congrArg Fin.val h; dsimp [nxt] at hv
      rcases Nat.lt_or_eq_of_le (show s.1 + 1 ≤ m + 2 from s.2) with h1 | h1 <;>
        [rw [Nat.mod_eq_of_lt h1] at hv; rw [h1, Nat.mod_self] at hv] <;> omega
    have hiter_val : ∀ d (s : Fin (m + 2)), (nxt^[d] s).1 = (s.1 + d) % (m + 2) := fun d s ↦ by
      induction d with
      | zero => simp [Nat.mod_eq_of_lt s.2]
      | succ d ih => rw [Function.iterate_succ_apply',
          show (nxt _).1 = ((nxt^[d] s).1 + 1) % (m + 2) from rfl, ih, Nat.mod_add_mod,
          Nat.add_assoc]
    have hlink' : ∀ s : Fin (m + 2),
        (vs' s = (petrieMatrixEndpoints (matrixOfMotzkinPath ω) (es s)).1 ∧
          vs' (nxt s) = (petrieMatrixEndpoints (matrixOfMotzkinPath ω) (es s)).2) ∨
        (vs' s = (petrieMatrixEndpoints (matrixOfMotzkinPath ω) (es s)).2 ∧
          vs' (nxt s) = (petrieMatrixEndpoints (matrixOfMotzkinPath ω) (es s)).1) := fun s ↦ by
      have hl := (isLink_petrieGraphOfEndpoints_iff _ (es s) (vs s) _).mp (hlink s)
      rw [petrieMatrixEndpoints_appendZeroCol] at hl; simpa [← hvs'_cast] using hl
    let de (s : Fin (m + 2)) : Fin (m + 2) × Bool :=
      (es s, decide ((petrieMatrixEndpoints (matrixOfMotzkinPath ω) (es s)).2 = vs' s))
    have hde_step : ∀ s : Fin (m + 2), nextDirEdge ω (de s) = de (nxt s) := fun s ↦ by
      have hdst : dirEdgeDst ω (de s) = vs' (nxt s) := by
        have hlt := (matrixOfMotzkinPath_row_endpoints ω (es s)).1
        rcases hlink' s with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [de, dirEdgeDst, (show (petrieMatrixEndpoints (matrixOfMotzkinPath ω) (es s)).2 ≠
            vs' s from h1 ▸ hlt.ne'), h2]
        · simp [de, dirEdgeDst, h1, h2]
      dsimp only [nextDirEdge]; rw [hdst]
      have hinc1 := (row_incident_iff ω _ _).mp (by
        rcases hlink' s with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr h2.symm; exact Or.inl h2.symm])
      have hinc2 := (row_incident_iff ω _ _).mp (by
        rcases hlink' (nxt s) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          [exact Or.inl h1.symm; exact Or.inr h1.symm])
      have hne_es : es s ≠ es (nxt s) := fun hc ↦ hne_nxt s (hes hc)
      have hlt_lh := (incRow_characterization ω (vs' (nxt s))).1
      have hi'_eq : (if es s = incRowHigh ω (vs' (nxt s)) then incRowLow ω (vs' (nxt s))
          else incRowHigh ω (vs' (nxt s))) = es (nxt s) := by
        rcases hinc1 with ha1 | ha2 <;> rcases hinc2 with hb1 | hb2
        · exact (hne_es (ha1.trans hb1.symm)).elim
        · rw [ite_eq_right (ha1 ▸ hlt_lh.ne), hb2]
        · rw [ite_eq_left ha2, hb1]
        · exact (hne_es (ha2.trans hb2.symm)).elim
      change (if (de s).1 = _ then _ else _, _) = de (nxt s); dsimp only [de]; rw [hi'_eq]
    have hde_iter : ∀ d (s : Fin (m + 2)), (nextDirEdge ω)^[d] (de s) = de (nxt^[d] s) :=
      fun d s ↦ by induction d with
        | zero => rfl
        | succ d ih => rw [Function.iterate_succ_apply', ih, hde_step, Function.iterate_succ_apply']
    have hmod_eq : ∀ d : ℕ, 0 < d → d ≤ m + 2 → (t : Fin (m + 2)) →
        (t.1 + d) % (m + 2) = t.1 → d = m + 2 := fun d hd0 hdle t hm ↦ by
      have hdiv := Nat.div_add_mod (t.1 + d) (m + 2); rw [hm] at hdiv
      rcases hq : (t.1 + d) / (m + 2) with _ | _ | k <;> rw [hq] at hdiv <;> [omega; omega; skip]
      have hge := Nat.mul_le_mul_left (m + 2) (show 2 ≤ k + 1 + 1 by omega); omega
    obtain ⟨t₀, ht₀⟩ := (hcov 0).mp (mem_univ 0)
    have hper' : (nextDirEdge ω)^[orbitLen ω] (0, false) = (0, false) := hper
    by_cases hdir0 : (de t₀).2 = false
    · have heq : de (nxt^[orbitLen ω] t₀) = de t₀ := by
        rw [← hde_iter, (show de t₀ = (0, false) from Prod.ext ht₀ hdir0), hper']
      have hfin := congrArg Fin.val (hes (congrArg Prod.fst heq)); rw [hiter_val] at hfin
      exact hmod_eq (orbitLen ω) (by omega) hle_m2 t₀ hfin
    · have hde0 : flipDirEdge (de t₀) = (0, false) := Prod.ext ht₀
        (by cases h : (de t₀).2 <;> simp_all [flipDirEdge])
      let t₁ := nxt^[m + 2 - orbitLen ω] t₀
      have ht₁_L : nxt^[orbitLen ω] t₁ = t₀ := Fin.ext (by
        rw [← Function.iterate_add_apply, hiter_val,
          show t₀.1 + (orbitLen ω + (m + 2 - orbitLen ω)) = t₀.1 + (m + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt t₀.2])
      have hflip := iterate_nextDirEdge_flip ω (orbitLen ω) (de t₁)
      rw [hde_iter, ht₁_L, hde0, hper', ← hde0] at hflip
      have heq_t : t₀ = t₁ :=
        hes (congrArg Prod.fst (by simpa [flipDirEdge] using congrArg flipDirEdge hflip))
      have hfin := congrArg Fin.val heq_t.symm; dsimp [t₁] at hfin; rw [hiter_val] at hfin
      by_contra hne_L; have := hmod_eq (m + 2 - orbitLen ω) (by omega) (by omega) t₀ hfin; omega
  · rw [isCyclePetrieMatrix_iff]; refine ⟨isTotallyPetrie_matrixOfMotzkinPath ω, ?_⟩
    rw [isCycleEdgeSet_iff]
    let es (s : Fin (m + 2)) : Fin (m + 2) := (orbEdge ω s.1).1
    let vs' (s : Fin (m + 2)) : Fin (m + 2) := dirEdgeSrc ω (orbEdge ω s.1)
    have hes_inj : Function.Injective es := fun a b h ↦
      Fin.ext (by simpa using congrArg Fin.val (@hfst_inj (a.cast hL.symm) (b.cast hL.symm) h))
    have horb_succ : ∀ n, orbEdge ω (n + 1) = nextDirEdge ω (orbEdge ω n) := fun n ↦
      Function.iterate_succ_apply' (nextDirEdge ω) n (0, false)
    have hstep_mod : ∀ s : Fin (m + 2),
        orbEdge ω ((s.1 + 1) % (m + 2)) = nextDirEdge ω (orbEdge ω s.1) := fun s ↦ by
      rcases Nat.lt_or_eq_of_le (show s.1 + 1 ≤ m + 2 from s.2) with hlt | heq <;>
        [rw [Nat.mod_eq_of_lt hlt, horb_succ];
         (rw [heq, Nat.mod_self, ← horb_succ, heq, (congrArg (orbEdge ω) hL.symm).trans hper]; rfl)]
    have hvs'_dst : ∀ s : Fin (m + 2), vs' ⟨(s.1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
        dirEdgeDst ω (orbEdge ω s.1) := fun s ↦ by
      dsimp [vs']; rw [hstep_mod, (nextDirEdge_props ω _).2.1]
    have hvs'_inj : Function.Injective vs' := fun a b h ↦ by
      let prv (s : Fin (m + 2)) : Fin (m + 2) :=
        ⟨(s.1 + (m + 1)) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
      have hprv : ∀ s : Fin (m + 2),
          (⟨((prv s).1 + 1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m + 2)) = s :=
        fun s ↦ Fin.ext (by dsimp [prv]; rw [Nat.mod_add_mod,
          show s.1 + (m + 1) + 1 = s.1 + (m + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt s.2])
      have hd : dirEdgeDst ω (orbEdge ω (prv a).1) = dirEdgeDst ω (orbEdge ω (prv b).1) := by
        rw [← hvs'_dst (prv a), ← hvs'_dst (prv b), hprv a, hprv b, h]
      have hfin := congrArg Fin.val (@hdst_inj ((prv a).cast hL.symm) ((prv b).cast hL.symm) hd)
      rw [← hprv a, ← hprv b, show prv a = prv b from Fin.ext (by simpa using hfin)]
    refine ⟨m + 2, Nat.succ_pos _, es, fun s ↦ (vs' s).castSucc, hes_inj,
      (Fin.castSucc_injective _).comp hvs'_inj, fun _ ↦ Fin.castSucc_ne_last _, fun i ↦ by
        simp only [mem_univ, true_iff]; exact (Finite.injective_iff_bijective.mp hes_inj).2 i,
      fun s ↦ ?_⟩
    rw [isLink_petrieGraphOfEndpoints_iff, petrieMatrixEndpoints_appendZeroCol]
    simp only [Fin.castSucc_inj]; rw [hvs'_dst s]; dsimp only [vs', es]
    cases h : (orbEdge ω s.1).2 <;>
      [exact Or.inl ⟨by simp [dirEdgeSrc, h], by simp [dirEdgeDst, h]⟩;
       exact Or.inr ⟨by simp [dirEdgeSrc, h], by simp [dirEdgeDst, h]⟩]

private theorem orbitLen_eq_iff_outward {m : ℕ} (ω : MotzkinPath m 0 0) :
    orbitLen ω = m + 2 ↔ RayTouchesAllOutwardSegments ω := by
  obtain ⟨N, hN, hno01, htop, hfull⟩ := full_ray_trajectory ω
  obtain ⟨_, hle_m2, _, _, _, _, _⟩ := orbit_structure ω
  refine ⟨fun hL ↦ ⟨N, hN, hno01, fun s hs ↦ hfull hL s (mem_union_left _ hs)⟩,
    fun ⟨N', hN', hno01', hout⟩ ↦ ?_⟩
  have hNN' : N' = N := by rcases lt_trichotomy N' N with hlt | rfl | hgt <;>
    [exact (hno01 N' hlt hN').elim; rfl; exact (hno01' N hgt hN).elim]
  rw [hNN'] at hout
  have hsurj : Function.Surjective
      (fun k : Fin (orbitLen ω) ↦ dirEdgeDst ω (orbEdge ω k.1)) := fun u ↦ by
    obtain ⟨t, htle, ht⟩ := hout _ (topSeg_mem_outward ω u)
    rw [show segMidpoint2 (((u.1 : ℤ), (topHeight ω u : ℤ)), ((u.1 : ℤ) + 1, (topHeight ω u : ℤ))) =
      (2 * (u.1 : ℤ) + 1, 2 * (topHeight ω u : ℤ)) from
      Prod.ext (by dsimp [segMidpoint2]; omega) (by dsimp [segMidpoint2]; omega)] at ht
    exact (htop u).mp ⟨t, htle, ht⟩
  have := Fintype.card_le_of_surjective _ hsurj; simp only [Fintype.card_fin] at this; omega

/-- Touching all pushed-outward Motzkin segments is equivalent to touching all boundary segments of
the enclosed region (including the bottom unit segments). -/
theorem rayTouchesAllOutwardSegments_iff_regionSegments {m : ℕ} (ω : MotzkinPath m 0 0) :
    RayTouchesAllOutwardSegments ω ↔ RayTouchesAllRegionSegments ω := by
  refine ⟨fun hout ↦ ?_,
    fun ⟨N, hN, hno01, hreg⟩ ↦ ⟨N, hN, hno01, fun s hs ↦ hreg s (mem_union_left _ hs)⟩⟩
  obtain ⟨N, hN, hno01, _, hfull⟩ := full_ray_trajectory ω
  exact ⟨N, hN, hno01, hfull ((orbitLen_eq_iff_outward ω).mpr hout)⟩

/-- **Ray-Shooting Characterization (§8.1.4 Proposition)**: a Motzkin path `ω : MotzkinPath m 0 0`
is the Motzkin path of an `(m + 2) × (m + 1)` cycle Petrie matrix if and only if the $45^\circ$
billiard ray from `(1/2, 0)` reaches `(0, 1/2)` after touching every pushed-outward Motzkin
segment. -/
theorem exists_isCyclePetrieMatrix_eq_iff_rayTouchesAll {m : ℕ} (ω : MotzkinPath m 0 0) :
    (∃ A : Matrix (Fin (m + 2)) (Fin (m + 1)) ℤ,
      ∃ hA : IsCyclePetrieMatrix A, cyclePetrieMotzkinPath hA = ω) ↔
      RayTouchesAllOutwardSegments ω := by
  rw [exists_isCyclePetrieMatrix_eq_iff, isCyclePetrieMatrix_matrixOfMotzkinPath_iff_orbitLen,
    orbitLen_eq_iff_outward]

end MotzkinRayShooting

end Papers.arxiv_2509_16872
