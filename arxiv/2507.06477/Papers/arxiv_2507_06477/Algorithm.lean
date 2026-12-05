module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo A. Akitaya, Greg Aloupis, Ahmad
   Biniaz, Prosenjit Bose, Jean-Lou De Carufel, Cyril Gavoille, John Iacono, Linda Kleist,
   Michiel Smid, Diane Souvaine, Leonidas Theocharous, "An Improved Bound for Plane Covering
   Paths", arXiv:2507.06477, https://arxiv.org/abs/2507.06477. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06477.Step
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Cslib.Algorithms.Lean.MergeSort.MergeSort
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane Covering Paths: O(n log n) Algorithm and Theorem 1

Assembles the full $O(n \log n)$-time plane covering path algorithm in `Cslib.Algorithms.Lean.TimeM`
and proves Theorem 1 (`\label{path-thr}`, `main.tex:200-205`) together with the introductory
trivial bounds $n/2 \le \pi(n) \le n - 1$ (`main.tex:162`) for arbitrary finite point sets in the
Euclidean plane (without any general-position restriction).

## Main definitions

* `planeCoveringPathAlgo`: the $O(n \log n)$-time `TimeM ℕ PolygonalPath` algorithm combining
  `Cslib.Algorithms.Lean.TimeM.mergeSort` lexicographic sorting, an $O(n)$ rigid rotation via
  `EuclideanGeometry.planarRot` from `PaperLib.Geometry.Euclidean.PlanarCurve`, the $O(n)$
  left-to-right sweep built on `intermediateStep`, and inverse rotation.
* `parabolaSet`: concrete $n$-point general-position witness set `{(k, k²) | 0 ≤ k < n}`.

## Main results

* `planeCoveringPathAlgo_correct`: for every finite point list `ps`, `⟪planeCoveringPathAlgo ps⟫`
  is non-crossing, covers every point of `ps`, and uses at most `⌈(6 * ps.length : ℝ) / 7⌉₊`
  segments (and for `2 ≤ ps.length`, at most `⌊6 * ps.length / 7⌋`).
* `planeCoveringPathAlgo_time_le` & `planeCoveringPathAlgo_time_isBigO`: explicit
  `n * Nat.clog 2 n + 15 * n + 3` cost bound and asymptotic `O(n log n)` theorem.
* `exists_plane_covering_path` & `planeCoveringNumber_le`: Theorem 1 (`main.tex:200-205`),
  `π(n) ≤ ⌈6n/7⌉` for all `n : ℕ`.
* `planeCoveringNumber_ge_half` & `planeCoveringNumber_le_sub_one`: introductory bounds
  `n / 2 ≤ π(n)` for all `n` and `π(n) ≤ n - 1` for all `n ≥ 2` (`main.tex:162`).
-/

public section

namespace Papers.arxiv_2507_06477

open EuclideanGeometry Cslib.Algorithms.Lean
open scoped Cslib.Algorithms.Lean.TimeM

/-! ### Rigid Planar Rotation as an Affine Equivalence -/

/-- Rigid counterclockwise rotation by angle `φ` packaged as an affine equivalence of `ℝ²`. -/
noncomputable def planarRotAffine (φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (planarRot φ).toLinearEquiv.toAffineEquiv

@[simp]
theorem planarRotAffine_apply (φ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarRotAffine φ p = planarRot φ p := by
  rfl

@[simp]
theorem planarRotAffine_symm_apply (φ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (planarRotAffine φ).symm p = planarRot (-φ) p := by
  rw [planarRotAffine]
  change (planarRot φ).symm p = planarRot (-φ) p
  rw [planarRot_symm]

/-! ### Phase 1: Lexicographic Sorting via `Cslib` MergeSort and Adjacent Deduplication -/

/-- Pack a point `p ∈ ℝ²` into its lexicographic coordinate pair `(p 0, p 1) : ℝ ×ₗ ℝ`. -/
def pointToLex (p : EuclideanSpace ℝ (Fin 2)) : ℝ ×ₗ ℝ :=
  toLex (p 0, p 1)

/-- Unpack a lexicographic pair `(x, y) : ℝ ×ₗ ℝ` back into `EuclideanSpace ℝ (Fin 2)`. -/
def lexToPoint (q : ℝ ×ₗ ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (ofLex q).1 (ofLex q).2

@[simp]
theorem lexToPoint_pointToLex (p : EuclideanSpace ℝ (Fin 2)) :
    lexToPoint (pointToLex p) = p := by
  rw [point2_ext_iff]
  simp [lexToPoint, pointToLex]

@[simp]
theorem pointToLex_lexToPoint (q : ℝ ×ₗ ℝ) :
    pointToLex (lexToPoint q) = q := by
  simp only [pointToLex, lexToPoint, planarPoint_apply_zero, planarPoint_apply_one,
    Prod.mk.eta, toLex_ofLex]

private theorem pointToLex_lt_iff (p q : EuclideanSpace ℝ (Fin 2)) :
    pointToLex p < pointToLex q ↔ p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1) := by
  simp [pointToLex, Prod.Lex.lt_iff]

/-- Lexicographically sort a list of points in `ℝ²` using `Cslib.Algorithms.Lean.TimeM.mergeSort`.
Cost model: 1 tick per comparison in `mergeSort` plus 1 tick per element for packing/unpacking. -/
noncomputable def lexSortPointsM (ps : List (EuclideanSpace ℝ (Fin 2))) :
    TimeM ℕ (List (EuclideanSpace ℝ (Fin 2))) := do
  ✓[ps.length] let qs := ps.map pointToLex
  let sorted ← TimeM.mergeSort qs
  ✓[sorted.length] return sorted.map lexToPoint

theorem lexSortPointsM_perm (ps : List (EuclideanSpace ℝ (Fin 2))) :
    List.Perm ⟪lexSortPointsM ps⟫ ps := by
  have h1 : List.Perm ⟪TimeM.mergeSort (ps.map pointToLex)⟫ (ps.map pointToLex) :=
    TimeM.mergeSort_perm (ps.map pointToLex)
  have h2 := h1.map lexToPoint
  simpa [lexSortPointsM, List.map_map, Function.comp_def] using h2

theorem lexSortPointsM_sorted (ps : List (EuclideanSpace ℝ (Fin 2))) :
    ⟪lexSortPointsM ps⟫.Pairwise (fun p q ↦ pointToLex p ≤ pointToLex q) := by
  have h1 : ⟪TimeM.mergeSort (ps.map pointToLex)⟫.Pairwise (· ≤ ·) :=
    TimeM.mergeSort_sorted (ps.map pointToLex)
  have h2 : (⟪TimeM.mergeSort (ps.map pointToLex)⟫.map lexToPoint).Pairwise
      (fun p q ↦ pointToLex p ≤ pointToLex q) := by
    rw [List.pairwise_map]
    exact h1.imp (by intro a b hab; simpa using hab)
  simpa [lexSortPointsM] using h2

theorem lexSortPointsM_time_le (ps : List (EuclideanSpace ℝ (Fin 2))) :
    (lexSortPointsM ps).time ≤ ps.length * Nat.clog 2 ps.length + 2 * ps.length := by
  have hms := TimeM.mergeSort_time (ps.map pointToLex)
  have hlen : ⟪TimeM.mergeSort (ps.map pointToLex)⟫.length = ps.length := by
    rw [TimeM.mergeSort_same_length, List.length_map]
  simp only [lexSortPointsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, hlen]
  simp only [List.length_map] at hms
  omega

/-- Remove adjacent duplicates from a sorted list in linear time (`1` tick per element). -/
noncomputable def dedupSortedM :
    List (EuclideanSpace ℝ (Fin 2)) → TimeM ℕ (List (EuclideanSpace ℝ (Fin 2)))
  | [] => pure []
  | [p] => do ✓ return [p]
  | p :: q :: rest => do
    ✓
    let tl ← dedupSortedM (q :: rest)
    if p = q then return tl else return p :: tl

private theorem dedupSortedM_time_le (ps : List (EuclideanSpace ℝ (Fin 2))) :
    (dedupSortedM ps).time ≤ ps.length := by
  match ps with
  | [] => simp [dedupSortedM]
  | [p] => simp [dedupSortedM]
  | p :: q :: rest =>
    have ih := dedupSortedM_time_le (q :: rest)
    simp only [dedupSortedM, TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> simp only [TimeM.time_pure, add_zero, List.length_cons] at ih ⊢ <;> omega

private theorem dedupSortedM_length_le (ps : List (EuclideanSpace ℝ (Fin 2))) :
    ⟪dedupSortedM ps⟫.length ≤ ps.length := by
  match ps with
  | [] => simp [dedupSortedM]
  | [p] => simp [dedupSortedM]
  | p :: q :: rest =>
    have ih := dedupSortedM_length_le (q :: rest)
    simp only [dedupSortedM, TimeM.ret_bind]
    split_ifs <;> simp only [TimeM.ret_pure, List.length_cons] at ih ⊢ <;> omega

private theorem mem_dedupSortedM_iff (ps : List (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ⟪dedupSortedM ps⟫ ↔ x ∈ ps := by
  match ps with
  | [] => simp [dedupSortedM]
  | [p] => simp [dedupSortedM]
  | p :: q :: rest =>
    have ih := mem_dedupSortedM_iff (q :: rest) x
    simp only [dedupSortedM, TimeM.ret_bind]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, TimeM.ret_pure, ih, List.mem_cons]
      tauto
    · simp only [hpq, ↓reduceIte, TimeM.ret_pure, List.mem_cons, ih]

private theorem dedupSortedM_pairwise_lt (ps : List (EuclideanSpace ℝ (Fin 2)))
    (hsort : ps.Pairwise (fun a b ↦ pointToLex a ≤ pointToLex b)) :
    ⟪dedupSortedM ps⟫.Pairwise (fun a b ↦ pointToLex a < pointToLex b) := by
  match ps with
  | [] => simp [dedupSortedM]
  | [p] => simp [dedupSortedM]
  | p :: q :: rest =>
    rw [List.pairwise_cons] at hsort
    have ih := dedupSortedM_pairwise_lt (q :: rest) hsort.2
    simp only [dedupSortedM, TimeM.ret_bind]
    by_cases hpq : p = q
    · simp only [hpq, ↓reduceIte, TimeM.ret_pure]
      exact ih
    · simp only [hpq, ↓reduceIte, TimeM.ret_pure, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro b hb
      rw [mem_dedupSortedM_iff] at hb
      have hle : pointToLex p ≤ pointToLex b := hsort.1 b hb
      have hne : pointToLex p ≠ pointToLex b := by
        intro heq
        have hpb : p = b := by
          have := congrArg lexToPoint heq
          simpa using this
        subst hpb
        rcases List.mem_cons.mp hb with rfl | hrest
        · exact hpq rfl
        · have hqp : pointToLex q ≤ pointToLex p := (List.pairwise_cons.mp hsort.2).1 p hrest
          have hpq_le : pointToLex p ≤ pointToLex q := hsort.1 q (List.mem_cons_self ..)
          have hlex : pointToLex p = pointToLex q := le_antisymm hpq_le hqp
          exact hpq (by simpa using congrArg lexToPoint hlex)
      exact lt_of_le_of_ne hle hne

/-! ### Phase 2: Finding a Suitable Rotation Angle in O(n) Time -/

/-- Linear scan computing the minimum positive gap `q 0 - p 0` between adjacent points of a
sorted list (`none` if all points share the same `x`-coordinate). -/
noncomputable def minPosDxM : List (EuclideanSpace ℝ (Fin 2)) → TimeM ℕ (Option ℝ)
  | [] => pure none
  | [_] => pure none
  | p :: q :: rest => do
    ✓
    let sub ← minPosDxM (q :: rest)
    let dx := q 0 - p 0
    if 0 < dx then
      match sub with
      | none => return some dx
      | some d => return some (min dx d)
    else
      return sub

private theorem minPosDxM_time_le (ps : List (EuclideanSpace ℝ (Fin 2))) :
    (minPosDxM ps).time ≤ ps.length := by
  match ps with
  | [] => simp [minPosDxM]
  | [_] => simp [minPosDxM]
  | p :: q :: rest =>
    have ih := minPosDxM_time_le (q :: rest)
    simp only [minPosDxM, TimeM.time_bind, TimeM.time_tick]
    split_ifs
    · cases ⟪minPosDxM (q :: rest)⟫ <;>
        simp only [TimeM.time_pure, add_zero, List.length_cons] at ih ⊢ <;> omega
    · simp only [TimeM.time_pure, add_zero, List.length_cons] at ih ⊢; omega

private theorem minPosDxM_spec (ps : List (EuclideanSpace ℝ (Fin 2)))
    (hsort : ps.Pairwise (fun a b ↦ a 0 ≤ b 0)) :
    (∀ d, ⟪minPosDxM ps⟫ = some d → 0 < d) ∧
    (∀ (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length), i < j →
      (ps[i]'hi) 0 < (ps[j]'hj) 0 →
      ∃ d, ⟪minPosDxM ps⟫ = some d ∧ d ≤ (ps[j]'hj) 0 - (ps[i]'hi) 0) := by
  match ps with
  | [] =>
    refine ⟨by simp [minPosDxM], fun i j hi _ _ _ ↦ by simp at hi⟩
  | [p] =>
    refine ⟨by simp [minPosDxM], fun i j hi hj hij _ ↦ by simp at hi hj; omega⟩
  | p :: q :: rest =>
    rw [List.pairwise_cons] at hsort
    have ih := minPosDxM_spec (q :: rest) hsort.2
    have hpq_le : p 0 ≤ q 0 := hsort.1 q (List.mem_cons_self ..)
    constructor
    · intro d hd
      simp only [minPosDxM, TimeM.ret_bind] at hd
      by_cases hdx : 0 < q 0 - p 0
      · simp only [hdx, ↓reduceIte] at hd
        cases hsub : ⟪minPosDxM (q :: rest)⟫ with
        | none =>
          rw [hsub] at hd; simp only [TimeM.ret_pure, Option.some.injEq] at hd
          linarith
        | some d' =>
          rw [hsub] at hd; simp only [TimeM.ret_pure, Option.some.injEq] at hd
          have hd' : 0 < d' := ih.1 d' hsub
          rw [← hd]; exact lt_min hdx hd'
      · simp only [hdx, ↓reduceIte, TimeM.ret_pure] at hd
        exact ih.1 d hd
    · intro i j hi hj hij hlt
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have hj' : j' < (q :: rest).length := by simp only [List.length_cons] at hj ⊢; omega
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt ⊢
          by_cases hdx : 0 < q 0 - p 0
          · have hq_le : q 0 ≤ ((q :: rest)[j']'hj') 0 := by
              cases j' with
              | zero => exact le_refl _
              | succ j'' =>
                exact (List.pairwise_cons.mp hsort.2).1 _ (List.getElem_mem _)
            simp only [minPosDxM, TimeM.ret_bind, hdx, ↓reduceIte]
            cases hsub : ⟪minPosDxM (q :: rest)⟫ with
            | none =>
              refine ⟨q 0 - p 0, by simp, by linarith⟩
            | some d' =>
              refine ⟨min (q 0 - p 0) d', by simp, le_trans (min_le_left _ _) (by linarith)⟩
          · have hpq_eq : p 0 = q 0 := by linarith
            have hj'_pos : 0 < j' := by
              cases j' with
              | zero => simp at hlt; linarith
              | succ _ => omega
            have ⟨d, hd, hle⟩ := ih.2 0 j' (by simp) hj' hj'_pos (by simpa [hpq_eq] using hlt)
            simp only [minPosDxM, TimeM.ret_bind, hdx, ↓reduceIte, TimeM.ret_pure]
            exact ⟨d, hd, by simpa [hpq_eq] using hle⟩
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hi' : i' < (q :: rest).length := by simp only [List.length_cons] at hi ⊢; omega
          have hj' : j' < (q :: rest).length := by simp only [List.length_cons] at hj ⊢; omega
          simp only [List.getElem_cons_succ] at hlt ⊢
          have ⟨d, hd, hle⟩ := ih.2 i' j' hi' hj' (by omega) hlt
          simp only [minPosDxM, TimeM.ret_bind]
          by_cases hdx : 0 < q 0 - p 0
          · simp only [hdx, ↓reduceIte, hd, TimeM.ret_pure]
            exact ⟨min (q 0 - p 0) d, rfl, le_trans (min_le_right _ _) hle⟩
          · simp only [hdx, ↓reduceIte, TimeM.ret_pure]
            exact ⟨d, hd, hle⟩

/-- Linear scan computing `(yMin, yMax)` of a list of points (`(0, 0)` on empty list). -/
noncomputable def yBoundsM : List (EuclideanSpace ℝ (Fin 2)) → TimeM ℕ (ℝ × ℝ)
  | [] => pure (0, 0)
  | [p] => do ✓ return (p 1, p 1)
  | p :: q :: rest => do
    ✓
    let (ymin, ymax) ← yBoundsM (q :: rest)
    return (min (p 1) ymin, max (p 1) ymax)

private theorem yBoundsM_time_le (ps : List (EuclideanSpace ℝ (Fin 2))) :
    (yBoundsM ps).time ≤ ps.length := by
  match ps with
  | [] => simp [yBoundsM]
  | [_] => simp [yBoundsM]
  | p :: q :: rest =>
    have ih := yBoundsM_time_le (q :: rest)
    simp only [yBoundsM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_cons] at ih ⊢
    omega

private theorem yBoundsM_spec (ps : List (EuclideanSpace ℝ (Fin 2))) :
    ∀ p ∈ ps, ⟪yBoundsM ps⟫.1 ≤ p 1 ∧ p 1 ≤ ⟪yBoundsM ps⟫.2 := by
  match ps with
  | [] => intro p hp; simp at hp
  | [p] =>
    intro x hx
    have hxp : x = p := List.mem_singleton.mp hx
    subst hxp
    simp [yBoundsM]
  | p :: q :: rest =>
    have ih := yBoundsM_spec (q :: rest)
    intro x hx
    simp only [yBoundsM, TimeM.ret_bind, TimeM.ret_pure]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · have ⟨hlo, hhi⟩ := ih x hmem
      exact ⟨le_trans (min_le_right _ _) hlo, le_trans hhi (le_max_right _ _)⟩

private noncomputable def rotEps (minDx : Option ℝ) (ymin ymax : ℝ) : ℝ :=
  match minDx with
  | none => 1
  | some d => d / (2 * (ymax - ymin + 1))

/-- Compute a rigid rotation angle `φ ∈ (-π/2, 0)` in `O(n)` time such that rotating a strictly
lexicographically sorted list `ps` by `planarRot φ` produces strictly increasing `x`-coordinates. -/
noncomputable def findRotationAngleM (ps : List (EuclideanSpace ℝ (Fin 2))) : TimeM ℕ ℝ := do
  let minDx ← minPosDxM ps
  let (ymin, ymax) ← yBoundsM ps
  ✓
  return -Real.arctan (rotEps minDx ymin ymax)

private theorem findRotationAngleM_time_le (ps : List (EuclideanSpace ℝ (Fin 2))) :
    (findRotationAngleM ps).time ≤ 2 * ps.length + 1 := by
  have h1 := minPosDxM_time_le ps
  have h2 := yBoundsM_time_le ps
  simp only [findRotationAngleM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  omega

private theorem planarRot_neg_arctan_x (eps : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (planarRot (-Real.arctan eps) p) 0 =
      Real.cos (Real.arctan eps) * (p 0 + eps * p 1) := by
  rw [planarRot_apply_zero, Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
  ring

private theorem findRotationAngleM_strictMono_x (ps : List (EuclideanSpace ℝ (Fin 2)))
    (hlex : ps.Pairwise (fun p q ↦ pointToLex p < pointToLex q)) :
    (ps.map (planarRot ⟪findRotationAngleM ps⟫)).Pairwise (fun p q ↦ p 0 < q 0) := by
  have hsort_x : ps.Pairwise (fun p q ↦ p 0 ≤ q 0) :=
    hlex.imp (fun {a b} hab ↦ by
      rw [pointToLex_lt_iff] at hab
      rcases hab with h | ⟨h, _⟩ <;> linarith)
  have hdx := minPosDxM_spec ps hsort_x
  have hyb := yBoundsM_spec ps
  set minDx := ⟪minPosDxM ps⟫
  set yb := ⟪yBoundsM ps⟫
  set eps : ℝ := rotEps minDx yb.1 yb.2
  have hφ : ⟪findRotationAngleM ps⟫ = -Real.arctan eps := by
    simp [findRotationAngleM, eps, minDx, yb]
  rw [hφ, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hlt_lex : pointToLex (ps[i]'hi) < pointToLex (ps[j]'hj) :=
    (List.pairwise_iff_getElem.mp hlex) i j hi hj hij
  have hcos_pos : 0 < Real.cos (Real.arctan eps) := by
    rw [Real.cos_arctan]; positivity
  rw [planarRot_neg_arctan_x, planarRot_neg_arctan_x, mul_lt_mul_iff_right₀ hcos_pos]
  have hy_i := hyb (ps[i]'hi) (List.getElem_mem hi)
  have hy_j := hyb (ps[j]'hj) (List.getElem_mem hj)
  have hyspan : 0 ≤ yb.2 - yb.1 := by linarith
  have heps_pos : 0 < eps := by
    cases h : minDx with
    | none => simp [eps, rotEps, h]
    | some d =>
      have hd : 0 < d := hdx.1 d h
      rw [show eps = d / (2 * (yb.2 - yb.1 + 1)) by simp [eps, rotEps, h]]
      exact div_pos hd (by linarith)
  rw [pointToLex_lt_iff] at hlt_lex
  rcases hlt_lex with hlt_x | ⟨heq_x, hlt_y⟩
  · have ⟨d, hd, hle⟩ := hdx.2 i j hi hj hij hlt_x
    have hd_pos : 0 < d := hdx.1 d hd
    have heps_eq : eps = d / (2 * (yb.2 - yb.1 + 1)) := by simp [eps, rotEps, hd]
    have hden_pos : 0 < 2 * (yb.2 - yb.1 + 1) := by linarith
    have hmul : eps * ((ps[i]'hi) 1 - (ps[j]'hj) 1) < d := by
      rw [heps_eq]
      have hdiff_le : (ps[i]'hi) 1 - (ps[j]'hj) 1 ≤ yb.2 - yb.1 := by linarith
      have h1 : d / (2 * (yb.2 - yb.1 + 1)) * ((ps[i]'hi) 1 - (ps[j]'hj) 1) ≤
          d / (2 * (yb.2 - yb.1 + 1)) * (yb.2 - yb.1) :=
        mul_le_mul_of_nonneg_left hdiff_le (div_nonneg hd_pos.le hden_pos.le)
      have h2 : d / (2 * (yb.2 - yb.1 + 1)) * (yb.2 - yb.1) < d := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        nlinarith
      exact lt_of_le_of_lt h1 h2
    linarith
  · rw [heq_x]
    nlinarith

/-! ### Phase 3: Linear-Time Left-to-Right Sweep via `intermediateStep` -/

/-- Build a strictly `x`-monotone path from a non-empty list `l' :: rem` in linear time. -/
private def tailPathM (l' : EuclideanSpace ℝ (Fin 2)) (rem : List (EuclideanSpace ℝ (Fin 2))) :
    TimeM ℕ PolygonalPath := do
  ✓[rem.length]
  return ⟨l' :: rem, List.cons_ne_nil _ _⟩

/-- Core right-associative linear-time sweep (`main.tex:220-417`): starting at the current
rightmost scanned point `l'` with remaining points `rem` strictly `x`-increasing to the right of
`l'`, iterates `intermediateStep` whenever `≥ 7` points remain (consuming 6 points in `≤ 5`
segments or 7 points in `≤ 6` segments) and finishes the remaining `≤ 6` points with an
`x`-monotone tail. Each step prepends at most 7 vertices, so the total sweep runs in `O(|rem|)`
time. -/
noncomputable def sweepLoopM (l' : EuclideanSpace ℝ (Fin 2)) :
    (rem : List (EuclideanSpace ℝ (Fin 2))) →
    (l' :: rem).Pairwise (fun p q ↦ p 0 < q 0) →
    TimeM ℕ PolygonalPath
  | [], _ => pure (PolygonalPath.single l')
  | [q₁], _ => tailPathM l' [q₁]
  | [q₁, q₂], _ => tailPathM l' [q₁, q₂]
  | [q₁, q₂, q₃], _ => tailPathM l' [q₁, q₂, q₃]
  | [q₁, q₂, q₃, q₄], _ => tailPathM l' [q₁, q₂, q₃, q₄]
  | [q₁, q₂, q₃, q₄, q₅], _ => tailPathM l' [q₁, q₂, q₃, q₄, q₅]
  | [q₁, q₂, q₃, q₄, q₅, q₆], _ => tailPathM l' [q₁, q₂, q₃, q₄, q₅, q₆]
  | q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest, hpw => do
    ✓[8]
    have h01 : l' 0 < q₁ 0 := (List.pairwise_cons.mp hpw).1 q₁ (by simp)
    have h1 := (List.pairwise_cons.mp hpw).2
    have h12 : q₁ 0 < q₂ 0 := (List.pairwise_cons.mp h1).1 q₂ (by simp)
    have h2 := (List.pairwise_cons.mp h1).2
    have h23 : q₂ 0 < q₃ 0 := (List.pairwise_cons.mp h2).1 q₃ (by simp)
    have h3 := (List.pairwise_cons.mp h2).2
    have h34 : q₃ 0 < q₄ 0 := (List.pairwise_cons.mp h3).1 q₄ (by simp)
    have h4 := (List.pairwise_cons.mp h3).2
    have h45 : q₄ 0 < q₅ 0 := (List.pairwise_cons.mp h4).1 q₅ (by simp)
    have h5 := (List.pairwise_cons.mp h4).2
    have h56 : q₅ 0 < q₆ 0 := (List.pairwise_cons.mp h5).1 q₆ (by simp)
    have h6 := (List.pairwise_cons.mp h5).2
    have h67 : q₆ 0 < q₇ 0 := (List.pairwise_cons.mp h6).1 q₇ (by simp)
    have h7 := (List.pairwise_cons.mp h6).2
    match intermediateStep h01 h12 h23 h34 h45 h56 h67 with
    | .six step =>
      let tail ← sweepLoopM q₆ (q₇ :: rest) h6
      return step.path.concat tail
    | .seven step =>
      let tail ← sweepLoopM q₇ rest h7
      return step.path.concat tail
termination_by rem => rem.length

private theorem sweepLoopM_time_le (l' : EuclideanSpace ℝ (Fin 2))
    (rem : List (EuclideanSpace ℝ (Fin 2)))
    (hpw : (l' :: rem).Pairwise (fun p q ↦ p 0 < q 0)) :
    (sweepLoopM l' rem hpw).time ≤ 8 * rem.length := by
  match rem with
  | [] => simp [sweepLoopM]
  | [_] => simp [sweepLoopM, tailPathM]
  | [_, _] => simp [sweepLoopM, tailPathM]
  | [_, _, _] => simp [sweepLoopM, tailPathM]
  | [_, _, _, _] => simp [sweepLoopM, tailPathM]
  | [_, _, _, _, _] => simp [sweepLoopM, tailPathM]
  | [_, _, _, _, _, _] => simp [sweepLoopM, tailPathM]
  | q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest =>
    have h01 : l' 0 < q₁ 0 := (List.pairwise_cons.mp hpw).1 q₁ (by simp)
    have h1 := (List.pairwise_cons.mp hpw).2
    have h12 : q₁ 0 < q₂ 0 := (List.pairwise_cons.mp h1).1 q₂ (by simp)
    have h2 := (List.pairwise_cons.mp h1).2
    have h23 : q₂ 0 < q₃ 0 := (List.pairwise_cons.mp h2).1 q₃ (by simp)
    have h3 := (List.pairwise_cons.mp h2).2
    have h34 : q₃ 0 < q₄ 0 := (List.pairwise_cons.mp h3).1 q₄ (by simp)
    have h4 := (List.pairwise_cons.mp h3).2
    have h45 : q₄ 0 < q₅ 0 := (List.pairwise_cons.mp h4).1 q₅ (by simp)
    have h5 := (List.pairwise_cons.mp h4).2
    have h56 : q₅ 0 < q₆ 0 := (List.pairwise_cons.mp h5).1 q₆ (by simp)
    have h6 := (List.pairwise_cons.mp h5).2
    have h67 : q₆ 0 < q₇ 0 := (List.pairwise_cons.mp h6).1 q₇ (by simp)
    have h7 := (List.pairwise_cons.mp h6).2
    simp only [sweepLoopM, TimeM.time_bind, TimeM.time_tick]
    split
    · have ih := sweepLoopM_time_le q₆ (q₇ :: rest) h6
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons] at ih ⊢
      omega
    · have ih := sweepLoopM_time_le q₇ rest h7
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero, List.length_cons] at ih ⊢
      omega
termination_by rem.length

/-- Invariant proved simultaneously by induction on `sweepLoopM`. -/
private theorem sweepLoopM_spec (l' : EuclideanSpace ℝ (Fin 2))
    (rem : List (EuclideanSpace ℝ (Fin 2)))
    (hpw : (l' :: rem).Pairwise (fun p q ↦ p 0 < q 0)) :
    let γ := ⟪sweepLoopM l' rem hpw⟫
    γ.firstVertex = l' ∧
    (∀ (i : ℕ), 0 < i → ∀ (hi : i < γ.verts.length), l' 0 < (γ.verts[i]'hi) 0) ∧
    γ.IsNoncrossing ∧
    (∀ p ∈ rem, p ∈ γ.support) ∧
    (rem ≠ [] → l' ∈ γ.support) ∧
    7 * γ.numSegments ≤ 6 * rem.length + 6 ∧
    (rem = [] → γ.numSegments = 0) ∧
    (rem ≠ [] → 1 ≤ γ.numSegments) := by
  have htail : ∀ (r : List (EuclideanSpace ℝ (Fin 2))),
      1 ≤ r.length → r.length ≤ 6 →
      (l' :: r).Pairwise (fun p q ↦ p 0 < q 0) →
      let γ := ⟪tailPathM l' r⟫
      γ.firstVertex = l' ∧
      (∀ (i : ℕ), 0 < i → ∀ (hi : i < γ.verts.length), l' 0 < (γ.verts[i]'hi) 0) ∧
      γ.IsNoncrossing ∧
      (∀ p ∈ r, p ∈ γ.support) ∧
      (r ≠ [] → l' ∈ γ.support) ∧
      7 * γ.numSegments ≤ 6 * r.length + 6 ∧
      (r = [] → γ.numSegments = 0) ∧
      (r ≠ [] → 1 ≤ γ.numSegments) := by
    intro r hr1 hr6 hrpw
    have hmono : ∀ (i j : ℕ) (hi : i < (l' :: r).length) (hj : j < (l' :: r).length),
        i < j → ((l' :: r)[i]'hi) 0 < ((l' :: r)[j]'hj) 0 :=
      List.pairwise_iff_getElem.mp hrpw
    simp only [tailPathM, TimeM.ret_bind, TimeM.ret_pure]
    refine ⟨by simp, ?_, isNoncrossing_of_strictMono_x _ hmono, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi hil
      exact hmono 0 i (by simp) hil hi
    · intro p hp
      exact PolygonalPath.vertex_mem_support
        (by simp only [PolygonalPath.numSegments_mk, List.length_cons, Nat.add_sub_cancel]; omega)
        (List.mem_cons_of_mem l' hp)
    · intro _
      exact PolygonalPath.vertex_mem_support
        (by simp only [PolygonalPath.numSegments_mk, List.length_cons, Nat.add_sub_cancel]; omega)
        (List.mem_cons_self ..)
    · simp only [PolygonalPath.numSegments_mk, List.length_cons, Nat.add_sub_cancel]; omega
    · intro hr0; subst hr0; simp at hr1
    · intro _; simp only [PolygonalPath.numSegments_mk, List.length_cons, Nat.add_sub_cancel]; omega
  match rem with
  | [] =>
    simp only [sweepLoopM, TimeM.ret_pure]
    refine ⟨by simp, ?_, PolygonalPath.isNoncrossing_single l', by simp, by simp,
      by simp, by simp, by simp⟩
    intro i hi hil
    simp only [PolygonalPath.verts_single, List.length_singleton] at hil
    omega
  | [q₁] => simp only [sweepLoopM]; exact htail [q₁] (by simp) (by simp) hpw
  | [q₁, q₂] => simp only [sweepLoopM]; exact htail [q₁, q₂] (by simp) (by simp) hpw
  | [q₁, q₂, q₃] => simp only [sweepLoopM]; exact htail [q₁, q₂, q₃] (by simp) (by simp) hpw
  | [q₁, q₂, q₃, q₄] =>
    simp only [sweepLoopM]; exact htail [q₁, q₂, q₃, q₄] (by simp) (by simp) hpw
  | [q₁, q₂, q₃, q₄, q₅] =>
    simp only [sweepLoopM]; exact htail [q₁, q₂, q₃, q₄, q₅] (by simp) (by simp) hpw
  | [q₁, q₂, q₃, q₄, q₅, q₆] =>
    simp only [sweepLoopM]; exact htail [q₁, q₂, q₃, q₄, q₅, q₆] (by simp) (by simp) hpw
  | q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest =>
    have h01 : l' 0 < q₁ 0 := (List.pairwise_cons.mp hpw).1 q₁ (by simp)
    have h1 := (List.pairwise_cons.mp hpw).2
    have h12 : q₁ 0 < q₂ 0 := (List.pairwise_cons.mp h1).1 q₂ (by simp)
    have h2 := (List.pairwise_cons.mp h1).2
    have h23 : q₂ 0 < q₃ 0 := (List.pairwise_cons.mp h2).1 q₃ (by simp)
    have h3 := (List.pairwise_cons.mp h2).2
    have h34 : q₃ 0 < q₄ 0 := (List.pairwise_cons.mp h3).1 q₄ (by simp)
    have h4 := (List.pairwise_cons.mp h3).2
    have h45 : q₄ 0 < q₅ 0 := (List.pairwise_cons.mp h4).1 q₅ (by simp)
    have h5 := (List.pairwise_cons.mp h4).2
    have h56 : q₅ 0 < q₆ 0 := (List.pairwise_cons.mp h5).1 q₆ (by simp)
    have h6 := (List.pairwise_cons.mp h5).2
    have h67 : q₆ 0 < q₇ 0 := (List.pairwise_cons.mp h6).1 q₇ (by simp)
    have h7 := (List.pairwise_cons.mp h6).2
    have hcombine : ∀ {maxS : ℕ} {endPt : EuclideanSpace ℝ (Fin 2)}
        {pts rem' : List (EuclideanSpace ℝ (Fin 2))}
        (S : SlabStep maxS l' endPt pts)
        (hl'e : l' 0 < endPt 0)
        (hpw' : (endPt :: rem').Pairwise (fun p q ↦ p 0 < q 0))
        (hgt_rem : ∀ p ∈ q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest,
          p ∈ pts ∨ p ∈ rem')
        (hseg_ok : 7 * maxS + 6 * rem'.length ≤
          6 * (q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest).length)
        (ih : let γ := ⟪sweepLoopM endPt rem' hpw'⟫
          γ.firstVertex = endPt ∧
          (∀ (i : ℕ), 0 < i → ∀ (hi : i < γ.verts.length), endPt 0 < (γ.verts[i]'hi) 0) ∧
          γ.IsNoncrossing ∧
          (∀ p ∈ rem', p ∈ γ.support) ∧
          (rem' ≠ [] → endPt ∈ γ.support) ∧
          7 * γ.numSegments ≤ 6 * rem'.length + 6 ∧
          (rem' = [] → γ.numSegments = 0) ∧
          (rem' ≠ [] → 1 ≤ γ.numSegments)),
        let γ := S.path.concat ⟪sweepLoopM endPt rem' hpw'⟫
        γ.firstVertex = l' ∧
        (∀ (i : ℕ), 0 < i → ∀ (hi : i < γ.verts.length), l' 0 < (γ.verts[i]'hi) 0) ∧
        γ.IsNoncrossing ∧
        (∀ p ∈ q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest, p ∈ γ.support) ∧
        ((q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest) ≠ [] → l' ∈ γ.support) ∧
        7 * γ.numSegments ≤
          6 * (q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest).length + 6 ∧
        ((q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest) = [] → γ.numSegments = 0) ∧
        ((q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest) ≠ [] → 1 ≤ γ.numSegments) := by
      intro maxS endPt pts rem' S hl'e hpw' hgt_rem hseg_ok ih
      rcases ih with ⟨ht_first, ht_gt, ht_nc, ht_cov, _, ht_seg, _, _⟩
      set tail := ⟪sweepLoopM endPt rem' hpw'⟫
      have hjoin : S.path.lastVertex = tail.firstVertex := S.last_eq.trans ht_first.symm
      refine ⟨by rw [PolygonalPath.firstVertex_concat, S.first_eq], ?_, ?_, ?_, ?_, ?_,
        by simp, ?_⟩
      · intro i hi hil
        have hlenS := S.path.length_verts
        have hlenC := PolygonalPath.numSegments_concat S.path tail
        have hlenV := (S.path.concat tail).length_verts
        by_cases hle : i ≤ S.path.numSegments
        · rw [PolygonalPath.getElem_concat_left S.path tail hle]
          exact S.gt_left i hi (by omega)
        · have hi_gt : S.path.numSegments < i := not_le.mp hle
          have hsub : 0 < i - S.path.numSegments := by omega
          have hltT : i - S.path.numSegments < tail.verts.length := by
            have := tail.length_verts; omega
          rw [PolygonalPath.getElem_concat_right hjoin hi_gt.le hil]
          exact hl'e.trans (ht_gt (i - S.path.numSegments) hsub hltT)
      · exact PolygonalPath.isNoncrossing_concat_of_slab S.isNoncrossing ht_nc
          S.last_eq ht_first S.lt_right ht_gt
      · intro p hp
        rw [PolygonalPath.support_concat hjoin]
        rcases hgt_rem p hp with h1 | h2
        · exact Or.inl (S.covers p h1)
        · exact Or.inr (ht_cov p h2)
      · intro _
        rw [PolygonalPath.support_concat hjoin]
        exact Or.inl S.first_mem_support
      · rw [PolygonalPath.numSegments_concat]
        have hS := S.numSegments_le
        omega
      · intro _
        rw [PolygonalPath.numSegments_concat]
        have := S.numSegments_pos; omega
    cases hst : intermediateStep h01 h12 h23 h34 h45 h56 h67 with
    | six step =>
      have hγ : ⟪sweepLoopM l' (q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest) hpw⟫ =
          step.path.concat ⟪sweepLoopM q₆ (q₇ :: rest) h6⟫ := by
        simp only [sweepLoopM, TimeM.ret_bind, hst, TimeM.ret_pure]
      simpa only [hγ] using
        hcombine step (by linarith) h6
          (fun p hp ↦ by
            simp only [List.mem_cons] at hp ⊢
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | hp' <;> tauto)
          (by simp; omega) (sweepLoopM_spec q₆ (q₇ :: rest) h6)
    | seven step =>
      have hγ : ⟪sweepLoopM l' (q₁ :: q₂ :: q₃ :: q₄ :: q₅ :: q₆ :: q₇ :: rest) hpw⟫ =
          step.path.concat ⟪sweepLoopM q₇ rest h7⟫ := by
        simp only [sweepLoopM, TimeM.ret_bind, hst, TimeM.ret_pure]
      simpa only [hγ] using
        hcombine step (by linarith) h7
          (fun p hp ↦ by
            simp only [List.mem_cons] at hp ⊢
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp' <;> tauto)
          (by simp; omega) (sweepLoopM_spec q₇ rest h7)
termination_by rem.length

/-! ### Phase 4: Full O(n log n) Algorithm (`planeCoveringPathAlgo`) -/

/-- Complete $O(n \log n)$-time algorithm constructing a non-crossing plane covering path for any
finite list of points `ps` in `ℝ²` (`main.tex:200-205, 405-417`):
1. Lexicographically sort `ps` via `Cslib.Algorithms.Lean.TimeM.mergeSort`.
2. Deduplicate adjacent identical points in `O(n)`.
3. Find a rotation angle `φ` in `O(n)` and rigidly rotate via `planarRot φ` so `x`-coordinates
   are strictly increasing.
4. Run the `O(n)` sweep (`sweepLoopM`) using `intermediateStep`.
5. Rigidly rotate the resulting polygonal path back by `planarRot (-φ)` in `O(n)`. -/
noncomputable def planeCoveringPathAlgo (ps : List (EuclideanSpace ℝ (Fin 2))) :
    TimeM ℕ PolygonalPath := do
  let sortM := lexSortPointsM ps
  ✓[sortM.time]
  let dedupM := dedupSortedM ⟪sortM⟫
  ✓[dedupM.time]
  match h : ⟪dedupM⟫ with
  | [] => return PolygonalPath.single 0
  | [p] => do
    ✓
    return PolygonalPath.ofSegment p (p + planarPoint 1 0)
  | p :: q :: rest => do
    let angleM := findRotationAngleM (p :: q :: rest)
    ✓[angleM.time]
    let φ := ⟪angleM⟫
    ✓[(p :: q :: rest).length]
    have hlex : (p :: q :: rest).Pairwise (fun a b ↦ pointToLex a < pointToLex b) := by
      have h1 := dedupSortedM_pairwise_lt ⟪sortM⟫ (lexSortPointsM_sorted ps)
      rwa [h] at h1
    have hpw : (planarRot φ p :: (q :: rest).map (planarRot φ)).Pairwise (fun a b ↦ a 0 < b 0) :=
      findRotationAngleM_strictMono_x (p :: q :: rest) hlex
    let γRot ← sweepLoopM (planarRot φ p) ((q :: rest).map (planarRot φ)) hpw
    ✓[γRot.verts.length]
    return γRot.mapAffine (planarRotAffine (-φ))

/-- Auxiliary arithmetic bound relating `7 * s ≤ 6 * n + 6` to the real ceiling `⌈6n / 7⌉`. -/
private theorem le_ceil_six_sevenths_of_mul_le {s n : ℕ} (h : 7 * s ≤ 6 * n + 6) :
    s ≤ ⌈(6 * (n : ℝ)) / 7⌉₊ := by
  have hceil : (6 * (n : ℝ)) / 7 ≤ (⌈(6 * (n : ℝ)) / 7⌉₊ : ℝ) := Nat.le_ceil _
  have hceil7 : (6 * (n : ℝ)) ≤ 7 * (⌈(6 * (n : ℝ)) / 7⌉₊ : ℝ) := by linarith
  have hceil7N : 6 * n ≤ 7 * ⌈(6 * (n : ℝ)) / 7⌉₊ := by exact_mod_cast hceil7
  omega

/-- Correctness of `planeCoveringPathAlgo` (`main.tex:200-205`): for any finite point list `ps`
(collinear or in general position, with or without duplicates), the returned path is non-crossing,
covers every point in `ps`, and uses at most `⌈(6 * ps.length : ℝ) / 7⌉₊` segments. -/
theorem planeCoveringPathAlgo_correct (ps : List (EuclideanSpace ℝ (Fin 2))) :
    let γ := ⟪planeCoveringPathAlgo ps⟫
    γ.IsNoncrossing ∧
    (∀ p ∈ ps, p ∈ γ.support) ∧
    γ.numSegments ≤ ⌈(6 * (ps.length : ℝ)) / 7⌉₊ := by
  have hperm := lexSortPointsM_perm ps
  have hsorted := lexSortPointsM_sorted ps
  have hdedup_len : ⟪dedupSortedM ⟪lexSortPointsM ps⟫⟫.length ≤ ps.length :=
    (dedupSortedM_length_le _).trans (by rw [hperm.length_eq])
  have hmem_iff : ∀ x, x ∈ ⟪dedupSortedM ⟪lexSortPointsM ps⟫⟫ ↔ x ∈ ps := fun x ↦
    (mem_dedupSortedM_iff _ x).trans hperm.mem_iff
  simp only [planeCoveringPathAlgo, TimeM.ret_bind]
  split
  · rename_i hded
    simp only [TimeM.ret_pure]
    refine ⟨PolygonalPath.isNoncrossing_single 0, ?_, by simp⟩
    intro p hp
    have := (hmem_iff p).mpr hp
    simp [hded] at this
  · rename_i p hded
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hp_ne : p ≠ p + planarPoint 1 0 := by
      intro heq
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) heq
      simp [planarPoint_apply_zero] at h0
    have hps_pos : 1 ≤ ps.length := by simpa [hded] using hdedup_len
    refine ⟨PolygonalPath.isNoncrossing_ofSegment hp_ne, ?_, ?_⟩
    · intro x hx
      have hxp : x = p := by simpa [hded] using (hmem_iff x).mpr hx
      rw [hxp]
      exact PolygonalPath.mem_support_ofSegment (left_mem_segment ℝ p _)
    · rw [PolygonalPath.numSegments_ofSegment]
      exact le_ceil_six_sevenths_of_mul_le (by omega)
  · rename_i p q rest hded
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    set φ := ⟪findRotationAngleM (p :: q :: rest)⟫
    have hlex : (p :: q :: rest).Pairwise (fun a b ↦ pointToLex a < pointToLex b) := by
      have h1 := dedupSortedM_pairwise_lt ⟪lexSortPointsM ps⟫ hsorted
      rwa [hded] at h1
    have hpw : (planarRot φ p :: (q :: rest).map (planarRot φ)).Pairwise (fun a b ↦ a 0 < b 0) :=
      findRotationAngleM_strictMono_x (p :: q :: rest) hlex
    have hspec := sweepLoopM_spec (planarRot φ p) ((q :: rest).map (planarRot φ)) hpw
    rcases hspec with ⟨_, _, hnc, hcov_rem, hcov_head, hseg, _, _⟩
    set γRot := ⟪sweepLoopM (planarRot φ p) ((q :: rest).map (planarRot φ)) hpw⟫
    refine ⟨PolygonalPath.isNoncrossing_mapAffine (planarRotAffine (-φ)) hnc, ?_, ?_⟩
    · intro x hx
      have hx_mem : x ∈ p :: q :: rest := by rw [← hded]; exact (hmem_iff x).mpr hx
      have hrot_mem : planarRot φ x ∈ γRot.support := by
        rcases List.mem_cons.mp hx_mem with rfl | htl
        · exact hcov_head (List.cons_ne_nil _ _)
        · exact hcov_rem (planarRot φ x) (List.mem_map_of_mem htl)
      have hmap := (PolygonalPath.mem_support_mapAffine_iff (planarRotAffine (-φ))).mpr hrot_mem
      simpa [planarRotAffine_apply, ← planarRot_add] using hmap
    · rw [PolygonalPath.numSegments_mapAffine]
      rw [hded] at hdedup_len
      simp only [List.length_map, List.length_cons] at hseg hdedup_len
      exact le_ceil_six_sevenths_of_mul_le (by omega)

/-- Strong segment-count bound for `2 ≤ ps.length`: `7 * numSegments ≤ 6 * ps.length`. -/
theorem planeCoveringPathAlgo_numSegments_mul_seven_le (ps : List (EuclideanSpace ℝ (Fin 2)))
    (h2 : 2 ≤ ps.length) :
    7 * ⟪planeCoveringPathAlgo ps⟫.numSegments ≤ 6 * ps.length := by
  have hperm := lexSortPointsM_perm ps
  have hsorted := lexSortPointsM_sorted ps
  have hdedup_len : ⟪dedupSortedM ⟪lexSortPointsM ps⟫⟫.length ≤ ps.length :=
    (dedupSortedM_length_le _).trans (by rw [hperm.length_eq])
  simp only [planeCoveringPathAlgo, TimeM.ret_bind]
  split
  · simp only [TimeM.ret_pure, PolygonalPath.numSegments_single]; omega
  · simp only [TimeM.ret_bind, TimeM.ret_pure, PolygonalPath.numSegments_ofSegment]; omega
  · rename_i p q rest hded
    simp only [TimeM.ret_bind, TimeM.ret_pure, PolygonalPath.numSegments_mapAffine]
    have hlex : (p :: q :: rest).Pairwise (fun a b ↦ pointToLex a < pointToLex b) := by
      have h1 := dedupSortedM_pairwise_lt ⟪lexSortPointsM ps⟫ hsorted
      rwa [hded] at h1
    have hpw := findRotationAngleM_strictMono_x (p :: q :: rest) hlex
    have hseg := (sweepLoopM_spec (planarRot ⟪findRotationAngleM (p :: q :: rest)⟫ p)
      ((q :: rest).map (planarRot ⟪findRotationAngleM (p :: q :: rest)⟫)) hpw).2.2.2.2.2.1
    rw [hded] at hdedup_len
    simp only [List.length_map, List.length_cons] at hseg hdedup_len
    omega

/-- Explicit worst-case running-time upper bound for `planeCoveringPathAlgo` in `TimeM ℕ`:
`time ≤ n * ⌈log₂ n⌉ + 15 * n + 3`. -/
theorem planeCoveringPathAlgo_time_le (ps : List (EuclideanSpace ℝ (Fin 2))) :
    (planeCoveringPathAlgo ps).time ≤ ps.length * Nat.clog 2 ps.length + 15 * ps.length + 3 := by
  have h1 := lexSortPointsM_time_le ps
  have hperm := lexSortPointsM_perm ps
  have hsorted := lexSortPointsM_sorted ps
  have h2 := dedupSortedM_time_le ⟪lexSortPointsM ps⟫
  rw [hperm.length_eq] at h2
  have hdedup_len : ⟪dedupSortedM ⟪lexSortPointsM ps⟫⟫.length ≤ ps.length :=
    (dedupSortedM_length_le _).trans (by rw [hperm.length_eq])
  simp only [planeCoveringPathAlgo, TimeM.time_bind, TimeM.time_tick]
  split
  · simp only [TimeM.time_pure, add_zero]; omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]; omega
  · rename_i p q rest hded
    have h3 := findRotationAngleM_time_le (p :: q :: rest)
    have hlex : (p :: q :: rest).Pairwise (fun a b ↦ pointToLex a < pointToLex b) := by
      have h' := dedupSortedM_pairwise_lt ⟪lexSortPointsM ps⟫ hsorted
      rwa [hded] at h'
    have hpw := findRotationAngleM_strictMono_x (p :: q :: rest) hlex
    have h4 := sweepLoopM_time_le (planarRot ⟪findRotationAngleM (p :: q :: rest)⟫ p)
      ((q :: rest).map (planarRot ⟪findRotationAngleM (p :: q :: rest)⟫)) hpw
    have hspec := sweepLoopM_spec (planarRot ⟪findRotationAngleM (p :: q :: rest)⟫ p)
      ((q :: rest).map (planarRot ⟪findRotationAngleM (p :: q :: rest)⟫)) hpw
    have hseg := hspec.2.2.2.2.2.1
    have hverts := (⟪sweepLoopM (planarRot ⟪findRotationAngleM (p :: q :: rest)⟫ p)
      ((q :: rest).map (planarRot ⟪findRotationAngleM (p :: q :: rest)⟫)) hpw⟫).length_verts
    rw [hded] at hdedup_len
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      List.length_map, List.length_cons] at h3 h4 hseg hdedup_len ⊢
    omega

private theorem time_envelope_le_mul_log {n : ℕ} (hn : 4 ≤ n) :
    ((n * Nat.clog 2 n + 15 * n + 3 : ℕ) : ℝ) ≤ 25 * ((n : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_ge_one : 1 ≤ Real.log (n : ℝ) := by
    have hlog4 : 1 ≤ Real.log 4 := by
      have hexp : Real.exp 1 ≤ 4 := by
        have := Real.exp_one_lt_d9
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) hexp
    exact hlog4.trans (Real.log_le_log (by norm_num) hn_ge4)
  have hclog_le : (Nat.clog 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
    have hpow : 2 ^ (Nat.clog 2 n - 1) < n := by
      have hlt : Nat.clog 2 n - 1 < Nat.clog 2 n := by omega
      exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hlt
    have hpowR : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ (n : ℝ) := by exact_mod_cast hpow.le
    have hlog_pow : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      calc ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) := (Real.log_pow 2 _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpowR
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2) ≤ 2 := by
        have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have h2 := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
    have hsub_cast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 n), Nat.cast_one]
    rw [hsub_cast] at hlog_pow
    have hclog_ge1 : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hpos
    nlinarith
  push_cast
  nlinarith

/-- Asymptotic complexity of the algorithm's cost envelope: `n * ⌈log₂ n⌉ + 15n + 3 = O(n log n)`
as `n → ∞` (`main.tex:204-205`). -/
theorem planeCoveringPathAlgo_time_isBigO :
    (fun n : ℕ ↦ ((n * Nat.clog 2 n + 15 * n + 3 : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨25, Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
  have hbound := time_envelope_le_mul_log hn
  have h_nonneg_lhs : (0 : ℝ) ≤ ((n * Nat.clog 2 n + 15 * n + 3 : ℕ) : ℝ) := by positivity
  have h_nonneg_rhs : (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact mul_nonneg (by positivity) (Real.log_nonneg this)
  rw [Real.norm_of_nonneg h_nonneg_lhs, Real.norm_of_nonneg h_nonneg_rhs]
  exact hbound

/-- Uniform `O(n log n)` worst-case time bound directly on `planeCoveringPathAlgo`
(`main.tex:203-205`): for every point list `ps` with `4 ≤ ps.length`,
`(planeCoveringPathAlgo ps).time ≤ 25 * ps.length * Real.log ps.length`. -/
theorem planeCoveringPathAlgo_time_O_n_log_n :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ ps : List (EuclideanSpace ℝ (Fin 2)), N ≤ ps.length →
      ((planeCoveringPathAlgo ps).time : ℝ) ≤
        C * ((ps.length : ℝ) * Real.log (ps.length : ℝ)) := by
  refine ⟨25, by norm_num, 4, fun ps hps ↦ ?_⟩
  have h1 : ((planeCoveringPathAlgo ps).time : ℝ) ≤
      ((ps.length * Nat.clog 2 ps.length + 15 * ps.length + 3 : ℕ) : ℝ) := by
    exact_mod_cast planeCoveringPathAlgo_time_le ps
  exact h1.trans (time_envelope_le_mul_log hps)

/-- For any family of `n`-point inputs `seq n`, the running time of `planeCoveringPathAlgo (seq n)`
is `O(n log n)` as `n → ∞` (`main.tex:203-205`). -/
theorem planeCoveringPathAlgo_time_isBigO_family
    (seq : ℕ → List (EuclideanSpace ℝ (Fin 2))) (hlen : ∀ n, (seq n).length = n) :
    (fun n : ℕ ↦ ((planeCoveringPathAlgo (seq n)).time : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨25, Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
  have h1 : ((planeCoveringPathAlgo (seq n)).time : ℝ) ≤
      ((n * Nat.clog 2 n + 15 * n + 3 : ℕ) : ℝ) := by
    have ht := planeCoveringPathAlgo_time_le (seq n)
    rw [hlen n] at ht
    exact_mod_cast ht
  have h_nonneg_lhs : (0 : ℝ) ≤ ((planeCoveringPathAlgo (seq n)).time : ℝ) := by positivity
  have h_nonneg_rhs : (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact mul_nonneg (by positivity) (Real.log_nonneg this)
  rw [Real.norm_of_nonneg h_nonneg_lhs, Real.norm_of_nonneg h_nonneg_rhs]
  exact h1.trans (time_envelope_le_mul_log hn)

/-! ### Theorem 1 (`\label{path-thr}`,
  `main.tex:200-205`) and Introductory Bounds (`main.tex:162`) -/

/-- **Theorem 1** (`\label{path-thr}`, `main.tex:200-205`): Any finite set `P` of `n` points in the
plane (in general position or with collinearities) can be covered by a non-crossing polygonal path
with at most `⌈6n / 7⌉` segments. -/
theorem exists_plane_covering_path (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ γ : PolygonalPath,
      γ.IsNoncrossing ∧ γ.Covers P ∧ γ.numSegments ≤ ⌈(6 * (P.card : ℝ)) / 7⌉₊ := by
  refine ⟨⟪planeCoveringPathAlgo P.toList⟫, ?_, ?_, ?_⟩
  · exact (planeCoveringPathAlgo_correct P.toList).1
  · rw [PolygonalPath.covers_iff]
    intro p hp
    exact (planeCoveringPathAlgo_correct P.toList).2.1 p (Finset.mem_toList.mpr hp)
  · simpa [Finset.length_toList] using (planeCoveringPathAlgo_correct P.toList).2.2

/-- **Theorem 1 (bound on `π(n)`)** (`main.tex:203`): `π(n) ≤ ⌈6n / 7⌉` for every `n : ℕ`. -/
theorem planeCoveringNumber_le (n : ℕ) :
    planeCoveringNumber n ≤ ⌈(6 * (n : ℝ)) / 7⌉₊ := by
  apply planeCoveringNumber_le_of_forall
  intro P hP
  rcases exists_plane_covering_path P with ⟨γ, hnc, hcov, hseg⟩
  exact ⟨γ, hnc, hcov, hP ▸ hseg⟩

/-- Introductory trivial upper bound (`main.tex:162`): `π(n) ≤ n - 1` for all `n ≥ 2`. -/
theorem planeCoveringNumber_le_sub_one {n : ℕ} (hn : 2 ≤ n) :
    planeCoveringNumber n ≤ n - 1 := by
  apply planeCoveringNumber_le_of_forall
  intro P hP
  have hperm := lexSortPointsM_perm P.toList
  have hsort := lexSortPointsM_sorted P.toList
  have hnd : ⟪lexSortPointsM P.toList⟫.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList P)
  have hlex : ⟪lexSortPointsM P.toList⟫.Pairwise (fun a b ↦ pointToLex a < pointToLex b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := (List.pairwise_iff_getElem.mp hsort) i j hi hj hij
    have hne : ⟪lexSortPointsM P.toList⟫[i]'hi ≠ ⟪lexSortPointsM P.toList⟫[j]'hj := by
      intro heq
      have hfin : (⟨i, hi⟩ : Fin ⟪lexSortPointsM P.toList⟫.length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.mp hnd heq
      exact hij.ne (Fin.mk.inj hfin)
    exact lt_of_le_of_ne hle (fun h ↦ hne (by simpa using congrArg lexToPoint h))
  set ps := ⟪lexSortPointsM P.toList⟫
  set φ := ⟪findRotationAngleM ps⟫
  have hpw := findRotationAngleM_strictMono_x ps hlex
  have hlen : ps.length = n := by rw [hperm.length_eq, Finset.length_toList, hP]
  have hrot_ne : ps.map (planarRot φ) ≠ [] :=
    List.ne_nil_of_length_pos (by simp [hlen]; omega)
  let γRot : PolygonalPath := ⟨ps.map (planarRot φ), hrot_ne⟩
  have hncRot : γRot.IsNoncrossing :=
    isNoncrossing_of_strictMono_x γRot (List.pairwise_iff_getElem.mp hpw)
  refine ⟨γRot.mapAffine (planarRotAffine (-φ)),
    PolygonalPath.isNoncrossing_mapAffine _ hncRot, ?_, ?_⟩
  · rw [PolygonalPath.covers_iff]
    intro p hp
    have hmem : p ∈ ps := hperm.mem_iff.mpr (Finset.mem_toList.mpr hp)
    have hsup : planarRot φ p ∈ γRot.support :=
      PolygonalPath.vertex_mem_support
        (by simp only [γRot, PolygonalPath.numSegments_mk, List.length_map, hlen]; omega)
        (List.mem_map_of_mem hmem)
    simpa [planarRotAffine_apply, ← planarRot_add] using
      (PolygonalPath.mem_support_mapAffine_iff (planarRotAffine (-φ))).mpr hsup
  · simp [γRot, hlen]

/-! ### General-Position Parabola Witness and Lower Bound `n / 2 ≤ π(n)` (`main.tex:162`) -/

/-- The `k`-th point `(k, k²)` on the unit parabola `y = x²`. -/
def parabolaPoint (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (k : ℝ) ((k : ℝ) ^ 2)

/-- Concrete `n`-point general-position set `{(k, k²) | 0 ≤ k < n}` on `y = x²`. -/
noncomputable def parabolaSet (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range n).image parabolaPoint

theorem parabolaPoint_injective : Function.Injective parabolaPoint := by
  intro i j hij
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
  simp only [parabolaPoint, planarPoint_apply_zero] at h0
  exact Nat.cast_injective h0

@[simp]
theorem card_parabolaSet (n : ℕ) : (parabolaSet n).card = n := by
  rw [parabolaSet, Finset.card_image_of_injective _ parabolaPoint_injective, Finset.card_range]

private theorem orient_of_mem_segment {a b p q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ segment ℝ a b) (hq : q ∈ segment ℝ a b) (hr : r ∈ segment ℝ a b) :
    orient p q r = 0 := by
  rcases hp with ⟨sp, tp, _, _, hstp, rfl⟩
  rcases hq with ⟨sq, tq, _, _, hstq, rfl⟩
  rcases hr with ⟨sr, tr, _, _, hstr, rfl⟩
  have hsp : sp = 1 - tp := by linarith
  have hsq : sq = 1 - tq := by linarith
  have hsr : sr = 1 - tr := by linarith
  subst hsp hsq hsr
  simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private theorem orient_parabolaPoint (i j k : ℕ) :
    orient (parabolaPoint i) (parabolaPoint j) (parabolaPoint k) =
      ((j : ℝ) - i) * ((k : ℝ) - i) * ((k : ℝ) - j) := by
  simp only [orient_eq, parabolaPoint, planarPoint_apply_zero, planarPoint_apply_one]
  ring

private theorem card_parabolaSet_filter_segment_le_two (n : ℕ)
    (a b : EuclideanSpace ℝ (Fin 2)) [DecidablePred (fun p ↦ p ∈ segment ℝ a b)] :
    ((parabolaSet n).filter (fun p ↦ p ∈ segment ℝ a b)).card ≤ 2 := by
  set S := (parabolaSet n).filter (fun p ↦ p ∈ segment ℝ a b)
  by_contra hgt
  have hgt' : 1 < S.card := by omega
  obtain ⟨p₁, hp₁, p₂, hp₂, h12⟩ := Finset.one_lt_card.mp hgt'
  have hsub_pos : 0 < ((S.erase p₁).erase p₂).card := by
    have hc1 := Finset.card_erase_of_mem hp₁
    have hp₂' : p₂ ∈ S.erase p₁ := Finset.mem_erase.mpr ⟨h12.symm, hp₂⟩
    have hc2 := Finset.card_erase_of_mem hp₂'
    omega
  obtain ⟨p₃, hp₃'⟩ := Finset.card_pos.mp hsub_pos
  have h32 : p₃ ≠ p₂ := (Finset.mem_erase.mp hp₃').1
  have hp₃'' := (Finset.mem_erase.mp hp₃').2
  have h31 : p₃ ≠ p₁ := (Finset.mem_erase.mp hp₃'').1
  have hp₃ := (Finset.mem_erase.mp hp₃'').2
  simp only [S, Finset.mem_filter] at hp₁ hp₂ hp₃
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp₁.1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp₂.1
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp₃.1
  have hij : (i : ℝ) ≠ j := by
    intro h; exact h12 (congrArg parabolaPoint (Nat.cast_injective h))
  have hik : (i : ℝ) ≠ k := by
    intro h; exact h31.symm (congrArg parabolaPoint (Nat.cast_injective h))
  have hjk : (j : ℝ) ≠ k := by
    intro h; exact h32.symm (congrArg parabolaPoint (Nat.cast_injective h))
  have ho0 := orient_of_mem_segment hp₁.2 hp₂.2 hp₃.2
  rw [orient_parabolaPoint] at ho0
  have hne : ((j : ℝ) - i) * ((k : ℝ) - i) * ((k : ℝ) - j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hij.symm) (sub_ne_zero.mpr hik.symm))
      (sub_ne_zero.mpr hjk.symm)
  exact hne ho0

/-- Any polygonal path covering the `n`-point parabola set has at least `n / 2` segments. -/
theorem parabolaSet_two_mul_numSegments_ge (n : ℕ) {γ : PolygonalPath}
    (hcov : γ.Covers (parabolaSet n)) :
    n ≤ 2 * γ.numSegments := by
  classical
  have hsub : parabolaSet n ⊆
      (Finset.range γ.numSegments).biUnion (fun i ↦
        if hi : i < γ.numSegments then
          (parabolaSet n).filter (fun p ↦
            p ∈ segment ℝ (γ.verts[i]'(by have := γ.length_verts; omega))
              (γ.verts[i + 1]'(by have := γ.length_verts; omega)))
        else ∅) := by
    intro p hp
    have hsup := (PolygonalPath.covers_iff.mp hcov) p hp
    rw [PolygonalPath.mem_support_iff] at hsup
    rcases hsup with ⟨i, hi, hseg⟩
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_range.mpr hi,
      by simp only [hi, ↓reduceDIte, Finset.mem_filter]; exact ⟨hp, hseg⟩⟩
  have hcard := Finset.card_le_card hsub
  rw [card_parabolaSet] at hcard
  have hsum : ((Finset.range γ.numSegments).biUnion (fun i ↦
        if hi : i < γ.numSegments then
          (parabolaSet n).filter (fun p ↦
            p ∈ segment ℝ (γ.verts[i]'(by have := γ.length_verts; omega))
              (γ.verts[i + 1]'(by have := γ.length_verts; omega)))
        else ∅)).card ≤ ∑ i ∈ Finset.range γ.numSegments, 2 := by
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i _ ↦ ?_)
    split_ifs
    · exact card_parabolaSet_filter_segment_le_two n _ _
    · simp
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  omega

/-- Introductory trivial lower bound (`main.tex:162`): `n / 2 ≤ π(n)` for every `n : ℕ`. -/
theorem planeCoveringNumber_ge_half (n : ℕ) :
    (n : ℝ) / 2 ≤ (planeCoveringNumber n : ℝ) := by
  have hne : {k : ℕ | ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n →
      ∃ γ : PolygonalPath, γ.IsNoncrossing ∧ γ.Covers P ∧ γ.numSegments ≤ k}.Nonempty :=
    ⟨⌈(6 * (n : ℝ)) / 7⌉₊, fun P hP ↦ by
      rcases exists_plane_covering_path P with ⟨γ, hnc, hcov, hseg⟩
      exact ⟨γ, hnc, hcov, hP ▸ hseg⟩⟩
  have hlb : (n + 1) / 2 ≤ planeCoveringNumber n := by
    apply le_planeCoveringNumber_of_exists hne
    refine ⟨parabolaSet n, card_parabolaSet n, fun γ _ hcov ↦ ?_⟩
    have h2 := parabolaSet_two_mul_numSegments_ge n hcov
    omega
  have h2' : (n : ℝ) ≤ 2 * (planeCoveringNumber n : ℝ) := by
    have : n ≤ 2 * planeCoveringNumber n := by omega
    exact_mod_cast this
  linarith

/-! ### Non-Degenerate Concrete Witnesses -/

/-- Non-degenerate 7-point general-position witness: `parabolaSet 7` has cardinality `7` and admits
a non-crossing covering path of at most `6 = ⌈42 / 7⌉` segments. -/
theorem witness_parabola7 :
    (parabolaSet 7).card = 7 ∧
    ∃ γ : PolygonalPath, γ.IsNoncrossing ∧ γ.Covers (parabolaSet 7) ∧ γ.numSegments ≤ 6 := by
  refine ⟨card_parabolaSet 7, ?_⟩
  rcases exists_plane_covering_path (parabolaSet 7) with ⟨γ, hnc, hcov, hseg⟩
  have hceil : ⌈(6 * ((parabolaSet 7).card : ℝ)) / 7⌉₊ = 6 := by
    rw [card_parabolaSet]; norm_num
  exact ⟨γ, hnc, hcov, hceil ▸ hseg⟩

/-- Non-degenerate 8-point general-position witness: `parabolaSet 8` has cardinality `8` and
admits a non-crossing covering path with at most `6` segments (strictly beating the trivial
`n - 1 = 7` bound and illustrating the `⌈6n / 7⌉` savings). -/
theorem witness_parabola8 :
    (parabolaSet 8).card = 8 ∧
    ∃ γ : PolygonalPath, γ.IsNoncrossing ∧ γ.Covers (parabolaSet 8) ∧ γ.numSegments ≤ 6 := by
  refine ⟨card_parabolaSet 8, ?_⟩
  have hc := planeCoveringPathAlgo_correct (parabolaSet 8).toList
  have h7 := planeCoveringPathAlgo_numSegments_mul_seven_le (parabolaSet 8).toList
    (by simp)
  simp only [Finset.length_toList, card_parabolaSet] at h7
  refine ⟨⟪planeCoveringPathAlgo (parabolaSet 8).toList⟫, hc.1, ?_, by omega⟩
  rw [PolygonalPath.covers_iff]
  intro p hp
  exact hc.2.1 p (Finset.mem_toList.mpr hp)

/-- Concrete $3 \times 3$ nine-dot grid (`card = 9`, containing horizontal, vertical, and diagonal
collinear triples), witnessing Theorem 1 on collinear point sets. -/
noncomputable def nineDotGrid : Finset (EuclideanSpace ℝ (Fin 2)) :=
  ((Finset.range 3) ×ˢ (Finset.range 3)).image (fun ij ↦ planarPoint (ij.1 : ℝ) (ij.2 : ℝ))

theorem card_nineDotGrid : nineDotGrid.card = 9 := by
  have hinj : Function.Injective (fun ij : ℕ × ℕ ↦ planarPoint (ij.1 : ℝ) (ij.2 : ℝ)) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    simp only [planarPoint_apply_zero, planarPoint_apply_one] at h0 h1
    exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)
  rw [nineDotGrid, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range]

theorem witness_nineDotGrid :
    nineDotGrid.card = 9 ∧
    ∃ γ : PolygonalPath, γ.IsNoncrossing ∧ γ.Covers nineDotGrid ∧ γ.numSegments ≤ 7 := by
  refine ⟨card_nineDotGrid, ?_⟩
  have hc := planeCoveringPathAlgo_correct nineDotGrid.toList
  have h7 := planeCoveringPathAlgo_numSegments_mul_seven_le nineDotGrid.toList
    (by simp [card_nineDotGrid])
  simp only [Finset.length_toList, card_nineDotGrid] at h7
  refine ⟨⟪planeCoveringPathAlgo nineDotGrid.toList⟫, hc.1, ?_, by omega⟩
  rw [PolygonalPath.covers_iff]
  intro p hp
  exact hc.2.1 p (Finset.mem_toList.mpr hp)

end Papers.arxiv_2507_06477
