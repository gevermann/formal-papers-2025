module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Koopman, Jordy Aaldering, Bernard
   van Gastel, Sven-Bodo Scholz, "VQhull: a Fast Planar Quickhull", arXiv:2510.09417,
   https://arxiv.org/abs/2510.09417. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09417.PlanarGeom

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Quickhull Algorithm (`arXiv:2510.09417`, Section 2.1, Algorithm 1)

This module formalizes the planar Quickhull algorithm (`Algorithm 1`, `main.tex:108-181`) from
Koopman, Aaldering, van Gastel, and
Scholz, *VQhull: a Fast Planar Quickhull* (`arXiv:2510.09417`), proved unconditionally under
standard Lean axioms for every finite planar point set `P : Finset Point` (with zero
general-position assumptions).

## Main definitions

* `Papers.arxiv_2510_09417.leftmostPoint`, `Papers.arxiv_2510_09417.rightmostPoint`:
  lexicographically leftmost and rightmost points of a nonempty finite set `P ⊂ ℝ²`.
* `Papers.arxiv_2510_09417.farthestPoint`: farthest point from a directed line `p → q` in a
  nonempty finite subset `S ⊂ ℝ²` (`argmax_{u ∈ S} d(u, p → q)` with deterministic tie-breaking).
* `Papers.arxiv_2510_09417.leftSet`, `Papers.arxiv_2510_09417.rightSet`:
  strict left/right half-plane subsets `S₁, S₂` (`main.tex:142, 144, 153, 155`).
* `Papers.arxiv_2510_09417.quickhullRec`, `Papers.arxiv_2510_09417.hullWithPivot`,
  `Papers.arxiv_2510_09417.quickhull`: Algorithm 1.

## Main results

* `Papers.arxiv_2510_09417.convexHull_quickhull`:
  `convexHull ℝ {x | x ∈ quickhull P} = convexHull ℝ (P : Set Point)`.
* `Papers.arxiv_2510_09417.quickhull_eq_extremePoints`:
  `{x | x ∈ quickhull P} = (convexHull ℝ (P : Set Point)).extremePoints ℝ`.
* `Papers.arxiv_2510_09417.quickhull_nodup`: the output vertex list has no duplicates.
* `Papers.arxiv_2510_09417.quickhull_clockwise`: every ordered triple `i < j < k` of vertices
  in `quickhull P` is strictly clockwise (`0 < orient H[i] H[j] H[k]`).
* `Papers.arxiv_2510_09417.quickhull_nonvacuity_witness`: concrete 7-point witness (convex
  pentagon plus an interior point and a collinear boundary edge point).
-/

public section

namespace Papers.arxiv_2510_09417

open Set

/-! ### Extreme and Farthest Point Selectors -/

private theorem exists_lexMin (P : Finset Point) (hP : P.Nonempty) :
    ∃ p ∈ P, ∀ u ∈ P, lexLE p u := by
  classical
  refine Finset.induction_on P (fun h ↦ absurd h Finset.not_nonempty_empty)
    (fun a s _ ih _ ↦ ?_) hP
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨a, Finset.mem_singleton_self a, fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu]; exact lexLE_refl a⟩
  · rcases ih hs with ⟨m, hm, hmin⟩
    rcases lexLE_total a m with h | h
    · refine ⟨a, Finset.mem_insert_self a s, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact lexLE_refl _
      · exact lexLE_trans h (hmin u hus)
    · refine ⟨m, Finset.mem_insert_of_mem hm, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact h
      · exact hmin u hus

private theorem exists_lexMax (P : Finset Point) (hP : P.Nonempty) :
    ∃ q ∈ P, ∀ u ∈ P, lexLE u q := by
  classical
  refine Finset.induction_on P (fun h ↦ absurd h Finset.not_nonempty_empty)
    (fun a s _ ih _ ↦ ?_) hP
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨a, Finset.mem_singleton_self a, fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu]; exact lexLE_refl a⟩
  · rcases ih hs with ⟨m, hm, hmax⟩
    rcases lexLE_total a m with h | h
    · refine ⟨m, Finset.mem_insert_of_mem hm, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact h
      · exact hmax u hus
    · refine ⟨a, Finset.mem_insert_self a s, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact lexLE_refl _
      · exact lexLE_trans (hmax u hus) h

/-- The unique lexicographically leftmost point of a nonempty finite set `P ⊂ ℝ²`
(`main.tex:140`). -/
noncomputable def leftmostPoint (P : Finset Point) (hP : P.Nonempty) : Point :=
  Classical.choose (exists_lexMin P hP)

/-- Membership of `leftmostPoint P hP` in `P`. -/
theorem leftmostPoint_mem (P : Finset Point) (hP : P.Nonempty) :
    leftmostPoint P hP ∈ P :=
  (Classical.choose_spec (exists_lexMin P hP)).1

/-- Minimality of `leftmostPoint P hP` under `lexLE`. -/
theorem leftmostPoint_le (P : Finset Point) (hP : P.Nonempty) {u : Point} (hu : u ∈ P) :
    lexLE (leftmostPoint P hP) u :=
  (Classical.choose_spec (exists_lexMin P hP)).2 u hu

/-- The unique lexicographically rightmost point of a nonempty finite set `P ⊂ ℝ²`
(`main.tex:141`). -/
noncomputable def rightmostPoint (P : Finset Point) (hP : P.Nonempty) : Point :=
  Classical.choose (exists_lexMax P hP)

/-- Membership of `rightmostPoint P hP` in `P`. -/
theorem rightmostPoint_mem (P : Finset Point) (hP : P.Nonempty) :
    rightmostPoint P hP ∈ P :=
  (Classical.choose_spec (exists_lexMax P hP)).1

/-- Maximality of `rightmostPoint P hP` under `lexLE`. -/
theorem le_rightmostPoint (P : Finset Point) (hP : P.Nonempty) {u : Point} (hu : u ∈ P) :
    lexLE u (rightmostPoint P hP) :=
  (Classical.choose_spec (exists_lexMax P hP)).2 u hu

/-- Total preorder comparing signed distance to `p → q` with deterministic tie-breaking by
minimizing `⟪·, q - p⟫` (picking the first extreme vertex along the supporting line). -/
def farthestLE (p q u v : Point) : Prop :=
  orient p u q < orient p v q ∨
    (orient p u q = orient p v q ∧ @inner ℝ Point _ v (q - p) ≤ @inner ℝ Point _ u (q - p))

private theorem farthestLE_refl (p q u : Point) : farthestLE p q u u :=
  Or.inr ⟨rfl, le_rfl⟩

private theorem farthestLE_trans {p q u v w : Point}
    (h1 : farthestLE p q u v) (h2 : farthestLE p q v w) : farthestLE p q u w := by
  rcases h1 with h1 | ⟨h1o, h1i⟩ <;> rcases h2 with h2 | ⟨h2o, h2i⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2o ▸ h1)
  · exact Or.inl (h1o.symm ▸ h2)
  · exact Or.inr ⟨h1o.trans h2o, h2i.trans h1i⟩

private theorem farthestLE_total (p q u v : Point) :
    farthestLE p q u v ∨ farthestLE p q v u := by
  rcases lt_trichotomy (orient p u q) (orient p v q) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (@inner ℝ Point _ v (q - p)) (@inner ℝ Point _ u (q - p)) with hi | hi
    · exact Or.inl (Or.inr ⟨h, hi⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hi⟩)
  · exact Or.inr (Or.inl h)

private theorem exists_farthest (p q : Point) (S : Finset Point) (hS : S.Nonempty) :
    ∃ r ∈ S, ∀ u ∈ S, farthestLE p q u r := by
  classical
  refine Finset.induction_on S (fun h ↦ absurd h Finset.not_nonempty_empty)
    (fun a s _ ih _ ↦ ?_) hS
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨a, Finset.mem_singleton_self a, fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu]; exact farthestLE_refl p q a⟩
  · rcases ih hs with ⟨m, hm, hmax⟩
    rcases farthestLE_total p q a m with h | h
    · refine ⟨m, Finset.mem_insert_of_mem hm, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact h
      · exact hmax u hus
    · refine ⟨a, Finset.mem_insert_self a s, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact farthestLE_refl p q _
      · exact farthestLE_trans (hmax u hus) h

/-- The farthest point from `p → q` in a nonempty finite set `S` (`argmax_{u ∈ S} d(u, p → q)`
in Algorithm 1, `main.tex:143, 145, 154, 156`), breaking ties by minimizing `⟪·, q - p⟫`. -/
noncomputable def farthestPoint (p q : Point) (S : Finset Point) (hS : S.Nonempty) : Point :=
  Classical.choose (exists_farthest p q S hS)

/-- Membership of `farthestPoint p q S hS` in `S`. -/
theorem farthestPoint_mem (p q : Point) (S : Finset Point) (hS : S.Nonempty) :
    farthestPoint p q S hS ∈ S :=
  (Classical.choose_spec (exists_farthest p q S hS)).1

/-- `farthestPoint p q S hS` maximizes `orient p · q` over `S`. -/
theorem orient_le_farthestPoint (p q : Point) (S : Finset Point) (hS : S.Nonempty)
    {u : Point} (hu : u ∈ S) :
    orient p u q ≤ orient p (farthestPoint p q S hS) q := by
  unfold farthestPoint
  rcases (Classical.choose_spec (exists_farthest p q S hS)).2 u hu with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

/-- Tie-breaking property of `farthestPoint`: among maximizers of `orient p · q`, it minimizes
`⟪·, q - p⟫`. -/
theorem farthestPoint_tie (p q : Point) (S : Finset Point) (hS : S.Nonempty)
    {u : Point} (hu : u ∈ S) (heq : orient p u q = orient p (farthestPoint p q S hS) q) :
    @inner ℝ Point _ (farthestPoint p q S hS) (q - p) ≤ @inner ℝ Point _ u (q - p) := by
  unfold farthestPoint at heq ⊢
  rcases (Classical.choose_spec (exists_farthest p q S hS)).2 u hu with h | ⟨_, hi⟩
  · linarith
  · exact hi

/-- `farthestPoint` attains the maximum Euclidean distance `distToLine p q` on `S` whenever all
points of `S` lie to the left of `p → q` (`p ≠ q`). -/
theorem distToLine_le_farthestPoint {p q : Point} (hpq : p ≠ q)
    (S : Finset Point) (hS : S.Nonempty) (hleft : ∀ u ∈ S, LeftOf p q u)
    {u : Point} (hu : u ∈ S) :
    distToLine p q u ≤ distToLine p q (farthestPoint p q S hS) := by
  have hr := farthestPoint_mem p q S hS
  have hu_pos : 0 ≤ orient p u q := (leftOf_iff_orient_pos.mp (hleft u hu)).le
  have hr_pos : 0 ≤ orient p (farthestPoint p q S hS) q :=
    (leftOf_iff_orient_pos.mp (hleft _ hr)).le
  rw [distToLine_eq hpq, distToLine_eq hpq, abs_of_nonneg hu_pos, abs_of_nonneg hr_pos]
  exact div_le_div_of_nonneg_right (orient_le_farthestPoint p q S hS hu) dist_nonneg

/-! ### Algorithm 1: Quickhull (`\label{alg:quickhull_vqhull}`, `main.tex:136-165`) -/

/-- Points of `P` strictly to the left of `p → q` (`main.tex:142, 153, 155`). -/
noncomputable def leftSet (P : Finset Point) (p q : Point) : Finset Point := by
  classical
  exact P.filter fun u ↦ LeftOf p q u

/-- Points of `P` strictly to the right of `p → q` (`main.tex:144`). -/
noncomputable def rightSet (P : Finset Point) (p q : Point) : Finset Point :=
  leftSet P q p

/-- Membership in `leftSet P p q`. -/
theorem mem_leftSet_iff {P : Finset Point} {p q u : Point} :
    u ∈ leftSet P p q ↔ u ∈ P ∧ LeftOf p q u := by
  classical
  unfold leftSet
  simp

/-- Membership in `rightSet P p q`. -/
theorem mem_rightSet_iff {P : Finset Point} {p q u : Point} :
    u ∈ rightSet P p q ↔ u ∈ P ∧ RightOf p q u := by
  rw [rightOf_iff_leftOf_swap]
  exact mem_leftSet_iff

/-- Subset inclusion `leftSet P p q ⊆ P`. -/
theorem leftSet_subset (P : Finset Point) (p q : Point) : leftSet P p q ⊆ P := by
  intro u hu
  exact (mem_leftSet_iff.mp hu).1

private theorem leftSet_card_lt_of_mem_not_left {S : Finset Point} {p q r : Point}
    (hr : r ∈ S) (hnot : ¬ LeftOf p q r) : (leftSet S p q).card < S.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨leftSet_subset S p q, fun heq ↦ ?_⟩
  have hmem : r ∈ leftSet S p q := heq.symm ▸ hr
  exact hnot (mem_leftSet_iff.mp hmem).2

private theorem leftSet_card_lt_farthest (p q : Point) (S : Finset Point) (hS : S.Nonempty) :
    (leftSet S p (farthestPoint p q S hS)).card < S.card ∧
      (leftSet S (farthestPoint p q S hS) q).card < S.card :=
  ⟨leftSet_card_lt_of_mem_not_left (farthestPoint_mem p q S hS) (not_leftOf_self_right p _),
    leftSet_card_lt_of_mem_not_left (farthestPoint_mem p q S hS) (not_leftOf_self_left _ q)⟩

/-- Recursive `Hull` subroutine of Algorithm 1 (`main.tex:149-161`), returning the strictly
clockwise chain of convex hull vertices strictly between `p` and `q` on the left of `p → q`. -/
noncomputable def quickhullRec (S : Finset Point) (p q : Point) : List Point :=
  if hS : S.Nonempty then
    let r := farthestPoint p q S hS
    if S.card ≤ 1 then
      [r]
    else
      let S₁ := leftSet S p r
      let S₂ := leftSet S r q
      quickhullRec S₁ p r ++ [r] ++ quickhullRec S₂ r q
  else
    []
termination_by S.card
decreasing_by
  · exact (leftSet_card_lt_farthest p q S hS).1
  · exact (leftSet_card_lt_farthest p q S hS).2

/-- Equation lemma for `quickhullRec` on the empty set. -/
@[simp]
theorem quickhullRec_empty (p q : Point) : quickhullRec ∅ p q = [] := by
  rw [quickhullRec.eq_def]
  simp

/-- Equation lemma for `quickhullRec` in the base case `|S| ≤ 1` (`main.tex:150-151`). -/
theorem quickhullRec_card_le_one {S : Finset Point} (hS : S.Nonempty) (hcard : S.card ≤ 1)
    (p q : Point) : quickhullRec S p q = [farthestPoint p q S hS] := by
  rw [quickhullRec.eq_def]
  simp only [hS, ↓reduceDIte, hcard, ↓reduceIte]

/-- Equation lemma for `quickhullRec` in the recursive case `|S| > 1` (`main.tex:152-159`). -/
theorem quickhullRec_step {S : Finset Point} (hS : S.Nonempty) (hcard : ¬ S.card ≤ 1)
    (p q : Point) :
    quickhullRec S p q =
      quickhullRec (leftSet S p (farthestPoint p q S hS)) p (farthestPoint p q S hS) ++
        [farthestPoint p q S hS] ++
        quickhullRec (leftSet S (farthestPoint p q S hS) q) (farthestPoint p q S hS) q := by
  rw [quickhullRec.eq_def]
  simp only [hS, ↓reduceDIte, hcard, ↓reduceIte]

/-- Four-argument `Hull(S, p, r, q)` interface matching line 149 of Algorithm 1 (`main.tex:149`),
taking an explicit pivot `r` (precomputed during subset extraction, `main.tex:464-465`). -/
noncomputable def hullWithPivot (S : Finset Point) (p r q : Point) : List Point :=
  if S.Nonempty then
    if S.card ≤ 1 then
      [r]
    else
      quickhullRec (leftSet S p r) p r ++ [r] ++ quickhullRec (leftSet S r q) r q
  else
    []

/-- `hullWithPivot` with `r = farthestPoint p q S hS` agrees identically with `quickhullRec`. -/
theorem hullWithPivot_eq_quickhullRec {S : Finset Point} (hS : S.Nonempty) (p q : Point) :
    hullWithPivot S p (farthestPoint p q S hS) q = quickhullRec S p q := by
  unfold hullWithPivot
  by_cases hcard : S.card ≤ 1
  · simp only [hS, hcard, ↓reduceIte, quickhullRec_card_le_one hS hcard]
  · simp only [hS, hcard, ↓reduceIte, quickhullRec_step hS hcard]

/-- Top-level planar Quickhull algorithm (`Algorithm 1`, `main.tex:136-165`), returning the list of
convex hull vertices of a finite planar point set `P ⊂ ℝ²` in clockwise order. -/
noncomputable def quickhull (P : Finset Point) : List Point :=
  if hP : P.Nonempty then
    let p := leftmostPoint P hP
    let q := rightmostPoint P hP
    if p = q then
      [p]
    else
      [p] ++ quickhullRec (leftSet P p q) p q ++ [q] ++ quickhullRec (rightSet P p q) q p
  else
    []

/-! ### Basic Subset and Convex Hull Coverage Theorems -/

/-- Every point emitted by `quickhullRec S p q` belongs to `S`. -/
theorem mem_of_mem_quickhullRec {S : Finset Point} {p q x : Point}
    (hx : x ∈ quickhullRec S p q) : x ∈ S := by
  by_cases hS : S.Nonempty
  · by_cases hcard : S.card ≤ 1
    · rw [quickhullRec_card_le_one hS hcard, List.mem_singleton] at hx
      exact hx ▸ farthestPoint_mem p q S hS
    · rw [quickhullRec_step hS hcard] at hx
      set r := farthestPoint p q S hS
      have ⟨hcard₁, hcard₂⟩ := leftSet_card_lt_farthest p q S hS
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | hx
      · exact leftSet_subset S p r (mem_of_mem_quickhullRec hx)
      · exact farthestPoint_mem p q S hS
      · exact leftSet_subset S r q (mem_of_mem_quickhullRec hx)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, quickhullRec_empty] at hx
    simp at hx
termination_by S.card

/-- Every point in `quickhull P` belongs to `P` (`H ⊆ P`, `main.tex:139`). -/
theorem quickhull_subset {P : Finset Point} {x : Point} (hx : x ∈ quickhull P) : x ∈ P := by
  unfold quickhull at hx
  by_cases hP : P.Nonempty
  · simp only [hP, ↓reduceDIte] at hx
    by_cases hpq : leftmostPoint P hP = rightmostPoint P hP
    · simp only [hpq, ↓reduceIte, List.mem_singleton] at hx
      exact hx ▸ rightmostPoint_mem P hP
    · simp only [hpq, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
      rcases hx with ((rfl | hx) | rfl) | hx
      · exact leftmostPoint_mem P hP
      · exact leftSet_subset P _ _ (mem_of_mem_quickhullRec hx)
      · exact rightmostPoint_mem P hP
      · exact leftSet_subset P _ _ (mem_of_mem_quickhullRec hx)
  · simp only [hP, ↓reduceDIte] at hx
    simp at hx

/-- Every point in `S` (assumed strictly to the left of `p → q`) lies in the convex hull of
`{p, q} ∪ quickhullRec S p q`. -/
theorem mem_convexHull_quickhullRec {S : Finset Point} {p q u : Point}
    (hleft : ∀ v ∈ S, LeftOf p q v) (hu : u ∈ S) :
    u ∈ convexHull ℝ ({p, q} ∪ {x : Point | x ∈ quickhullRec S p q}) := by
  have hS : S.Nonempty := ⟨u, hu⟩
  by_cases hcard : S.card ≤ 1
  · rw [quickhullRec_card_le_one hS hcard]
    set r := farthestPoint p q S hS
    have hsing : S = {r} := by
      have hr : r ∈ S := farthestPoint_mem p q S hS
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hr, fun v hv ↦ by
        by_contra hne
        have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨v, hv, r, hr, hne⟩
        omega⟩
    have hur : u = r := Finset.mem_singleton.mp (hsing ▸ hu)
    subst hur
    exact subset_convexHull ℝ _ (Or.inr (by simp [r]))
  · rw [quickhullRec_step hS hcard]
    set r := farthestPoint p q S hS
    have ⟨hcard₁, hcard₂⟩ := leftSet_card_lt_farthest p q S hS
    by_cases h1 : LeftOf p r u
    · have hu1 : u ∈ leftSet S p r := mem_leftSet_iff.mpr ⟨hu, h1⟩
      have hih := mem_convexHull_quickhullRec (fun v hv ↦ (mem_leftSet_iff.mp hv).2) hu1
      refine convexHull_mono (fun x hx ↦ ?_) hih
      rcases hx with (rfl | rfl) | hx
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (by simp [r])
      · exact Or.inr (by
          change x ∈ quickhullRec (leftSet S p r) p r at hx
          change x ∈ quickhullRec (leftSet S p r) p r ++ [r] ++ quickhullRec (leftSet S r q) r q
          simp [hx])
    · by_cases h2 : LeftOf r q u
      · have hu2 : u ∈ leftSet S r q := mem_leftSet_iff.mpr ⟨hu, h2⟩
        have hih := mem_convexHull_quickhullRec (fun v hv ↦ (mem_leftSet_iff.mp hv).2) hu2
        refine convexHull_mono (fun x hx ↦ ?_) hih
        rcases hx with (rfl | rfl) | hx
        · exact Or.inr (by simp [r])
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (by
            change x ∈ quickhullRec (leftSet S r q) r q at hx
            change x ∈ quickhullRec (leftSet S p r) p r ++ [r] ++ quickhullRec (leftSet S r q) r q
            simp [hx])
      · have hr_left : LeftOf p q r := hleft r (farthestPoint_mem p q S hS)
        have hu_nonneg : 0 ≤ orient p u q := (leftOf_iff_orient_pos.mp (hleft u hu)).le
        have htri : u ∈ convexHull ℝ ({p, r, q} : Set Point) :=
          mem_convexHull_triangle_of_not_leftOf hr_left hu_nonneg h1 h2
        refine convexHull_mono (fun x hx ↦ ?_) htri
        rcases hx with rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (by simp [r])
        · exact Or.inl (Or.inr rfl)
termination_by S.card

private theorem mem_segment_of_orient_eq_zero_of_lex {p q u : Point}
    (hpq : p ≠ q) (hpu : lexLE p u) (huq : lexLE u q) (ho : orient p u q = 0) :
    u ∈ convexHull ℝ ({p, q} : Set Point) := by
  rw [convexHull_pair]
  have hpq_le : p 0 ≤ q 0 := by
    rcases lexLE_iff.mp (lexLE_trans hpu huq) with h | ⟨h, _⟩ <;> linarith
  rcases lt_or_eq_of_le hpq_le with hlt | heq
  · have hpx : p 0 ≤ u 0 := by rcases lexLE_iff.mp hpu with h | ⟨h, _⟩ <;> linarith
    have hxq : u 0 ≤ q 0 := by rcases lexLE_iff.mp huq with h | ⟨h, _⟩ <;> linarith
    have hd : 0 < q 0 - p 0 := by linarith
    let t : ℝ := (u 0 - p 0) / (q 0 - p 0)
    refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
    · have : t ≤ 1 := (div_le_one hd).mpr (by linarith)
      linarith
    · exact div_nonneg (by linarith) hd.le
    · apply point_ext_iff.mpr
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [orient_eq_cross] at ho
      have hne : q 0 - p 0 ≠ 0 := hd.ne'
      constructor
      · dsimp only [t]; field_simp [hne]; ring
      · dsimp only [t]; field_simp [hne]; linarith
  · have hux : u 0 = p 0 := by
      rcases lexLE_iff.mp hpu with h1 | ⟨h1, _⟩ <;>
        rcases lexLE_iff.mp huq with h2 | ⟨h2, _⟩ <;> linarith
    have hpy : p 1 ≤ u 1 := by
      rcases lexLE_iff.mp hpu with h1 | ⟨_, h1⟩
      · linarith
      · exact h1
    have hyq : u 1 ≤ q 1 := by
      rcases lexLE_iff.mp huq with h2 | ⟨_, h2⟩
      · linarith
      · exact h2
    have hylt : p 1 < q 1 := by
      rcases lt_or_eq_of_le (hpy.trans hyq) with h | h
      · exact h
      · exfalso; exact hpq (point_ext_iff.mpr ⟨heq, h⟩)
    have hd : 0 < q 1 - p 1 := by linarith
    let t : ℝ := (u 1 - p 1) / (q 1 - p 1)
    refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
    · have : t ≤ 1 := (div_le_one hd).mpr (by linarith)
      linarith
    · exact div_nonneg (by linarith) hd.le
    · apply point_ext_iff.mpr
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : q 1 - p 1 ≠ 0 := hd.ne'
      constructor
      · rw [← heq, hux]; ring
      · dsimp only [t]; field_simp [hne]; ring

/-- Main hull-equality theorem for Algorithm 1: the convex hull of the vertices returned by
`quickhull P` equals the convex hull of `P`. -/
theorem convexHull_quickhull (P : Finset Point) :
    convexHull ℝ {x : Point | x ∈ quickhull P} = convexHull ℝ (P : Set Point) := by
  apply le_antisymm
  · exact convexHull_mono (fun x hx ↦ quickhull_subset hx)
  · refine convexHull_min (fun u hu ↦ ?_) (convex_convexHull ℝ _)
    have hP : P.Nonempty := ⟨u, hu⟩
    unfold quickhull
    simp only [hP, ↓reduceDIte]
    set p := leftmostPoint P hP
    set q := rightmostPoint P hP
    by_cases hpq : p = q
    · simp only [hpq, ↓reduceIte]
      have hup : u = p := lexLE_antisymm (hpq ▸ le_rightmostPoint P hP hu)
        (leftmostPoint_le P hP hu)
      subst hup
      exact subset_convexHull ℝ _ (by simp [q, ← hpq])
    · simp only [hpq, ↓reduceIte]
      rcases lt_trichotomy (orient p u q) 0 with hneg | hzero | hpos
      · have hu2 : u ∈ rightSet P p q :=
          mem_rightSet_iff.mpr ⟨hu, rightOf_iff_orient_neg.mpr hneg⟩
        have hcov := mem_convexHull_quickhullRec (fun v hv ↦ (mem_leftSet_iff.mp hv).2) hu2
        refine convexHull_mono (fun x hx ↦ ?_) hcov
        rcases hx with (rfl | rfl) | hx
        · simp
        · simp
        · change x ∈ quickhullRec (rightSet P p q) q p at hx
          simp [hx]
      · have hseg := mem_segment_of_orient_eq_zero_of_lex hpq
          (leftmostPoint_le P hP hu) (le_rightmostPoint P hP hu) hzero
        refine convexHull_mono (fun x hx ↦ ?_) hseg
        rcases hx with rfl | rfl <;> simp
      · have hu1 : u ∈ leftSet P p q :=
          mem_leftSet_iff.mpr ⟨hu, leftOf_iff_orient_pos.mpr hpos⟩
        have hcov := mem_convexHull_quickhullRec (fun v hv ↦ (mem_leftSet_iff.mp hv).2) hu1
        refine convexHull_mono (fun x hx ↦ ?_) hcov
        rcases hx with (rfl | rfl) | hx
        · simp
        · simp
        · change x ∈ quickhullRec (leftSet P p q) p q at hx
          simp [hx]

/-! ### Conic Half-Plane Pruning Invariant and Exact Extreme-Point Characterization -/

private theorem linear_orient_left_identity (f : Point →ₗ[ℝ] ℝ) (p r q u : Point) :
    f (q - p) * orient p u r = f (r - p) * orient p u q - orient p r q * f (u - p) := by
  let c₀ : ℝ := f (mkPoint 1 0)
  let c₁ : ℝ := f (mkPoint 0 1)
  have hf : ∀ v : Point, f v = c₀ * v 0 + c₁ * v 1 := by
    intro v
    have hv : v = v 0 • mkPoint 1 0 + v 1 • mkPoint 0 1 := by
      apply point_ext_iff.mpr
      simp [PiLp.add_apply, PiLp.smul_apply]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hf (q - p), hf (r - p), hf (u - p)]
  simp only [orient_eq_cross, PiLp.sub_apply]
  ring

private theorem linear_orient_right_identity (f : Point →ₗ[ℝ] ℝ) (p r q u : Point) :
    f (p - q) * orient r u q = f (r - q) * orient p u q - orient p r q * f (u - q) := by
  have h := linear_orient_left_identity f q r p u
  have h1 : orient q u r = -orient r u q := orient_swap_outer _ _ _
  have h2 : orient q u p = -orient p u q := orient_swap_outer _ _ _
  have h3 : orient q r p = -orient p r q := orient_swap_outer _ _ _
  rw [h1, h2, h3] at h
  linarith

/-- Recursive supporting-half-plane invariant for Quickhull: `S` contains *every* point of `P`
strictly to the left of `p → q`, and `p, q` each admit supporting linear functionals on `P`
strictly positive toward the opposite endpoint. -/
private structure QuickhullRecInv (P S : Finset Point) (p q : Point) : Prop where
  hpP : p ∈ P
  hqP : q ∈ P
  hpq : p ≠ q
  hsub : S ⊆ P
  hleft : ∀ u ∈ S, LeftOf p q u
  hcomplete : ∀ u ∈ P, LeftOf p q u → u ∈ S
  hsup_p : ∃ f : Point →ₗ[ℝ] ℝ, (∀ u ∈ P, 0 ≤ f (u - p)) ∧ 0 < f (q - p)
  hsup_q : ∃ g : Point →ₗ[ℝ] ℝ, (∀ u ∈ P, 0 ≤ g (u - q)) ∧ 0 < g (p - q)

private theorem quickhullRecInv_child_left {P S : Finset Point} {p q : Point}
    (hinv : QuickhullRecInv P S p q) (hS : S.Nonempty) :
    let r := farthestPoint p q S hS
    (∀ u ∈ P, LeftOf p r u → u ∈ leftSet S p r) ∧
    ((leftSet S p r).Nonempty → QuickhullRecInv P (leftSet S p r) p r) := by
  set r := farthestPoint p q S hS
  have hrS : r ∈ S := farthestPoint_mem p q S hS
  have hrP : r ∈ P := hinv.hsub hrS
  have hr_pos : 0 < orient p r q := leftOf_iff_orient_pos.mp (hinv.hleft r hrS)
  have hpr_ne : p ≠ r := fun h ↦ by rw [h] at hr_pos; simp at hr_pos
  have hmaxP : ∀ u ∈ P, orient p u q ≤ orient p r q := by
    intro u hu
    by_cases hlu : LeftOf p q u
    · exact orient_le_farthestPoint p q S hS (hinv.hcomplete u hu hlu)
    · have : orient p u q ≤ 0 := not_lt.mp (fun h ↦ hlu (leftOf_iff_orient_pos.mpr h))
      linarith
  rcases hinv.hsup_p with ⟨f, hf_nonneg, hf_q⟩
  have hcomp₁ : ∀ u ∈ P, LeftOf p r u → u ∈ leftSet S p r := by
    intro u hu hlu
    apply mem_leftSet_iff.mpr
    refine ⟨?_, hlu⟩
    apply hinv.hcomplete u hu
    rw [leftOf_iff_orient_pos]
    by_contra hle
    push Not at hle
    have hid := linear_orient_left_identity f p r q u
    have h1 : f (r - p) * orient p u q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hf_nonneg r hrP) hle
    have h2 : 0 ≤ orient p r q * f (u - p) := mul_nonneg hr_pos.le (hf_nonneg u hu)
    have h3 : 0 < f (q - p) * orient p u r := mul_pos hf_q (leftOf_iff_orient_pos.mp hlu)
    linarith
  refine ⟨hcomp₁, fun hS₁ ↦ ?_⟩
  rcases hS₁ with ⟨u₀, hu₀⟩
  have hu₀_left : 0 < orient p u₀ r := leftOf_iff_orient_pos.mp (mem_leftSet_iff.mp hu₀).2
  have hu₀P : u₀ ∈ P := hinv.hsub (leftSet_subset S p r hu₀)
  have hfr_pos : 0 < f (r - p) := by
    have hge := hf_nonneg r hrP
    rcases eq_or_lt_of_le hge with h0 | hpos
    · exfalso
      have hid := linear_orient_left_identity f p r q u₀
      rw [← h0, zero_mul, zero_sub] at hid
      have h1 : 0 < f (q - p) * orient p u₀ r := mul_pos hf_q hu₀_left
      have h2 : 0 ≤ orient p r q * f (u₀ - p) := mul_nonneg hr_pos.le (hf_nonneg u₀ hu₀P)
      linarith
    · exact hpos
  let nr : Point →ₗ[ℝ] ℝ := -orientLinear p q
  have hnr_nonneg : ∀ u ∈ P, 0 ≤ nr (u - r) := by
    intro u hu
    change -(orientLinear p q (u - r)) ≥ 0
    rw [map_sub]
    have h1 := hmaxP u hu
    rw [orient_eq_orientLinear_sub, orient_eq_orientLinear_sub] at h1
    linarith
  have hnr_p : 0 < nr (p - r) := by
    change 0 < -(orientLinear p q (p - r))
    rw [map_sub]
    rw [orient_eq_orientLinear_sub] at hr_pos
    linarith
  exact
    { hpP := hinv.hpP
      hqP := hrP
      hpq := hpr_ne
      hsub := (leftSet_subset S p r).trans hinv.hsub
      hleft := fun u hu ↦ (mem_leftSet_iff.mp hu).2
      hcomplete := hcomp₁
      hsup_p := ⟨f, hf_nonneg, hfr_pos⟩
      hsup_q := ⟨nr, hnr_nonneg, hnr_p⟩ }

private theorem quickhullRecInv_child_right {P S : Finset Point} {p q : Point}
    (hinv : QuickhullRecInv P S p q) (hS : S.Nonempty) :
    let r := farthestPoint p q S hS
    (∀ u ∈ P, LeftOf r q u → u ∈ leftSet S r q) ∧
    ((leftSet S r q).Nonempty → QuickhullRecInv P (leftSet S r q) r q) := by
  set r := farthestPoint p q S hS
  have hrS : r ∈ S := farthestPoint_mem p q S hS
  have hrP : r ∈ P := hinv.hsub hrS
  have hr_pos : 0 < orient p r q := leftOf_iff_orient_pos.mp (hinv.hleft r hrS)
  have hrq_ne : r ≠ q := fun h ↦ by rw [h] at hr_pos; simp at hr_pos
  have hmaxP : ∀ u ∈ P, orient p u q ≤ orient p r q := by
    intro u hu
    by_cases hlu : LeftOf p q u
    · exact orient_le_farthestPoint p q S hS (hinv.hcomplete u hu hlu)
    · have : orient p u q ≤ 0 := not_lt.mp (fun h ↦ hlu (leftOf_iff_orient_pos.mpr h))
      linarith
  rcases hinv.hsup_q with ⟨g, hg_nonneg, hg_p⟩
  have hcomp₂ : ∀ u ∈ P, LeftOf r q u → u ∈ leftSet S r q := by
    intro u hu hlu
    apply mem_leftSet_iff.mpr
    refine ⟨?_, hlu⟩
    apply hinv.hcomplete u hu
    rw [leftOf_iff_orient_pos]
    by_contra hle
    push Not at hle
    have hid := linear_orient_right_identity g p r q u
    have h1 : g (r - q) * orient p u q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hg_nonneg r hrP) hle
    have h2 : 0 ≤ orient p r q * g (u - q) := mul_nonneg hr_pos.le (hg_nonneg u hu)
    have h3 : 0 < g (p - q) * orient r u q := mul_pos hg_p (leftOf_iff_orient_pos.mp hlu)
    linarith
  refine ⟨hcomp₂, fun hS₂ ↦ ?_⟩
  rcases hS₂ with ⟨u₀, hu₀⟩
  have hu₀_left : 0 < orient r u₀ q := leftOf_iff_orient_pos.mp (mem_leftSet_iff.mp hu₀).2
  have hu₀P : u₀ ∈ P := hinv.hsub (leftSet_subset S r q hu₀)
  have hgr_pos : 0 < g (r - q) := by
    have hge := hg_nonneg r hrP
    rcases eq_or_lt_of_le hge with h0 | hpos
    · exfalso
      have hid := linear_orient_right_identity g p r q u₀
      rw [← h0, zero_mul, zero_sub] at hid
      have h1 : 0 < g (p - q) * orient r u₀ q := mul_pos hg_p hu₀_left
      have h2 : 0 ≤ orient p r q * g (u₀ - q) := mul_nonneg hr_pos.le (hg_nonneg u₀ hu₀P)
      linarith
    · exact hpos
  let nr : Point →ₗ[ℝ] ℝ := -orientLinear p q
  have hnr_nonneg : ∀ u ∈ P, 0 ≤ nr (u - r) := by
    intro u hu
    change -(orientLinear p q (u - r)) ≥ 0
    rw [map_sub]
    have h1 := hmaxP u hu
    rw [orient_eq_orientLinear_sub, orient_eq_orientLinear_sub] at h1
    linarith
  have hnr_q : 0 < nr (q - r) := by
    change 0 < -(orientLinear p q (q - r))
    rw [map_sub]
    have hqp : orientLinear p q q = orientLinear p q p := by
      have := orient_eq_orientLinear_sub p q q
      rw [orient_self_right] at this
      linarith
    rw [hqp]
    rw [orient_eq_orientLinear_sub] at hr_pos
    linarith
  exact
    { hpP := hrP
      hqP := hinv.hqP
      hpq := hrq_ne
      hsub := (leftSet_subset S r q).trans hinv.hsub
      hleft := fun u hu ↦ (mem_leftSet_iff.mp hu).2
      hcomplete := hcomp₂
      hsup_p := ⟨nr, hnr_nonneg, hnr_q⟩
      hsup_q := ⟨g, hg_nonneg, hgr_pos⟩ }

private theorem farthestPoint_mem_extremePoints_of_inv {P S : Finset Point} {p q : Point}
    (hinv : QuickhullRecInv P S p q) (hS : S.Nonempty) :
    farthestPoint p q S hS ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
  set r := farthestPoint p q S hS
  have hrS : r ∈ S := farthestPoint_mem p q S hS
  have hr_pos : 0 < orient p r q := leftOf_iff_orient_pos.mp (hinv.hleft r hrS)
  refine farthest_mem_extremePoints hinv.hpq (hinv.hsub hrS) ?_ ?_
  · intro u hu
    by_cases hlu : LeftOf p q u
    · exact orient_le_farthestPoint p q S hS (hinv.hcomplete u hu hlu)
    · have : orient p u q ≤ 0 := not_lt.mp (fun h ↦ hlu (leftOf_iff_orient_pos.mpr h))
      linarith
  · intro u hu heq
    have hlu : LeftOf p q u := leftOf_iff_orient_pos.mpr (by linarith)
    exact farthestPoint_tie p q S hS (hinv.hcomplete u hu hlu) heq

private theorem quickhullRec_mem_extremePoints {P S : Finset Point} {p q : Point}
    (hinv : QuickhullRecInv P S p q) {x : Point} (hx : x ∈ quickhullRec S p q) :
    x ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
  by_cases hS : S.Nonempty
  · by_cases hcard : S.card ≤ 1
    · rw [quickhullRec_card_le_one hS hcard, List.mem_singleton] at hx
      exact hx ▸ farthestPoint_mem_extremePoints_of_inv hinv hS
    · rw [quickhullRec_step hS hcard] at hx
      set r := farthestPoint p q S hS
      have ⟨hcard₁, hcard₂⟩ := leftSet_card_lt_farthest p q S hS
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | rfl) | hx
      · have hne : (leftSet S p r).Nonempty := ⟨x, mem_of_mem_quickhullRec hx⟩
        exact quickhullRec_mem_extremePoints ((quickhullRecInv_child_left hinv hS).2 hne) hx
      · exact farthestPoint_mem_extremePoints_of_inv hinv hS
      · have hne : (leftSet S r q).Nonempty := ⟨x, mem_of_mem_quickhullRec hx⟩
        exact quickhullRec_mem_extremePoints ((quickhullRecInv_child_right hinv hS).2 hne) hx
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, quickhullRec_empty] at hx
    simp at hx
termination_by S.card

private theorem root_quickhullRecInv_upper {P : Finset Point} (hP : P.Nonempty)
    (hpq : leftmostPoint P hP ≠ rightmostPoint P hP) :
    QuickhullRecInv P (leftSet P (leftmostPoint P hP) (rightmostPoint P hP))
      (leftmostPoint P hP) (rightmostPoint P hP) := by
  set p := leftmostPoint P hP
  set q := rightmostPoint P hP
  have hle : lexLE p q := leftmostPoint_le P hP (rightmostPoint_mem P hP)
  have hsup : (∃ f : Point →ₗ[ℝ] ℝ, (∀ u ∈ P, 0 ≤ f (u - p)) ∧ 0 < f (q - p)) ∧
      (∃ g : Point →ₗ[ℝ] ℝ, (∀ u ∈ P, 0 ≤ g (u - q)) ∧ 0 < g (p - q)) := by
    rcases lexLE_iff.mp hle with hxlt | ⟨hxeq, hyle⟩
    · let f₁ : Point →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ v 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let g₁ : Point →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ -v 0
          map_add' := fun _ _ ↦ by simp [PiLp.add_apply]; ring
          map_smul' := fun _ _ ↦ by simp [PiLp.smul_apply] }
      refine ⟨⟨f₁, ?_, ?_⟩, ⟨g₁, ?_, ?_⟩⟩
      · intro u hu
        change 0 ≤ u 0 - p 0
        rcases lexLE_iff.mp (leftmostPoint_le P hP hu) with h | ⟨h, _⟩ <;> linarith
      · change 0 < q 0 - p 0; linarith
      · intro u hu
        change 0 ≤ -(u 0 - q 0)
        rcases lexLE_iff.mp (le_rightmostPoint P hP hu) with h | ⟨h, _⟩ <;> linarith
      · change 0 < -(p 0 - q 0); linarith
    · have hylt : p 1 < q 1 := lt_of_le_of_ne hyle (fun h ↦ hpq (point_ext_iff.mpr ⟨hxeq, h⟩))
      let f₂ : Point →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ v 1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let g₂ : Point →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ -v 1
          map_add' := fun _ _ ↦ by simp [PiLp.add_apply]; ring
          map_smul' := fun _ _ ↦ by simp [PiLp.smul_apply] }
      refine ⟨⟨f₂, ?_, ?_⟩, ⟨g₂, ?_, ?_⟩⟩
      · intro u hu
        change 0 ≤ u 1 - p 1
        have hpu := lexLE_iff.mp (leftmostPoint_le P hP hu)
        have huq := lexLE_iff.mp (le_rightmostPoint P hP hu)
        rcases hpu with h1 | ⟨_, h1⟩
        · rcases huq with h2 | ⟨h2, _⟩ <;> linarith
        · linarith
      · change 0 < q 1 - p 1; linarith
      · intro u hu
        change 0 ≤ -(u 1 - q 1)
        have hpu := lexLE_iff.mp (leftmostPoint_le P hP hu)
        have huq := lexLE_iff.mp (le_rightmostPoint P hP hu)
        rcases huq with h2 | ⟨_, h2⟩
        · rcases hpu with h1 | ⟨h1, _⟩ <;> linarith
        · linarith
      · change 0 < -(p 1 - q 1); linarith
  exact
    { hpP := leftmostPoint_mem P hP
      hqP := rightmostPoint_mem P hP
      hpq := hpq
      hsub := leftSet_subset P p q
      hleft := fun u hu ↦ (mem_leftSet_iff.mp hu).2
      hcomplete := fun u hu hl ↦ mem_leftSet_iff.mpr ⟨hu, hl⟩
      hsup_p := hsup.1
      hsup_q := hsup.2 }

private theorem root_quickhullRecInv_lower {P : Finset Point} (hP : P.Nonempty)
    (hpq : leftmostPoint P hP ≠ rightmostPoint P hP) :
    QuickhullRecInv P (rightSet P (leftmostPoint P hP) (rightmostPoint P hP))
      (rightmostPoint P hP) (leftmostPoint P hP) := by
  have hup := root_quickhullRecInv_upper hP hpq
  exact
    { hpP := hup.hqP
      hqP := hup.hpP
      hpq := hpq.symm
      hsub := leftSet_subset P _ _
      hleft := fun u hu ↦ (mem_leftSet_iff.mp hu).2
      hcomplete := fun u hu hl ↦ mem_leftSet_iff.mpr ⟨hu, hl⟩
      hsup_p := hup.hsup_q
      hsup_q := hup.hsup_p }

/-- Exact vertex-set correctness of Algorithm 1 (`main.tex:139`): the points output by
`quickhull P` are **precisely** the extreme points (vertices) of `convexHull ℝ P`, with zero
general-position assumptions. -/
theorem quickhull_eq_extremePoints (P : Finset Point) :
    {x : Point | x ∈ quickhull P} = (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ quickhull P at hx
    unfold quickhull at hx
    by_cases hP : P.Nonempty
    · simp only [hP, ↓reduceDIte] at hx
      by_cases hpq : leftmostPoint P hP = rightmostPoint P hP
      · simp only [hpq, ↓reduceIte, List.mem_singleton] at hx
        subst hx
        exact rightmost_mem_extremePoints (rightmostPoint_mem P hP)
          (fun u hu ↦ le_rightmostPoint P hP hu)
      · simp only [hpq, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
        rcases hx with ((rfl | hx) | rfl) | hx
        · exact leftmost_mem_extremePoints (leftmostPoint_mem P hP)
            (fun u hu ↦ leftmostPoint_le P hP hu)
        · exact quickhullRec_mem_extremePoints (root_quickhullRecInv_upper hP hpq) hx
        · exact rightmost_mem_extremePoints (rightmostPoint_mem P hP)
            (fun u hu ↦ le_rightmostPoint P hP hu)
        · exact quickhullRec_mem_extremePoints (root_quickhullRecInv_lower hP hpq) hx
    · simp only [hP, ↓reduceDIte] at hx
      simp at hx
  · rw [← convexHull_quickhull P]
    exact extremePoints_convexHull_subset

/-! ### Duplicate-Freeness and Strict Clockwise Convex Ordering (`main.tex:139`) -/

private theorem orient_lt_of_leftOf_left_child {p r q x : Point}
    (hr : 0 < orient p r q) (hx_left : 0 < orient p x r)
    (hmax : orient p x q ≤ orient p r q)
    (htie : orient p x q = orient p r q →
      @inner ℝ Point _ r (q - p) ≤ @inner ℝ Point _ x (q - p)) :
    orient p x q < orient p r q := by
  rcases lt_or_eq_of_le hmax with hlt | heq
  · exact hlt
  · exfalso
    have hti := htie heq
    rw [inner_eq, inner_eq] at hti
    simp only [PiLp.sub_apply] at hti
    have hnorm_sq : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
      have hpq : p ≠ q := fun h ↦ by subst h; simp at hr
      have hsq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = dist p q ^ 2 := by
        rw [dist_sq_eq]; ring
      rw [hsq]
      have : 0 < dist p q := dist_pos.mpr hpq
      positivity
    have hident :
        ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * orient p x r =
          ((x 0 - r 0) * (q 0 - p 0) + (x 1 - r 1) * (q 1 - p 1)) * (-orient p r q) +
          (orient p x q - orient p r q) *
            ((r 0 - p 0) * (q 0 - p 0) + (r 1 - p 1) * (q 1 - p 1)) := by
      simp only [orient_eq_cross]; ring
    rw [heq, sub_self, zero_mul, add_zero] at hident
    have hdot_nonneg : 0 ≤ (x 0 - r 0) * (q 0 - p 0) + (x 1 - r 1) * (q 1 - p 1) := by linarith
    have hpos_lhs : 0 < ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * orient p x r :=
      mul_pos hnorm_sq hx_left
    have hnonpos_rhs :
        ((x 0 - r 0) * (q 0 - p 0) + (x 1 - r 1) * (q 1 - p 1)) * (-orient p r q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdot_nonneg (by linarith)
    linarith

private theorem orient_cross_pivot_pos {p r q x z : Point}
    (hr : 0 < orient p r q)
    (hx_pr : 0 ≤ orient p x r) (hx_lt : orient p x q < orient p r q)
    (hz_rq : 0 ≤ orient r z q) (hz_le : orient p z q ≤ orient p r q)
    (hz_strict : 0 < orient r z q ∨ orient p z q < orient p r q) :
    0 < orient x r z := by
  have hx_rq_neg : orient r x q < 0 := by
    have := orient_add_orient p r q x
    linarith
  have hz_pr_neg : orient p z r < 0 := by
    have := orient_add_orient p r q z
    rcases hz_strict with h | h <;> linarith
  have hα₁ : 0 < orient q x r := by rw [orient_swap_outer]; linarith
  have hβ₁ : orient r x p ≤ 0 := by rw [orient_swap_outer]; linarith
  have hα₂ : orient q z r ≤ 0 := by rw [orient_swap_outer]; linarith
  have hβ₂ : 0 < orient r z p := by rw [orient_swap_outer]; linarith
  have hsum₁ : 0 < orient q x r + orient r x p := by
    have := orient_barycentric_sum p r q x
    linarith
  have hsum₂ : 0 ≤ orient q z r + orient r z p := by
    have := orient_barycentric_sum p r q z
    linarith
  have hdet :
      orient p r q * orient x r z =
        orient q x r * orient r z p - orient r x p * orient q z r := by
    simp only [orient_eq_cross]; ring
  have hprod : orient r x p * orient q z r < orient q x r * orient r z p := by
    have ha : -orient r x p < orient q x r := by linarith
    have hb : -orient q z r ≤ orient r z p := by linarith
    have h1 : 0 ≤ -orient r x p := by linarith
    calc orient r x p * orient q z r
        = (-orient r x p) * (-orient q z r) := by ring
      _ ≤ (-orient r x p) * orient r z p := mul_le_mul_of_nonneg_left hb h1
      _ < orient q x r * orient r z p := mul_lt_mul_of_pos_right ha hβ₂
  have hpos : 0 < orient p r q * orient x r z := by linarith
  nlinarith

private theorem orient_triple_left_of_extreme {P : Finset Point} {x y r z : Point}
    (hx_ext : x ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ)
    (hyP : y ∈ P) (hrP : r ∈ P) (hzP : z ∈ P)
    (hxy : x ≠ y) (hxr : x ≠ r) (hxz : x ≠ z)
    (h1 : 0 < orient x y r) (h2 : 0 < orient x r z) (h3 : 0 < orient y r z) :
    0 < orient x y z := by
  by_contra hle
  push Not at hle
  have hyxz : 0 ≤ orient y x z := by rw [orient_swap_left]; linarith
  have hnot1 : ¬ LeftOf y r x := by
    rw [leftOf_iff_orient_pos, orient_swap_left]; linarith
  have hnot2 : ¬ LeftOf r z x := by
    rw [leftOf_iff_orient_pos, orient_swap_left]; linarith
  have hbad := triangle_discard_not_mem_extremePoints hyP hrP hzP
    (leftOf_iff_orient_pos.mpr h3) hyxz hnot1 hnot2 hxy hxr hxz
  exact hbad hx_ext

private theorem orient_triple_right_of_extreme {P : Finset Point} {x r y z : Point}
    (hz_ext : z ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ)
    (hxP : x ∈ P) (hrP : r ∈ P) (hyP : y ∈ P)
    (hzx : z ≠ x) (hzr : z ≠ r) (hzy : z ≠ y)
    (h1 : 0 < orient x r y) (h2 : 0 < orient x r z) (h3 : 0 < orient r y z) :
    0 < orient x y z := by
  by_contra hle
  push Not at hle
  have hxzy : 0 ≤ orient x z y := by rw [orient_swap_right]; linarith
  have hnot1 : ¬ LeftOf x r z := by
    rw [leftOf_iff_orient_pos, orient_swap_right]; linarith
  have hnot2 : ¬ LeftOf r y z := by
    rw [leftOf_iff_orient_pos, orient_swap_right]; linarith
  have hbad := triangle_discard_not_mem_extremePoints hxP hrP hyP
    (leftOf_iff_orient_pos.mpr h1) hxzy hnot1 hnot2 hzx hzr hzy
  exact hbad hz_ext

/-- Predicate stating that a list `L` is duplicate-free and every ordered triple `(i < j < k)` in
`L` is strictly clockwise (`0 < orient L[i] L[j] L[k]`). -/
def IsClockwiseConvex (L : List Point) : Prop :=
  L.Nodup ∧ ∀ i j k (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i < j → j < k → 0 < orient L[i] L[j] L[k]

private theorem isClockwiseConvex_append_pivot {P : Finset Point} {L₁ L₂ : List Point} {r : Point}
    (h1 : IsClockwiseConvex (L₁ ++ [r]))
    (h2 : IsClockwiseConvex (r :: L₂))
    (h1_ext : ∀ x ∈ L₁, x ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ)
    (h2_ext : ∀ z ∈ L₂, z ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ)
    (hrP : r ∈ P)
    (hcross : ∀ x ∈ L₁, ∀ z ∈ L₂, 0 < orient x r z) :
    IsClockwiseConvex (L₁ ++ r :: L₂) := by
  have h1_sub : ∀ x ∈ L₁, x ∈ P := fun x hx ↦
    extremePoints_convexHull_subset (h1_ext x hx)
  have h2_sub : ∀ z ∈ L₂, z ∈ P := fun z hz ↦
    extremePoints_convexHull_subset (h2_ext z hz)
  have hdisj : ∀ x ∈ L₁, ∀ z ∈ L₂, x ≠ z := by
    intro x hx z hz heq
    subst heq
    have hc := hcross x hx x hz
    simp at hc
  have hr1 : r ∉ L₁ := by
    have := h1.1
    rw [List.nodup_append] at this
    exact fun hr ↦ this.2.2 r hr r (List.mem_singleton_self r) rfl
  have hr2 : r ∉ L₂ := (List.nodup_cons.mp h2.1).1
  have hnodup : (L₁ ++ r :: L₂).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_append.mp h1.1).1, h2.1, fun x hx z hz heq ↦ ?_⟩
    subst heq
    rcases List.mem_cons.mp hz with rfl | hz2
    · exact hr1 hx
    · exact hdisj x hx x hz2 rfl
  refine ⟨hnodup, ?_⟩
  intro i j k hi hj hk hij hjk
  have hlen : (L₁ ++ r :: L₂).length = L₁.length + 1 + L₂.length := by simp; omega
  have hget_l : ∀ idx (hidx : idx < L₁.length),
      (L₁ ++ r :: L₂)[idx]'(by omega) = L₁[idx] := fun idx hidx ↦
    List.getElem_append_left hidx
  have hget_r : (L₁ ++ r :: L₂)[L₁.length]'(by omega) = r := by
    rw [List.getElem_append_right le_rfl]; simp
  have hcons : ∀ (d : ℕ) (hd : 0 < d) (hlt : d < (r :: L₂).length),
      (r :: L₂)[d]'hlt = L₂[d - 1]'(by simp at hlt; omega) := by
    rintro (_ | d) hd hlt
    · omega
    · rfl
  have hget_2 : ∀ idx (hlo : L₁.length < idx) (hhi : idx < (L₁ ++ r :: L₂).length),
      (L₁ ++ r :: L₂)[idx]'hhi = L₂[idx - L₁.length - 1]'(by omega) := by
    intro idx hlo hhi
    rw [List.getElem_append_right (by omega)]
    exact hcons _ (by omega) _
  have hmem_l : ∀ idx (hidx : idx < L₁.length), L₁[idx] ∈ L₁ := fun idx hidx ↦ List.getElem_mem hidx
  have hmem_2 : ∀ idx (hidx : idx < L₂.length), L₂[idx] ∈ L₂ := fun idx hidx ↦ List.getElem_mem hidx
  have horient_l_r : ∀ a b (ha : a < L₁.length) (hb : b < L₁.length), a < b →
      0 < orient L₁[a] L₁[b] r := by
    intro a b ha hb hab
    have h := h1.2 a b L₁.length (by simp; omega) (by simp; omega) (by simp) hab hb
    simpa [List.getElem_append_left ha, List.getElem_append_left hb] using h
  have horient_r_2 : ∀ a b (ha : a < L₂.length) (hb : b < L₂.length), a < b →
      0 < orient r L₂[a] L₂[b] := by
    intro a b ha hb hab
    have h := h2.2 0 (a + 1) (b + 1) (by simp) (by simp; omega) (by simp; omega)
      (Nat.succ_pos a) (Nat.succ_lt_succ hab)
    simpa using h
  by_cases hk_le : k ≤ L₁.length
  · have hi_lt : i < L₁.length := by omega
    have hj_lt : j < L₁.length := by omega
    rcases lt_or_eq_of_le hk_le with hk_lt | rfl
    · rw [hget_l i hi_lt, hget_l j hj_lt, hget_l k hk_lt]
      have h := h1.2 i j k (by simp; omega) (by simp; omega) (by simp; omega) hij hjk
      simpa [List.getElem_append_left hi_lt, List.getElem_append_left hj_lt,
        List.getElem_append_left hk_lt] using h
    · rw [hget_l i hi_lt, hget_l j hj_lt, hget_r]
      exact horient_l_r i j hi_lt hj_lt hij
  · push Not at hk_le
    by_cases hi_ge : L₁.length ≤ i
    · have hj_gt : L₁.length < j := by omega
      rcases eq_or_lt_of_le hi_ge with rfl | hi_gt
      · rw [hget_r, hget_2 j hj_gt hj, hget_2 k hk_le hk]
        exact horient_r_2 _ _ (by omega) (by omega) (by omega)
      · rw [hget_2 i hi_gt hi, hget_2 j hj_gt hj, hget_2 k hk_le hk]
        have h := h2.2 (i - L₁.length) (j - L₁.length) (k - L₁.length)
          (by simp; omega) (by simp; omega) (by simp; omega) (by omega) (by omega)
        rw [hcons _ (by omega) _, hcons _ (by omega) _, hcons _ (by omega) _] at h
        exact h
    · push Not at hi_ge
      rw [hget_l i hi_ge, hget_2 k hk_le hk]
      rcases lt_trichotomy j L₁.length with hj_lt | rfl | hj_gt
      · rw [hget_l j hj_lt]
        have hxi := hmem_l i hi_ge
        have hxj := hmem_l j hj_lt
        have hxk := hmem_2 (k - L₁.length - 1) (by omega)
        have hne_ij : L₁[i] ≠ L₁[j] := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff (List.nodup_append.mp h1.1).1).mp h
          omega
        exact orient_triple_left_of_extreme (h1_ext _ hxi) (h1_sub _ hxj) hrP (h2_sub _ hxk)
          hne_ij (fun h ↦ hr1 (h ▸ hxi)) (hdisj _ hxi _ hxk)
          (horient_l_r i j hi_ge hj_lt hij) (hcross _ hxi _ hxk) (hcross _ hxj _ hxk)
      · rw [hget_r]
        exact hcross _ (hmem_l i hi_ge) _ (hmem_2 (k - L₁.length - 1) (by omega))
      · rw [hget_2 j hj_gt hj]
        have hxi := hmem_l i hi_ge
        have hxj := hmem_2 (j - L₁.length - 1) (by omega)
        have hxk := hmem_2 (k - L₁.length - 1) (by omega)
        have hne_jk : L₂[k - L₁.length - 1] ≠ L₂[j - L₁.length - 1] := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff (List.nodup_cons.mp h2.1).2).mp h
          omega
        exact orient_triple_right_of_extreme (h2_ext _ hxk) (h1_sub _ hxi) hrP (h2_sub _ hxj)
          (hdisj _ hxi _ hxk).symm (fun h ↦ hr2 (h ▸ hxk)) hne_jk
          (hcross _ hxi _ hxj) (hcross _ hxi _ hxk)
          (horient_r_2 _ _ (by omega) (by omega) (by omega))

private theorem quickhullRec_isClockwiseConvex {P S : Finset Point} {p q : Point}
    (hinv : QuickhullRecInv P S p q)
    (hp_ext : p ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ)
    (hq_ext : q ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ) :
    IsClockwiseConvex ([p] ++ quickhullRec S p q ++ [q]) := by
  by_cases hS : S.Nonempty
  · by_cases hcard : S.card ≤ 1
    · rw [quickhullRec_card_le_one hS hcard]
      set r := farthestPoint p q S hS
      have hr_pos : 0 < orient p r q :=
        leftOf_iff_orient_pos.mp (hinv.hleft r (farthestPoint_mem p q S hS))
      have hpr : p ≠ r := fun h ↦ by rw [h] at hr_pos; simp at hr_pos
      have hrq : r ≠ q := fun h ↦ by rw [h] at hr_pos; simp at hr_pos
      refine ⟨by simp [hpr, hinv.hpq, hrq], ?_⟩
      intro i j k hi hj hk hij hjk
      simp only [List.length_append, List.length_singleton] at hi hj hk
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      have hk2 : k = 2 := by omega
      subst hi0 hj1 hk2
      simpa using hr_pos
    · rw [quickhullRec_step hS hcard]
      set r := farthestPoint p q S hS
      have hrS : r ∈ S := farthestPoint_mem p q S hS
      have hrP : r ∈ P := hinv.hsub hrS
      have hr_pos : 0 < orient p r q := leftOf_iff_orient_pos.mp (hinv.hleft r hrS)
      have hr_ext : r ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ :=
        farthestPoint_mem_extremePoints_of_inv hinv hS
      have ⟨hcard₁, hcard₂⟩ := leftSet_card_lt_farthest p q S hS
      have h1 : IsClockwiseConvex ([p] ++ quickhullRec (leftSet S p r) p r ++ [r]) := by
        by_cases hne : (leftSet S p r).Nonempty
        · exact quickhullRec_isClockwiseConvex ((quickhullRecInv_child_left hinv hS).2 hne)
            hp_ext hr_ext
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, quickhullRec_empty]
          have hpr : p ≠ r := fun h ↦ by rw [h] at hr_pos; simp at hr_pos
          refine ⟨by simp [hpr], fun i j k hi hj hk hij hjk ↦ ?_⟩
          simp at hi hj hk; omega
      have h2 : IsClockwiseConvex ([r] ++ quickhullRec (leftSet S r q) r q ++ [q]) := by
        by_cases hne : (leftSet S r q).Nonempty
        · exact quickhullRec_isClockwiseConvex ((quickhullRecInv_child_right hinv hS).2 hne)
            hr_ext hq_ext
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, quickhullRec_empty]
          have hrq : r ≠ q := fun h ↦ by rw [h] at hr_pos; simp at hr_pos
          refine ⟨by simp [hrq], fun i j k hi hj hk hij hjk ↦ ?_⟩
          simp at hi hj hk; omega
      have h1_ext : ∀ x ∈ [p] ++ quickhullRec (leftSet S p r) p r,
          x ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | hx
        · exact hp_ext
        · have hne : (leftSet S p r).Nonempty := ⟨x, mem_of_mem_quickhullRec hx⟩
          exact quickhullRec_mem_extremePoints ((quickhullRecInv_child_left hinv hS).2 hne) hx
      have h2_ext : ∀ z ∈ quickhullRec (leftSet S r q) r q ++ [q],
          z ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
        intro z hz
        simp only [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · have hne : (leftSet S r q).Nonempty := ⟨z, mem_of_mem_quickhullRec hz⟩
          exact quickhullRec_mem_extremePoints ((quickhullRecInv_child_right hinv hS).2 hne) hz
        · exact hq_ext
      have hcross : ∀ x ∈ [p] ++ quickhullRec (leftSet S p r) p r,
          ∀ z ∈ quickhullRec (leftSet S r q) r q ++ [q], 0 < orient x r z := by
        intro x hx z hz
        have hx_pr : 0 ≤ orient p x r ∧ orient p x q < orient p r q := by
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with rfl | hx
          · exact ⟨by simp, by simpa using hr_pos⟩
          · have hxS₁ := mem_of_mem_quickhullRec hx
            have hx_left := leftOf_iff_orient_pos.mp (mem_leftSet_iff.mp hxS₁).2
            have hxS := leftSet_subset S p r hxS₁
            exact ⟨hx_left.le, orient_lt_of_leftOf_left_child hr_pos hx_left
              (orient_le_farthestPoint p q S hS hxS) (farthestPoint_tie p q S hS hxS)⟩
        have hz_rq : 0 ≤ orient r z q ∧ orient p z q ≤ orient p r q ∧
            (0 < orient r z q ∨ orient p z q < orient p r q) := by
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · have hzS₂ := mem_of_mem_quickhullRec hz
            have hz_left := leftOf_iff_orient_pos.mp (mem_leftSet_iff.mp hzS₂).2
            have hzS := leftSet_subset S r q hzS₂
            exact ⟨hz_left.le, orient_le_farthestPoint p q S hS hzS, Or.inl hz_left⟩
          · exact ⟨by simp, by simpa using hr_pos.le, Or.inr (by simpa using hr_pos)⟩
        exact orient_cross_pivot_pos hr_pos hx_pr.1 hx_pr.2 hz_rq.1 hz_rq.2.1 hz_rq.2.2
      have hcomb := isClockwiseConvex_append_pivot h1 (by simpa using h2) h1_ext h2_ext hrP hcross
      simpa [List.append_assoc] using hcomb
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, quickhullRec_empty]
    refine ⟨by simp [hinv.hpq], fun i j k hi hj hk hij hjk ↦ ?_⟩
    simp at hi hj hk; omega
termination_by S.card

/-- Complete clockwise ordering and duplicate-freeness theorem for Algorithm 1 (`main.tex:139`):
`quickhull P` is duplicate-free and every ordered triple `(i < j < k)` of vertices in
`quickhull P` is strictly clockwise (`0 < orient H[i] H[j] H[k]`). -/
theorem quickhull_isClockwiseConvex (P : Finset Point) :
    IsClockwiseConvex (quickhull P) := by
  unfold quickhull
  by_cases hP : P.Nonempty
  · simp only [hP, ↓reduceDIte]
    set p := leftmostPoint P hP
    set q := rightmostPoint P hP
    by_cases hpq : p = q
    · simp only [hpq, ↓reduceIte]
      refine ⟨List.nodup_singleton _, fun i j k hi hj hk hij hjk ↦ ?_⟩
      simp at hi hj hk; omega
    · simp only [hpq, ↓reduceIte]
      have hp_ext := leftmost_mem_extremePoints (leftmostPoint_mem P hP)
        (fun u hu ↦ leftmostPoint_le P hP hu)
      have hq_ext := rightmost_mem_extremePoints (rightmostPoint_mem P hP)
        (fun u hu ↦ le_rightmostPoint P hP hu)
      have h1 : IsClockwiseConvex ([p] ++ quickhullRec (leftSet P p q) p q ++ [q]) :=
        quickhullRec_isClockwiseConvex (root_quickhullRecInv_upper hP hpq) hp_ext hq_ext
      have h2 : IsClockwiseConvex ([q] ++ quickhullRec (rightSet P p q) q p ++ [p]) :=
        quickhullRec_isClockwiseConvex (root_quickhullRecInv_lower hP hpq) hq_ext hp_ext
      have h2_drop : IsClockwiseConvex (q :: quickhullRec (rightSet P p q) q p) := by
        have hlen : ([q] ++ quickhullRec (rightSet P p q) q p ++ [p]).length =
            (q :: quickhullRec (rightSet P p q) q p).length + 1 := by simp
        refine ⟨(List.nodup_append.mp h2.1).1, fun i j k hi hj hk hij hjk ↦ ?_⟩
        have h := h2.2 i j k (by omega) (by omega) (by omega) hij hjk
        have hget : ∀ idx (hidx : idx < (q :: quickhullRec (rightSet P p q) q p).length),
            ([q] ++ quickhullRec (rightSet P p q) q p ++ [p])[idx]'(by omega) =
              (q :: quickhullRec (rightSet P p q) q p)[idx]'hidx := fun idx hidx ↦
          List.getElem_append_left (as := q :: quickhullRec (rightSet P p q) q p) (bs := [p]) hidx
        rw [hget i hi, hget j hj, hget k hk] at h
        exact h
      have h1_ext : ∀ x ∈ [p] ++ quickhullRec (leftSet P p q) p q,
          x ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := by
        intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | hx
        · exact hp_ext
        · exact quickhullRec_mem_extremePoints (root_quickhullRecInv_upper hP hpq) hx
      have h2_ext : ∀ z ∈ quickhullRec (rightSet P p q) q p,
          z ∈ (convexHull ℝ (P : Set Point)).extremePoints ℝ := fun z hz ↦
        quickhullRec_mem_extremePoints (root_quickhullRecInv_lower hP hpq) hz
      have hcross : ∀ x ∈ [p] ++ quickhullRec (leftSet P p q) p q,
          ∀ z ∈ quickhullRec (rightSet P p q) q p, 0 < orient x q z := by
        intro x hx z hz
        have hzS₂ := mem_of_mem_quickhullRec hz
        have hz_pos : 0 < orient q z p := leftOf_iff_orient_pos.mp (mem_leftSet_iff.mp hzS₂).2
        have hzP := leftSet_subset P q p hzS₂
        have hpx_lt_qx : p 0 < q 0 := by
          have hle := lexLE_iff.mp (leftmostPoint_le P hP (rightmostPoint_mem P hP))
          rcases hle with hlt | ⟨heq, _⟩
          · exact hlt
          · exfalso
            have hzx : z 0 = p 0 := by
              rcases lexLE_iff.mp (leftmostPoint_le P hP hzP) with h1 | ⟨h1, _⟩ <;>
                rcases lexLE_iff.mp (le_rightmostPoint P hP hzP) with h2 | ⟨h2, _⟩ <;> linarith
            have hpq0 : p 0 = q 0 := heq
            have : orient q z p = 0 := by
              simp only [orient_eq_cross, hpq0, hzx]; ring
            linarith
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with rfl | hx
        · rw [orient_cyclic]; exact hz_pos
        · have hxS₁ := mem_of_mem_quickhullRec hx
          have hx_pos : 0 < orient p x q := leftOf_iff_orient_pos.mp (mem_leftSet_iff.mp hxS₁).2
          have hxP := leftSet_subset P p q hxS₁
          have hqx_pos : 0 < q 0 - x 0 := by
            rcases lexLE_iff.mp (le_rightmostPoint P hP hxP) with hlt | ⟨heq, hyle⟩
            · linarith
            · exfalso
              have : orient p x q = (q 0 - p 0) * (x 1 - q 1) := by
                simp only [orient_eq_cross, heq]; ring
              have : (q 0 - p 0) * (x 1 - q 1) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
              linarith
          have hqz_nonneg : 0 ≤ q 0 - z 0 := by
            rcases lexLE_iff.mp (le_rightmostPoint P hP hzP) with hlt | ⟨heq, _⟩ <;> linarith
          have hid : (q 0 - p 0) * orient x q z =
              (q 0 - z 0) * orient p x q + (q 0 - x 0) * orient q z p := by
            simp only [orient_eq_cross]; ring
          have hterm1 : 0 ≤ (q 0 - z 0) * orient p x q := mul_nonneg hqz_nonneg hx_pos.le
          have hterm2 : 0 < (q 0 - x 0) * orient q z p := mul_pos hqx_pos hz_pos
          nlinarith
      have hcomb := isClockwiseConvex_append_pivot h1 h2_drop h1_ext h2_ext
        (rightmostPoint_mem P hP) hcross
      simpa [List.append_assoc] using hcomb
  · simp only [hP, ↓reduceDIte]
    refine ⟨List.nodup_nil, fun i j k hi hj hk hij hjk ↦ ?_⟩
    simp at hi

/-- The vertex list returned by `quickhull P` contains no duplicate points. -/
theorem quickhull_nodup (P : Finset Point) : (quickhull P).Nodup :=
  (quickhull_isClockwiseConvex P).1

/-- Every ordered triple `(i < j < k)` of vertices returned by `quickhull P` is strictly
clockwise (`0 < orient H[i] H[j] H[k]`, `main.tex:139`). -/
theorem quickhull_clockwise (P : Finset Point) {i j k : ℕ}
    (hi : i < (quickhull P).length) (hj : j < (quickhull P).length)
    (hk : k < (quickhull P).length) (hij : i < j) (hjk : j < k) :
    0 < orient (quickhull P)[i] (quickhull P)[j] (quickhull P)[k] :=
  (quickhull_isClockwiseConvex P).2 i j k hi hj hk hij hjk

private def linFun (a b : ℝ) : Point →ₗ[ℝ] ℝ where
  toFun q := a * q 0 + b * q 1
  map_add' _ _ := by simp [PiLp.add_apply]; ring
  map_smul' _ _ := by simp [PiLp.smul_apply]; ring

private theorem linFun_apply (a b : ℝ) (q : Point) : linFun a b q = a * q 0 + b * q 1 := rfl

/-- Non-degenerate 7-point witness (convex pentagon plus one interior point and one collinear
boundary-edge midpoint): `quickhull` returns all 5 extreme vertices in strict clockwise order
and discards both the interior point and the collinear edge midpoint. -/
theorem quickhull_nonvacuity_witness :
    let v₀ : Point := mkPoint 0 0
    let v₁ : Point := mkPoint 0 2
    let v₂ : Point := mkPoint 1 3
    let v₃ : Point := mkPoint 2 2
    let v₄ : Point := mkPoint 2 0
    let mid : Point := mkPoint 1 0
    let inside : Point := mkPoint 1 1
    let P : Finset Point := {v₀, v₁, v₂, v₃, v₄, mid, inside}
    {x : Point | x ∈ quickhull P} = {v₀, v₁, v₂, v₃, v₄} ∧
    mid ∉ quickhull P ∧
    inside ∉ quickhull P ∧
    (quickhull P).length = 5 := by
  intro v₀ v₁ v₂ v₃ v₄ mid inside P
  have hExt : (convexHull ℝ (P : Set Point)).extremePoints ℝ = {v₀, v₁, v₂, v₃, v₄} := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxP : x ∈ (P : Set Point) := extremePoints_convexHull_subset hx
      simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hxP
      rcases hxP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp
      · simp
      · exfalso
        have hmid : mid ∈ convexHull ℝ ({v₀, v₄} : Set Point) := by
          rw [convexHull_pair]
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          apply point_ext_iff.mpr
          simp [v₀, v₄, mid, PiLp.add_apply, PiLp.smul_apply]
        have hsub : ({v₀, v₄} : Set Point) ⊆ convexHull ℝ (P : Set Point) := by
          intro y hy
          rcases hy with rfl | rfl <;> exact subset_convexHull ℝ (P : Set Point) (by simp [P])
        have hnot : mid ∉ ({v₀, v₄} : Set Point) := by
          rintro (h | h)
          · have := congrArg (fun q : Point ↦ q 0) h; simp [mid, v₀] at this
          · have := congrArg (fun q : Point ↦ q 0) h; simp [mid, v₄] at this
        exact not_mem_extremePoints_of_mem_convexHull_subset hsub hmid hnot hx
      · exfalso
        have hins : inside ∈ convexHull ℝ ({v₀, v₂, v₄} : Set Point) := by
          refine mem_convexHull_triangle_of_not_leftOf ?_ ?_ ?_ ?_
          · rw [leftOf_iff_orient_pos, orient_eq_cross]; simp [v₀, v₂, v₄]
          · rw [orient_eq_cross]; simp [v₀, inside, v₄]
          · rw [leftOf_iff_orient_pos, orient_eq_cross]; simp [v₀, inside, v₂]
          · rw [leftOf_iff_orient_pos, orient_eq_cross]; simp [v₂, inside, v₄]
        have hsub : ({v₀, v₂, v₄} : Set Point) ⊆ convexHull ℝ (P : Set Point) := by
          intro y hy
          rcases hy with rfl | rfl | rfl <;>
            exact subset_convexHull ℝ (P : Set Point) (by simp [P])
        have hnot : inside ∉ ({v₀, v₂, v₄} : Set Point) := by
          rintro (h | h | h)
          · have := congrArg (fun q : Point ↦ q 0) h; simp [inside, v₀] at this
          · have := congrArg (fun q : Point ↦ q 1) h; simp [inside, v₂] at this
          · have := congrArg (fun q : Point ↦ q 0) h; simp [inside, v₄] at this
        exact not_mem_extremePoints_of_mem_convexHull_subset hsub hins hnot hx
    · intro x hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · refine leftmost_mem_extremePoints (by simp [P]) (fun u hu ↦ ?_)
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [lexLE_iff, v₀, v₁, v₂, v₃, v₄, mid, inside]
      · refine mem_extremePoints_convexHull_of_lex_max (by simp [P])
          (linFun (-1) 1) (linFun (-1) 0) ?_ ?_ ?_
        · intro y hy
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [linFun_apply, v₀, v₁, v₂, v₃, v₄, mid, inside] <;> norm_num
        · intro y hy heq
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [linFun_apply, v₀, v₁, v₂, v₃, v₄, mid, inside] at heq ⊢
        · intro y hy h1 h2
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [linFun_apply, v₀, v₁] at h1
          · rfl
          · simp [linFun_apply, v₁, v₂] at h2
          · simp [linFun_apply, v₁, v₃] at h1
          · simp [linFun_apply, v₁, v₄] at h1; linarith
          · simp [linFun_apply, v₁, mid] at h1; linarith
          · simp [linFun_apply, v₁, inside] at h1
      · refine mem_extremePoints_convexHull_of_lex_max (by simp [P])
          (linFun 0 1) (linFun 1 0) ?_ ?_ ?_
        · intro y hy
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [linFun_apply, v₀, v₁, v₂, v₃, v₄, mid, inside] <;> norm_num
        · intro y hy heq
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [linFun_apply, v₀, v₁, v₂, v₃, v₄, mid, inside] at heq ⊢
        · intro y hy h1 _
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [linFun_apply, v₀, v₂] at h1
          · simp [linFun_apply, v₁, v₂] at h1
          · rfl
          · simp [linFun_apply, v₂, v₃] at h1
          · simp [linFun_apply, v₂, v₄] at h1
          · simp [linFun_apply, v₂, mid] at h1
          · simp [linFun_apply, v₂, inside] at h1
      · refine rightmost_mem_extremePoints (by simp [P]) (fun u hu ↦ ?_)
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [lexLE_iff, v₀, v₁, v₂, v₃, v₄, mid, inside]
      · refine mem_extremePoints_convexHull_of_lex_max (by simp [P])
          (linFun 1 (-1)) (linFun 1 0) ?_ ?_ ?_
        · intro y hy
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [linFun_apply, v₀, v₁, v₂, v₃, v₄, mid, inside]
          norm_num
        · intro y hy heq
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [linFun_apply, v₀, v₁, v₂, v₃, v₄, mid, inside] at heq ⊢
        · intro y hy h1 _
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp [linFun_apply, v₀, v₄] at h1
          · simp [linFun_apply, v₁, v₄] at h1; linarith
          · simp [linFun_apply, v₂, v₄] at h1; linarith
          · simp [linFun_apply, v₃, v₄] at h1
          · rfl
          · simp [linFun_apply, mid, v₄] at h1
          · simp [linFun_apply, inside, v₄] at h1
  have hSet : {x : Point | x ∈ quickhull P} = {v₀, v₁, v₂, v₃, v₄} := by
    rw [quickhull_eq_extremePoints, hExt]
  have hmid_not : mid ∉ quickhull P := by
    intro hm
    have : mid ∈ ({v₀, v₁, v₂, v₃, v₄} : Set Point) := hSet ▸ hm
    rcases this with h | h | h | h | h
    · have := congrArg (fun q : Point ↦ q 0) h; simp [mid, v₀] at this
    · have := congrArg (fun q : Point ↦ q 0) h; simp [mid, v₁] at this
    · have := congrArg (fun q : Point ↦ q 1) h; simp [mid, v₂] at this
    · have := congrArg (fun q : Point ↦ q 0) h; simp [mid, v₃] at this
    · have := congrArg (fun q : Point ↦ q 0) h; simp [mid, v₄] at this
  have hins_not : inside ∉ quickhull P := by
    intro hm
    have : inside ∈ ({v₀, v₁, v₂, v₃, v₄} : Set Point) := hSet ▸ hm
    rcases this with h | h | h | h | h
    · have := congrArg (fun q : Point ↦ q 0) h; simp [inside, v₀] at this
    · have := congrArg (fun q : Point ↦ q 0) h; simp [inside, v₁] at this
    · have := congrArg (fun q : Point ↦ q 1) h; simp [inside, v₂] at this
    · have := congrArg (fun q : Point ↦ q 0) h; simp [inside, v₃] at this
    · have := congrArg (fun q : Point ↦ q 0) h; simp [inside, v₄] at this
  have hlen : (quickhull P).length = 5 := by
    classical
    have hfin : (quickhull P).toFinset = {v₀, v₁, v₂, v₃, v₄} := by
      ext x
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      have hx : x ∈ {y : Point | y ∈ quickhull P} ↔ x ∈ ({v₀, v₁, v₂, v₃, v₄} : Set Point) := by
        rw [hSet]
      simpa using hx
    have hcard : ({v₀, v₁, v₂, v₃, v₄} : Finset Point).card = 5 := by
      have h01 : v₀ ≠ v₁ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 1) h; simp [v₀, v₁] at this
      have h02 : v₀ ≠ v₂ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 0) h; simp [v₀, v₂] at this
      have h03 : v₀ ≠ v₃ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 0) h; simp [v₀, v₃] at this
      have h04 : v₀ ≠ v₄ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 0) h; simp [v₀, v₄] at this
      have h12 : v₁ ≠ v₂ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 0) h; simp [v₁, v₂] at this
      have h13 : v₁ ≠ v₃ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 0) h; simp [v₁, v₃] at this
      have h14 : v₁ ≠ v₄ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 0) h; simp [v₁, v₄] at this
      have h23 : v₂ ≠ v₃ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 0) h; simp [v₂, v₃] at this
      have h24 : v₂ ≠ v₄ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 0) h; simp [v₂, v₄] at this
      have h34 : v₃ ≠ v₄ := fun h ↦ by
        have := congrArg (fun q : Point ↦ q 1) h; simp [v₃, v₄] at this
      simp [Finset.card_insert_of_notMem, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
    rw [← List.toFinset_card_of_nodup (quickhull_nodup P), hfin, hcard]
  exact ⟨hSet, hmid_not, hins_not, hlen⟩

end Papers.arxiv_2510_09417
