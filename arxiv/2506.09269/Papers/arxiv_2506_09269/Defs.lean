module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Duc Bui, "Straight-line Orthogonal
   Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area", arXiv:2506.09269,
   https://arxiv.org/abs/2506.09269. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Orthogonal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.UpperLower.Closure
public import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Straight-Line Orthogonal Drawings of Complete Ternary Trees

Formalizes the definitions from Sections 1–4 of Hong Duc Bui,
*Straight-line Orthogonal Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area*
(`arXiv:2506.09269`):

* Complete ternary trees `TernaryNode l` and `completeTernaryTree l` (`main.tex:131-135`).
* Straight-line orthogonal grid drawings `StraightLineOrthogonalDrawing` reusing
  `Cslib.Orthogonal` continuous real segments (`main.tex:60-76`), the subtree separation property
  `HasSubtreeSeparation` (`main.tex:141-147`), the embeddability predicate `TreeFits l w h`
  ($T_l \le (w, h)$, `main.tex:162-170`), and Pareto-optimal grid sizes `IsParetoOptimal`
  (`main.tex:234-238`).
* Upper-closed grid-size sets `upperGridSet` ($S_l$), scaling shifts `shift` ($\Delta$),
  the advance operator `advance` ($N$), the advance-at-infinity operator `advanceInf` ($N^\infty$),
  the lower-bound envelope `lowerBoundSet` ($S(\sigma, \varepsilon)$), and `softmax` ($\mathrm{sm}$)
  using Mathlib's `UpperSet (ℝ × ℝ)` whose canonical order `A ≤ B ↔ (B : Set _) ⊆ A` matches
  `main.tex:324-326` verbatim.
-/

public section

namespace Papers.arxiv_2506_09269

open Cslib.Orthogonal

/-! ## Complete Ternary Trees (`main.tex:131-135`) -/

/-- Vertices of the rooted complete ternary tree `T_l` with `l` layers (`main.tex:131-135`).
`TernaryNode 0` is empty, `TernaryNode 1` has `1` vertex (the root), `TernaryNode 2` has `4`
vertices, and in general `TernaryNode l` has `(3^l - 1) / 2` vertices. -/
inductive TernaryNode : ℕ → Type
  | root {l : ℕ} : TernaryNode (l + 1)
  | child {l : ℕ} (dir : Fin 3) (u : TernaryNode l) : TernaryNode (l + 1)

/-- Explicit decidable equality on `TernaryNode l`. -/
def TernaryNode.decEq : {l : ℕ} → (u v : TernaryNode l) → Decidable (u = v)
  | _ + 1, .root, .root => isTrue rfl
  | _ + 1, .root, .child _ _ => isFalse (by rintro ⟨⟩)
  | _ + 1, .child _ _, .root => isFalse (by rintro ⟨⟩)
  | _ + 1, .child d₁ u, .child d₂ v =>
    if hd : d₁ = d₂ then
      match TernaryNode.decEq u v with
      | isTrue hu => isTrue (by subst hd; subst hu; rfl)
      | isFalse hu => isFalse (fun h => by cases h; exact hu rfl)
    else
      isFalse (fun h => by cases h; exact hd rfl)

instance instDecidableEqTernaryNode (l : ℕ) : DecidableEq (TernaryNode l) :=
  TernaryNode.decEq

/-- Number of nodes of the complete ternary tree `T_l`: `numNodes 1 = 1`, `numNodes 2 = 4`,
and `2 * numNodes l + 1 = 3 ^ l`. -/
@[expose] def numNodes : ℕ → ℕ
  | 0 => 0
  | l + 1 => 1 + 3 * numNodes l

/-- Closed-form identity `2 * numNodes l + 1 = 3 ^ l`. -/
theorem two_mul_numNodes_add_one (l : ℕ) : 2 * numNodes l + 1 = 3 ^ l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [numNodes, pow_succ]
    omega

/-- Closed-form identity `numNodes l = (3 ^ l - 1) / 2`. -/
theorem numNodes_eq_div_two (l : ℕ) : numNodes l = (3 ^ l - 1) / 2 := by
  have h := two_mul_numNodes_add_one l
  omega

/-- Lower bound `3 ^ (l - 1) ≤ numNodes l` for `l ≥ 1`. -/
theorem pow_pred_le_numNodes {l : ℕ} (hl : 1 ≤ l) : 3 ^ (l - 1) ≤ numNodes l := by
  cases l with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h := two_mul_numNodes_add_one (k + 1)
    have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    rw [pow_succ] at h
    omega

/-- Upper bound `numNodes l ≤ 3 ^ l`. -/
theorem numNodes_le_pow (l : ℕ) : numNodes l ≤ 3 ^ l := by
  have h := two_mul_numNodes_add_one l
  omega

/-- Positivity of `numNodes l` for `1 ≤ l`. -/
theorem numNodes_pos {l : ℕ} (hl : 1 ≤ l) : 0 < numNodes l := by
  cases l with
  | zero => omega
  | succ k => simp [numNodes]

/-- Equivalence `TernaryNode 0 ≃ Empty`. -/
def ternaryNodeZeroEquiv : TernaryNode 0 ≃ Empty where
  toFun u := nomatch u
  invFun e := e.elim
  left_inv u := nomatch u
  right_inv e := e.elim

/-- Equivalence `TernaryNode (l + 1) ≃ Unit ⊕ (Fin 3 × TernaryNode l)`. -/
def ternaryNodeSuccEquiv (l : ℕ) : TernaryNode (l + 1) ≃ Unit ⊕ (Fin 3 × TernaryNode l) where
  toFun
    | .root => Sum.inl ()
    | .child d u => Sum.inr (d, u)
  invFun
    | Sum.inl () => .root
    | Sum.inr (d, u) => .child d u
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨d, u⟩ <;> rfl

instance instFintypeTernaryNode : (l : ℕ) → Fintype (TernaryNode l)
  | 0 => Fintype.ofEquiv Empty ternaryNodeZeroEquiv.symm
  | l + 1 =>
    let _ := instFintypeTernaryNode l
    Fintype.ofEquiv (Unit ⊕ (Fin 3 × TernaryNode l)) (ternaryNodeSuccEquiv l).symm

/-- Cardinality of `TernaryNode l` equals `numNodes l`. -/
theorem card_ternaryNode (l : ℕ) : Fintype.card (TernaryNode l) = numNodes l := by
  induction l with
  | zero =>
    change Fintype.card (TernaryNode 0) = 0
    exact Fintype.card_eq_zero_iff.mpr ⟨fun u => nomatch u⟩
  | succ l ih =>
    have hcard : Fintype.card (TernaryNode (l + 1)) =
        Fintype.card (Unit ⊕ (Fin 3 × TernaryNode l)) :=
      Fintype.card_congr (ternaryNodeSuccEquiv l)
    rw [hcard, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin, ih]
    rfl

/-- Depth of a vertex from the root (`0` for the root, `l - 1` for every leaf). -/
@[expose] def TernaryNode.depth : {l : ℕ} → TernaryNode l → ℕ
  | _ + 1, .root => 0
  | _ + 1, .child _ u => u.depth + 1

/-- Every vertex of `T_l` has depth strictly less than `l`. -/
theorem TernaryNode.depth_lt : {l : ℕ} → (v : TernaryNode l) → v.depth < l
  | _ + 1, .root => Nat.zero_lt_succ _
  | _ + 1, .child _ u => Nat.succ_lt_succ (TernaryNode.depth_lt u)

/-- Root-to-descendant partial order on `TernaryNode l`: `IsDescendant a v` means `v` lies in
the subtree rooted at `a`. -/
@[expose] def IsDescendant : {l : ℕ} → TernaryNode l → TernaryNode l → Prop
  | _ + 1, .root, _ => True
  | _ + 1, .child _ _, .root => False
  | _ + 1, .child d₁ u, .child d₂ v => d₁ = d₂ ∧ IsDescendant u v

/-- Every vertex of `T_{l+1}` is a descendant of the root. -/
@[simp] theorem isDescendant_root {l : ℕ} (v : TernaryNode (l + 1)) :
    IsDescendant .root v := trivial

/-- The root is never a descendant of any child-subtree vertex. -/
@[simp] theorem not_isDescendant_child_root {l : ℕ} (d : Fin 3) (u : TernaryNode l) :
    ¬IsDescendant (.child d u) .root := id

/-- Characterization of `IsDescendant` between two child-subtree vertices. -/
theorem isDescendant_child_child_iff {l : ℕ} (d₁ d₂ : Fin 3) (u v : TernaryNode l) :
    IsDescendant (.child d₁ u) (.child d₂ v) ↔ d₁ = d₂ ∧ IsDescendant u v := Iff.rfl

/-- Reflexivity of `IsDescendant`. -/
theorem isDescendant_refl : {l : ℕ} → (a : TernaryNode l) → IsDescendant a a
  | _ + 1, .root => trivial
  | _ + 1, .child _ u => by
      simp only [IsDescendant, true_and]
      exact isDescendant_refl u

/-- Transitivity of `IsDescendant`. -/
theorem isDescendant_trans : {l : ℕ} → {a b c : TernaryNode l} →
    IsDescendant a b → IsDescendant b c → IsDescendant a c
  | _ + 1, .root, _, _, _, _ => trivial
  | _ + 1, .child _ _, .root, _, h₁, _ => False.elim h₁
  | _ + 1, .child _ _, .child _ _, .root, _, h₂ => False.elim h₂
  | _ + 1, .child _ _, .child _ _, .child _ _, h₁, h₂ => by
      simp only [IsDescendant] at h₁ h₂ ⊢
      exact ⟨h₁.1.trans h₂.1, isDescendant_trans h₁.2 h₂.2⟩

/-- Antisymmetry of `IsDescendant`. -/
theorem isDescendant_antisymm : {l : ℕ} → {a b : TernaryNode l} →
    IsDescendant a b → IsDescendant b a → a = b
  | _ + 1, .root, .root, _, _ => rfl
  | _ + 1, .root, .child _ _, _, h₂ => False.elim h₂
  | _ + 1, .child _ _, .root, h₁, _ => False.elim h₁
  | _ + 1, .child _ _, .child _ _, h₁, h₂ => by
      simp only [IsDescendant] at h₁ h₂
      rcases h₁ with ⟨rfl, hu⟩
      rw [isDescendant_antisymm hu h₂.2]

/-- Two subtrees are vertex-disjoint iff neither root is a descendant of the other. -/
theorem disjoint_subtrees_iff {l : ℕ} (a b : TernaryNode l) :
    (∀ v : TernaryNode l, ¬(IsDescendant a v ∧ IsDescendant b v)) ↔
      ¬IsDescendant a b ∧ ¬IsDescendant b a := by
  constructor
  · intro h
    exact ⟨fun hab => h b ⟨hab, isDescendant_refl b⟩, fun hba => h a ⟨isDescendant_refl a, hba⟩⟩
  · intro ⟨hab, hba⟩ v ⟨hav, hbv⟩
    induction l with
    | zero => exact nomatch a
    | succ l ih =>
      cases a with
      | root => exact hab trivial
      | child d₁ u₁ =>
        cases b with
        | root => exact hba trivial
        | child d₂ u₂ =>
          cases v with
          | root => exact hav
          | child d₃ u₃ =>
            simp only [IsDescendant] at hav hbv hab hba
            rcases hav with ⟨rfl, hu₁⟩
            rcases hbv with ⟨rfl, hu₂⟩
            exact ih u₁ u₂ (fun h => hab ⟨rfl, h⟩) (fun h => hba ⟨rfl, h⟩) u₃ hu₁ hu₂

/-- Directed parent-child relation in `T_l`. -/
@[expose] def IsParentChild : {l : ℕ} → TernaryNode l → TernaryNode l → Prop
  | _ + 2, .root, .child _ .root => True
  | _ + 1, .child d₁ u, .child d₂ v => d₁ = d₂ ∧ IsParentChild u v
  | _, _, _ => False

/-- `IsParentChild` is irreflexive. -/
theorem not_isParentChild_self : {l : ℕ} → (u : TernaryNode l) → ¬IsParentChild u u
  | 0, u => nomatch u
  | 1, .root => by simp [IsParentChild]
  | _ + 2, .root => by simp [IsParentChild]
  | _ + 1, .child _ u => fun h => by
      simp only [IsParentChild] at h
      exact not_isParentChild_self u h.2

/-- The complete ternary tree `T_l` as a Mathlib `SimpleGraph`. -/
def completeTernaryTree (l : ℕ) : SimpleGraph (TernaryNode l) where
  Adj u v := IsParentChild u v ∨ IsParentChild v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => h.elim (not_isParentChild_self u) (not_isParentChild_self u)⟩

/-- Characterization of adjacency in `completeTernaryTree l`. -/
theorem completeTernaryTree_adj_iff {l : ℕ} (u v : TernaryNode l) :
    (completeTernaryTree l).Adj u v ↔ IsParentChild u v ∨ IsParentChild v u := Iff.rfl

/-- Adjacency between the root and a child subtree vertex in `T_{l+2}`. -/
theorem completeTernaryTree_adj_root_child {l : ℕ} (d : Fin 3) (u : TernaryNode (l + 1)) :
    (completeTernaryTree (l + 2)).Adj .root (.child d u) ↔ u = .root := by
  constructor
  · rintro (h | h)
    · cases u with
      | root => rfl
      | child _ _ => simp [IsParentChild] at h
    · simp [IsParentChild] at h
  · rintro rfl
    exact Or.inl trivial

/-- Adjacency between two child subtree vertices in `T_{l+1}`. -/
theorem completeTernaryTree_adj_child_child {l : ℕ} (d₁ d₂ : Fin 3) (u v : TernaryNode l) :
    (completeTernaryTree (l + 1)).Adj (.child d₁ u) (.child d₂ v) ↔
      d₁ = d₂ ∧ (completeTernaryTree l).Adj u v := by
  simp only [completeTernaryTree_adj_iff, IsParentChild]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨rfl, Or.inl h⟩
    · exact ⟨rfl, Or.inr h⟩
  · rintro ⟨rfl, h | h⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h⟩

/-- Every vertex of `T_{l+1}` is connected to the root by a walk in `completeTernaryTree (l+1)`. -/
theorem completeTernaryTree_reachable_root {l : ℕ} (v : TernaryNode (l + 1)) :
    (completeTernaryTree (l + 1)).Reachable .root v := by
  induction l with
  | zero =>
    cases v with
    | root => exact SimpleGraph.Reachable.refl _
    | child _ u => exact nomatch u
  | succ l ih =>
    cases v with
    | root => exact SimpleGraph.Reachable.refl _
    | child d u =>
      have h1 : (completeTernaryTree (l + 2)).Adj .root (.child d .root) :=
        (completeTernaryTree_adj_root_child d .root).2 rfl
      obtain ⟨w⟩ := ih u
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable h1) ?_
      let hhom : (completeTernaryTree (l + 1)) →g (completeTernaryTree (l + 2)) :=
        { toFun := TernaryNode.child d
          map_rel' := fun hadj => (completeTernaryTree_adj_child_child d d _ _).2 ⟨rfl, hadj⟩ }
      exact ⟨w.map hhom⟩

/-! ## Straight-Line Orthogonal Drawings and Subtree Separation (`main.tex:60-76, 141-170`) -/

/-- A straight-line orthogonal drawing of `T_l` in a `w × h` integer grid
`{0, ..., w - 1} × {0, ..., h - 1}` (`main.tex:60-76`), using continuous real segments from
`Cslib.Orthogonal`. -/
@[ext]
structure StraightLineOrthogonalDrawing (l w h : ℕ) where
  /-- Grid coordinates assigned to each vertex of `T_l`. -/
  pos : TernaryNode l → Point
  /-- Every vertex lies in the `w × h` grid `{0, ..., w - 1} × {0, ..., h - 1}`. -/
  inGrid : ∀ v, 0 ≤ (pos v).1 ∧ (pos v).1 < w ∧ 0 ≤ (pos v).2 ∧ (pos v).2 < h
  /-- Distinct vertices of `T_l` are mapped to distinct grid points. -/
  injective : Function.Injective pos
  /-- Every tree edge is drawn as a proper horizontal or vertical straight-line segment. -/
  edgeAxisAligned : ∀ u v, (completeTernaryTree l).Adj u v → AxisAligned (pos u) (pos v)
  /-- No vertex lies on a non-incident edge segment. -/
  edgeAvoidsVertex : ∀ u v x, (completeTernaryTree l).Adj u v →
    realPoint (pos x) ∈ segment (pos u) (pos v) → x = u ∨ x = v
  /-- Distinct edge segments meet in `ℝ²` only at a shared tree endpoint. -/
  edgeContacts : ∀ u₁ v₁ u₂ v₂,
    (completeTernaryTree l).Adj u₁ v₁ → (completeTernaryTree l).Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) →
    ∀ p ∈ segment (pos u₁) (pos v₁), p ∈ segment (pos u₂) (pos v₂) →
      ∃ x, (x = u₁ ∨ x = v₁) ∧ (x = u₂ ∨ x = v₂) ∧ p = realPoint (pos x)

/-- Membership of a grid point `q` in the smallest axis-aligned bounding rectangle of the subtree
rooted at `a` (`main.tex:141-147`). -/
def InSubtreeBBox {l : ℕ} (pos : TernaryNode l → Point) (a : TernaryNode l) (q : Point) : Prop :=
  (∃ u, IsDescendant a u ∧ (pos u).1 ≤ q.1) ∧
  (∃ u, IsDescendant a u ∧ q.1 ≤ (pos u).1) ∧
  (∃ u, IsDescendant a u ∧ (pos u).2 ≤ q.2) ∧
  (∃ u, IsDescendant a u ∧ q.2 ≤ (pos u).2)

/-- Characterization of `InSubtreeBBox`. -/
theorem inSubtreeBBox_iff {l : ℕ} (pos : TernaryNode l → Point) (a : TernaryNode l) (q : Point) :
    InSubtreeBBox pos a q ↔
      (∃ u, IsDescendant a u ∧ (pos u).1 ≤ q.1) ∧
      (∃ u, IsDescendant a u ∧ q.1 ≤ (pos u).1) ∧
      (∃ u, IsDescendant a u ∧ (pos u).2 ≤ q.2) ∧
      (∃ u, IsDescendant a u ∧ q.2 ≤ (pos u).2) := Iff.rfl

/-- Every vertex in the subtree rooted at `a` lies in its subtree bounding box. -/
theorem mem_inSubtreeBBox_of_descendant {l : ℕ} (pos : TernaryNode l → Point)
    {a v : TernaryNode l} (hv : IsDescendant a v) : InSubtreeBBox pos a (pos v) :=
  ⟨⟨v, hv, le_rfl⟩, ⟨v, hv, le_rfl⟩, ⟨v, hv, le_rfl⟩, ⟨v, hv, le_rfl⟩⟩

/-- Subtree bounding box monotonicity: a descendant's bounding box lies in its ancestor's. -/
theorem inSubtreeBBox_mono {l : ℕ} (pos : TernaryNode l → Point)
    {a b : TernaryNode l} (hab : IsDescendant a b) {q : Point}
    (hq : InSubtreeBBox pos b q) : InSubtreeBBox pos a q := by
  rcases hq with ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩, ⟨u₃, hu₃, h₃⟩, ⟨u₄, hu₄, h₄⟩⟩
  exact ⟨⟨u₁, isDescendant_trans hab hu₁, h₁⟩, ⟨u₂, isDescendant_trans hab hu₂, h₂⟩,
    ⟨u₃, isDescendant_trans hab hu₃, h₃⟩, ⟨u₄, isDescendant_trans hab hu₄, h₄⟩⟩

/-- The subtree separation property (`main.tex:141-147`): for any two nodes whose subtrees are
vertex-disjoint, their smallest axis-aligned bounding rectangles share no grid points. -/
def HasSubtreeSeparation {l w h : ℕ} (D : StraightLineOrthogonalDrawing l w h) : Prop :=
  ∀ a b : TernaryNode l,
    (∀ v : TernaryNode l, ¬(IsDescendant a v ∧ IsDescendant b v)) →
    ∀ q : Point, ¬(InSubtreeBBox D.pos a q ∧ InSubtreeBBox D.pos b q)

/-- Characterization of `HasSubtreeSeparation`. -/
theorem hasSubtreeSeparation_iff {l w h : ℕ} (D : StraightLineOrthogonalDrawing l w h) :
    HasSubtreeSeparation D ↔
      ∀ a b : TernaryNode l,
        (∀ v : TernaryNode l, ¬(IsDescendant a v ∧ IsDescendant b v)) →
        ∀ q : Point, ¬(InSubtreeBBox D.pos a q ∧ InSubtreeBBox D.pos b q) := Iff.rfl

/-- The vertical ray from the root to the top of the grid avoids all other tree nodes and edges
(`main.tex:168-169`). -/
def HasEmptyTopRay {l w h : ℕ} (D : StraightLineOrthogonalDrawing (l + 1) w h) : Prop :=
  (∀ v : TernaryNode (l + 1), v ≠ .root →
    ¬((D.pos v).1 = (D.pos .root).1 ∧ (D.pos .root).2 < (D.pos v).2)) ∧
  (∀ u v : TernaryNode (l + 1), (completeTernaryTree (l + 1)).Adj u v →
    ∀ p ∈ segment (D.pos u) (D.pos v),
      p.1 = ((D.pos .root).1 : ℝ) → p.2 ≤ ((D.pos .root).2 : ℝ))

/-- Characterization of `HasEmptyTopRay`. -/
theorem hasEmptyTopRay_iff {l w h : ℕ} (D : StraightLineOrthogonalDrawing (l + 1) w h) :
    HasEmptyTopRay D ↔
      (∀ v : TernaryNode (l + 1), v ≠ .root →
        ¬((D.pos v).1 = (D.pos .root).1 ∧ (D.pos .root).2 < (D.pos v).2)) ∧
      (∀ u v : TernaryNode (l + 1), (completeTernaryTree (l + 1)).Adj u v →
        ∀ p ∈ segment (D.pos u) (D.pos v),
          p.1 = ((D.pos .root).1 : ℝ) → p.2 ≤ ((D.pos .root).2 : ℝ)) := Iff.rfl

/-- The root lies on the middle vertical grid line of an odd-width grid (`main.tex:167`). -/
def RootOnMiddleLine {l w h : ℕ} (D : StraightLineOrthogonalDrawing (l + 1) w h) : Prop :=
  Odd w ∧ 2 * (D.pos .root).1 + 1 = (w : ℤ)

/-- Characterization of `RootOnMiddleLine`. -/
theorem rootOnMiddleLine_iff {l w h : ℕ} (D : StraightLineOrthogonalDrawing (l + 1) w h) :
    RootOnMiddleLine D ↔ Odd w ∧ 2 * (D.pos .root).1 + 1 = (w : ℤ) := Iff.rfl

/-- Vertical symmetry of a drawing of `T_l` (`main.tex:221`): reflecting across the vertical
centerline `x ↦ w - 1 - x` maps the drawing to itself via a tree automorphism. -/
@[expose] def TernaryNode.mirror : {l : ℕ} → TernaryNode l → TernaryNode l
  | _ + 1, .root => .root
  | _ + 1, .child d u =>
    let d' : Fin 3 :=
      if d = 0 then 2 else if d = 2 then 0 else 1
    .child d' u.mirror

/-- A drawing is vertically symmetric if reflection across the middle vertical grid line
agrees with the canonical left-right mirror automorphism `TernaryNode.mirror`. -/
def IsVerticallySymmetric {l w h : ℕ} (D : StraightLineOrthogonalDrawing l w h) : Prop :=
  ∀ v : TernaryNode l,
    D.pos v.mirror = ((w : ℤ) - 1 - (D.pos v).1, (D.pos v).2)

/-- Characterization of `IsVerticallySymmetric`. -/
theorem isVerticallySymmetric_iff {l w h : ℕ} (D : StraightLineOrthogonalDrawing l w h) :
    IsVerticallySymmetric D ↔
      ∀ v : TernaryNode l,
        D.pos v.mirror = ((w : ℤ) - 1 - (D.pos v).1, (D.pos v).2) := Iff.rfl

/-- The relation `T_l ≤ (w, h)` (`main.tex:162-170`): for positive integers `l` and `h` and odd
positive integer `w`, there exists a straight-line orthogonal drawing of `T_l` in a `w × h` grid
satisfying subtree separation, root on the middle vertical grid line, and empty upward ray from
the root. -/
def TreeFits (l w h : ℕ) : Prop :=
  ∃ (l' : ℕ), l = l' + 1 ∧
    0 < w ∧ 0 < h ∧
    ∃ D : StraightLineOrthogonalDrawing (l' + 1) w h,
      HasSubtreeSeparation D ∧ RootOnMiddleLine D ∧ HasEmptyTopRay D

/-- Characterization of `TreeFits l w h`. -/
theorem treeFits_iff (l w h : ℕ) :
    TreeFits l w h ↔
      ∃ l' : ℕ, l = l' + 1 ∧ 0 < w ∧ 0 < h ∧
        ∃ D : StraightLineOrthogonalDrawing (l' + 1) w h,
          HasSubtreeSeparation D ∧ RootOnMiddleLine D ∧ HasEmptyTopRay D := Iff.rfl

/-- Characterization of `TreeFits (l + 1) w h`. -/
theorem treeFits_succ_iff (l w h : ℕ) :
    TreeFits (l + 1) w h ↔
      0 < w ∧ 0 < h ∧
      ∃ D : StraightLineOrthogonalDrawing (l + 1) w h,
        HasSubtreeSeparation D ∧ RootOnMiddleLine D ∧ HasEmptyTopRay D := by
  constructor
  · rintro ⟨l', hl, hw, hh, D, hsep, hmid, hray⟩
    have hll : l' = l := Nat.succ.inj hl.symm
    subst hll
    exact ⟨hw, hh, D, hsep, hmid, hray⟩
  · rintro ⟨hw, hh, D, hsep, hmid, hray⟩
    exact ⟨l, rfl, hw, hh, D, hsep, hmid, hray⟩

/-- `TreeFits 0 w h` is false (the paper defines `T_l` for positive integers `l ≥ 1`). -/
theorem not_treeFits_zero (w h : ℕ) : ¬TreeFits 0 w h := by
  rintro ⟨_, hl, _⟩
  exact Nat.succ_ne_zero _ hl.symm

/-- Every `(w, h)` satisfying `TreeFits l w h` has odd `w ≥ 1` and `h ≥ 1`. -/
theorem treeFits_odd_pos {l w h : ℕ} (hfit : TreeFits l w h) :
    1 ≤ l ∧ Odd w ∧ 1 ≤ w ∧ 1 ≤ h := by
  rcases hfit with ⟨l', rfl, hw, hh, D, _, hmid, _⟩
  exact ⟨Nat.succ_pos l', hmid.1, hw, hh⟩

/-- Pareto-optimal grid sizes at level `l` (`main.tex:234-238`). -/
def IsParetoOptimal (l w h : ℕ) : Prop :=
  TreeFits l w h ∧
    ∀ w' h' : ℕ, w' ≤ w → h' ≤ h → w' * h' < w * h → ¬TreeFits l w' h'

/-- Characterization of `IsParetoOptimal`. -/
theorem isParetoOptimal_iff (l w h : ℕ) :
    IsParetoOptimal l w h ↔
      TreeFits l w h ∧
        ∀ w' h' : ℕ, w' ≤ w → h' ≤ h → w' * h' < w * h → ¬TreeFits l w' h' := Iff.rfl

/-- Minimum grid area among drawings witnessing `TreeFits l w h`. -/
noncomputable def minSubtreeSepArea (l : ℕ) : ℕ :=
  sInf { a : ℕ | ∃ w h, TreeFits l w h ∧ a = w * h }

/-- Minimum grid area among all straight-line orthogonal drawings of `T_l` satisfying the
subtree separation property (without middle-line or empty-top-ray restrictions). -/
noncomputable def minGeneralSubtreeSepArea (l : ℕ) : ℕ :=
  sInf { a : ℕ | ∃ w h, 0 < w ∧ 0 < h ∧
    ∃ D : StraightLineOrthogonalDrawing l w h, HasSubtreeSeparation D ∧ a = w * h }

/-- Minimum grid area among all straight-line orthogonal drawings of `T_l`. -/
noncomputable def minArea (l : ℕ) : ℕ :=
  sInf { a : ℕ | ∃ w h, 0 < w ∧ 0 < h ∧
    Nonempty (StraightLineOrthogonalDrawing l w h) ∧ a = w * h }

/-- Every drawing witnessing `TreeFits` is a general subtree-separated drawing, so
`minGeneralSubtreeSepArea l ≤ minSubtreeSepArea l` whenever `TreeFits` is inhabited. -/
theorem minGeneralSubtreeSepArea_le_minSubtreeSepArea {l : ℕ}
    (hne : ∃ w h, TreeFits l w h) :
    minGeneralSubtreeSepArea l ≤ minSubtreeSepArea l := by
  rcases hne with ⟨w₀, h₀, hfit⟩
  refine csInf_le_csInf (OrderBot.bddBelow _) ⟨w₀ * h₀, w₀, h₀, hfit, rfl⟩ ?_
  rintro a ⟨w, h, ⟨l', rfl, hw, hh, D, hsep, _, _⟩, rfl⟩
  exact ⟨w, h, hw, hh, D, hsep, rfl⟩

/-- Every subtree-separated drawing is a straight-line orthogonal drawing, so
`minArea l ≤ minGeneralSubtreeSepArea l` whenever the latter is inhabited. -/
theorem minArea_le_minGeneralSubtreeSepArea {l : ℕ}
    (hne : ∃ w h, 0 < w ∧ 0 < h ∧
      ∃ D : StraightLineOrthogonalDrawing l w h, HasSubtreeSeparation D) :
    minArea l ≤ minGeneralSubtreeSepArea l := by
  rcases hne with ⟨w₀, h₀, hw₀, hh₀, D₀, hsep₀⟩
  refine csInf_le_csInf (OrderBot.bddBelow _) ⟨w₀ * h₀, w₀, h₀, hw₀, hh₀, D₀, hsep₀, rfl⟩ ?_
  rintro a ⟨w, h, hw, hh, D, _, rfl⟩
  exact ⟨w, h, hw, hh, ⟨D⟩, rfl⟩

/-- Any grid size witnessing `TreeFits l w h` bounds `minSubtreeSepArea l` from above. -/
theorem minSubtreeSepArea_le {l w h : ℕ} (hfit : TreeFits l w h) :
    minSubtreeSepArea l ≤ w * h :=
  Nat.sInf_le ⟨w, h, hfit, rfl⟩

/-- `minSubtreeSepArea l` is attained by some grid size witnessing `TreeFits l w h` whenever one
exists. -/
theorem minSubtreeSepArea_mem {l : ℕ} (hne : ∃ w h, TreeFits l w h) :
    ∃ w h, TreeFits l w h ∧ minSubtreeSepArea l = w * h := by
  rcases hne with ⟨w₀, h₀, hfit₀⟩
  exact Nat.sInf_mem (s := { a : ℕ | ∃ w h, TreeFits l w h ∧ a = w * h })
    ⟨w₀ * h₀, w₀, h₀, hfit₀, rfl⟩

/-- `minGeneralSubtreeSepArea l` is attained by some subtree-separated drawing whenever one
exists. -/
theorem minGeneralSubtreeSepArea_mem {l : ℕ}
    (hne : ∃ w h, 0 < w ∧ 0 < h ∧
      ∃ D : StraightLineOrthogonalDrawing l w h, HasSubtreeSeparation D) :
    ∃ w h, 0 < w ∧ 0 < h ∧
      ∃ D : StraightLineOrthogonalDrawing l w h, HasSubtreeSeparation D ∧
        minGeneralSubtreeSepArea l = w * h := by
  rcases hne with ⟨w₀, h₀, hw₀, hh₀, D₀, hsep₀⟩
  exact Nat.sInf_mem
    (s := { a : ℕ | ∃ w h, 0 < w ∧ 0 < h ∧
      ∃ D : StraightLineOrthogonalDrawing l w h, HasSubtreeSeparation D ∧ a = w * h })
    ⟨w₀ * h₀, w₀, h₀, hw₀, hh₀, D₀, hsep₀, rfl⟩

/-! ## Upper-Closed Grid-Size Sets, Shifts, and Advance Operators (`main.tex:279-326, 419-466`) -/

/-- The set `E_l ⊆ ℝ²` of real pairs corresponding to valid grid sizes `(w, h)` with
`T_l ≤ (w, h)` (`main.tex:289-293`). -/
def gridSizeSet (l : ℕ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | ∃ w h : ℕ, TreeFits l w h ∧ p = ((w : ℝ), (h : ℝ)) }

/-- The upper-closed set `S_l = C(E_l)` as a Mathlib `UpperSet (ℝ × ℝ)` (`main.tex:289-293`).
Note that Mathlib's `UpperSet` order `A ≤ B ↔ (B : Set _) ⊆ A` matches `main.tex:324-326`. -/
def upperGridSet (l : ℕ) : UpperSet (ℝ × ℝ) :=
  upperClosure (gridSizeSet l)

/-- Characterization of membership in `upperGridSet l`. -/
theorem mem_upperGridSet_iff {l : ℕ} {p : ℝ × ℝ} :
    p ∈ upperGridSet l ↔ ∃ w h : ℕ, TreeFits l w h ∧ (w : ℝ) ≤ p.1 ∧ (h : ℝ) ≤ p.2 := by
  simp only [upperGridSet, mem_upperClosure, gridSizeSet, Set.mem_ofPred_eq, Prod.le_def]
  constructor
  · rintro ⟨_, ⟨w, h, hfit, rfl⟩, hw, hh⟩
    exact ⟨w, h, hfit, hw, hh⟩
  · rintro ⟨w, h, hfit, hw, hh⟩
    exact ⟨((w : ℝ), (h : ℝ)), ⟨w, h, hfit, rfl⟩, hw, hh⟩

/-- Every element of `upperGridSet l` has coordinates at least `1`. -/
theorem one_le_of_mem_upperGridSet {l : ℕ} {p : ℝ × ℝ} (hp : p ∈ upperGridSet l) :
    1 ≤ p.1 ∧ 1 ≤ p.2 := by
  rcases mem_upperGridSet_iff.1 hp with ⟨w, h, hfit, hw, hh⟩
  obtain ⟨_, _, hw1, hh1⟩ := treeFits_odd_pos hfit
  have hw1' : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hh1' : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  exact ⟨hw1'.trans hw, hh1'.trans hh⟩

/-- Scaling order isomorphism `(w, h) ↦ (w * exp δ, h * exp δ)` on `ℝ × ℝ`. -/
noncomputable def scaleOrderIso (δ : ℝ) : (ℝ × ℝ) ≃o (ℝ × ℝ) where
  toFun p := (p.1 * Real.exp δ, p.2 * Real.exp δ)
  invFun p := (p.1 * Real.exp (-δ), p.2 * Real.exp (-δ))
  left_inv p := by
    ext <;> dsimp <;> rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  right_inv p := by
    ext <;> dsimp <;> rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  map_rel_iff' := by
    intro p q
    have hpos : 0 < Real.exp δ := Real.exp_pos δ
    simp only [Equiv.coe_fn_mk, Prod.le_def, mul_le_mul_iff_left₀ hpos]

/-- The shift operator `Δ(A, δ)` (`main.tex:299-302`). -/
noncomputable def shift (A : UpperSet (ℝ × ℝ)) (δ : ℝ) : UpperSet (ℝ × ℝ) :=
  UpperSet.map (scaleOrderIso δ) A

/-- Characterization of membership in `shift A δ`. -/
theorem mem_shift_iff {A : UpperSet (ℝ × ℝ)} {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ shift A δ ↔ (p.1 * Real.exp (-δ), p.2 * Real.exp (-δ)) ∈ A :=
  UpperSet.mem_map

/-- Equivalent existential characterization of membership in `shift A δ`. -/
theorem mem_shift_iff_exists {A : UpperSet (ℝ × ℝ)} {δ : ℝ} {p : ℝ × ℝ} :
    p ∈ shift A δ ↔ ∃ q ∈ A, p = (q.1 * Real.exp δ, q.2 * Real.exp δ) := by
  rw [mem_shift_iff]
  constructor
  · intro h
    refine ⟨(p.1 * Real.exp (-δ), p.2 * Real.exp (-δ)), h, ?_⟩
    ext <;> dsimp <;> rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · rintro ⟨q, hq, rfl⟩
    have heq : (q.1 * Real.exp δ * Real.exp (-δ), q.2 * Real.exp δ * Real.exp (-δ)) = q := by
      ext <;> dsimp <;> rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [heq]

/-- Scaling a point in `A` by `exp δ` lands in `shift A δ`. -/
theorem mul_exp_mem_shift {A : UpperSet (ℝ × ℝ)} {δ : ℝ} {p : ℝ × ℝ} (hp : p ∈ A) :
    (p.1 * Real.exp δ, p.2 * Real.exp δ) ∈ shift A δ :=
  mem_shift_iff_exists.2 ⟨p, hp, rfl⟩

/-- Shifting by `0` is the identity. -/
@[simp]
theorem shift_zero (A : UpperSet (ℝ × ℝ)) : shift A 0 = A := by
  ext p
  change p ∈ shift A 0 ↔ p ∈ A
  rw [mem_shift_iff]
  simp only [neg_zero, Real.exp_zero, mul_one, Prod.mk.eta]

/-- Composition law `Δ(Δ(A, δ₁), δ₂) = Δ(A, δ₁ + δ₂)`. -/
theorem shift_shift (A : UpperSet (ℝ × ℝ)) (δ₁ δ₂ : ℝ) :
    shift (shift A δ₁) δ₂ = shift A (δ₁ + δ₂) := by
  ext p
  change p ∈ shift (shift A δ₁) δ₂ ↔ p ∈ shift A (δ₁ + δ₂)
  simp only [mem_shift_iff]
  have h1 : p.1 * Real.exp (-δ₂) * Real.exp (-δ₁) = p.1 * Real.exp (-(δ₁ + δ₂)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have h2 : p.2 * Real.exp (-δ₂) * Real.exp (-δ₁) = p.2 * Real.exp (-(δ₁ + δ₂)) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  rw [h1, h2]

/-- Monotonicity of `shift · δ` in the `UpperSet` order. -/
@[gcongr]
theorem shift_mono {A B : UpperSet (ℝ × ℝ)} (hAB : A ≤ B) (δ : ℝ) :
    shift A δ ≤ shift B δ := by
  intro p hp
  exact mem_shift_iff.2 (hAB (mem_shift_iff.1 hp))

/-- Shift cancels from both sides of an `UpperSet` inequality. -/
theorem shift_le_shift_iff {A B : UpperSet (ℝ × ℝ)} {δ : ℝ} :
    shift A δ ≤ shift B δ ↔ A ≤ B := by
  constructor
  · intro h
    have h' := shift_mono h (-δ)
    rwa [shift_shift, shift_shift, add_neg_cancel, shift_zero, shift_zero] at h'
  · intro h
    exact shift_mono h δ

/-- Shifting commutes with `upperClosure`. -/
theorem shift_upperClosure (s : Set (ℝ × ℝ)) (δ : ℝ) :
    shift (upperClosure s) δ = upperClosure (scaleOrderIso δ '' s) :=
  (upperClosure_image (scaleOrderIso δ)).symm

/-- Construction 1 size formula on real pairs (`main.tex:223, 308`). -/
@[expose] noncomputable def c1Map (p q : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.2 + q.1, p.1 / 2 + max (p.1 / 2) (q.2 + 1 / 2))

/-- First coordinate of `c1Map`. -/
@[simp] theorem c1Map_fst (p q : ℝ × ℝ) : (c1Map p q).1 = 2 * p.2 + q.1 := rfl

/-- Second coordinate of `c1Map`. -/
@[simp] theorem c1Map_snd (p q : ℝ × ℝ) :
    (c1Map p q).2 = p.1 / 2 + max (p.1 / 2) (q.2 + 1 / 2) := rfl

/-- Construction 2 size formula on real pairs (`main.tex:224, 312`). -/
@[expose] noncomputable def c2Map (p q : ℝ × ℝ) : ℝ × ℝ :=
  (max (2 * p.2 + 1) q.1, p.1 + q.2)

/-- First coordinate of `c2Map`. -/
@[simp] theorem c2Map_fst (p q : ℝ × ℝ) : (c2Map p q).1 = max (2 * p.2 + 1) q.1 := rfl

/-- Second coordinate of `c2Map`. -/
@[simp] theorem c2Map_snd (p q : ℝ × ℝ) : (c2Map p q).2 = p.1 + q.2 := rfl

/-- Construction 1 size formula at infinity (`main.tex:424`). -/
@[expose] noncomputable def c1InfMap (p q : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.2 + q.1, p.1 / 2 + max (p.1 / 2) q.2)

/-- First coordinate of `c1InfMap`. -/
@[simp] theorem c1InfMap_fst (p q : ℝ × ℝ) : (c1InfMap p q).1 = 2 * p.2 + q.1 := rfl

/-- Second coordinate of `c1InfMap`. -/
@[simp] theorem c1InfMap_snd (p q : ℝ × ℝ) :
    (c1InfMap p q).2 = p.1 / 2 + max (p.1 / 2) q.2 := rfl

/-- Construction 2 size formula at infinity (`main.tex:428`). -/
@[expose] noncomputable def c2InfMap (p q : ℝ × ℝ) : ℝ × ℝ :=
  (max (2 * p.2) q.1, p.1 + q.2)

/-- First coordinate of `c2InfMap`. -/
@[simp] theorem c2InfMap_fst (p q : ℝ × ℝ) : (c2InfMap p q).1 = max (2 * p.2) q.1 := rfl

/-- Second coordinate of `c2InfMap`. -/
@[simp] theorem c2InfMap_snd (p q : ℝ × ℝ) : (c2InfMap p q).2 = p.1 + q.2 := rfl

/-- Monotonicity of `c1Map`. -/
theorem c1Map_mono {p₁ p₂ q₁ q₂ : ℝ × ℝ} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    c1Map p₁ q₁ ≤ c1Map p₂ q₂ := by
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  constructor
  · dsimp [c1Map]; linarith
  · dsimp [c1Map]
    have hm : max (p₁.1 / 2) (q₁.2 + 1 / 2) ≤ max (p₂.1 / 2) (q₂.2 + 1 / 2) :=
      max_le_max (by linarith) (by linarith)
    linarith

/-- Monotonicity of `c2Map`. -/
theorem c2Map_mono {p₁ p₂ q₁ q₂ : ℝ × ℝ} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    c2Map p₁ q₁ ≤ c2Map p₂ q₂ := by
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  constructor
  · dsimp [c2Map]
    exact max_le_max (by linarith) hq1
  · dsimp [c2Map]; linarith

/-- Monotonicity of `c1InfMap`. -/
theorem c1InfMap_mono {p₁ p₂ q₁ q₂ : ℝ × ℝ} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    c1InfMap p₁ q₁ ≤ c1InfMap p₂ q₂ := by
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  constructor
  · dsimp [c1InfMap]; linarith
  · dsimp [c1InfMap]
    have hm : max (p₁.1 / 2) q₁.2 ≤ max (p₂.1 / 2) q₂.2 := max_le_max (by linarith) hq2
    linarith

/-- Monotonicity of `c2InfMap`. -/
theorem c2InfMap_mono {p₁ p₂ q₁ q₂ : ℝ × ℝ} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    c2InfMap p₁ q₁ ≤ c2InfMap p₂ q₂ := by
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  constructor
  · dsimp [c2InfMap]
    exact max_le_max (by linarith) hq1
  · dsimp [c2InfMap]; linarith

/-- The advance operator `N(A)` (`main.tex:304-316`). -/
def advance (A : UpperSet (ℝ × ℝ)) : UpperSet (ℝ × ℝ) :=
  upperClosure ({ r | ∃ p ∈ A, ∃ q ∈ A, r = c1Map p q } ∪
                { r | ∃ p ∈ A, ∃ q ∈ A, r = c2Map p q })

/-- The advance-at-infinity operator `N^∞(A)` (`main.tex:419-432`). -/
def advanceInf (A : UpperSet (ℝ × ℝ)) : UpperSet (ℝ × ℝ) :=
  upperClosure ({ r | ∃ p ∈ A, ∃ q ∈ A, r = c1InfMap p q } ∪
                { r | ∃ p ∈ A, ∃ q ∈ A, r = c2InfMap p q })

/-- Characterization of membership in `advance A`. -/
theorem mem_advance_iff {A : UpperSet (ℝ × ℝ)} {r : ℝ × ℝ} :
    r ∈ advance A ↔
      (∃ p ∈ A, ∃ q ∈ A, c1Map p q ≤ r) ∨ (∃ p ∈ A, ∃ q ∈ A, c2Map p q ≤ r) := by
  simp only [advance, mem_upperClosure, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨p, hp, q, hq, rfl⟩ | ⟨p, hp, q, hq, rfl⟩, hxr⟩
    · exact Or.inl ⟨p, hp, q, hq, hxr⟩
    · exact Or.inr ⟨p, hp, q, hq, hxr⟩
  · rintro (⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩)
    · exact ⟨c1Map p q, Or.inl ⟨p, hp, q, hq, rfl⟩, h⟩
    · exact ⟨c2Map p q, Or.inr ⟨p, hp, q, hq, rfl⟩, h⟩

/-- Characterization of membership in `advanceInf A`. -/
theorem mem_advanceInf_iff {A : UpperSet (ℝ × ℝ)} {r : ℝ × ℝ} :
    r ∈ advanceInf A ↔
      (∃ p ∈ A, ∃ q ∈ A, c1InfMap p q ≤ r) ∨ (∃ p ∈ A, ∃ q ∈ A, c2InfMap p q ≤ r) := by
  simp only [advanceInf, mem_upperClosure, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨p, hp, q, hq, rfl⟩ | ⟨p, hp, q, hq, rfl⟩, hxr⟩
    · exact Or.inl ⟨p, hp, q, hq, hxr⟩
    · exact Or.inr ⟨p, hp, q, hq, hxr⟩
  · rintro (⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩)
    · exact ⟨c1InfMap p q, Or.inl ⟨p, hp, q, hq, rfl⟩, h⟩
    · exact ⟨c2InfMap p q, Or.inr ⟨p, hp, q, hq, rfl⟩, h⟩

/-- Monotonicity of `advance` in the `UpperSet` order. -/
@[gcongr]
theorem advance_mono {A B : UpperSet (ℝ × ℝ)} (hAB : A ≤ B) : advance A ≤ advance B := by
  intro r hr
  rcases mem_advance_iff.1 hr with ⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩
  · exact mem_advance_iff.2 (Or.inl ⟨p, hAB hp, q, hAB hq, h⟩)
  · exact mem_advance_iff.2 (Or.inr ⟨p, hAB hp, q, hAB hq, h⟩)

/-- Monotonicity of `advanceInf` in the `UpperSet` order. -/
@[gcongr]
theorem advanceInf_mono {A B : UpperSet (ℝ × ℝ)} (hAB : A ≤ B) :
    advanceInf A ≤ advanceInf B := by
  intro r hr
  rcases mem_advanceInf_iff.1 hr with ⟨p, hp, q, hq, h⟩ | ⟨p, hp, q, hq, h⟩
  · exact mem_advanceInf_iff.2 (Or.inl ⟨p, hAB hp, q, hAB hq, h⟩)
  · exact mem_advanceInf_iff.2 (Or.inr ⟨p, hAB hp, q, hAB hq, h⟩)

/-- Positive homogeneity of `c1InfMap`. -/
theorem c1InfMap_scale (p q : ℝ × ℝ) {s : ℝ} (hs : 0 < s) :
    c1InfMap (p.1 * s, p.2 * s) (q.1 * s, q.2 * s) =
      ((c1InfMap p q).1 * s, (c1InfMap p q).2 * s) := by
  ext <;> dsimp [c1InfMap]
  · ring
  · rw [add_mul, mul_div_right_comm, max_mul_of_nonneg _ _ hs.le]

/-- Positive homogeneity of `c2InfMap`. -/
theorem c2InfMap_scale (p q : ℝ × ℝ) {s : ℝ} (hs : 0 < s) :
    c2InfMap (p.1 * s, p.2 * s) (q.1 * s, q.2 * s) =
      ((c2InfMap p q).1 * s, (c2InfMap p q).2 * s) := by
  ext <;> dsimp [c2InfMap]
  · rw [max_mul_of_nonneg _ _ hs.le, mul_assoc]
  · ring

/-- Shift invariance of `N^∞`: `N^∞(Δ(A, d)) = Δ(N^∞(A), d)` (`main.tex:436-437`). -/
theorem advanceInf_shift (A : UpperSet (ℝ × ℝ)) (d : ℝ) :
    advanceInf (shift A d) = shift (advanceInf A) d := by
  have hexp : 0 < Real.exp d := Real.exp_pos d
  have hexp' : 0 < Real.exp (-d) := Real.exp_pos (-d)
  ext r
  change r ∈ advanceInf (shift A d) ↔ r ∈ shift (advanceInf A) d
  rw [mem_advanceInf_iff, mem_shift_iff, mem_advanceInf_iff]
  constructor
  · rintro (⟨p, hp, q, hq, hle⟩ | ⟨p, hp, q, hq, hle⟩)
    · refine Or.inl ⟨(p.1 * Real.exp (-d), p.2 * Real.exp (-d)), mem_shift_iff.1 hp,
        (q.1 * Real.exp (-d), q.2 * Real.exp (-d)), mem_shift_iff.1 hq, ?_⟩
      rw [c1InfMap_scale p q hexp']
      exact ⟨mul_le_mul_of_nonneg_right hle.1 hexp'.le,
        mul_le_mul_of_nonneg_right hle.2 hexp'.le⟩
    · refine Or.inr ⟨(p.1 * Real.exp (-d), p.2 * Real.exp (-d)), mem_shift_iff.1 hp,
        (q.1 * Real.exp (-d), q.2 * Real.exp (-d)), mem_shift_iff.1 hq, ?_⟩
      rw [c2InfMap_scale p q hexp']
      exact ⟨mul_le_mul_of_nonneg_right hle.1 hexp'.le,
        mul_le_mul_of_nonneg_right hle.2 hexp'.le⟩
  · rintro (⟨p, hp, q, hq, hle⟩ | ⟨p, hp, q, hq, hle⟩)
    · refine Or.inl ⟨(p.1 * Real.exp d, p.2 * Real.exp d), mul_exp_mem_shift hp,
        (q.1 * Real.exp d, q.2 * Real.exp d), mul_exp_mem_shift hq, ?_⟩
      rw [c1InfMap_scale p q hexp]
      have h1 := mul_le_mul_of_nonneg_right hle.1 hexp.le
      have h2 := mul_le_mul_of_nonneg_right hle.2 hexp.le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1 h2
      exact ⟨h1, h2⟩
    · refine Or.inr ⟨(p.1 * Real.exp d, p.2 * Real.exp d), mul_exp_mem_shift hp,
        (q.1 * Real.exp d, q.2 * Real.exp d), mul_exp_mem_shift hq, ?_⟩
      rw [c2InfMap_scale p q hexp]
      have h1 := mul_le_mul_of_nonneg_right hle.1 hexp.le
      have h2 := mul_le_mul_of_nonneg_right hle.2 hexp.le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1 h2
      exact ⟨h1, h2⟩

/-- The lower-bound set `S(σ, ε)` (`main.tex:461-466`). -/
noncomputable def lowerBoundSet (σ ε : ℝ) : UpperSet (ℝ × ℝ) :=
  upperClosure { p : ℝ × ℝ |
    ∃ ω : ℝ, p = (Real.exp ω, Real.exp (max (-ω / σ) (-ω * σ) + ε)) }

/-- Logarithmic characterization of `lowerBoundSet σ ε` for `σ > 0` (`main.tex:501-505`). -/
theorem mem_lowerBoundSet_iff {σ ε : ℝ} (hσ : 0 < σ) {p : ℝ × ℝ} :
    p ∈ lowerBoundSet σ ε ↔
      0 < p.1 ∧ 0 < p.2 ∧
      ε - Real.log p.1 * σ ≤ Real.log p.2 ∧
      ε - Real.log p.1 / σ ≤ Real.log p.2 := by
  simp only [lowerBoundSet, mem_upperClosure, Set.mem_ofPred_eq, Prod.le_def]
  constructor
  · rintro ⟨_, ⟨ω, rfl⟩, hw, hh⟩
    have hp1 : 0 < p.1 := (Real.exp_pos ω).trans_le hw
    have hp2 : 0 < p.2 := (Real.exp_pos _).trans_le hh
    have hlogw : ω ≤ Real.log p.1 := by
      rw [← Real.exp_le_exp, Real.exp_log hp1]
      exact hw
    have hlogh : max (-ω / σ) (-ω * σ) + ε ≤ Real.log p.2 := by
      rw [← Real.exp_le_exp, Real.exp_log hp2]
      exact hh
    have h1 : -ω * σ + ε ≤ Real.log p.2 := by
      linarith [le_max_right (-ω / σ) (-ω * σ)]
    have h2 : -ω / σ + ε ≤ Real.log p.2 := by
      linarith [le_max_left (-ω / σ) (-ω * σ)]
    refine ⟨hp1, hp2, ?_, ?_⟩
    · have : Real.log p.1 * σ ≥ ω * σ := mul_le_mul_of_nonneg_right hlogw hσ.le
      linarith
    · have : Real.log p.1 / σ ≥ ω / σ := div_le_div_of_nonneg_right hlogw hσ.le
      rw [neg_div] at h2
      linarith
  · rintro ⟨hp1, hp2, h1, h2⟩
    refine ⟨(Real.exp (Real.log p.1),
        Real.exp (max (-Real.log p.1 / σ) (-Real.log p.1 * σ) + ε)),
      ⟨Real.log p.1, rfl⟩, ?_, ?_⟩
    · rw [Real.exp_log hp1]
    · rw [← Real.exp_log hp2]
      apply Real.exp_le_exp.2
      rw [← max_add_add_right, max_le_iff]
      constructor
      · rw [neg_div]; linarith
      · linarith

/-- The softmax (log-sum-exp) function `sm(a, b) = log(exp a + exp b)` (`main.tex:517`). -/
@[expose] noncomputable def softmax (a b : ℝ) : ℝ :=
  Real.log (Real.exp a + Real.exp b)

/-- Explicit logarithmic expression for `softmax`. -/
theorem softmax_eq_log (a b : ℝ) : softmax a b = Real.log (Real.exp a + Real.exp b) := rfl

/-- Specialization of `softmax` with first argument `0`. -/
theorem softmax_zero_left (b : ℝ) : softmax 0 b = Real.log (1 + Real.exp b) := by
  simp [softmax]

/-- Specialization of `softmax` with second argument `0`. -/
theorem softmax_zero_right (a : ℝ) : softmax a 0 = Real.log (Real.exp a + 1) := by
  simp [softmax]

/-- Translation equivariance `sm(a + d, b + d) = sm(a, b) + d` (`main.tex:535`). -/
theorem softmax_add_right (a b d : ℝ) : softmax (a + d) (b + d) = softmax a b + d := by
  have hpos : 0 < Real.exp a + Real.exp b := by positivity
  simp only [softmax, Real.exp_add, ← add_mul, Real.log_mul hpos.ne' (Real.exp_pos d).ne',
    Real.log_exp]

/-- Symmetry `sm(a, b) = sm(b, a)`. -/
theorem softmax_comm (a b : ℝ) : softmax a b = softmax b a := by
  simp only [softmax, add_comm]

/-- Monotonicity of `softmax` in both arguments. -/
@[gcongr]
theorem softmax_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    softmax a₁ b₁ ≤ softmax a₂ b₂ := by
  apply Real.log_le_log (by positivity)
  exact add_le_add (Real.exp_le_exp.2 ha) (Real.exp_le_exp.2 hb)

/-- Lower bound `max a b ≤ softmax a b`. -/
theorem max_le_softmax (a b : ℝ) : max a b ≤ softmax a b := by
  rw [max_le_iff]
  constructor
  · calc a = Real.log (Real.exp a) := (Real.log_exp a).symm
      _ ≤ Real.log (Real.exp a + Real.exp b) :=
          Real.log_le_log (Real.exp_pos a) (by linarith [Real.exp_pos b])
  · calc b = Real.log (Real.exp b) := (Real.log_exp b).symm
      _ ≤ Real.log (Real.exp a + Real.exp b) :=
          Real.log_le_log (Real.exp_pos b) (by linarith [Real.exp_pos a])

/-- Key weighted convexity inequality for `softmax` (log-sum-exp convexity via weighted AM-GM):
for `p, q ≥ 0` with `p + q = 1`, `sm(p a₁ + q a₂, p b₁ + q b₂) ≤ p sm(a₁, b₁) + q sm(a₂, b₂)`. -/
theorem softmax_convex {p q a₁ a₂ b₁ b₂ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    softmax (p * a₁ + q * a₂) (p * b₁ + q * b₂) ≤
      p * softmax a₁ b₁ + q * softmax a₂ b₂ := by
  have hS₁ : 0 < Real.exp a₁ + Real.exp b₁ := by positivity
  have hS₂ : 0 < Real.exp a₂ + Real.exp b₂ := by positivity
  have hrpow1 : (Real.exp a₁ / (Real.exp a₁ + Real.exp b₁)) ^ p *
      (Real.exp a₂ / (Real.exp a₂ + Real.exp b₂)) ^ q ≤
      p * (Real.exp a₁ / (Real.exp a₁ + Real.exp b₁)) +
      q * (Real.exp a₂ / (Real.exp a₂ + Real.exp b₂)) :=
    Real.geom_mean_le_arith_mean2_weighted hp hq (by positivity) (by positivity) hpq
  have hrpow2 : (Real.exp b₁ / (Real.exp a₁ + Real.exp b₁)) ^ p *
      (Real.exp b₂ / (Real.exp a₂ + Real.exp b₂)) ^ q ≤
      p * (Real.exp b₁ / (Real.exp a₁ + Real.exp b₁)) +
      q * (Real.exp b₂ / (Real.exp a₂ + Real.exp b₂)) :=
    Real.geom_mean_le_arith_mean2_weighted hp hq (by positivity) (by positivity) hpq
  have hsum_rhs :
      (p * (Real.exp a₁ / (Real.exp a₁ + Real.exp b₁)) +
        q * (Real.exp a₂ / (Real.exp a₂ + Real.exp b₂))) +
      (p * (Real.exp b₁ / (Real.exp a₁ + Real.exp b₁)) +
        q * (Real.exp b₂ / (Real.exp a₂ + Real.exp b₂))) = 1 := by
    have h1 : Real.exp a₁ / (Real.exp a₁ + Real.exp b₁) +
        Real.exp b₁ / (Real.exp a₁ + Real.exp b₁) = 1 := by
      rw [← add_div, div_self hS₁.ne']
    have h2 : Real.exp a₂ / (Real.exp a₂ + Real.exp b₂) +
        Real.exp b₂ / (Real.exp a₂ + Real.exp b₂) = 1 := by
      rw [← add_div, div_self hS₂.ne']
    calc
      (p * (Real.exp a₁ / (Real.exp a₁ + Real.exp b₁)) +
          q * (Real.exp a₂ / (Real.exp a₂ + Real.exp b₂))) +
        (p * (Real.exp b₁ / (Real.exp a₁ + Real.exp b₁)) +
          q * (Real.exp b₂ / (Real.exp a₂ + Real.exp b₂)))
        = p * (Real.exp a₁ / (Real.exp a₁ + Real.exp b₁) +
            Real.exp b₁ / (Real.exp a₁ + Real.exp b₁)) +
          q * (Real.exp a₂ / (Real.exp a₂ + Real.exp b₂) +
            Real.exp b₂ / (Real.exp a₂ + Real.exp b₂)) := by ring
      _ = p * 1 + q * 1 := by rw [h1, h2]
      _ = 1 := by linarith
  have hsum_le : (Real.exp a₁ / (Real.exp a₁ + Real.exp b₁)) ^ p *
      (Real.exp a₂ / (Real.exp a₂ + Real.exp b₂)) ^ q +
      (Real.exp b₁ / (Real.exp a₁ + Real.exp b₁)) ^ p *
      (Real.exp b₂ / (Real.exp a₂ + Real.exp b₂)) ^ q ≤ 1 := by
    linarith
  have hDpos : 0 < (Real.exp a₁ + Real.exp b₁) ^ p * (Real.exp a₂ + Real.exp b₂) ^ q := by
    positivity
  have hmul := mul_le_mul_of_nonneg_right hsum_le hDpos.le
  rw [one_mul, add_mul] at hmul
  have hterm : ∀ x₁ x₂ : ℝ,
      (Real.exp x₁ / (Real.exp a₁ + Real.exp b₁)) ^ p *
        (Real.exp x₂ / (Real.exp a₂ + Real.exp b₂)) ^ q *
        ((Real.exp a₁ + Real.exp b₁) ^ p * (Real.exp a₂ + Real.exp b₂) ^ q) =
      Real.exp (p * x₁ + q * x₂) := by
    intro x₁ x₂
    rw [Real.div_rpow (Real.exp_pos x₁).le hS₁.le, Real.div_rpow (Real.exp_pos x₂).le hS₂.le]
    have hD1 : (Real.exp a₁ + Real.exp b₁) ^ p ≠ 0 := (Real.rpow_pos_of_pos hS₁ p).ne'
    have hD2 : (Real.exp a₂ + Real.exp b₂) ^ q ≠ 0 := (Real.rpow_pos_of_pos hS₂ q).ne'
    rw [← Real.exp_mul, ← Real.exp_mul, Real.exp_add]
    field_simp [hD1, hD2]
  rw [hterm a₁ a₂, hterm b₁ b₂] at hmul
  have hlog := Real.log_le_log (by positivity) hmul
  rw [Real.log_mul (Real.rpow_pos_of_pos hS₁ p).ne' (Real.rpow_pos_of_pos hS₂ q).ne',
    Real.log_rpow hS₁, Real.log_rpow hS₂] at hlog
  exact hlog

end Papers.arxiv_2506_09269
