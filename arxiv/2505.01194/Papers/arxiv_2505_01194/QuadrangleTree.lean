module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "A Combinatorial Proof of Universal Optimality for Computing a Planar Convex
   Hull", arXiv:2505.01194, https://arxiv.org/abs/2505.01194. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_01194.UpperHull

/-!
# Quadrangle Trees and Witness Ascension (`arXiv:2505.01194`, Section 4)

Formalization of quadrangle trees (`main.tex:470-495`), the quadrangle-tree partial order
$\prec_{\mathcal{Q}}$ (`main.tex:519-529`), the double quadrangle-tree order for arbitrary
planar point sets in general position, and the geometric witness-ascension property
(`main.tex:689-691`).

## Main definitions

* `Papers.arxiv_2505_01194.QuadTree`, `Papers.arxiv_2505_01194.IsValidQuadTree`,
  `Papers.arxiv_2505_01194.IsBalancedQuadTree`: quadrangle tree on a rooted upper point set
  (`main.tex:476-486`, using the intended child non-degeneracy conditions $p \ne r$ and $q \ne s$).
* `Papers.arxiv_2505_01194.quadLocate`, `Papers.arxiv_2505_01194.quadLt`:
  node-population address and partial order $\prec_{\mathcal{Q}}$ (`main.tex:488-490`,
  `main.tex:519-529`).
* `Papers.arxiv_2505_01194.doubleQuadLt`: disjoint-union partial order for upper and lower
  quadrangle trees on an arbitrary planar point set $P$ in general position.
* `Papers.arxiv_2505_01194.IsGlobalCut`: global upper-hull cut invariant for recursive
  subproblems.

## Main results

* `Papers.arxiv_2505_01194.quadLt_irrefl`, `Papers.arxiv_2505_01194.quadLt_trans`:
  $\prec_{\mathcal{Q}}$ is a strict partial order.
* `Papers.arxiv_2505_01194.exists_witness_corner_quadLt`,
  `Papers.arxiv_2505_01194.exists_witness_corner_doubleQuadLt`: every internal point's witness
  triangle has a corner strictly above it in $\prec_{\mathcal{Q}}$ (`main.tex:689-691`).
-/

public section

namespace Papers.arxiv_2505_01194

/-! ### Quadrangle Trees and the Partial Order $\prec_{\mathcal{Q}}$ -/

/-- A quadrangle tree (`main.tex:476-486`): either a degenerate base-case leaf at a single vertex
`p` (`p_ℓ = p_r`), or an internal node storing the quadrangle vertices `(p, q, r, s)` together
with left and right subtrees for `(p, r)` and `(s, q)`. -/
inductive QuadTree where
  | leaf (p : Point2D)
  | node (p q r s : Point2D) (left right : QuadTree)

/-- Validity of a `QuadTree` for a rooted upper set `(S, p, q)`. Note that when `r = p` the left
subproblem is `{p}` (a `leaf`), and when `s = q` the right subproblem is `{q}` (a `leaf`),
matching the intended child conditions `p ≠ r` and `q ≠ s` of `main.tex:476-486`. -/
inductive IsValidQuadTree : Finset Point2D → Point2D → Point2D → QuadTree → Prop
  | leaf (p : Point2D) : IsValidQuadTree {p} p p (.leaf p)
  | node {S : Finset Point2D} {p q r s : Point2D} {L R : QuadTree}
      (hS : IsRootedUpperSet S p q)
      (hpq : lexLt p q)
      (he : IsUpperHullEdge S r s)
      (hL : IsValidQuadTree (upperLeftSub S p r) p r L)
      (hR : IsValidQuadTree (upperRightSub S s q) s q R) :
      IsValidQuadTree S p q (.node p q r s L R)

/-- Balanced-split condition on a `QuadTree` (satisfied by Kirkpatrick–McQueen–Seidel via median
splitting: `|S₁|, |S₂| ≤ ⌈|S| / 2⌉` at every internal node). -/
inductive IsBalancedQuadTree : Finset Point2D → Point2D → Point2D → QuadTree → Prop
  | leaf (p : Point2D) : IsBalancedQuadTree {p} p p (.leaf p)
  | node {S : Finset Point2D} {p q r s : Point2D} {L R : QuadTree}
      (hS : IsRootedUpperSet S p q)
      (hpq : lexLt p q)
      (he : IsUpperHullEdge S r s)
      (hcardL : (upperLeftSub S p r).card ≤ (S.card + 1) / 2)
      (hcardR : (upperRightSub S s q).card ≤ (S.card + 1) / 2)
      (hL : IsBalancedQuadTree (upperLeftSub S p r) p r L)
      (hR : IsBalancedQuadTree (upperRightSub S s q) s q R) :
      IsBalancedQuadTree S p q (.node p q r s L R)

theorem IsBalancedQuadTree.toValid {S : Finset Point2D} {p q : Point2D} {Q : QuadTree}
    (h : IsBalancedQuadTree S p q Q) : IsValidQuadTree S p q Q := by
  induction h with
  | leaf p => exact .leaf p
  | node hS hpq he _ _ _ _ ihL ihR => exact .node hS hpq he ihL ihR

/-- Strict prefix relation on tree addresses `List Bool` (`a` is a strict ancestor of `b`). -/
@[expose] def IsStrictPrefix {α : Type*} (a b : List α) : Prop :=
  ∃ t : List α, t ≠ [] ∧ a ++ t = b

theorem isStrictPrefix_irrefl {α : Type*} (a : List α) : ¬ IsStrictPrefix a a := by
  rintro ⟨t, ht, heq⟩
  have hlen := congr_arg List.length heq
  simp only [List.length_append] at hlen
  exact ht (List.eq_nil_of_length_eq_zero (by omega))

theorem isStrictPrefix_trans {α : Type*} {a b c : List α}
    (hab : IsStrictPrefix a b) (hbc : IsStrictPrefix b c) : IsStrictPrefix a c := by
  rcases hab with ⟨t₁, ht₁, rfl⟩
  rcases hbc with ⟨t₂, ht₂, rfl⟩
  refine ⟨t₁ ++ t₂, ?_, by simp [List.append_assoc]⟩
  intro h
  exact ht₁ (List.append_eq_nil_iff.mp h).1

/-- Locate a point `x` in the population of a node of `Q`, returning `some (addr, p_u, q_u)`
where `addr : List Bool` is the node address and `(p_u, q_u)` is the root edge of that node
(`main.tex:488-490`, `main.tex:521-522`). -/
noncomputable def quadLocate : QuadTree → Point2D → Option (List Bool × Point2D × Point2D)
  | .leaf _, _ => none
  | .node p q r s L R, x => by
    classical
    exact if 0 < orient p q x then
      if r ≠ p ∧ 0 < orient p r x then
        (quadLocate L x).map fun ⟨a, e⟩ ↦ (false :: a, e)
      else if s ≠ q ∧ 0 < orient s q x then
        (quadLocate R x).map fun ⟨a, e⟩ ↦ (true :: a, e)
      else
        some ([], p, q)
    else
      none

/-- Leaf nodes locate no point. -/
theorem quadLocate_leaf (p x : Point2D) : quadLocate (.leaf p) x = none := by
  rfl

/-- Points on or below the root edge `(p, q)` are not located in `.node p q r s L R`. -/
theorem quadLocate_node_of_nonpos {p q r s : Point2D} {L R : QuadTree} {x : Point2D}
    (h : orient p q x ≤ 0) : quadLocate (.node p q r s L R) x = none := by
  classical
  unfold quadLocate
  simp only [not_lt.mpr h, ↓reduceIte]

/-- A point strictly above `(p, q)` entering neither child is located at the root `([], p, q)`. -/
theorem quadLocate_node_here {p q r s : Point2D} {L R : QuadTree} {x : Point2D}
    (hpos : 0 < orient p q x) (hL : ¬ (r ≠ p ∧ 0 < orient p r x))
    (hR : ¬ (s ≠ q ∧ 0 < orient s q x)) :
    quadLocate (.node p q r s L R) x = some ([], p, q) := by
  classical
  conv_lhs => unfold quadLocate
  simp only [hpos, hL, hR, ↓reduceIte]

/-- A point strictly above `(p, q)` and strictly above `(p, r)` (with `r ≠ p`) recurses left. -/
theorem quadLocate_node_left {p q r s : Point2D} {L R : QuadTree} {x : Point2D}
    (hpos : 0 < orient p q x) (hrp : r ≠ p) (hL : 0 < orient p r x) :
    quadLocate (.node p q r s L R) x = (quadLocate L x).map fun ⟨a, e⟩ ↦ (false :: a, e) := by
  classical
  conv_lhs => unfold quadLocate
  simp only [hpos, hrp, hL, and_self, ↓reduceIte, ne_eq, not_false_eq_true]

/-- A point strictly above `(p, q)` not entering the left child and strictly above `(s, q)`
(with `s ≠ q`) recurses right. -/
theorem quadLocate_node_right {p q r s : Point2D} {L R : QuadTree} {x : Point2D}
    (hpos : 0 < orient p q x) (hnotL : ¬ (r ≠ p ∧ 0 < orient p r x))
    (hsq : s ≠ q) (hR : 0 < orient s q x) :
    quadLocate (.node p q r s L R) x = (quadLocate R x).map fun ⟨a, e⟩ ↦ (true :: a, e) := by
  classical
  conv_lhs => unfold quadLocate
  simp only [hpos, hnotL, hsq, hR, and_self, ↓reduceIte, ne_eq, not_false_eq_true]

/-- Two points located at the same address in `Q` receive the same node root edge. -/
theorem quadLocate_edge_unique {Q : QuadTree} {x y : Point2D} {a : List Bool}
    {p₁ q₁ p₂ q₂ : Point2D}
    (hx : quadLocate Q x = some (a, p₁, q₁)) (hy : quadLocate Q y = some (a, p₂, q₂)) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  induction Q generalizing a with
  | leaf p => simp [quadLocate] at hx
  | node p q r s L R ihL ihR =>
    classical
    unfold quadLocate at hx hy
    split_ifs at hx with h1 h2 h3
    · cases hLx : quadLocate L x with
      | none => simp [hLx] at hx
      | some v =>
        rcases v with ⟨ax, e⟩
        simp only [hLx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
        rcases hx with ⟨rfl, rfl, rfl⟩
        split_ifs at hy with h1' h2' h3'
        · cases hLy : quadLocate L y with
          | none => simp [hLy] at hy
          | some v' =>
            rcases v' with ⟨ay, e'⟩
            simp only [hLy, Option.map_some, Option.some.injEq, Prod.mk.injEq,
              List.cons.injEq, true_and] at hy
            rcases hy with ⟨rfl, rfl, rfl⟩
            exact ihL hLx hLy
        · cases hRy : quadLocate R y with
          | none => simp [hRy] at hy
          | some v' =>
            rcases v' with ⟨ay, e'⟩
            simp [hRy] at hy
        · simp at hy
    · cases hRx : quadLocate R x with
      | none => simp [hRx] at hx
      | some v =>
        rcases v with ⟨ax, e⟩
        simp only [hRx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
        rcases hx with ⟨rfl, rfl, rfl⟩
        split_ifs at hy with h1' h2' h3'
        · cases hLy : quadLocate L y with
          | none => simp [hLy] at hy
          | some v' =>
            rcases v' with ⟨ay, e'⟩
            simp [hLy] at hy
        · cases hRy : quadLocate R y with
          | none => simp [hRy] at hy
          | some v' =>
            rcases v' with ⟨ay, e'⟩
            simp only [hRy, Option.map_some, Option.some.injEq, Prod.mk.injEq,
              List.cons.injEq, true_and] at hy
            rcases hy with ⟨rfl, rfl, rfl⟩
            exact ihR hRx hRy
        · simp at hy
    · simp only [Option.some.injEq, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl, rfl⟩
      split_ifs at hy with h1' h2' h3'
      · cases hLy : quadLocate L y with
        | none => simp [hLy] at hy
        | some v' => rcases v' with ⟨ay, e'⟩; simp [hLy] at hy
      · cases hRy : quadLocate R y with
        | none => simp [hRy] at hy
        | some v' => rcases v' with ⟨ay, e'⟩; simp [hRy] at hy
      · simp only [Option.some.injEq, Prod.mk.injEq] at hy
        exact ⟨hy.2.1, hy.2.2⟩

/-- The quadrangle-tree partial order $\prec_{\mathcal{Q}}$ (`main.tex:519-529`): `x ≺_Q y` iff
`r(x)` is a strict ancestor of `r(y)`, or `r(x) = r(y)` and `y` lies strictly deeper inside the
halfplane of `r(x)` than `x` (`orient px qx x < orient px qx y`). -/
def quadLt (Q : QuadTree) (x y : Point2D) : Prop :=
  ∃ ax px qx ay py qy,
    quadLocate Q x = some (ax, px, qx) ∧
    quadLocate Q y = some (ay, py, qy) ∧
    (IsStrictPrefix ax ay ∨ (ax = ay ∧ orient px qx x < orient px qx y))

/-- Unfolding characterization of `quadLt`. -/
theorem quadLt_iff {Q : QuadTree} {x y : Point2D} :
    quadLt Q x y ↔ ∃ ax px qx ay py qy,
      quadLocate Q x = some (ax, px, qx) ∧
      quadLocate Q y = some (ay, py, qy) ∧
      (IsStrictPrefix ax ay ∨ (ax = ay ∧ orient px qx x < orient px qx y)) := Iff.rfl

theorem quadLt_irrefl (Q : QuadTree) (x : Point2D) : ¬ quadLt Q x x := by
  rintro ⟨ax, px, qx, ay, py, qy, hx, hy, h | ⟨_, hlt⟩⟩
  · rw [hx, Option.some.injEq, Prod.mk.injEq] at hy
    exact isStrictPrefix_irrefl ax (hy.1 ▸ h)
  · exact lt_irrefl _ hlt

theorem quadLt_trans (Q : QuadTree) {x y z : Point2D}
    (hxy : quadLt Q x y) (hyz : quadLt Q y z) : quadLt Q x z := by
  rcases hxy with ⟨ax, px, qx, ay, py, qy, hx, hy, h1⟩
  rcases hyz with ⟨ay', py', qy', az, pz, qz, hy', hz, h2⟩
  rw [hy, Option.some.injEq, Prod.mk.injEq] at hy'
  rcases hy' with ⟨rfl, rfl, rfl⟩
  refine ⟨ax, px, qx, az, pz, qz, hx, hz, ?_⟩
  rcases h1 with hp1 | ⟨rfl, hlt1⟩ <;> rcases h2 with hp2 | ⟨rfl, hlt2⟩
  · exact Or.inl (isStrictPrefix_trans hp1 hp2)
  · exact Or.inl hp1
  · exact Or.inl hp2
  · rcases quadLocate_edge_unique hx hy with ⟨rfl, rfl⟩
    exact Or.inr ⟨rfl, hlt1.trans hlt2⟩

/-- Any point with `(quadLocate Q y).isSome` in a valid quadrangle tree on `(S, p, q)` lies
strictly above `(p, q)`. -/
theorem quadLocate_isSome_implies_pos {S : Finset Point2D} {p q : Point2D} {Q : QuadTree}
    (hQ : IsValidQuadTree S p q Q) {y : Point2D} (hy : (quadLocate Q y).isSome) :
    0 < orient p q y := by
  cases hQ with
  | leaf => simp [quadLocate] at hy
  | node =>
    classical
    unfold quadLocate at hy
    by_contra hle
    simp only [hle, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hy

/-- If a point `y ∈ S` has address starting with `false` in `.node p q r s L R`, then `y` lies in
`upperLeftSub S p r` with `0 < orient p r y` and is located in `L` at the tail address. -/
theorem quadLocate_node_false_imp {S : Finset Point2D} {p q r s : Point2D} {L R : QuadTree}
    {y py qy : Point2D} {a : List Bool} (hyS : y ∈ S)
    (hloc : quadLocate (.node p q r s L R) y = some (false :: a, py, qy)) :
    y ∈ upperLeftSub S p r ∧ 0 < orient p r y ∧ quadLocate L y = some (a, py, qy) := by
  classical
  unfold quadLocate at hloc
  split_ifs at hloc with h1 h2 h3
  · cases hLy : quadLocate L y with
    | none => simp [hLy] at hloc
    | some v =>
      rcases v with ⟨ay, e⟩
      simp only [hLy, Option.map_some, Option.some.injEq, Prod.mk.injEq,
        List.cons.injEq, true_and] at hloc
      rcases hloc with ⟨rfl, rfl, rfl⟩
      exact ⟨mem_upperLeftSub_iff.mpr (Or.inr ⟨h2.1, hyS, h2.2.le⟩), h2.2, rfl⟩
  · cases hRy : quadLocate R y with
    | none => simp [hRy] at hloc
    | some v => rcases v with ⟨ay, e⟩; simp [hRy] at hloc
  · simp at hloc

/-- Symmetric characterization for right-subtree addresses starting with `true`. -/
theorem quadLocate_node_true_imp {S : Finset Point2D} {p q r s : Point2D} {L R : QuadTree}
    {y py qy : Point2D} {a : List Bool} (hyS : y ∈ S)
    (hloc : quadLocate (.node p q r s L R) y = some (true :: a, py, qy)) :
    y ∈ upperRightSub S s q ∧ 0 < orient s q y ∧ quadLocate R y = some (a, py, qy) := by
  classical
  unfold quadLocate at hloc
  split_ifs at hloc with h1 h2 h3
  · cases hLy : quadLocate L y with
    | none => simp [hLy] at hloc
    | some v => rcases v with ⟨ay, e⟩; simp [hLy] at hloc
  · cases hRy : quadLocate R y with
    | none => simp [hRy] at hloc
    | some v =>
      rcases v with ⟨ay, e⟩
      simp only [hRy, Option.map_some, Option.some.injEq, Prod.mk.injEq,
        List.cons.injEq, true_and] at hloc
      rcases hloc with ⟨rfl, rfl, rfl⟩
      exact ⟨mem_upperRightSub_iff.mpr (Or.inr ⟨h3.1, hyS, h3.2.le⟩), h3.2, rfl⟩
  · simp at hloc

/-- Every point `x ∈ S \ {p, q}` of a valid quadrangle tree `(S, p, q, Q)` is located in a unique
node of `Q`, and `quadLocate Q x = none` for `x ∈ {p, q}`. -/
theorem quadLocate_isSome_of_mem {S : Finset Point2D} {p q : Point2D} {Q : QuadTree}
    (hQ : IsValidQuadTree S p q Q) {x : Point2D} (hx : x ∈ S) :
    (0 < orient p q x → (quadLocate Q x).isSome) ∧
    (orient p q x ≤ 0 → quadLocate Q x = none) := by
  induction hQ with
  | leaf p₀ =>
    have hx' : x = p₀ := Finset.mem_singleton.mp hx
    subst hx'
    simp [quadLocate]
  | @node S p q r s L R hS hpq he hL hR ihL ihR =>
    constructor
    · intro hpos
      classical
      conv_lhs => unfold quadLocate
      simp only [hpos, ↓reduceIte]
      split_ifs with h1 h2
      · have hxL : x ∈ upperLeftSub S p r := mem_upperLeftSub_iff.mpr (Or.inr ⟨h1.1, hx, h1.2.le⟩)
        have hsome := (ihL hxL).1 h1.2
        simp [hsome]
      · have hxR : x ∈ upperRightSub S s q := mem_upperRightSub_iff.mpr (Or.inr ⟨h2.1, hx, h2.2.le⟩)
        have hsome := (ihR hxR).1 h2.2
        simp [hsome]
      · rfl
    · intro hle
      classical
      conv_lhs => unfold quadLocate
      simp only [not_lt.mpr hle, ↓reduceIte]

/-- For a valid quadrangle tree `Q` on `(S, p, q)`, every point `x` in the strict left subproblem
`S₁ \ {p, r}` is located in the left subtree `L`, and every point in `S₂ \ {s, q}` is located in
the right subtree `R`. -/
theorem quadLocate_left_child {S : Finset Point2D} {p q r s : Point2D} {L R : QuadTree}
    (hS : IsRootedUpperSet S p q) (he : IsUpperHullEdge S r s)
    {x : Point2D} (hx : x ∈ upperLeftSub S p r) (hpos : 0 < orient p r x) :
    quadLocate (.node p q r s L R) x =
      (quadLocate L x).map fun ⟨a, e⟩ ↦ (false :: a, e) := by
  classical
  have hrp : r ≠ p := by rintro rfl; simp at hpos
  have hxS : x ∈ S := upperLeftSub_subset hS.left_mem hx
  have hx_ne_p : x ≠ p := by rintro rfl; simp at hpos
  have hx_ne_q : x ≠ q := by
    rintro rfl
    have hle := upperLeftSub_le hS he hx
    have hsr : lexLe s x := hS.mem_le s he.right_mem
    exact lexLe_iff_not_lexLt.mp (lexLe_trans hsr hle) he.lex_lt
  have hpq_pos : 0 < orient p q x :=
    lt_of_le_of_ne (hS.above_base x hxS)
      (Ne.symm (hS.generalPos.orient_ne_zero hS.left_mem hS.right_mem hxS
        (fun heq ↦ by
          have := hS.eq_singleton_of_eq heq
          rw [this, Finset.mem_singleton] at hxS
          exact hx_ne_p hxS)
        hx_ne_p.symm hx_ne_q.symm))
  conv_lhs => unfold quadLocate
  split_ifs with h1
  · rfl
  · exact absurd (And.intro hrp hpos) h1
  · exact absurd (And.intro hrp hpos) h1

theorem quadLocate_right_child {S : Finset Point2D} {p q r s : Point2D} {L R : QuadTree}
    (hS : IsRootedUpperSet S p q) (he : IsUpperHullEdge S r s)
    {x : Point2D} (hx : x ∈ upperRightSub S s q) (hpos : 0 < orient s q x) :
    quadLocate (.node p q r s L R) x =
      (quadLocate R x).map fun ⟨a, e⟩ ↦ (true :: a, e) := by
  classical
  have hsq : s ≠ q := by rintro rfl; simp at hpos
  have hxS : x ∈ S := upperRightSub_subset hS.right_mem hx
  have hx_ne_q : x ≠ q := by rintro rfl; simp at hpos
  have hx_ne_p : x ≠ p := by
    rintro rfl
    have hge := upperRightSub_ge hS he hx
    exact lexLe_iff_not_lexLt.mp (lexLe_trans hge (hS.le_mem r he.left_mem)) he.lex_lt
  have hpq_pos : 0 < orient p q x :=
    lt_of_le_of_ne (hS.above_base x hxS)
      (Ne.symm (hS.generalPos.orient_ne_zero hS.left_mem hS.right_mem hxS
        (fun heq ↦ by
          have := hS.eq_singleton_of_eq heq
          rw [this, Finset.mem_singleton] at hxS
          exact hx_ne_p hxS)
        hx_ne_p.symm hx_ne_q.symm))
  have hnotL : ¬ (r ≠ p ∧ 0 < orient p r x) := by
    rintro ⟨hrp, hposL⟩
    have hxL : x ∈ upperLeftSub S p r := mem_upperLeftSub_iff.mpr (Or.inr ⟨hrp, hxS, hposL.le⟩)
    exact Finset.disjoint_left.mp (upperLeftSub_disjoint_upperRightSub hS he) hxL hx
  conv_lhs => unfold quadLocate
  split_ifs with h1
  · rfl
  · exact absurd (And.intro hsq hpos) h1


/-! ### Global Upper-Hull Invariant and Witness Ascension (`main.tex:689-691`) -/

/-- A rooted upper subset `S ⊆ P` satisfies `IsGlobalCut P S p q` if `S` is cut out of `P` by the
halfplane `0 ≤ orient p q ·` (when `p ≠ q`), and its endpoints `(p, q)` are bounded by global
upper-hull edges of `P` (or equal to `leftmost P` / `rightmost P`). -/
structure IsGlobalCut (P S : Finset Point2D) (hP : P.Nonempty) (p q : Point2D) : Prop where
  subset : S ⊆ P
  rooted : IsRootedUpperSet S p q
  cut_eq : p ≠ q → ∀ z ∈ P, z ∈ S ↔ 0 ≤ orient p q z
  left_bound : p = leftmost P hP ∨ ∃ a ∈ P, IsUpperHullEdge P a p
  right_bound : q = rightmost P hP ∨ ∃ b ∈ P, IsUpperHullEdge P q b

/-- Key algebraic slope-comparison lemma: if `IsUpperHullEdge P a p` and `IsUpperHullEdge S u v`
with `p ≤_lex u <_lex v`, then any `z ∈ P` with `z <_lex p` satisfies `orient u v z ≤ 0`. -/
private lemma orient_le_zero_of_lt_left_bound {P S : Finset Point2D} (hgen : InGeneralPosition P)
    (hSP : S ⊆ P) {a p u v z : Point2D}
    (hap : IsUpperHullEdge P a p) (huv : IsUpperHullEdge S u v)
    (hpS : p ∈ S) (hpu : lexLe p u) (hzP : z ∈ P) (hzp : lexLt z p) :
    orient u v z ≤ 0 := by
  have haP := hap.left_mem
  have hpP := hap.right_mem
  have huP := hSP huv.left_mem
  have hvP := hSP huv.right_mem
  have hpv : lexLt p v := lexLt_iff_lexLe_and_ne.mpr
    ⟨lexLe_trans hpu (lexLt_iff_lexLe_and_ne.mp huv.lex_lt).1, fun h ↦
      lexLe_iff_not_lexLt.mp (h ▸ hpu) huv.lex_lt⟩
  have h1 : orient a p z ≤ 0 := hap.orient_le hzP
  have h2 : orient a p v ≤ 0 := hap.orient_le hvP
  have h3 : orient u v p ≤ 0 := huv.orient_le hpS
  have hx_ap : a 0 ≤ p 0 := by rcases hap.lex_lt with h | ⟨h, _⟩ <;> linarith
  have hx_uv : u 0 ≤ v 0 := by rcases huv.lex_lt with h | ⟨h, _⟩ <;> linarith
  have hx_pv : p 0 ≤ v 0 := by rcases hpv with h | ⟨h, _⟩ <;> linarith
  have hx_zp : z 0 ≤ p 0 := by rcases hzp with h | ⟨h, _⟩ <;> linarith
  -- Rule out vertical cases cleanly:
  rcases eq_or_lt_of_le hx_ap with hx_ap0 | hx_ap_lt
  · -- a 0 = p 0 and a 1 < p 1, so orient a p w = -(p 1 - a 1) * (w 0 - p 0) ≤ 0 → p 0 ≤ w 0.
    have hy_ap : a 1 < p 1 := by
      rcases hap.lex_lt with h | ⟨_, h⟩
      · linarith
      · exact h
    have hz_ge : p 0 ≤ z 0 := by
      simp only [orient_eq_det, hx_ap0, sub_self, zero_mul, zero_sub] at h1
      nlinarith
    have hz0 : z 0 = p 0 := le_antisymm hx_zp hz_ge
    have hor0 : orient a p z = 0 := by simp [orient_eq_det, hx_ap0, hz0]
    by_cases hza : z = a
    · subst hza
      have hrel : orient u v z = orient u v p - (v 0 - u 0) * (p 1 - z 1) := by
        simp only [orient_eq_det, hx_ap0]; ring
      nlinarith
    · exact absurd hor0 (hgen.orient_ne_zero haP hpP hzP (lexLt_iff_lexLe_and_ne.mp hap.lex_lt).2
        (Ne.symm hza) (lexLt_iff_lexLe_and_ne.mp hzp).2.symm)
  · -- a 0 < p 0!
    rcases eq_or_lt_of_le hx_pv with hx_pv0 | hx_pv_lt
    · -- p 0 = v 0 and p 1 < v 1, so orient a p v = (p 0 - a 0) * (v 1 - p 1) > 0, contradicts h2!
      have hy_pv : p 1 < v 1 := by
        rcases hpv with h | ⟨_, h⟩
        · linarith
        · exact h
      have hpos : 0 < orient a p v := by
        have : orient a p v = (p 0 - a 0) * (v 1 - p 1) := by
          simp only [orient_eq_det, ← hx_pv0]; ring
        rw [this]; exact mul_pos (sub_pos.mpr hx_ap_lt) (sub_pos.mpr hy_pv)
      linarith
    · -- a 0 < p 0 < v 0! Check u 0 vs v 0:
      rcases eq_or_lt_of_le hx_uv with hx_uv0 | hx_uv_lt
      · -- u 0 = v 0, u 1 < v 1. Since p 0 < v 0 = u 0, orient u v p = (v 1 - u 1)*(v 0 - p 0) > 0.
        have hy_uv : u 1 < v 1 := by
          rcases huv.lex_lt with h | ⟨_, h⟩
          · linarith
          · exact h
        have hpos : 0 < orient u v p := by
          have : orient u v p = (v 1 - u 1) * (v 0 - p 0) := by
            simp only [orient_eq_det, hx_uv0]; ring
          rw [this]; exact mul_pos (sub_pos.mpr hy_uv) (sub_pos.mpr hx_pv_lt)
        linarith
      · -- Generic case: a 0 < p 0 < v 0 and u 0 < v 0 and z 0 ≤ p 0!
        -- Exact polynomial identity:
        have hid : (v 0 - p 0) * (p 0 - a 0) * orient u v z =
            (v 0 - p 0) * (v 0 - u 0) * orient a p z +
            (v 0 - z 0) * (p 0 - a 0) * orient u v p +
            (p 0 - z 0) * (v 0 - u 0) * orient a p v := by
          simp only [orient_eq_det]; ring
        have hd1 : 0 < p 0 - a 0 := sub_pos.mpr hx_ap_lt
        have hd2 : 0 < v 0 - u 0 := sub_pos.mpr hx_uv_lt
        have hd3 : 0 < v 0 - p 0 := sub_pos.mpr hx_pv_lt
        have hd4 : 0 ≤ p 0 - z 0 := sub_nonneg.mpr hx_zp
        have hd34 : 0 ≤ v 0 - z 0 := by linarith
        have t1 : (v 0 - p 0) * (v 0 - u 0) * orient a p z ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hd3 hd2).le h1
        have t2 : (v 0 - z 0) * (p 0 - a 0) * orient u v p ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd34 hd1.le) h3
        have t3 : (p 0 - z 0) * (v 0 - u 0) * orient a p v ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd4 hd2.le) h2
        have hlhs : (v 0 - p 0) * (p 0 - a 0) * orient u v z ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right hlhs (mul_pos hd3 hd1)

/-- Mirror-image algebraic slope-comparison lemma for `q <_lex z` using `IsUpperHullEdge P q b`. -/
private lemma orient_le_zero_of_gt_right_bound {P S : Finset Point2D} (hgen : InGeneralPosition P)
    (hSP : S ⊆ P) {q b u v z : Point2D}
    (hqb : IsUpperHullEdge P q b) (huv : IsUpperHullEdge S u v)
    (hqS : q ∈ S) (hvq : lexLe v q) (hzP : z ∈ P) (hqz : lexLt q z) :
    orient u v z ≤ 0 := by
  have hqP := hqb.left_mem
  have hbP := hqb.right_mem
  have huP := hSP huv.left_mem
  have hvP := hSP huv.right_mem
  have huq : lexLt u q := lexLt_iff_lexLe_and_ne.mpr
    ⟨lexLe_trans (lexLt_iff_lexLe_and_ne.mp huv.lex_lt).1 hvq, fun h ↦
      lexLe_iff_not_lexLt.mp (h ▸ hvq) huv.lex_lt⟩
  have h1 : orient q b z ≤ 0 := hqb.orient_le hzP
  have h2 : orient q b u ≤ 0 := hqb.orient_le huP
  have h3 : orient u v q ≤ 0 := huv.orient_le hqS
  have hx_qb : q 0 ≤ b 0 := by rcases hqb.lex_lt with h | ⟨h, _⟩ <;> linarith
  have hx_uv : u 0 ≤ v 0 := by rcases huv.lex_lt with h | ⟨h, _⟩ <;> linarith
  have hx_uq : u 0 ≤ q 0 := by rcases huq with h | ⟨h, _⟩ <;> linarith
  have hx_qz : q 0 ≤ z 0 := by rcases hqz with h | ⟨h, _⟩ <;> linarith
  rcases eq_or_lt_of_le hx_qb with hx_qb0 | hx_qb_lt
  · -- q 0 = b 0, q 1 < b 1: orient q b w = -(b 1 - q 1) * (w 0 - q 0) ≤ 0 → q 0 ≤ w 0.
    have hy_qb : q 1 < b 1 := by
      rcases hqb.lex_lt with h | ⟨_, h⟩
      · linarith
      · exact h
    have hu_ge : q 0 ≤ u 0 := by
      simp only [orient_eq_det, hx_qb0, sub_self, zero_mul, zero_sub] at h2
      nlinarith
    have hu0 : u 0 = q 0 := le_antisymm hx_uq hu_ge
    have hor0 : orient q b u = 0 := by simp [orient_eq_det, hx_qb0, hu0]
    exact absurd hor0 (hgen.orient_ne_zero hqP hbP huP (lexLt_iff_lexLe_and_ne.mp hqb.lex_lt).2
      (lexLt_iff_lexLe_and_ne.mp huq).2.symm
      (lexLt_iff_lexLe_and_ne.mp (lexLt_trans huq hqb.lex_lt)).2.symm)
  · rcases eq_or_lt_of_le hx_uq with hx_uq0 | hx_uq_lt
    · -- u 0 = q 0, u 1 < q 1: since u <_lex v ≤_lex q, v 0 = u 0 = q 0 → 3 collinear!
      have hv0 : v 0 = q 0 := by
        have hvq_x : v 0 ≤ q 0 := by rcases hvq with h | ⟨h, _⟩ <;> linarith
        linarith
      by_cases hvq_eq : v = q
      · -- u = (q 0, u 1), v = q = (q 0, q 1), orient u v z = -(q 1 - u 1) * (z 0 - q 0) ≤ 0!
        subst hvq_eq
        have hy_uq : u 1 < v 1 := by
          rcases huq with h | ⟨_, h⟩
          · linarith
          · exact h
        have : orient u v z = -((v 1 - u 1) * (z 0 - v 0)) := by
          simp only [orient_eq_det, hx_uq0]; ring
        rw [this]
        exact neg_nonpos.mpr (mul_nonneg (sub_pos.mpr hy_uq).le (sub_nonneg.mpr hx_qz))
      · have hor0 : orient u v q = 0 := by simp [orient_eq_det, hx_uq0, hv0]
        exact absurd hor0 (hgen.orient_ne_zero huP hvP hqP
          (lexLt_iff_lexLe_and_ne.mp huv.lex_lt).2 (lexLt_iff_lexLe_and_ne.mp huq).2 hvq_eq)
    · rcases eq_or_lt_of_le hx_uv with hx_uv0 | hx_uv_lt
      · -- u 0 = v 0, u 1 < v 1, and u 0 < q 0 ≤ z 0: orient u v z = -(v 1 - u 1)*(z 0 - u 0) ≤ 0.
        have hy_uv : u 1 < v 1 := by
          rcases huv.lex_lt with h | ⟨_, h⟩
          · linarith
          · exact h
        have : orient u v z = -((v 1 - u 1) * (z 0 - u 0)) := by
          simp only [orient_eq_det, hx_uv0]; ring
        rw [this]
        exact neg_nonpos.mpr (mul_nonneg (sub_pos.mpr hy_uv).le (by linarith))
      · have hid : (q 0 - u 0) * (b 0 - q 0) * orient u v z =
            (q 0 - u 0) * (v 0 - u 0) * orient q b z +
            (z 0 - u 0) * (b 0 - q 0) * orient u v q +
            (z 0 - q 0) * (v 0 - u 0) * orient q b u := by
          simp only [orient_eq_det]; ring
        have hd1 : 0 < b 0 - q 0 := sub_pos.mpr hx_qb_lt
        have hd2 : 0 < v 0 - u 0 := sub_pos.mpr hx_uv_lt
        have hd3 : 0 < q 0 - u 0 := sub_pos.mpr hx_uq_lt
        have hd4 : 0 ≤ z 0 - q 0 := sub_nonneg.mpr hx_qz
        have hd34 : 0 ≤ z 0 - u 0 := by linarith
        have t1 : (q 0 - u 0) * (v 0 - u 0) * orient q b z ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hd3 hd2).le h1
        have t2 : (z 0 - u 0) * (b 0 - q 0) * orient u v q ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd34 hd1.le) h3
        have t3 : (z 0 - q 0) * (v 0 - u 0) * orient q b u ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd4 hd2.le) h2
        have hlhs : (q 0 - u 0) * (b 0 - q 0) * orient u v z ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_right hlhs (mul_pos hd3 hd1)

/-- Any upper-hull edge `(u, v)` of a global cut `(S, p, q)` of `P` is a global upper-hull edge
of `P`! -/
theorem IsGlobalCut.upperHullEdge_global {P S : Finset Point2D} {hP : P.Nonempty}
    (hgen : InGeneralPosition P) {p q u v : Point2D}
    (hcut : IsGlobalCut P S hP p q) (huv : IsUpperHullEdge S u v) :
    IsUpperHullEdge P u v := by
  refine isUpperHullEdge_iff.mpr ⟨hcut.subset huv.left_mem, hcut.subset huv.right_mem,
    huv.lex_lt, fun z hzP ↦ ?_⟩
  by_cases hzS : z ∈ S
  · exact huv.orient_le hzS
  · rcases lexLt_or_eq_or_gt z p with hzp | rfl | hpz
    · rcases hcut.left_bound with rfl | ⟨a, _, hap⟩
      · exact absurd hzp (lexLe_iff_not_lexLt.mp (leftmost_le hP hzP))
      · exact orient_le_zero_of_lt_left_bound hgen hcut.subset hap huv hcut.rooted.left_mem
          (hcut.rooted.le_mem u huv.left_mem) hzP hzp
    · exact absurd hcut.rooted.left_mem hzS
    · rcases lexLt_or_eq_or_gt q z with hqz | rfl | hzq
      · rcases hcut.right_bound with rfl | ⟨b, _, hqb⟩
        · exact absurd hqz (lexLe_iff_not_lexLt.mp (le_rightmost hP hzP))
        · exact orient_le_zero_of_gt_right_bound hgen hcut.subset hqb huv hcut.rooted.right_mem
            (hcut.rooted.mem_le v huv.right_mem) hzP hqz
      · exact absurd hcut.rooted.right_mem hzS
      · -- p <_lex z <_lex q and z ∉ S!
        have hpq_ne : p ≠ q := (lexLt_iff_lexLe_and_ne.mp (lexLt_trans hpz hzq)).2
        have hneg : orient p q z < 0 :=
          lt_of_not_ge (fun hge ↦ hzS ((hcut.cut_eq hpq_ne z hzP).mpr hge))
        have hx_pz : p 0 ≤ z 0 := by rcases hpz with h | ⟨h, _⟩ <;> linarith
        have hx_zq : z 0 ≤ q 0 := by rcases hzq with h | ⟨h, _⟩ <;> linarith
        have hx_pq : p 0 < q 0 := by
          rcases eq_or_lt_of_le (hx_pz.trans hx_zq) with heq | hlt
          · have hz0 : z 0 = p 0 := by linarith
            simp [orient_eq_det, ← heq, hz0] at hneg
          · exact hlt
        have hx_uv : u 0 ≤ v 0 := by rcases huv.lex_lt with h | ⟨h, _⟩ <;> linarith
        rcases eq_or_lt_of_le hx_uv with hx_uv0 | hx_uv_lt
        · have hy_uv : u 1 < v 1 := by
            rcases huv.lex_lt with h | ⟨_, h⟩
            · linarith
            · exact h
          have hu_eq_p : u 0 = p 0 := by
            -- Since u 0 = v 0, orient u v p ≤ 0 means p 0 ≥ u 0; and p ≤_lex u means p 0 ≤ u 0.
            have hle_p := huv.orient_le hcut.rooted.left_mem
            simp only [orient_eq_det, hx_uv0, sub_self, zero_mul, zero_sub] at hle_p
            have hpu_x : p 0 ≤ u 0 := by
              rcases hcut.rooted.le_mem u huv.left_mem with h | ⟨h, _⟩ <;> linarith
            nlinarith
          have hv_eq_p : v 0 = p 0 := hx_uv0.symm.trans hu_eq_p
          have : orient u v z = -((v 1 - u 1) * (z 0 - p 0)) := by
            simp only [orient_eq_det, hu_eq_p, hv_eq_p]; ring
          rw [this]
          exact neg_nonpos.mpr (mul_nonneg (sub_pos.mpr hy_uv).le (sub_nonneg.mpr hx_pz))
        · -- Generic strip identity: z lies vertically below segment [p, q].
          have hid : (q 0 - p 0) * orient u v z =
              (q 0 - z 0) * orient u v p + (z 0 - p 0) * orient u v q +
              (v 0 - u 0) * orient p q z := by
            simp only [orient_eq_det]; ring
          have t1 : (q 0 - z 0) * orient u v p ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx_zq)
              (huv.orient_le hcut.rooted.left_mem)
          have t2 : (z 0 - p 0) * orient u v q ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx_pz)
              (huv.orient_le hcut.rooted.right_mem)
          have t3 : (v 0 - u 0) * orient p q z ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hx_uv_lt).le hneg.le
          have hlhs : (q 0 - p 0) * orient u v z ≤ 0 := by linarith
          exact nonpos_of_mul_nonpos_right hlhs (sub_pos.mpr hx_pq)

/-- Global cut property propagates to the left subproblem `(S₁, p, r)`. -/
theorem IsGlobalCut.leftChild {P S : Finset Point2D} {hP : P.Nonempty}
    (hgen : InGeneralPosition P) {p q r s : Point2D}
    (hcut : IsGlobalCut P S hP p q) (he : IsUpperHullEdge S r s) :
    IsGlobalCut P (upperLeftSub S p r) hP p r where
  subset := (upperLeftSub_subset hcut.rooted.left_mem).trans hcut.subset
  rooted := isRootedUpperSet_upperLeftSub hcut.rooted he
  cut_eq := by
    intro hpr z hzP
    rw [mem_upperLeftSub_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, hge⟩)
      · exact absurd h.symm hpr
      · exact hge
    · intro hge
      refine Or.inr ⟨Ne.symm hpr, ?_, hge⟩
      have hpq_ne : p ≠ q := by
        intro heq
        have := hcut.rooted.eq_singleton_of_eq heq
        have hr := this ▸ he.left_mem
        exact hpr (Finset.mem_singleton.mp hr).symm
      rw [hcut.cut_eq hpq_ne z hzP]
      by_contra hneg
      have hlt : orient p q z < 0 := lt_of_not_ge hneg
      have hrq_ne : r ≠ q := fun h ↦
        lexLe_iff_not_lexLt.mp (h ▸ hcut.rooted.mem_le s he.right_mem) he.lex_lt
      have hor_r : 0 < orient p q r :=
        lt_of_le_of_ne (hcut.rooted.above_base r he.left_mem)
          (Ne.symm (hcut.rooted.generalPos.orient_ne_zero hcut.rooted.left_mem
            hcut.rooted.right_mem he.left_mem hpq_ne hpr hrq_ne.symm))
      have hx_id : orient p q r * (p 0 - z 0) =
          (-orient p q z) * (r 0 - p 0) + orient p r z * (q 0 - p 0) := by
        simp only [orient_eq_det]; ring
      have hy_id : orient p q r * (p 1 - z 1) =
          (-orient p q z) * (r 1 - p 1) + orient p r z * (q 1 - p 1) := by
        simp only [orient_eq_det]; ring
      have hpr_lt : lexLt p r := lexLt_iff_lexLe_and_ne.mpr ⟨hcut.rooted.le_mem r he.left_mem, hpr⟩
      have hpq_lt : lexLt p q := lexLt_iff_lexLe_and_ne.mpr ⟨hcut.rooted.left_le_right, hpq_ne⟩
      have hzp : lexLt z p := by
        have hx1 : 0 ≤ r 0 - p 0 := by rcases hpr_lt with h | ⟨h, _⟩ <;> linarith
        have hx2 : 0 ≤ q 0 - p 0 := by rcases hpq_lt with h | ⟨h, _⟩ <;> linarith
        have hpx : z 0 ≤ p 0 := by nlinarith
        rcases lt_or_eq_of_le hpx with hlt_x | heq_x
        · exact Or.inl hlt_x
        · refine Or.inr ⟨heq_x, ?_⟩
          have ht1 : (-orient p q z) * (r 0 - p 0) = 0 := by nlinarith
          have hr0 : r 0 - p 0 = 0 := (mul_eq_zero.mp ht1).resolve_left (by linarith)
          have hy1 : p 1 < r 1 := by
            rcases hpr_lt with h | ⟨_, h⟩
            · linarith
            · exact h
          have ht2 : orient p r z * (q 0 - p 0) = 0 := by nlinarith
          have hy2 : 0 ≤ orient p r z * (q 1 - p 1) := by
            rcases mul_eq_zero.mp ht2 with h0 | hq0
            · rw [h0, zero_mul]
            · have hyq : p 1 < q 1 := by
                rcases hpq_lt with h | ⟨_, h⟩
                · linarith
                · exact h
              exact mul_nonneg hge (sub_pos.mpr hyq).le
          have hpos1 : 0 < (-orient p q z) * (r 1 - p 1) := mul_pos (by linarith) (sub_pos.mpr hy1)
          nlinarith
      rcases hcut.left_bound with rfl | ⟨a, haP, hap⟩
      · exact absurd hzp (lexLe_iff_not_lexLt.mp (leftmost_le hP hzP))
      · have hid : orient p q r * orient a p z =
            (-orient p q z) * (-orient a p r) + orient p r z * (-orient a p q) := by
          simp only [orient_eq_det]; ring
        have hor_ar : orient a p r < 0 :=
          lt_of_le_of_ne (hap.orient_le (hcut.subset he.left_mem))
            (hgen.orient_ne_zero hap.left_mem hap.right_mem (hcut.subset he.left_mem)
              (lexLt_iff_lexLe_and_ne.mp hap.lex_lt).2
              (lexLt_iff_lexLe_and_ne.mp (lexLt_trans hap.lex_lt hpr_lt)).2 hpr)
        have hor_aq : orient a p q ≤ 0 := hap.orient_le (hcut.subset hcut.rooted.right_mem)
        have hor_az : orient a p z ≤ 0 := hap.orient_le hzP
        have hpos : 0 < (-orient p q z) * (-orient a p r) := mul_pos (by linarith) (by linarith)
        have hnn : 0 ≤ orient p r z * (-orient a p q) := mul_nonneg hge (by linarith)
        nlinarith
  left_bound := hcut.left_bound
  right_bound := Or.inr ⟨s, hcut.subset he.right_mem, hcut.upperHullEdge_global hgen he⟩

/-- Global cut property propagates to the right subproblem `(S₂, s, q)`. -/
theorem IsGlobalCut.rightChild {P S : Finset Point2D} {hP : P.Nonempty}
    (hgen : InGeneralPosition P) {p q r s : Point2D}
    (hcut : IsGlobalCut P S hP p q) (he : IsUpperHullEdge S r s) :
    IsGlobalCut P (upperRightSub S s q) hP s q where
  subset := (upperRightSub_subset hcut.rooted.right_mem).trans hcut.subset
  rooted := isRootedUpperSet_upperRightSub hcut.rooted he
  cut_eq := by
    intro hsq z hzP
    rw [mem_upperRightSub_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, hge⟩)
      · exact absurd h hsq
      · exact hge
    · intro hge
      refine Or.inr ⟨hsq, ?_, hge⟩
      have hpq_ne : p ≠ q := by
        intro heq
        have := hcut.rooted.eq_singleton_of_eq heq
        have hs := this ▸ he.right_mem
        exact hsq ((Finset.mem_singleton.mp hs).trans heq)
      rw [hcut.cut_eq hpq_ne z hzP]
      by_contra hneg
      have hlt : orient p q z < 0 := lt_of_not_ge hneg
      have hps_ne : p ≠ s := fun h ↦
        lexLe_iff_not_lexLt.mp (h ▸ hcut.rooted.le_mem r he.left_mem) he.lex_lt
      have hor_s : 0 < orient p q s :=
        lt_of_le_of_ne (hcut.rooted.above_base s he.right_mem)
          (Ne.symm (hcut.rooted.generalPos.orient_ne_zero hcut.rooted.left_mem
            hcut.rooted.right_mem he.right_mem hpq_ne hps_ne hsq.symm))
      have hx_id : orient p q s * (z 0 - q 0) =
          (-orient p q z) * (q 0 - s 0) + orient s q z * (q 0 - p 0) := by
        simp only [orient_eq_det]; ring
      have hy_id : orient p q s * (z 1 - q 1) =
          (-orient p q z) * (q 1 - s 1) + orient s q z * (q 1 - p 1) := by
        simp only [orient_eq_det]; ring
      have hsq_lt : lexLt s q := lexLt_iff_lexLe_and_ne.mpr ⟨hcut.rooted.mem_le s he.right_mem, hsq⟩
      have hpq_lt : lexLt p q := lexLt_iff_lexLe_and_ne.mpr ⟨hcut.rooted.left_le_right, hpq_ne⟩
      have hqz : lexLt q z := by
        have hx1 : 0 ≤ q 0 - s 0 := by rcases hsq_lt with h | ⟨h, _⟩ <;> linarith
        have hx2 : 0 ≤ q 0 - p 0 := by rcases hpq_lt with h | ⟨h, _⟩ <;> linarith
        have hqx : q 0 ≤ z 0 := by nlinarith
        rcases lt_or_eq_of_le hqx with hlt_x | heq_x
        · exact Or.inl hlt_x
        · refine Or.inr ⟨heq_x, ?_⟩
          have ht1 : (-orient p q z) * (q 0 - s 0) = 0 := by nlinarith
          have hs0 : q 0 - s 0 = 0 := (mul_eq_zero.mp ht1).resolve_left (by linarith)
          have hy1 : s 1 < q 1 := by
            rcases hsq_lt with h | ⟨_, h⟩
            · linarith
            · exact h
          have ht2 : orient s q z * (q 0 - p 0) = 0 := by nlinarith
          have hy2 : 0 ≤ orient s q z * (q 1 - p 1) := by
            rcases mul_eq_zero.mp ht2 with h0 | hp0
            · rw [h0, zero_mul]
            · have hyp : p 1 < q 1 := by
                rcases hpq_lt with h | ⟨_, h⟩
                · linarith
                · exact h
              exact mul_nonneg hge (sub_pos.mpr hyp).le
          have hpos1 : 0 < (-orient p q z) * (q 1 - s 1) := mul_pos (by linarith) (sub_pos.mpr hy1)
          nlinarith
      rcases hcut.right_bound with rfl | ⟨b, _, hqb⟩
      · exact absurd hqz (lexLe_iff_not_lexLt.mp (le_rightmost hP hzP))
      · have hid : orient p q s * orient q b z =
            (-orient p q z) * (-orient q b s) + orient s q z * (-orient q b p) := by
          simp only [orient_eq_det]; ring
        have hor_bs : orient q b s < 0 :=
          lt_of_le_of_ne (hqb.orient_le (hcut.subset he.right_mem))
            (hgen.orient_ne_zero hqb.left_mem hqb.right_mem (hcut.subset he.right_mem)
              (lexLt_iff_lexLe_and_ne.mp hqb.lex_lt).2 hsq.symm
              (lexLt_iff_lexLe_and_ne.mp (lexLt_trans hsq_lt hqb.lex_lt)).2.symm)
        have hor_bp : orient q b p ≤ 0 := hqb.orient_le (hcut.subset hcut.rooted.left_mem)
        have hor_bz : orient q b z ≤ 0 := hqb.orient_le hzP
        have hpos : 0 < (-orient p q z) * (-orient q b s) := mul_pos (by linarith) (by linarith)
        have hnn : 0 ≤ orient s q z * (-orient q b p) := mul_nonneg hge (by linarith)
        nlinarith
  left_bound := Or.inr ⟨r, hcut.subset he.left_mem, hcut.upperHullEdge_global hgen he⟩
  right_bound := hcut.right_bound

theorem isGlobalCut_upperHalfSet {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) :
    IsGlobalCut P (upperHalfSet P hP) hP (leftmost P hP) (rightmost P hP) where
  subset := upperHalfSet_subset hP
  rooted := isRootedUpperSet_upperHalfSet hP hgen
  cut_eq := fun _ z hzP ↦ by simp [mem_upperHalfSet_iff, hzP]
  left_bound := Or.inl rfl
  right_bound := Or.inl rfl

/-- **Key Geometric Witness-Ascension Lemma (`main.tex:689-691`)**: for any global cut `(S, p, q)`
of `P` with valid quadrangle tree `Q`, if `x ∈ S` has `0 < orient p q x` and `(a, b, c)` is a
witness triangle of `x` in `P`, then at least one corner `y ∈ {a, b,
  c}` satisfies `quadLt Q x y`. -/
theorem exists_witness_corner_quadLt {P S : Finset Point2D} {hP : P.Nonempty}
    (hgen : InGeneralPosition P) {p q : Point2D} {Q : QuadTree}
    (hcut : IsGlobalCut P S hP p q) (hQ : IsValidQuadTree S p q Q)
    {x a b c : Point2D} (hx : x ∈ S) (hx_pos : 0 < orient p q x)
    (hw : IsTriangleWitness P x a b c) :
    quadLt Q x a ∨ quadLt Q x b ∨ quadLt Q x c := by
  induction hQ generalizing P with
  | leaf p₀ =>
    have hx' : x = p₀ := Finset.mem_singleton.mp hx
    subst hx'
    simp at hx_pos
  | @node S p q r s L R hS hpq he hL hR ihL ihR =>
    -- Check whether x falls in left subtree, right subtree, or root population!
    by_cases h1 : r ≠ p ∧ 0 < orient p r x
    · have hxL : x ∈ upperLeftSub S p r := mem_upperLeftSub_iff.mpr (Or.inr ⟨h1.1, hx, h1.2.le⟩)
      have hcutL := hcut.leftChild hgen he
      have hrec := ihL hgen hcutL hxL h1.2 hw
      -- Lift quadLt L x y to quadLt (.node p q r s L R) x y!
      rcases isTriangleWitness_iff.mp hw with ⟨haP, hbP, hcP, _⟩
      have hliftP : ∀ y ∈ P, quadLt L x y → quadLt (.node p q r s L R) x y := by
        intro y hyP ⟨ax, px, qx, ay, py, qy, hLx, hLy, hord⟩
        have hpy : 0 < orient p r y :=
          quadLocate_isSome_implies_pos hL (by simp [hLy])
        have hyL : y ∈ upperLeftSub S p r := (hcutL.cut_eq h1.1.symm y hyP).mpr hpy.le
        refine ⟨false :: ax, px, qx, false :: ay, py, qy, ?_, ?_, ?_⟩
        · rw [quadLocate_left_child hS he hxL h1.2, hLx]; rfl
        · rw [quadLocate_left_child hS he hyL hpy, hLy]; rfl
        · rcases hord with ⟨t, ht, rfl⟩ | ⟨rfl, hlt⟩
          · exact Or.inl ⟨t, ht, rfl⟩
          · exact Or.inr ⟨rfl, hlt⟩
      rcases hrec with h | h | h
      · exact Or.inl (hliftP a haP h)
      · exact Or.inr (Or.inl (hliftP b hbP h))
      · exact Or.inr (Or.inr (hliftP c hcP h))
    · by_cases h2 : s ≠ q ∧ 0 < orient s q x
      · have hxR : x ∈ upperRightSub S s q := mem_upperRightSub_iff.mpr (Or.inr ⟨h2.1, hx, h2.2.le⟩)
        have hcutR := hcut.rightChild hgen he
        have hrec := ihR hgen hcutR hxR h2.2 hw
        rcases isTriangleWitness_iff.mp hw with ⟨haP, hbP, hcP, _⟩
        have hliftP : ∀ y ∈ P, quadLt R x y → quadLt (.node p q r s L R) x y := by
          intro y hyP ⟨ax, px, qx, ay, py, qy, hRx, hRy, hord⟩
          have hpy : 0 < orient s q y :=
            quadLocate_isSome_implies_pos hR (by simp [hRy])
          have hyR : y ∈ upperRightSub S s q := (hcutR.cut_eq h2.1 y hyP).mpr hpy.le
          refine ⟨true :: ax, px, qx, true :: ay, py, qy, ?_, ?_, ?_⟩
          · rw [quadLocate_right_child hS he hxR h2.2, hRx]; rfl
          · rw [quadLocate_right_child hS he hyR hpy, hRy]; rfl
          · rcases hord with ⟨t, ht, rfl⟩ | ⟨rfl, hlt⟩
            · exact Or.inl ⟨t, ht, rfl⟩
            · exact Or.inr ⟨rfl, hlt⟩
        rcases hrec with h | h | h
        · exact Or.inl (hliftP a haP h)
        · exact Or.inr (Or.inl (hliftP b hbP h))
        · exact Or.inr (Or.inr (hliftP c hcP h))
      · -- x is in the ROOT population: quadLocate (.node ...) x = some ([], p, q)!
        have hlocx : quadLocate (.node p q r s L R) x = some ([], p, q) := by
          classical
          conv_lhs => unfold quadLocate
          simp only [hx_pos, h1, h2, ↓reduceIte]
        rcases isTriangleWitness_iff.mp hw with ⟨haP, hbP, hcP, hint⟩
        rcases mem_interior_convexHull_triple_iff_barycentric.mp hint with
          ⟨hor_abc, wa, wb, wc, hwa, hwb, hwc, hsum, hcomb⟩
        -- orient p q x = wa * orient p q a + wb * orient p q b + wc * orient p q c.
        have hlin : orient p q x = wa * orient p q a + wb * orient p q b + wc * orient p q c := by
          rw [← hcomb, orient_affine_comb_three p q a b c hsum]
        -- Since a, b, c are non-collinear and p ≠ q, orient p q cannot be constant on {a, b, c}!
        have hnotconst : ¬ (orient p q a ≤ orient p q x ∧ orient p q b ≤ orient p q x ∧
            orient p q c ≤ orient p q x) := by
          rintro ⟨ha_le, hb_le, hc_le⟩
          have ha_eq : orient p q a = orient p q x := by nlinarith
          have hb_eq : orient p q b = orient p q x := by nlinarith
          have hc_eq : orient p q c = orient p q x := by nlinarith
          -- Three points with identical orient p q (and p ≠ q) are collinear!
          have h12 : (q 0 - p 0) * (b 1 - a 1) = (q 1 - p 1) * (b 0 - a 0) := by
            have : orient p q b - orient p q a = 0 := by linarith
            simp only [orient_eq_det] at this; linear_combination this
          have h13 : (q 0 - p 0) * (c 1 - a 1) = (q 1 - p 1) * (c 0 - a 0) := by
            have : orient p q c - orient p q a = 0 := by linarith
            simp only [orient_eq_det] at this; linear_combination this
          have hpq_ne : p ≠ q := (lexLt_iff_lexLe_and_ne.mp hpq).2
          have hdx_or_dy : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
            by_contra h; push Not at h; apply hpq_ne
            rw [point2D_ext_iff]; exact ⟨(sub_eq_zero.mp h.1).symm, (sub_eq_zero.mp h.2).symm⟩
          apply hor_abc
          rcases hdx_or_dy with hdx | hdy
          · have hmul : (q 0 - p 0) * orient a b c = 0 := by
              simp only [orient_eq_det]
              linear_combination (b 0 - a 0) * h13 - (c 0 - a 0) * h12
            exact (mul_eq_zero.mp hmul).resolve_left hdx
          · have hmul : (q 1 - p 1) * orient a b c = 0 := by
              simp only [orient_eq_det]
              linear_combination (b 1 - a 1) * h13 - (c 1 - a 1) * h12
            exact (mul_eq_zero.mp hmul).resolve_left hdy
        -- Hence at least one y ∈ {a, b, c} satisfies orient p q x < orient p q y!
        have hstep : ∀ y ∈ P, orient p q x < orient p q y → quadLt (.node p q r s L R) x y := by
          intro y hyP hlt
          have hy_pos : 0 < orient p q y := hx_pos.trans hlt
          have hyS : y ∈ S := (hcut.cut_eq (lexLt_iff_lexLe_and_ne.mp hpq).2 y hyP).mpr hy_pos.le
          have hsome := (quadLocate_isSome_of_mem (.node hS hpq he hL hR) hyS).1 hy_pos
          rcases Option.isSome_iff_exists.mp hsome with ⟨⟨ay, py, qy⟩, hlocy⟩
          refine ⟨[], p, q, ay, py, qy, hlocx, hlocy, ?_⟩
          cases ay with
          | nil => exact Or.inr ⟨rfl, hlt⟩
          | cons hd tl => exact Or.inl ⟨hd :: tl, List.cons_ne_nil _ _, rfl⟩
        by_cases ha_gt : orient p q x < orient p q a
        · exact Or.inl (hstep a haP ha_gt)
        · by_cases hb_gt : orient p q x < orient p q b
          · exact Or.inr (Or.inl (hstep b hbP hb_gt))
          · by_cases hc_gt : orient p q x < orient p q c
            · exact Or.inr (Or.inr (hstep c hcP hc_gt))
            · exact absurd ⟨not_lt.mp ha_gt, not_lt.mp hb_gt, not_lt.mp hc_gt⟩ hnotconst

/-- Disjoint-union partial order $\prec_{\mathcal{Q}^+, \mathcal{Q}^-}$ for an arbitrary planar
point set `P` split along `(leftmost P, rightmost P)` into upper tree `Q⁺` on `upperHalfSet P hP`
and lower tree `Q⁻` on `lowerHalfSetNeg P hP` (via `x ↦ -x`). -/
def doubleQuadLt (Qpos Qneg : QuadTree) (x y : Point2D) : Prop :=
  quadLt Qpos x y ∨ quadLt Qneg (-x) (-y)

/-- Unfolding characterization of `doubleQuadLt`. -/
theorem doubleQuadLt_iff {Qpos Qneg : QuadTree} {x y : Point2D} :
    doubleQuadLt Qpos Qneg x y ↔ quadLt Qpos x y ∨ quadLt Qneg (-x) (-y) := Iff.rfl

theorem doubleQuadLt_irrefl (Qpos Qneg : QuadTree) (x : Point2D) :
    ¬ doubleQuadLt Qpos Qneg x x := by
  rintro (h | h)
  · exact quadLt_irrefl Qpos x h
  · exact quadLt_irrefl Qneg (-x) h

/-- When `Qpos` is valid on `upperHalfSet P hP` and `Qneg` is valid on `lowerHalfSetNeg P hP`,
their domains of `quadLocate` are completely disjoint, so `doubleQuadLt` is transitive. -/
theorem doubleQuadLt_trans {P : Finset Point2D} (hP : P.Nonempty)
    {Qpos Qneg : QuadTree}
    (hQpos : IsValidQuadTree (upperHalfSet P hP) (leftmost P hP) (rightmost P hP) Qpos)
    (hQneg : IsValidQuadTree (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP)) Qneg)
    {x y z : Point2D}
    (hxy : doubleQuadLt Qpos Qneg x y) (hyz : doubleQuadLt Qpos Qneg y z) :
    doubleQuadLt Qpos Qneg x z := by
  have hpos_implies : ∀ w, (quadLocate Qpos w).isSome →
      0 < orient (leftmost P hP) (rightmost P hP) w :=
    fun _ hw ↦ quadLocate_isSome_implies_pos hQpos hw
  have hneg_implies : ∀ w, (quadLocate Qneg (-w)).isSome →
      orient (leftmost P hP) (rightmost P hP) w < 0 := by
    intro w hw
    have h := quadLocate_isSome_implies_pos hQneg hw
    rw [orient_neg_points, orient_swap_ab] at h
    linarith
  rcases hxy with h1 | h1 <;> rcases hyz with h2 | h2
  · exact Or.inl (quadLt_trans Qpos h1 h2)
  · rcases h1 with ⟨_, _, _, _, _, _, _, hloc1, _⟩
    rcases h2 with ⟨_, _, _, _, _, _, hloc2, _, _⟩
    have hp := hpos_implies y (by simp [hloc1])
    have hn := hneg_implies y (by simp [hloc2])
    linarith
  · rcases h1 with ⟨_, _, _, _, _, _, _, hloc1, _⟩
    rcases h2 with ⟨_, _, _, _, _, _, hloc2, _, _⟩
    have hn := hneg_implies y (by simp [hloc1])
    have hp := hpos_implies y (by simp [hloc2])
    linarith
  · exact Or.inr (quadLt_trans Qneg h1 h2)

/-- **Witness Ascension for arbitrary planar point sets `P` in general position** via the double
quadrangle tree `(Qpos, Qneg)`. -/
theorem exists_witness_corner_doubleQuadLt {P : Finset Point2D} (hP : P.Nonempty)
    (hgen : InGeneralPosition P) {Qpos Qneg : QuadTree}
    (hQpos : IsValidQuadTree (upperHalfSet P hP) (leftmost P hP) (rightmost P hP) Qpos)
    (hQneg : IsValidQuadTree (lowerHalfSetNeg P hP) (-(rightmost P hP)) (-(leftmost P hP)) Qneg)
    {x a b c : Point2D} (hxP : x ∈ P) (hx_not_hull : x ∉ hullVertices P)
    (hw : IsTriangleWitness P x a b c) :
    doubleQuadLt Qpos Qneg x a ∨ doubleQuadLt Qpos Qneg x b ∨ doubleQuadLt Qpos Qneg x c := by
  have hx_ne_ℓ : x ≠ leftmost P hP := fun h ↦ hx_not_hull (h ▸ leftmost_mem_hullVertices hP)
  have hx_ne_r : x ≠ rightmost P hP := fun h ↦ hx_not_hull (h ▸ rightmost_mem_hullVertices hP)
  have hℓr_ne : leftmost P hP ≠ rightmost P hP := fun h ↦
    hx_ne_ℓ (lexLe_antisymm (h ▸ le_rightmost hP hxP) (leftmost_le hP hxP))
  have hor_ne : orient (leftmost P hP) (rightmost P hP) x ≠ 0 :=
    hgen.orient_ne_zero (leftmost_mem hP) (rightmost_mem hP) hxP hℓr_ne hx_ne_ℓ.symm hx_ne_r.symm
  rcases lt_or_gt_of_ne hor_ne with hneg | hpos
  · -- x lies in the lower half; negate everything!
    let Q := P.image (fun p ↦ -p)
    have hQ : Q.Nonempty := hP.image _
    have hQgen : InGeneralPosition Q := hgen.neg
    have hQ_left : leftmost Q hQ = -(rightmost P hP) := by
      apply (eq_leftmost_of_le hQ (Finset.mem_image_of_mem _ (rightmost_mem hP)) fun q hq ↦ ?_).symm
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact lexLe_neg_iff.mpr (le_rightmost hP hp)
    have hQ_right : rightmost Q hQ = -(leftmost P hP) := by
      apply (eq_rightmost_of_ge hQ (Finset.mem_image_of_mem _ (leftmost_mem hP)) fun q hq ↦ ?_).symm
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      exact lexLe_neg_iff.mpr (leftmost_le hP hp)
    have hUQ : upperHalfSet Q hQ = lowerHalfSetNeg P hP := by
      ext z
      rw [mem_upperHalfSet_iff, mem_lowerHalfSetNeg_iff, hQ_left, hQ_right]
      simp only [Q, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hpP, rfl⟩, hor⟩
        rw [orient_neg_points] at hor
        exact ⟨p, hpP, hor, rfl⟩
      · rintro ⟨p, hpP, hor, rfl⟩
        exact ⟨⟨p, hpP, rfl⟩, by rwa [orient_neg_points]⟩
    have hcut_neg : IsGlobalCut Q (lowerHalfSetNeg P hP) hQ (-(rightmost P hP)) (-(leftmost P hP))
      := by
      rw [← hUQ, ← hQ_left, ← hQ_right]
      exact isGlobalCut_upperHalfSet hQ hQgen
    have hpos_neg : 0 < orient (-(rightmost P hP)) (-(leftmost P hP)) (-x) := by
      rw [orient_neg_points, orient_swap_ab]; linarith
    have hx_neg_mem : -x ∈ lowerHalfSetNeg P hP :=
      (mem_lowerHalfSetNeg_iff hP).mpr ⟨x, hxP, by rw [orient_swap_ab]; linarith, rfl⟩
    have hw_neg : IsTriangleWitness Q (-x) (-a) (-b) (-c) := by
      rcases isTriangleWitness_iff.mp hw with ⟨haP, hbP, hcP, hint⟩
      refine isTriangleWitness_iff.mpr ⟨Finset.mem_image_of_mem _ haP,
        Finset.mem_image_of_mem _ hbP, Finset.mem_image_of_mem _ hcP, ?_⟩
      rw [mem_interior_triangle_iff_orient] at hint ⊢
      simpa only [orient_neg_points] using hint
    rcases exists_witness_corner_quadLt hQgen hcut_neg hQneg hx_neg_mem hpos_neg hw_neg with
      h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))
  · have hxU : x ∈ upperHalfSet P hP := (mem_upperHalfSet_iff hP).mpr ⟨hxP, hpos.le⟩
    rcases exists_witness_corner_quadLt hgen (isGlobalCut_upperHalfSet hP hgen)
        hQpos hxU hpos hw with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inr (Or.inl h))


end Papers.arxiv_2505_01194
