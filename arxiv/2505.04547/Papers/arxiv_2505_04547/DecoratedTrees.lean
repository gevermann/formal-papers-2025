module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04547.CubicNLS

/-!
# Decorated Trees, Symmetry Factors, and Iterated Poisson Brackets

Formalizes Section 4 of Jacob Armstrong-Goodall and Yvain Bruned, *Birkhoff normal form via
decorated trees* (`arXiv:2505.04547v1`), encoding iterated formal Fourier Poisson brackets,
symmetry factors, comb trees, and finite decorated-tree spaces for cubic NLS under standard Lean
axioms.

## Main declarations

* `NodeDecoration`, `DecoratedTree`, `rootDec`, `relabelRoot`, `leafCountByDec`, `leafCount`,
  `edgeCount`, `treeDeg`: planar binary trees decorated by `{∘, k, n, r}` and homogeneous degree.
* `IsSubtreeValid`, `IsAdmissibleTree`, `IsLiteralSubtreeValid`, `IsLiteralAdmissibleTree`,
  `badLiteralTree`, `goodStepTwoTree`: node-decoration and degree-ordering admissibility.
* `evalTree`, `symmFactorAux`, `symmFactor`, `literalSymmFactorAux`: formal Poisson bracket
  evaluation `Π` and combinatorial symmetry factor `S(T)`.
* `combTree`, `prop_iterated_bracket`, `sum_combTree_piFinset`: left-growing comb trees and
  iterated Poisson bracket Taylor coefficients.
* `NoLargeNBranch`, `admissibleTreesUpTo`, `treesResLt`, `treesCircleEq`, `treesNonResEq`,
  `treesCircleRange`, `treeSum`: finite spaces of admissible trees and low-degree enumerations.

## Source correspondence

* Section 4 (`Birkhoff_paper.tex:1089-1425`), Assumption 1, Eqs.,, Proposition 1 —
  `DecoratedTree`, `treeDeg`, `IsAdmissibleTree`, `evalTree`, `symmFactor`,
  `prop_iterated_bracket`.
* Section 4, Definition 7 (`\label{spaces_trees}`, `Birkhoff_paper.tex:1428-1818`) — `treesResLt`,
  `treesCircleEq`, `treesNonResEq`, `treesCircleRange`, `treeSum`, and explicit enumerations.

## Formalization Notes

* Assumption 1(i) (`Birkhoff_paper.tex:1141`) writes `|T₃| ≥ |T₂|`, whereas
  `Birkhoff_paper.tex:1735-1798, 1977` use `|T₃| ≤ |T₂|`; see `badLiteralTree_comparison`,
  `goodStepTwoTree_comparison`, and `README.md#formalization-notes`.
* Eq. (`\label{rec_def_S}`, `Birkhoff_paper.tex:1255-1273`) resets `S^j` at `n`/`r` roots,
  contradicting `S(T̄) = 2` (`Birkhoff_paper.tex:1291-1304, 1566-1638`); see
  `literalSymmFactorAux_exampleTreeBar` and `README.md#formalization-notes`.
* Proposition 1 (`\label{prop_iterated_bracket}`, `Birkhoff_paper.tex:1324-1350`) writes `1 / p!` on
  `(T₁; T₂, …, Tₚ)` (`p - 1` right branches, `Bs.length = p - 1`) without requiring equal
  right-branch degrees or a non-merging `∘`-stem on `T₁`; see
  `prop_iterated_bracket_literal_counterexample`, `prop_iterated_bracket_stem_counterexample`,
  `prop_iterated_bracket_unequal_deg_counterexample`, and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2505_04547

open scoped BigOperators

/-! ### Part 1: Node Decorations, Planar Binary Trees, and Homogeneous Degree -/

/-- Node decoration alphabet `{∘, k, n, r}` for planar binary Birkhoff normal form trees. -/
inductive NodeDecoration : Type
  /-- Unprojected Poisson bracket or quartic interaction decoration `∘`. -/ | circ
  /-- Quadratic kinetic energy leaf decoration `k`. -/ | k
  /-- Non-resonant phase-filtered decoration `n`. -/ | n
  /-- Near-resonant projected decoration `r`. -/ | r
  deriving DecidableEq, Repr
/-- Finite enumeration of `{∘, k, n, r}`. -/
instance instFintypeNodeDecoration : Fintype NodeDecoration where
  elems := {.circ, .k, .n, .r}
  complete x := by cases x <;> simp
/-- Planar binary rooted tree with nodes decorated by `NodeDecoration`. -/
inductive DecoratedTree : Type
  /-- Leaf node carrying decoration `dec`. -/ | leaf (dec : NodeDecoration)
  /-- Binary node carrying decoration `dec` and children `left`, `right`. -/
  | branch (dec : NodeDecoration) (left right : DecoratedTree)
  deriving DecidableEq, Repr

/-- Decoration at the root node of a decorated tree. -/
def rootDec : DecoratedTree → NodeDecoration | .leaf d => d | .branch d _ _ => d
/-- Replaces the decoration at the root node of a decorated tree with `d`. -/
def relabelRoot (d : NodeDecoration) : DecoratedTree → DecoratedTree
  | .leaf _ => .leaf d | .branch _ l r => .branch d l r
@[simp] theorem rootDec_leaf (d) : rootDec (.leaf d) = d := by rfl
@[simp] theorem rootDec_branch (d l r) : rootDec (.branch d l r) = d := by rfl
@[simp] theorem relabelRoot_leaf (d d') : relabelRoot d (.leaf d') = .leaf d := by rfl
@[simp] theorem relabelRoot_branch (d d' l r) :
    relabelRoot d (.branch d' l r) = .branch d l r := by rfl
@[simp] theorem relabelRoot_relabelRoot (d₁ d₂ T) :
    relabelRoot d₁ (relabelRoot d₂ T) = relabelRoot d₁ T := by cases T <;> rfl
@[simp] theorem rootDec_relabelRoot (d T) : rootDec (relabelRoot d T) = d := by cases T <;> rfl
@[simp] theorem relabelRoot_rootDec (T) : relabelRoot (rootDec T) T = T := by cases T <;> rfl

/-- Number of leaves of `T` decorated by `i` (`|L_T^i|`). -/
def leafCountByDec (i : NodeDecoration) : DecoratedTree → ℕ
  | .leaf d => if d = i then 1 else 0
  | .branch _ l r => leafCountByDec i l + leafCountByDec i r
@[simp] theorem leafCountByDec_leaf (i d) :
    leafCountByDec i (.leaf d) = if d = i then 1 else 0 := by rfl
@[simp] theorem leafCountByDec_branch (i d l r) :
    leafCountByDec i (.branch d l r) = leafCountByDec i l + leafCountByDec i r := by rfl
/-- Total number of leaves of a decorated tree. -/
def leafCount : DecoratedTree → ℕ | .leaf _ => 1 | .branch _ l r => leafCount l + leafCount r
@[simp] theorem leafCount_leaf (d) : leafCount (.leaf d) = 1 := by rfl
@[simp] theorem leafCount_branch (d l r) :
    leafCount (.branch d l r) = leafCount l + leafCount r := by rfl
/-- Every decorated binary tree has at least one leaf. -/
theorem one_le_leafCount (T : DecoratedTree) : 1 ≤ leafCount T := by
  induction T with | leaf _ => exact le_refl 1 | branch _ _ _ ihl _ => simp; omega

private lemma leafCount_eq_sum_byDec (T : DecoratedTree) :
    leafCount T = leafCountByDec .k T +
      (leafCountByDec .circ T + leafCountByDec .n T + leafCountByDec .r T) := by
  induction T with
  | leaf d => cases d <;> simp
  | branch _ _ _ _ _ => simp only [leafCount_branch, leafCountByDec_branch]; omega

/-- Number of edges `|E_T|` of a planar binary tree (`0` on a leaf, `+ 2` per binary branch). -/
def edgeCount : DecoratedTree → ℕ | .leaf _ => 0 | .branch _ l r => edgeCount l + edgeCount r + 2
@[simp] theorem edgeCount_leaf (d) : edgeCount (.leaf d) = 0 := by rfl
@[simp] theorem edgeCount_branch (d l r) :
    edgeCount (.branch d l r) = edgeCount l + edgeCount r + 2 := by rfl
/-- In any planar binary tree, `|E_T| = 2 (|L_T| - 1)`. -/
theorem edgeCount_eq_two_mul_leafCount_sub_two (T : DecoratedTree) :
    edgeCount T = 2 * (leafCount T - 1) := by
  induction T with
  | leaf _ => rfl
  | branch _ l r ihl ihr =>
    have := one_le_leafCount l; have := one_le_leafCount r
    simp only [edgeCount_branch, leafCount_branch, ihl, ihr]; omega

/-- Homogeneous polynomial degree `|T| = 2 |L_T^k| + 4 (|L_T^∘| + |L_T^n| + |L_T^r|) - |E_T|`. -/
def treeDeg (T : DecoratedTree) : ℕ :=
  2 * leafCountByDec .k T +
    4 * (leafCountByDec .circ T + leafCountByDec .n T + leafCountByDec .r T) - edgeCount T
/-- Definitional formula for `treeDeg`. -/
theorem treeDeg_def (T : DecoratedTree) : treeDeg T =
    2 * leafCountByDec .k T +
      4 * (leafCountByDec .circ T + leafCountByDec .n T + leafCountByDec .r T) - edgeCount T := by
  rfl
/-- Closed formula `|T| = 2 (|L_T^∘| + |L_T^n| + |L_T^r|) + 2` for `treeDeg`. -/
theorem treeDeg_eq_two_mul_nonK_add_two (T : DecoratedTree) :
    treeDeg T = 2 * (leafCountByDec .circ T + leafCountByDec .n T + leafCountByDec .r T) + 2 := by
  have := one_le_leafCount T; have := leafCount_eq_sum_byDec T
  rw [treeDeg_def, edgeCount_eq_two_mul_leafCount_sub_two]; omega
@[simp] theorem treeDeg_leaf_k : treeDeg (.leaf .k) = 2 := by rfl
@[simp] theorem treeDeg_leaf_circ : treeDeg (.leaf .circ) = 4 := by rfl
@[simp] theorem treeDeg_leaf_n : treeDeg (.leaf .n) = 4 := by rfl
@[simp] theorem treeDeg_leaf_r : treeDeg (.leaf .r) = 4 := by rfl
@[simp] theorem treeDeg_branch (d l r) : treeDeg (.branch d l r) = treeDeg l + treeDeg r - 2 := by
  simp only [treeDeg_eq_two_mul_nonK_add_two, leafCountByDec_branch]; omega

/-- Every decorated tree has polynomial degree at least `2`. -/
theorem two_le_treeDeg (T : DecoratedTree) : 2 ≤ treeDeg T := by
  rw [treeDeg_eq_two_mul_nonK_add_two]; omega
/-- Every decorated tree has even polynomial degree. -/
theorem even_treeDeg (T : DecoratedTree) : Even (treeDeg T) :=
  ⟨leafCountByDec .circ T + leafCountByDec .n T + leafCountByDec .r T + 1, by
    rw [treeDeg_eq_two_mul_nonK_add_two]; ring⟩
/-- Relabelling the root to any non-`k` decoration preserves `treeDeg` whenever `T ≠ .leaf .k`. -/
theorem treeDeg_relabelRoot_of_ne_k {d : NodeDecoration} {T : DecoratedTree} (hd : d ≠ .k)
    (hT : T ≠ .leaf .k) : treeDeg (relabelRoot d T) = treeDeg T := by
  cases T with
  | leaf d' => have : d' ≠ .k := fun h ↦ hT (h ▸ rfl); cases d <;> cases d' <;> simp_all
  | branch _ _ _ => simp

/-- Worked two-leaf example tree `T` with `∘` root and leaves `(∘, n)`. -/
def exampleTreeT : DecoratedTree := .branch .circ (.leaf .circ) (.leaf .n)
/-- Worked three-leaf example tree `T̄` with `r` root, left `(k, n)` `∘`-branch, and right `n`. -/
def exampleTreeBar : DecoratedTree := .branch .r (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n)
/-- Polynomial degree `|exampleTreeT| = 6`. -/
theorem treeDeg_exampleTreeT : treeDeg exampleTreeT = 6 := by rfl
/-- Polynomial degree `|exampleTreeBar| = 6`. -/
theorem treeDeg_exampleTreeBar : treeDeg exampleTreeBar = 6 := by rfl

/-! ### Part 2: Decoration Constraints and Degree-Ordering Admissibility -/

/-- Recursive node-decoration and degree-ordering constraints on subtrees. -/
def IsSubtreeValid : DecoratedTree → Prop
  | .leaf _ => True
  | .branch d T₁ T₂ =>
    d ≠ .k ∧ rootDec T₂ = .n ∧ rootDec T₁ ≠ .n ∧ (T₁ = .leaf .k → d = .circ) ∧
      (rootDec T₁ = .circ →
        treeDeg T₂ ≤ treeDeg T₁ ∧ ∀ j T₄ T₃, T₁ = .branch j T₄ T₃ → treeDeg T₃ ≤ treeDeg T₂) ∧
      (rootDec T₁ = .r → treeDeg T₁ < treeDeg T₂) ∧ IsSubtreeValid T₁ ∧ IsSubtreeValid T₂
@[simp] theorem isSubtreeValid_leaf (d) : IsSubtreeValid (.leaf d) := by trivial
@[simp] theorem isSubtreeValid_branch (d T₁ T₂) :
    IsSubtreeValid (.branch d T₁ T₂) ↔
      d ≠ .k ∧ rootDec T₂ = .n ∧ rootDec T₁ ≠ .n ∧ (T₁ = .leaf .k → d = .circ) ∧
        (rootDec T₁ = .circ →
          treeDeg T₂ ≤ treeDeg T₁ ∧ ∀ j T₄ T₃, T₁ = .branch j T₄ T₃ → treeDeg T₃ ≤ treeDeg T₂) ∧
        (rootDec T₁ = .r → treeDeg T₁ < treeDeg T₂) ∧
        IsSubtreeValid T₁ ∧ IsSubtreeValid T₂ := by rfl

/-- Constructive decidability of `IsSubtreeValid`. -/
instance instDecidablePredIsSubtreeValid : DecidablePred IsSubtreeValid
  | .leaf d => isTrue (isSubtreeValid_leaf d)
  | .branch d T₁ T₂ =>
    let _ := instDecidablePredIsSubtreeValid T₁; let _ := instDecidablePredIsSubtreeValid T₂
    have : Decidable (∀ j T₄ T₃, T₁ = .branch j T₄ T₃ → treeDeg T₃ ≤ treeDeg T₂) :=
      match T₁ with
      | .leaf _ => isTrue (by intro _ _ _ h; cases h)
      | .branch j₀ U₀ V₀ => decidable_of_iff (treeDeg V₀ ≤ treeDeg T₂)
          ⟨by intro h _ _ _ heq; cases heq; exact h, fun h ↦ h j₀ U₀ V₀ rfl⟩
    decidable_of_iff _ (isSubtreeValid_branch d T₁ T₂).symm

/-- Full root-level admissibility of a decorated tree. -/
def IsAdmissibleTree (T : DecoratedTree) : Prop :=
  T ≠ .leaf .k ∧ (∀ d B, T ≠ .branch d (.leaf .k) B) ∧ IsSubtreeValid T
@[simp] theorem isAdmissibleTree_iff (T : DecoratedTree) :
    IsAdmissibleTree T ↔
      T ≠ .leaf .k ∧ (∀ d B, T ≠ .branch d (.leaf .k) B) ∧ IsSubtreeValid T := by rfl
/-- Constructive decidability of `IsAdmissibleTree`. -/
instance instDecidablePredIsAdmissibleTree : DecidablePred IsAdmissibleTree := fun T ↦
  have : Decidable (∀ d B, T ≠ .branch d (.leaf .k) B) :=
    match T with
    | .branch d₀ (.leaf .k) B₀ => isFalse (fun h ↦ h d₀ B₀ rfl)
    | .leaf _ | .branch _ (.leaf .circ) _ | .branch _ (.leaf .n) _ | .branch _ (.leaf .r) _
    | .branch _ (.branch _ _ _) _ => isTrue (by intro _ _ h; cases h)
  decidable_of_iff _ (isAdmissibleTree_iff T).symm
/-- `exampleTreeT` satisfies all decorated-tree admissibility conditions. -/
theorem isAdmissibleTree_exampleTreeT : IsAdmissibleTree exampleTreeT := by decide
/-- `exampleTreeBar` satisfies all decorated-tree admissibility conditions. -/
theorem isAdmissibleTree_exampleTreeBar : IsAdmissibleTree exampleTreeBar := by decide

/-- Literal subtree validity using the unflipped inner inequality `treeDeg T₂ ≤ treeDeg T₃`. -/
def IsLiteralSubtreeValid : DecoratedTree → Prop
  | .leaf _ => True
  | .branch d T₁ T₂ =>
    d ≠ .k ∧ rootDec T₂ = .n ∧ rootDec T₁ ≠ .n ∧ (T₁ = .leaf .k → d = .circ) ∧
      (rootDec T₁ = .circ →
        treeDeg T₂ ≤ treeDeg T₁ ∧ ∀ j T₄ T₃, T₁ = .branch j T₄ T₃ → treeDeg T₂ ≤ treeDeg T₃) ∧
      (rootDec T₁ = .r → treeDeg T₁ < treeDeg T₂) ∧
      IsLiteralSubtreeValid T₁ ∧ IsLiteralSubtreeValid T₂
/-- Constructive decidability of `IsLiteralSubtreeValid`. -/
instance instDecidablePredIsLiteralSubtreeValid : DecidablePred IsLiteralSubtreeValid
  | .leaf _ => isTrue (by trivial)
  | .branch d T₁ T₂ =>
    let _ := instDecidablePredIsLiteralSubtreeValid T₁
    let _ := instDecidablePredIsLiteralSubtreeValid T₂
    have : Decidable (∀ j T₄ T₃, T₁ = .branch j T₄ T₃ → treeDeg T₂ ≤ treeDeg T₃) :=
      match T₁ with
      | .leaf _ => isTrue (by intro _ _ _ h; cases h)
      | .branch j₀ U₀ V₀ => decidable_of_iff (treeDeg T₂ ≤ treeDeg V₀)
          ⟨by intro h _ _ _ heq; cases heq; exact h, fun h ↦ h j₀ U₀ V₀ rfl⟩
    decidable_of_iff (d ≠ .k ∧ rootDec T₂ = .n ∧ rootDec T₁ ≠ .n ∧ (T₁ = .leaf .k → d = .circ) ∧
      (rootDec T₁ = .circ →
        treeDeg T₂ ≤ treeDeg T₁ ∧ ∀ j T₄ T₃, T₁ = .branch j T₄ T₃ → treeDeg T₂ ≤ treeDeg T₃) ∧
      (rootDec T₁ = .r → treeDeg T₁ < treeDeg T₂) ∧
      IsLiteralSubtreeValid T₁ ∧ IsLiteralSubtreeValid T₂) (by rfl)
/-- Root-level admissibility under the literal `treeDeg T₂ ≤ treeDeg T₃` inner inequality. -/
def IsLiteralAdmissibleTree (T : DecoratedTree) : Prop :=
  T ≠ .leaf .k ∧ (∀ d B, T ≠ .branch d (.leaf .k) B) ∧ IsLiteralSubtreeValid T
/-- Constructive decidability of `IsLiteralAdmissibleTree`. -/
instance instDecidablePredIsLiteralAdmissibleTree : DecidablePred IsLiteralAdmissibleTree :=
  fun T ↦
    have : Decidable (∀ d B, T ≠ .branch d (.leaf .k) B) :=
      match T with
      | .branch d₀ (.leaf .k) B₀ => isFalse (fun h ↦ h d₀ B₀ rfl)
      | .leaf _ | .branch _ (.leaf .circ) _ | .branch _ (.leaf .n) _ | .branch _ (.leaf .r) _
      | .branch _ (.branch _ _ _) _ => isTrue (by intro _ _ h; cases h)
    decidable_of_iff
      (T ≠ .leaf .k ∧ (∀ d B, T ≠ .branch d (.leaf .k) B) ∧ IsLiteralSubtreeValid T) (by rfl)

/-- Spurious degree-`8` `∘`-rooted tree admitted by literal `|T₃| ≥ |T₂|` and excluded by
`IsAdmissibleTree`. -/
def badLiteralTree : DecoratedTree :=
  .branch .circ (.branch .circ (.leaf .k) (.branch .n (.leaf .circ) (.leaf .n))) (.leaf .n)
/-- Genuine second-step tree (`{{H₁, F₁}, F₂}`) admitted by `IsAdmissibleTree` and rejected by
`IsLiteralAdmissibleTree`. -/
def goodStepTwoTree : DecoratedTree :=
  .branch .circ (.branch .circ (.leaf .circ) (.leaf .n)) (.branch .n (.leaf .circ) (.leaf .n))
/-- `badLiteralTree` satisfies `IsLiteralAdmissibleTree` (`|T| = 8`) while failing
`IsAdmissibleTree`. -/
theorem badLiteralTree_comparison :
    IsLiteralAdmissibleTree badLiteralTree ∧ rootDec badLiteralTree = .circ ∧
      treeDeg badLiteralTree = 8 ∧ ¬ IsAdmissibleTree badLiteralTree := by decide
/-- `goodStepTwoTree` satisfies `IsAdmissibleTree` while failing `IsLiteralAdmissibleTree`. -/
theorem goodStepTwoTree_comparison :
    IsAdmissibleTree goodStepTwoTree ∧ ¬ IsLiteralAdmissibleTree goodStepTwoTree := by decide

private lemma four_le_treeDeg_of_isSubtreeValid {T : DecoratedTree} (hT : IsSubtreeValid T)
    (hne : T ≠ .leaf .k) : 4 ≤ treeDeg T := by
  induction T with
  | leaf d => cases d <;> simp_all
  | branch _ T₁ T₂ _ ih₂ =>
    obtain ⟨_, hr₂, _, _, _, _, _, hv₂⟩ := hT
    have := ih₂ hv₂ (fun h ↦ by rw [h] at hr₂; cases hr₂); have := two_le_treeDeg T₁
    rw [treeDeg_branch]; omega
/-- Every admissible decorated tree has polynomial degree at least `4`. -/
theorem four_le_treeDeg_of_isAdmissibleTree {T : DecoratedTree} (hT : IsAdmissibleTree T) :
    4 ≤ treeDeg T := four_le_treeDeg_of_isSubtreeValid hT.2.2 hT.1
/-- Any valid subtree whose root decoration is neither `∘` nor `k` is automatically admissible. -/
theorem isAdmissibleTree_of_rootDec_ne {T : DecoratedTree} (hT : IsSubtreeValid T)
    (hnc : rootDec T ≠ .circ) (hnk : rootDec T ≠ .k) : IsAdmissibleTree T :=
  ⟨fun h ↦ hnk (by simp [h]), fun _ _ h ↦ hnc (by subst h; exact hT.2.2.2.1 rfl), hT⟩
/-- Simultaneous bound on `k`-leaves versus non-`k` leaves in any valid subtree. -/
theorem leafCountByDec_k_le_of_isSubtreeValid {T : DecoratedTree} (hT : IsSubtreeValid T) :
    (rootDec T = .n → leafCountByDec .k T + 1 ≤
      leafCountByDec .circ T + leafCountByDec .n T + leafCountByDec .r T) ∧
    (T ≠ .leaf .k → leafCountByDec .k T ≤
      leafCountByDec .circ T + leafCountByDec .n T + leafCountByDec .r T) := by
  induction T with
  | leaf d => exact ⟨fun hd ↦ by cases d <;> simp_all, fun hne ↦ by cases d <;> simp_all⟩
  | branch d T₁ T₂ ih₁ ih₂ =>
    obtain ⟨_, hr₂, _, hk_d, _, _, hv₁, hv₂⟩ := hT; have h₂ := (ih₂ hv₂).1 hr₂
    by_cases hk : T₁ = .leaf .k
    · subst hk; obtain rfl := hk_d rfl
      simp only [rootDec_branch, reduceCtorEq, leafCountByDec_branch, leafCountByDec_leaf,
        ↓reduceIte, ne_eq, IsEmpty.forall_iff, true_and]; omega
    · have h₁ := (ih₁ hv₁).2 hk
      simp only [leafCountByDec_branch]; exact ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
/-- Every admissible tree `T` has at most `|T| - 2` total leaves. -/
theorem leafCount_le_treeDeg_sub_two {T : DecoratedTree} (hT : IsAdmissibleTree T) :
    leafCount T ≤ treeDeg T - 2 := by
  have := (leafCountByDec_k_le_of_isSubtreeValid hT.2.2).2 hT.1
  have := leafCount_eq_sum_byDec T; rw [treeDeg_eq_two_mul_nonK_add_two]; omega
/-- Relabelling the root of an admissible tree to a non-`k` decoration preserves admissibility. -/
theorem isAdmissibleTree_relabelRoot {T : DecoratedTree} {d : NodeDecoration}
    (hT : IsAdmissibleTree T) (hd : d ≠ .k) : IsAdmissibleTree (relabelRoot d T) := by
  obtain ⟨_, hno_k, hv⟩ := hT
  cases T with
  | leaf _ => exact ⟨fun h ↦ hd (DecoratedTree.leaf.inj h), fun _ _ h ↦ (by cases h), trivial⟩
  | branch d₀ T₁ T₂ =>
    have hT₁ : T₁ ≠ .leaf .k := fun h ↦ hno_k d₀ T₂ (h ▸ rfl)
    obtain ⟨_, hr₂, hr₁, _, hcirc, hr, hv₁, hv₂⟩ := hv
    exact ⟨fun h ↦ (by cases h), fun _ _ h ↦ hT₁ (DecoratedTree.branch.inj h).2.1,
      hd, hr₂, hr₁, fun h ↦ absurd h hT₁, hcirc, hr, hv₁, hv₂⟩

/-! ### Part 3: Recursive Formal Fourier Series Evaluation `Π` -/

/-- Recursive map `Π` interpreting a decorated tree as an iterated formal Fourier Poisson
bracket. -/
noncomputable def evalTree (d : ℕ) (N : ℝ) : DecoratedTree → FourierSeries d
  | .leaf .k => nlsH0 d
  | .leaf .circ => nlsH1 d
  | .leaf .n => nonResPhaseFilter N (nlsH1 d)
  | .leaf .r => resPart N (nlsH1 d)
  | .branch .circ T₁ T₂ => fourierPoissonBracket (evalTree d N T₁) (evalTree d N T₂)
  | .branch .n T₁ T₂ => nonResPhiBracket N (evalTree d N T₁) (evalTree d N T₂)
  | .branch .r T₁ T₂ => resBracket N (evalTree d N T₁) (evalTree d N T₂)
  | .branch .k _ _ => 0
@[simp] theorem evalTree_leaf_k (d N) : evalTree d N (.leaf .k) = nlsH0 d := by rfl
@[simp] theorem evalTree_leaf_circ (d N) : evalTree d N (.leaf .circ) = nlsH1 d := by rfl
@[simp] theorem evalTree_leaf_n (d N) : evalTree d N (.leaf .n) = nonResPhaseFilter N (nlsH1 d) :=
  by rfl
@[simp] theorem evalTree_leaf_r (d N) : evalTree d N (.leaf .r) = resPart N (nlsH1 d) := by rfl
@[simp] theorem evalTree_branch_circ (d N T₁ T₂) :
    evalTree d N (.branch .circ T₁ T₂) =
      fourierPoissonBracket (evalTree d N T₁) (evalTree d N T₂) := by rfl
@[simp] theorem evalTree_branch_n (d N T₁ T₂) :
    evalTree d N (.branch .n T₁ T₂) =
      nonResPhiBracket N (evalTree d N T₁) (evalTree d N T₂) := by rfl
@[simp] theorem evalTree_branch_r (d N T₁ T₂) :
    evalTree d N (.branch .r T₁ T₂) = resBracket N (evalTree d N T₁) (evalTree d N T₂) := by rfl
@[simp] theorem evalTree_branch_k (d N T₁ T₂) : evalTree d N (.branch .k T₁ T₂) = 0 := by rfl
/-- Relabelling a `∘`-rooted tree to `n` applies `nonResPhaseFilter N` to its evaluation. -/
theorem evalTree_relabelRoot_n_of_rootDec_circ {d : ℕ} {N : ℝ} {T : DecoratedTree}
    (h : rootDec T = .circ) :
    evalTree d N (relabelRoot .n T) = nonResPhaseFilter N (evalTree d N T) := by
  cases T <;> cases h <;> simp
/-- Relabelling a `∘`-rooted tree to `r` applies `resPart N` to its evaluation. -/
theorem evalTree_relabelRoot_r_of_rootDec_circ {d : ℕ} {N : ℝ} {T : DecoratedTree}
    (h : rootDec T = .circ) :
    evalTree d N (relabelRoot .r T) = resPart N (evalTree d N T) := by
  cases T <;> cases h <;> simp
/-- `evalTree d N T` conserves spatial momentum for every decorated tree `T`. -/
theorem isMomentumConserving_evalTree (d : ℕ) (N : ℝ) (T : DecoratedTree) :
    IsMomentumConserving (evalTree d N T) := by
  induction T with
  | leaf dec =>
    cases dec <;> [exact isMomentumConserving_nlsH1 d; exact isMomentumConserving_nlsH0 d;
      exact isMomentumConserving_nonResPhaseFilter N (isMomentumConserving_nlsH1 d);
      exact isMomentumConserving_resPart N (isMomentumConserving_nlsH1 d)]
  | branch dec _ _ ih₁ ih₂ =>
    cases dec <;> [exact isMomentumConserving_fourierPoissonBracket ih₁ ih₂;
      exact isMomentumConserving_zero;
      (rw [evalTree_branch_n, nonResPhiBracket_def]
       exact isMomentumConserving_nonResPhaseFilter N
         (isMomentumConserving_fourierPoissonBracket ih₁ ih₂));
      (rw [evalTree_branch_r, resBracket_def]
       exact isMomentumConserving_resPart N (isMomentumConserving_fourierPoissonBracket ih₁ ih₂))]
/-- `evalTree d N T` is homogeneous of total polynomial degree `treeDeg T`. -/
theorem isHomogeneousOfDeg_evalTree (d : ℕ) (N : ℝ) (T : DecoratedTree) :
    IsHomogeneousOfDeg (treeDeg T) (evalTree d N T) := by
  induction T with
  | leaf dec =>
    cases dec <;> [exact isHomogeneousOfDeg_nlsH1 d; exact isHomogeneousOfDeg_nlsH0 d;
      exact isHomogeneousOfDeg_nonResPhaseFilter N (isHomogeneousOfDeg_nlsH1 d);
      exact isHomogeneousOfDeg_resPart N (isHomogeneousOfDeg_nlsH1 d)]
  | branch dec _ _ ih₁ ih₂ =>
    cases dec <;> [(rw [evalTree_branch_circ, treeDeg_branch]
                    exact isHomogeneousOfDeg_fourierPoissonBracket ih₁ ih₂);
      exact isHomogeneousOfDeg_zero _;
      (rw [evalTree_branch_n, nonResPhiBracket_def, treeDeg_branch]
       exact isHomogeneousOfDeg_nonResPhaseFilter N
         (isHomogeneousOfDeg_fourierPoissonBracket ih₁ ih₂));
      (rw [evalTree_branch_r, resBracket_def, treeDeg_branch]
       exact isHomogeneousOfDeg_resPart N (isHomogeneousOfDeg_fourierPoissonBracket ih₁ ih₂))]

/-! ### Part 4: Combinatorial Symmetry Factors `S^j` and `S` -/

/-- Auxiliary combinatorial symmetry factor `S^j(T)` tracking repeated equal-degree right subtrees
along `∘`-decorated left chains. -/
def symmFactorAux (j : ℕ) : DecoratedTree → ℕ
  | .leaf _ => j + 1
  | .branch _ T₁ T₂ =>
    match T₁ with
    | .branch .circ _ T₄ =>
      if treeDeg T₄ = treeDeg T₂ then (j + 1) * symmFactorAux (j + 1) T₁ * symmFactorAux 0 T₂
      else (j + 1) * symmFactorAux 0 T₁ * symmFactorAux 0 T₂
    | _ => (j + 1) * symmFactorAux 0 T₁ * symmFactorAux 0 T₂
/-- Combinatorial symmetry factor `S(T) = S^0(T)` of a decorated tree. -/
def symmFactor (T : DecoratedTree) : ℕ := symmFactorAux 0 T
/-- Definitional equation `symmFactor T = symmFactorAux 0 T`. -/
theorem symmFactor_def (T : DecoratedTree) : symmFactor T = symmFactorAux 0 T := by rfl
@[simp] theorem symmFactorAux_leaf (j d) : symmFactorAux j (.leaf d) = j + 1 := by rfl
@[simp] theorem symmFactor_leaf (d) : symmFactor (.leaf d) = 1 := by rfl
@[simp] theorem symmFactor_relabelRoot (d T) : symmFactor (relabelRoot d T) = symmFactor T := by
  cases T <;> rfl
private lemma symmFactorAux_branch_of_eq (j : ℕ) (d : NodeDecoration) (U V T₂ : DecoratedTree)
    (h : treeDeg V = treeDeg T₂) :
    symmFactorAux j (.branch d (.branch .circ U V) T₂) =
      (j + 1) * symmFactorAux (j + 1) (.branch .circ U V) * symmFactor T₂ := by
  simp [symmFactorAux, h, symmFactor_def]
private lemma symmFactorAux_branch_of_not (j : ℕ) (d : NodeDecoration) (T₁ T₂ : DecoratedTree)
    (h : ¬ ∃ U V, T₁ = .branch .circ U V ∧ treeDeg V = treeDeg T₂) :
    symmFactorAux j (.branch d T₁ T₂) = (j + 1) * symmFactor T₁ * symmFactor T₂ := by
  cases T₁ with
  | leaf _ => rfl
  | branch dec U V =>
    cases dec
    · simp [symmFactorAux, show treeDeg V ≠ treeDeg T₂ from fun heq ↦ h ⟨U, V, rfl, heq⟩,
        symmFactor_def]
    all_goals rfl
/-- Multiplicativity of `symmFactor` when `T₁` is not a `∘`-branch with right child of degree
`|T₂|`. -/
theorem symmFactor_branch_of_not (d : NodeDecoration) (T₁ T₂ : DecoratedTree)
    (h : ¬ ∃ U V, T₁ = .branch .circ U V ∧ treeDeg V = treeDeg T₂) :
    symmFactor (.branch d T₁ T₂) = symmFactor T₁ * symmFactor T₂ := by
  rw [symmFactor_def, symmFactorAux_branch_of_not 0 d T₁ T₂ h, zero_add, one_mul]
/-- Positivity of `symmFactorAux j T`. -/
theorem symmFactorAux_pos (j : ℕ) (T : DecoratedTree) : 0 < symmFactorAux j T := by
  induction T generalizing j with
  | leaf _ => exact Nat.succ_pos j
  | branch d T₁ T₂ ih₁ ih₂ =>
    by_cases h : ∃ U V, T₁ = .branch .circ U V ∧ treeDeg V = treeDeg T₂
    · obtain ⟨U, V, rfl, hdeg⟩ := h
      rw [symmFactorAux_branch_of_eq j d U V T₂ hdeg, symmFactor_def]
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos j) (ih₁ (j + 1))) (ih₂ 0)
    · rw [symmFactorAux_branch_of_not j d T₁ T₂ h, symmFactor_def, symmFactor_def]
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos j) (ih₁ 0)) (ih₂ 0)
/-- Positivity of `symmFactor T`. -/
theorem symmFactor_pos (T : DecoratedTree) : 0 < symmFactor T := symmFactorAux_pos 0 T
/-- Worked symmetry factor `S(exampleTreeT) = 1`. -/
theorem symmFactor_exampleTreeT : symmFactor exampleTreeT = 1 := by rfl
/-- Worked symmetry factor `S(exampleTreeBar) = 2`. -/
theorem symmFactor_exampleTreeBar : symmFactor exampleTreeBar = 2 := by rfl
/-- Literal auxiliary symmetry factor resetting the left-chain counter whenever the branch root is
`n` or `r`. -/
def literalSymmFactorAux (j : ℕ) : DecoratedTree → ℕ
  | .leaf _ => j + 1
  | .branch .circ T₁ T₂ =>
    match T₁ with
    | .branch .circ _ T₄ =>
      if treeDeg T₄ = treeDeg T₂ then
        (j + 1) * literalSymmFactorAux (j + 1) T₁ * literalSymmFactorAux 0 T₂
      else (j + 1) * literalSymmFactorAux 0 T₁ * literalSymmFactorAux 0 T₂
    | _ => (j + 1) * literalSymmFactorAux 0 T₁ * literalSymmFactorAux 0 T₂
  | .branch _ T₁ T₂ => (j + 1) * literalSymmFactorAux 0 T₁ * literalSymmFactorAux 0 T₂
/-- On `exampleTreeBar`, `literalSymmFactorAux` yields `1` rather than `2`. -/
theorem literalSymmFactorAux_exampleTreeBar :
    literalSymmFactorAux 0 exampleTreeBar = 1 ∧
      literalSymmFactorAux 0 exampleTreeBar ≠ symmFactor exampleTreeBar := by decide

/-! ### Part 5: Left-Comb Trees and Iterated Poisson Bracket Formula -/

/-- Left-growing `∘`-comb tree attaching right subtrees `Bs` successively above `T₀`. -/
def combTree (T₀ : DecoratedTree) (Bs : List DecoratedTree) : DecoratedTree :=
  Bs.foldl (fun acc B ↦ .branch .circ acc B) T₀
@[simp] theorem combTree_nil (T₀) : combTree T₀ [] = T₀ := by rfl
@[simp] theorem combTree_cons (T₀ B Bs) :
    combTree T₀ (B :: Bs) = combTree (.branch .circ T₀ B) Bs := by rfl
@[simp] theorem combTree_append (T₀ Bs₁ Bs₂) :
    combTree T₀ (Bs₁ ++ Bs₂) = combTree (combTree T₀ Bs₁) Bs₂ := by simp [combTree]
/-- Appending a single right branch `B` adds a `∘`-root above `combTree T₀ Bs` and `B`. -/
theorem combTree_concat (T₀ Bs B) :
    combTree T₀ (Bs ++ [B]) = .branch .circ (combTree T₀ Bs) B := by simp
/-- Homogeneous degree of `combTree T₀ Bs` when every right branch in `Bs` has degree `s`. -/
theorem treeDeg_combTree {T₀ : DecoratedTree} {Bs : List DecoratedTree} {s : ℕ}
    (hBs : ∀ B ∈ Bs, treeDeg B = s) :
    treeDeg (combTree T₀ Bs) = treeDeg T₀ + Bs.length * (s - 2) := by
  induction Bs generalizing T₀ with
  | nil => simp
  | cons B Bs ih =>
    have hB := hBs B List.mem_cons_self
    have : 2 ≤ s := hB ▸ two_le_treeDeg B; have := two_le_treeDeg T₀
    rw [combTree_cons, ih (fun B' hB' ↦ hBs B' (List.mem_cons_of_mem B hB')),
      treeDeg_branch, hB, List.length_cons, Nat.add_one_mul]; omega
/-- `evalTree` sends `combTree T₀ Bs` to the left-nested formal Poisson bracket along `Bs`. -/
theorem evalTree_combTree (d : ℕ) (N : ℝ) (T₀ : DecoratedTree) (Bs : List DecoratedTree) :
    evalTree d N (combTree T₀ Bs) =
      Bs.foldl (fun acc B ↦ fourierPoissonBracket acc (evalTree d N B)) (evalTree d N T₀) := by
  induction Bs generalizing T₀ with | nil => rfl | cons _ _ ih => simp [ih]
private lemma symmFactorAux_combTree_branch {s : ℕ} (Bs : List DecoratedTree) (j : ℕ)
    (U B₁ : DecoratedTree) (hB₁ : treeDeg B₁ = s) (hBs : ∀ B ∈ Bs, treeDeg B = s) :
    symmFactorAux j (combTree (.branch .circ U B₁) Bs) =
      (∏ i ∈ Finset.range Bs.length, (j + 1 + i)) *
        symmFactorAux (j + Bs.length) (.branch .circ U B₁) * (Bs.map symmFactor).prod := by
  induction Bs generalizing U B₁ j with
  | nil => simp
  | cons B₂ Bs ih =>
    have hB₂ := hBs B₂ List.mem_cons_self
    rw [combTree_cons,
      ih j (.branch .circ U B₁) B₂ hB₂ (fun B hB ↦ hBs B (List.mem_cons_of_mem _ hB)),
      symmFactorAux_branch_of_eq (j + Bs.length) .circ U B₁ B₂ (hB₁.trans hB₂.symm)]
    simp only [List.length_cons, Finset.prod_range_succ, List.map_cons, List.prod_cons,
      ← Nat.add_assoc]; ring
private lemma prod_range_one_add (n : ℕ) : (∏ i ∈ Finset.range n, (1 + i)) = n.factorial := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; ring
/-- Symmetry factor formula `S(combTree T₀ Bs) = p! S(T₀) ∏_{B ∈ Bs} S(B)` when all `B ∈ Bs` have
common degree `s` and `T₀` is not a `∘`-branch with right child of degree `s`. -/
theorem symmFactor_combTree {T₀ : DecoratedTree} {Bs : List DecoratedTree} {s : ℕ}
    (hBs : ∀ B ∈ Bs, treeDeg B = s)
    (hT₀ : ¬ ∃ U V, T₀ = .branch .circ U V ∧ treeDeg V = s) :
    symmFactor (combTree T₀ Bs) =
      Bs.length.factorial * symmFactor T₀ * (Bs.map symmFactor).prod := by
  cases Bs with
  | nil => simp
  | cons B₁ Bs =>
    have hB₁ := hBs B₁ List.mem_cons_self
    have hnot : ¬ ∃ U V, T₀ = .branch .circ U V ∧ treeDeg V = treeDeg B₁ := by rwa [hB₁]
    rw [symmFactor_def, combTree_cons,
      symmFactorAux_combTree_branch Bs 0 T₀ B₁ hB₁ (fun B hB ↦ hBs B (List.mem_cons_of_mem _ hB)),
      Nat.zero_add Bs.length, symmFactorAux_branch_of_not Bs.length .circ T₀ B₁ hnot,
      show (fun i ↦ 0 + 1 + i) = (fun i ↦ 1 + i) by ext i; omega, prod_range_one_add]
    simp only [List.length_cons, Nat.factorial_succ, List.map_cons, List.prod_cons]; ring
private lemma foldl_bracket_smul (d : ℕ) (N : ℝ) (Bs : List DecoratedTree) (c : ℂ)
    (X : FourierSeries d) :
    Bs.foldl (fun acc B ↦ fourierPoissonBracket acc ((symmFactor B : ℂ)⁻¹ • evalTree d N B))
        (c • X) =
      (c * (Bs.map fun B ↦ (symmFactor B : ℂ)⁻¹).prod) •
        Bs.foldl (fun acc B ↦ fourierPoissonBracket acc (evalTree d N B)) X := by
  induction Bs generalizing c X with
  | nil => simp
  | cons _ _ ih =>
    rw [List.foldl_cons, fourierPoissonBracket_smul_left, fourierPoissonBracket_smul_right,
      smul_smul, ih, List.map_cons, List.prod_cons, mul_assoc, List.foldl_cons]
private lemma prod_map_inv_symmFactor (Bs : List DecoratedTree) :
    (Bs.map fun B ↦ (symmFactor B : ℂ)⁻¹).prod = (((Bs.map symmFactor).prod : ℕ) : ℂ)⁻¹ := by
  induction Bs with | nil => simp | cons _ _ ih => simp [ih, mul_comm]

/-- Iterated formal Poisson bracket identity `(1 / p!) {{Π T₀ / S(T₀), Π B₁ / S(B₁)}, …,
Π B_p / S(B_p)} = Π(combTree T₀ Bs) / S(combTree T₀ Bs)` for equal-degree right branches `Bs`. -/
theorem prop_iterated_bracket (d : ℕ) (N : ℝ) {T₀ : DecoratedTree} {Bs : List DecoratedTree}
    {s : ℕ} (hBs : ∀ B ∈ Bs, treeDeg B = s)
    (hT₀ : ¬ ∃ U V, T₀ = .branch .circ U V ∧ treeDeg V = s) :
    (Bs.length.factorial : ℂ)⁻¹ •
        Bs.foldl (fun acc B ↦ fourierPoissonBracket acc ((symmFactor B : ℂ)⁻¹ • evalTree d N B))
          ((symmFactor T₀ : ℂ)⁻¹ • evalTree d N T₀) =
      (symmFactor (combTree T₀ Bs) : ℂ)⁻¹ • evalTree d N (combTree T₀ Bs) := by
  rw [foldl_bracket_smul, ← evalTree_combTree, smul_smul, prod_map_inv_symmFactor,
    symmFactor_combTree hBs hT₀]
  congr 1; push_cast; simp only [mul_inv_rev]; ring
private lemma sum_foldl_ofFn_piFinset (d : ℕ) (N : ℝ) (X : FourierSeries d)
    (S : Finset DecoratedTree) (p : ℕ) :
    (∑ f ∈ Fintype.piFinset (fun _ : Fin p ↦ S),
      (List.ofFn f).foldl
        (fun acc B ↦ fourierPoissonBracket acc ((symmFactor B : ℂ)⁻¹ • evalTree d N B)) X) =
      iteratedBracket fourierPoissonBracket X
        (∑ B ∈ S, (symmFactor B : ℂ)⁻¹ • evalTree d N B) p := by
  classical
  let term : DecoratedTree → FourierSeries d := fun B ↦ (symmFactor B : ℂ)⁻¹ • evalTree d N B
  have hmom : ∀ B, IsMomentumConserving (term B) :=
    fun B ↦ isMomentumConserving_smul _ (isMomentumConserving_evalTree d N B)
  have hmomS := isMomentumConserving_sum S term (fun B _ ↦ hmom B)
  induction p with
  | zero =>
    rw [show Fintype.piFinset (fun _ : Fin 0 ↦ S) = {default} by
      ext f; simp [Subsingleton.elim f default],
      Finset.sum_singleton, List.ofFn_zero, List.foldl_nil, iteratedBracket_zero]
  | succ p ih =>
    let P : Finset (Fin p → DecoratedTree) := Fintype.piFinset (fun _ : Fin p ↦ S)
    have hbij : (∑ f ∈ Fintype.piFinset (fun _ : Fin (p + 1) ↦ S),
        (List.ofFn f).foldl (fun acc B ↦ fourierPoissonBracket acc (term B)) X) =
        ∑ g ∈ P, ∑ b ∈ S, fourierPoissonBracket
          ((List.ofFn g).foldl (fun acc B ↦ fourierPoissonBracket acc (term B)) X) (term b) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun f ↦ (Fin.init f, f (Fin.last p)))
        (fun gb ↦ Fin.snoc gb.1 gb.2) ?_ ?_ (fun f _ ↦ Fin.snoc_init_self f) ?_ ?_
      · intro f hf; rw [Fintype.mem_piFinset] at hf
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ hf i.castSucc), hf _⟩
      · intro gb hgb; obtain ⟨hg, hb⟩ := Finset.mem_product.mp hgb
        rw [Fintype.mem_piFinset] at hg ⊢
        exact Fin.lastCases (by simpa using hb) (fun i ↦ by simpa using hg i)
      · intro ⟨g, b⟩ _; ext1 <;> [ext i; skip] <;> simp [Fin.init, Fin.snoc]
      · intro f _; rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
          List.foldl_nil]; rfl
    rw [hbij]; simp_rw [← fourierPoissonBracket_sum_right_of_right _ S term (fun B _ ↦ hmom B)]
    rw [← fourierPoissonBracket_sum_left_of_right P _ hmomS, ih, iteratedBracket_succ]
/-- Multi-linearity expansion expressing `(1 / p!)` of the `p`-fold iterated bracket with a
homogeneous tree sum `∑_{B ∈ S} Π B / S(B)` as the tree sum over `p`-tuples of comb trees. -/
theorem sum_combTree_piFinset (d : ℕ) (N : ℝ) {T₀ : DecoratedTree} (S : Finset DecoratedTree)
    {s : ℕ} (hS : ∀ B ∈ S, treeDeg B = s)
    (hT₀ : ¬ ∃ U V, T₀ = .branch .circ U V ∧ treeDeg V = s) (p : ℕ) :
    (∑ f ∈ Fintype.piFinset (fun _ : Fin p ↦ S),
      (symmFactor (combTree T₀ (List.ofFn f)) : ℂ)⁻¹ •
        evalTree d N (combTree T₀ (List.ofFn f))) =
      (p.factorial : ℂ)⁻¹ • iteratedBracket fourierPoissonBracket
        ((symmFactor T₀ : ℂ)⁻¹ • evalTree d N T₀)
        (∑ B ∈ S, (symmFactor B : ℂ)⁻¹ • evalTree d N B) p := by
  have hterm : ∀ f ∈ Fintype.piFinset (fun _ : Fin p ↦ S),
      (symmFactor (combTree T₀ (List.ofFn f)) : ℂ)⁻¹ •
        evalTree d N (combTree T₀ (List.ofFn f)) =
      (p.factorial : ℂ)⁻¹ • (List.ofFn f).foldl
        (fun acc B ↦ fourierPoissonBracket acc ((symmFactor B : ℂ)⁻¹ • evalTree d N B))
        ((symmFactor T₀ : ℂ)⁻¹ • evalTree d N T₀) := fun f hf ↦ by
    have hBs : ∀ B ∈ List.ofFn f, treeDeg B = s := fun B hB ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB; exact hS (f i) (Fintype.mem_piFinset.mp hf i)
    have h := prop_iterated_bracket d N hBs hT₀; rw [List.length_ofFn] at h; exact h.symm
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, sum_foldl_ofFn_piFinset]
/-- Counterexample on `exampleTreeT` showing `2! S(.leaf .circ) S(.leaf .n) = 2 ≠ 1 = S(T)`
when `p!` (`p = 2`) is used instead of `(p - 1)! = Bs.length! = 1!`. -/
theorem prop_iterated_bracket_literal_counterexample :
    Nat.factorial 2 * symmFactor (.leaf .circ) * symmFactor (.leaf .n) = 2 ∧
      symmFactor exampleTreeT = 1 ∧
      symmFactor exampleTreeT ≠
        Nat.factorial 2 * symmFactor (.leaf .circ) * symmFactor (.leaf .n) := by decide

/-- Counterexample witnessing that the non-merging `∘`-stem hypothesis `¬ ∃ U V, T₀ =
.branch .circ U V ∧ treeDeg V = s` is required in `prop_iterated_bracket`: for `T₀ =
∘(∘(k, n), n)` (`S(T₀) = 2`) and `Bs = [n]` (`|n| = 4`, `Bs.length! = 1`),
`S(combTree T₀ Bs) = 6 ≠ 2 = 1! S(T₀) S(n)` (and also `6 ≠ 4 = 2! S(T₀) S(n)`). -/
theorem prop_iterated_bracket_stem_counterexample :
    let T₀ : DecoratedTree := .branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n)
    let Bs : List DecoratedTree := [.leaf .n]
    symmFactor T₀ = 2 ∧
      symmFactor (combTree T₀ Bs) = 6 ∧
      symmFactor (combTree T₀ Bs) ≠
        Bs.length.factorial * symmFactor T₀ * (Bs.map symmFactor).prod ∧
      symmFactor (combTree T₀ Bs) ≠
        (Bs.length + 1).factorial * symmFactor T₀ * (Bs.map symmFactor).prod := by decide

/-- Counterexample witnessing that equal right-branch degree is required in `prop_iterated_bracket`
even with `Bs.length!` when `Bs` has length `≥ 2`: for `T₀ = .leaf .k`, `B₁ = .leaf .n`
(`|B₁| = 4`), `B₂ = .branch .n (.leaf .circ) (.leaf .n)` (`|B₂| = 6`),
`S(combTree T₀ [B₁, B₂]) = 1 ≠ 2 = 2! S(T₀) S(B₁) S(B₂)`. -/
theorem prop_iterated_bracket_unequal_deg_counterexample :
    let T₀ : DecoratedTree := .leaf .k
    let B₁ : DecoratedTree := .leaf .n
    let B₂ : DecoratedTree := .branch .n (.leaf .circ) (.leaf .n)
    let Bs : List DecoratedTree := [B₁, B₂]
    treeDeg B₁ = 4 ∧ treeDeg B₂ = 6 ∧
      symmFactor (combTree T₀ Bs) = 1 ∧
      Bs.length.factorial * symmFactor T₀ * (Bs.map symmFactor).prod = 2 ∧
      symmFactor (combTree T₀ Bs) ≠
        Bs.length.factorial * symmFactor T₀ * (Bs.map symmFactor).prod := by decide

/-! ### Part 6: Finite Spaces of Decorated Trees and Low-Degree Enumerations -/

/-- Absence of any `n`-decorated binary branch node of degree at least `2 * m`. -/
def NoLargeNBranch (m : ℕ) : DecoratedTree → Prop
  | .leaf _ => True
  | .branch d T₁ T₂ =>
    (d = .n → treeDeg T₁ + treeDeg T₂ - 2 < 2 * m) ∧ NoLargeNBranch m T₁ ∧ NoLargeNBranch m T₂
@[simp] theorem noLargeNBranch_leaf (m d) : NoLargeNBranch m (.leaf d) := by trivial
@[simp] theorem noLargeNBranch_branch (m d T₁ T₂) :
    NoLargeNBranch m (.branch d T₁ T₂) ↔
      (d = .n → treeDeg T₁ + treeDeg T₂ - 2 < 2 * m) ∧
        NoLargeNBranch m T₁ ∧ NoLargeNBranch m T₂ := by rfl
/-- Constructive decidability of `NoLargeNBranch m`. -/
instance instDecidablePredNoLargeNBranch (m : ℕ) : DecidablePred (NoLargeNBranch m)
  | .leaf d => isTrue (noLargeNBranch_leaf m d)
  | .branch d T₁ T₂ =>
    let _ := instDecidablePredNoLargeNBranch m T₁; let _ := instDecidablePredNoLargeNBranch m T₂
    decidable_of_iff _ (noLargeNBranch_branch m d T₁ T₂).symm
/-- Monotonicity of `NoLargeNBranch m` in the degree threshold `m`. -/
theorem noLargeNBranch_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {T : DecoratedTree}
    (hT : NoLargeNBranch m₁ T) : NoLargeNBranch m₂ T := by
  induction T with
  | leaf _ => trivial
  | branch _ _ _ ih₁ ih₂ =>
    exact ⟨fun hd ↦ lt_of_lt_of_le (hT.1 hd) (by omega), ih₁ hT.2.1, ih₂ hT.2.2⟩
/-- Any decorated tree of degree strictly below `2 * m` satisfies `NoLargeNBranch m`. -/
theorem noLargeNBranch_of_treeDeg_lt {m : ℕ} {T : DecoratedTree} (h : treeDeg T < 2 * m) :
    NoLargeNBranch m T := by
  induction T with
  | leaf _ => trivial
  | branch _ T₁ T₂ ih₁ ih₂ =>
    rw [treeDeg_branch] at h; have := two_le_treeDeg T₁; have := two_le_treeDeg T₂
    exact ⟨fun _ ↦ h, ih₁ (by omega), ih₂ (by omega)⟩
/-- For `3 ≤ m`, any `n`-rooted tree satisfying `NoLargeNBranch m` has degree `< 2 * m`. -/
theorem treeDeg_lt_two_mul_of_rootDec_n {m : ℕ} {B : DecoratedTree} (hm : 3 ≤ m)
    (hroot : rootDec B = .n) (hno : NoLargeNBranch m B) : treeDeg B < 2 * m := by
  cases B <;> cases hroot <;> [(simp only [treeDeg_leaf_n]; omega);
    (rw [treeDeg_branch]; exact hno.1 rfl)]

/-- Finite set of all decorated planar binary trees with at most `L` leaves. -/
def treesOfMaxLeaves : ℕ → Finset DecoratedTree
  | 0 => ∅
  | L + 1 =>
    Finset.univ.image DecoratedTree.leaf ∪
      ((Finset.univ ×ˢ (treesOfMaxLeaves L ×ˢ treesOfMaxLeaves L)).image
        fun x : NodeDecoration × DecoratedTree × DecoratedTree ↦
          .branch x.1 x.2.1 x.2.2).filter (fun T ↦ leafCount T ≤ L + 1)
@[simp] theorem mem_treesOfMaxLeaves_iff {L : ℕ} {T : DecoratedTree} :
    T ∈ treesOfMaxLeaves L ↔ leafCount T ≤ L := by
  induction L generalizing T with
  | zero =>
    simp only [treesOfMaxLeaves, Finset.notMem_empty, false_iff, not_le]; exact one_le_leafCount T
  | succ L ih =>
    simp only [treesOfMaxLeaves, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter, Finset.mem_product, Prod.exists]
    refine ⟨fun h ↦ by rcases h with ⟨d, rfl⟩ | ⟨_, hle⟩ <;> [simp; exact hle], fun hle ↦ ?_⟩
    cases T with
    | leaf d => exact Or.inl ⟨d, rfl⟩
    | branch d l r =>
      have := one_le_leafCount l; have := one_le_leafCount r; rw [leafCount_branch] at hle
      exact Or.inr ⟨⟨d, l, r, ⟨ih.mpr (by omega), ih.mpr (by omega)⟩, rfl⟩,
        by rw [leafCount_branch]; exact hle⟩
/-- Finite set of all admissible decorated trees of polynomial degree at most `D`. -/
def admissibleTreesUpTo (D : ℕ) : Finset DecoratedTree :=
  (treesOfMaxLeaves D).filter (fun T ↦ IsAdmissibleTree T ∧ treeDeg T ≤ D)
@[simp] theorem mem_admissibleTreesUpTo_iff {D : ℕ} {T : DecoratedTree} :
    T ∈ admissibleTreesUpTo D ↔ IsAdmissibleTree T ∧ treeDeg T ≤ D := by
  simp only [admissibleTreesUpTo, Finset.mem_filter, mem_treesOfMaxLeaves_iff]
  exact ⟨fun h ↦ h.2, fun ⟨hT, hD⟩ ↦ ⟨(leafCount_le_treeDeg_sub_two hT).trans (by omega), hT, hD⟩⟩

/-- Finite set `𝒯_r^{< m}` of admissible `r`-rooted decorated trees with `|T| < 2 m`. -/
def treesResLt (m : ℕ) : Finset DecoratedTree :=
  (admissibleTreesUpTo (2 * m)).filter (fun T ↦ rootDec T = .r ∧ treeDeg T < 2 * m)
/-- Finite set `𝒯_∘^m` of admissible `∘`-rooted decorated trees with `|T| = 2 m`. -/
def treesCircleEq (m : ℕ) : Finset DecoratedTree :=
  (admissibleTreesUpTo (2 * m)).filter (fun T ↦ rootDec T = .circ ∧ treeDeg T = 2 * m)
/-- Finite set `𝒯_n^m` of admissible `n`-rooted decorated trees with `|T| = 2 m`. -/
def treesNonResEq (m : ℕ) : Finset DecoratedTree :=
  (admissibleTreesUpTo (2 * m)).filter (fun T ↦ rootDec T = .n ∧ treeDeg T = 2 * m)
/-- Finite set `𝒯_∘^{m, ℓ}` of admissible `∘`-rooted decorated trees with `2 m < |T| ≤ 2 ℓ` and
`NoLargeNBranch m T`. -/
def treesCircleRange (m ℓ : ℕ) : Finset DecoratedTree :=
  (admissibleTreesUpTo (2 * ℓ)).filter
    (fun T ↦ rootDec T = .circ ∧ 2 * m < treeDeg T ∧ treeDeg T ≤ 2 * ℓ ∧ NoLargeNBranch m T)
@[simp] theorem mem_treesResLt_iff {m : ℕ} {T : DecoratedTree} :
    T ∈ treesResLt m ↔ IsAdmissibleTree T ∧ rootDec T = .r ∧ treeDeg T < 2 * m := by
  simp only [treesResLt, Finset.mem_filter, mem_admissibleTreesUpTo_iff]
  exact ⟨fun ⟨⟨hT, _⟩, hr, hlt⟩ ↦ ⟨hT, hr, hlt⟩, fun ⟨hT, hr, hlt⟩ ↦ ⟨⟨hT, hlt.le⟩, hr, hlt⟩⟩
@[simp] theorem mem_treesCircleEq_iff {m : ℕ} {T : DecoratedTree} :
    T ∈ treesCircleEq m ↔ IsAdmissibleTree T ∧ rootDec T = .circ ∧ treeDeg T = 2 * m := by
  simp only [treesCircleEq, Finset.mem_filter, mem_admissibleTreesUpTo_iff]
  exact ⟨fun ⟨⟨hT, _⟩, hc, heq⟩ ↦ ⟨hT, hc, heq⟩, fun ⟨hT, hc, heq⟩ ↦ ⟨⟨hT, heq.le⟩, hc, heq⟩⟩
@[simp] theorem mem_treesNonResEq_iff {m : ℕ} {T : DecoratedTree} :
    T ∈ treesNonResEq m ↔ IsAdmissibleTree T ∧ rootDec T = .n ∧ treeDeg T = 2 * m := by
  simp only [treesNonResEq, Finset.mem_filter, mem_admissibleTreesUpTo_iff]
  exact ⟨fun ⟨⟨hT, _⟩, hn, heq⟩ ↦ ⟨hT, hn, heq⟩, fun ⟨hT, hn, heq⟩ ↦ ⟨⟨hT, heq.le⟩, hn, heq⟩⟩
@[simp] theorem mem_treesCircleRange_iff {m ℓ : ℕ} {T : DecoratedTree} :
    T ∈ treesCircleRange m ℓ ↔
      IsAdmissibleTree T ∧ rootDec T = .circ ∧ 2 * m < treeDeg T ∧ treeDeg T ≤ 2 * ℓ ∧
        NoLargeNBranch m T := by
  simp only [treesCircleRange, Finset.mem_filter, mem_admissibleTreesUpTo_iff]
  exact ⟨fun ⟨⟨hT, _⟩, hc, hgt, hle, hno⟩ ↦ ⟨hT, hc, hgt, hle, hno⟩,
    fun ⟨hT, hc, hgt, hle, hno⟩ ↦ ⟨⟨hT, hle⟩, hc, hgt, hle, hno⟩⟩
/-- For `ℓ = m + 1`, `treesCircleRange m (m + 1)` consists of the trees in `treesCircleEq (m + 1)`
satisfying `NoLargeNBranch m`. -/
theorem mem_treesCircleRange_succ_iff {m : ℕ} {T : DecoratedTree} :
    T ∈ treesCircleRange m (m + 1) ↔ T ∈ treesCircleEq (m + 1) ∧ NoLargeNBranch m T := by
  obtain ⟨k, hk⟩ := even_treeDeg T; simp only [mem_treesCircleRange_iff, mem_treesCircleEq_iff]
  exact ⟨fun ⟨hT, hc, hgt, hle, hno⟩ ↦ ⟨⟨hT, hc, by omega⟩, hno⟩,
    fun ⟨⟨hT, hc, heq⟩, hno⟩ ↦ ⟨hT, hc, by omega, by omega, hno⟩⟩

/-- Weighted formal Fourier series `∑_{T ∈ S} S(T)⁻¹ • Π T` over a finite set of decorated
trees. -/
noncomputable def treeSum (d : ℕ) (N : ℝ) (S : Finset DecoratedTree) : FourierSeries d :=
  ∑ T ∈ S, (symmFactor T : ℂ)⁻¹ • evalTree d N T
/-- Definitional equation for `treeSum`. -/
theorem treeSum_def (d : ℕ) (N : ℝ) (S : Finset DecoratedTree) :
    treeSum d N S = ∑ T ∈ S, (symmFactor T : ℂ)⁻¹ • evalTree d N T := by rfl
private lemma relabelRoot_injOn_circ {d : NodeDecoration} {T₁ T₂ : DecoratedTree}
    (h₁ : rootDec T₁ = .circ) (h₂ : rootDec T₂ = .circ)
    (heq : relabelRoot d T₁ = relabelRoot d T₂) : T₁ = T₂ := by
  have h := congrArg (relabelRoot .circ) heq
  rw [relabelRoot_relabelRoot, relabelRoot_relabelRoot] at h
  rw [← relabelRoot_rootDec T₁, h₁, h, ← h₂, relabelRoot_rootDec]
/-- Root-relabelling bijection `𝒯_n^m = relabelRoot n '' 𝒯_∘^m`. -/
theorem treesNonResEq_eq_image_relabelRoot (m : ℕ) :
    treesNonResEq m = (treesCircleEq m).image (relabelRoot .n) := by
  ext T; simp only [mem_treesNonResEq_iff, Finset.mem_image, mem_treesCircleEq_iff]
  refine ⟨fun ⟨hT, hn, hdeg⟩ ↦ ⟨relabelRoot .circ T,
    ⟨isAdmissibleTree_relabelRoot hT (by decide), rootDec_relabelRoot .circ T,
      (treeDeg_relabelRoot_of_ne_k (by decide) hT.1).trans hdeg⟩,
    by rw [relabelRoot_relabelRoot, ← hn, relabelRoot_rootDec]⟩, ?_⟩
  rintro ⟨U, ⟨hU, _, hdeg⟩, rfl⟩
  exact ⟨isAdmissibleTree_relabelRoot hU (by decide), rootDec_relabelRoot .n U,
    (treeDeg_relabelRoot_of_ne_k (by decide) hU.1).trans hdeg⟩
/-- Evaluating `treeSum` over `𝒯_n^m` applies `nonResPhaseFilter N` to `treeSum` over `𝒯_∘^m`. -/
theorem treeSum_treesNonResEq (d : ℕ) (N : ℝ) (m : ℕ) :
    treeSum d N (treesNonResEq m) = nonResPhaseFilter N (treeSum d N (treesCircleEq m)) := by
  rw [treesNonResEq_eq_image_relabelRoot, treeSum_def, treeSum_def, Finset.sum_image,
    nonResPhaseFilter_sum]
  · refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [symmFactor_relabelRoot,
      evalTree_relabelRoot_n_of_rootDec_circ (mem_treesCircleEq_iff.mp hT).2.1,
      nonResPhaseFilter_smul]
  · exact fun T₁ h₁ T₂ h₂ ↦ relabelRoot_injOn_circ
      (mem_treesCircleEq_iff.mp h₁).2.1 (mem_treesCircleEq_iff.mp h₂).2.1
/-- Disjointness of `𝒯_r^{< m}` and the `r`-relabelled image of `𝒯_∘^m`. -/
theorem disjoint_treesResLt_image_relabelRoot (m : ℕ) :
    Disjoint (treesResLt m) ((treesCircleEq m).image (relabelRoot .r)) := by
  refine Finset.disjoint_left.mpr fun T hlt himg ↦ ?_
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp himg
  obtain ⟨hU_adm, _, hdeg_eq⟩ := mem_treesCircleEq_iff.mp hU
  have hdeg_lt := (mem_treesResLt_iff.mp hlt).2.2
  rw [treeDeg_relabelRoot_of_ne_k (by decide) hU_adm.1, hdeg_eq] at hdeg_lt
  exact lt_irrefl _ hdeg_lt
/-- Decomposition `𝒯_r^{< m + 1} = 𝒯_r^{< m} ∪ relabelRoot r '' 𝒯_∘^m`. -/
theorem treesResLt_succ_eq_disjUnion (m : ℕ) :
    treesResLt (m + 1) = treesResLt m ∪ (treesCircleEq m).image (relabelRoot .r) := by
  ext T; obtain ⟨k, hk⟩ := even_treeDeg T
  simp only [mem_treesResLt_iff, Finset.mem_union, Finset.mem_image, mem_treesCircleEq_iff]
  refine ⟨fun ⟨hT, hr, hlt⟩ ↦ ?_, ?_⟩
  · by_cases hlt' : treeDeg T < 2 * m
    · exact Or.inl ⟨hT, hr, hlt'⟩
    · exact Or.inr ⟨relabelRoot .circ T,
        ⟨isAdmissibleTree_relabelRoot hT (by decide), rootDec_relabelRoot .circ T,
          (treeDeg_relabelRoot_of_ne_k (by decide) hT.1).trans (by omega)⟩,
        by rw [relabelRoot_relabelRoot, ← hr, relabelRoot_rootDec]⟩
  · rintro (⟨hT, hr, hlt⟩ | ⟨U, ⟨hU, _, hdeg⟩, rfl⟩)
    · exact ⟨hT, hr, by omega⟩
    · exact ⟨isAdmissibleTree_relabelRoot hU (by decide), rootDec_relabelRoot .r U, by
        rw [treeDeg_relabelRoot_of_ne_k (by decide) hU.1, hdeg]; omega⟩
/-- Recursive resonant sum `treeSum (𝒯_r^{< m + 1}) =
treeSum (𝒯_r^{< m}) + (treeSum 𝒯_∘^m)^{res}`. -/
theorem treeSum_treesResLt_succ (d : ℕ) (N : ℝ) (m : ℕ) :
    treeSum d N (treesResLt (m + 1)) =
      treeSum d N (treesResLt m) + resPart N (treeSum d N (treesCircleEq m)) := by
  rw [treesResLt_succ_eq_disjUnion, treeSum_def,
    Finset.sum_union (disjoint_treesResLt_image_relabelRoot m), ← treeSum_def]
  congr 1; rw [treeSum_def, Finset.sum_image, resPart_sum]
  · refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [symmFactor_relabelRoot,
      evalTree_relabelRoot_r_of_rootDec_circ (mem_treesCircleEq_iff.mp hT).2.1, resPart_smul]
  · exact fun T₁ h₁ T₂ h₂ ↦ relabelRoot_injOn_circ
      (mem_treesCircleEq_iff.mp h₁).2.1 (mem_treesCircleEq_iff.mp h₂).2.1

private lemma eq_leaf_k_of_isSubtreeValid_deg_two {T : DecoratedTree} (hT : IsSubtreeValid T)
    (hdeg : treeDeg T = 2) : T = .leaf .k := by
  by_contra hne; have := four_le_treeDeg_of_isSubtreeValid hT hne; omega
private lemma valid_deg_four_cases {T : DecoratedTree} (hT : IsSubtreeValid T)
    (hdeg : treeDeg T = 4) :
    T = .leaf .circ ∨ T = .leaf .n ∨ T = .leaf .r ∨
      T = .branch .circ (.leaf .k) (.leaf .n) := by
  cases T with
  | leaf d => cases d <;> simp_all
  | branch d T₁ T₂ =>
    obtain ⟨_, hr₂, _, hk_d, _, _, hv₁, hv₂⟩ := hT
    have := four_le_treeDeg_of_isSubtreeValid hv₂ (fun h ↦ by rw [h] at hr₂; cases hr₂)
    have := two_le_treeDeg T₁; rw [treeDeg_branch] at hdeg
    have hT₁_eq := eq_leaf_k_of_isSubtreeValid_deg_two hv₁ (by omega)
    subst hT₁_eq; obtain rfl := hk_d rfl; right; right; right
    have hd₂ : treeDeg T₂ = 4 := by omega
    cases T₂ with
    | leaf _ => cases hr₂; rfl
    | branch _ U₁ U₂ =>
      cases hr₂; obtain ⟨_, hrU₂, _, hkU, _, _, hvU₁, hvU₂⟩ := hv₂
      have := four_le_treeDeg_of_isSubtreeValid hvU₂ (fun h ↦ by rw [h] at hrU₂; cases hrU₂)
      have := two_le_treeDeg U₁; rw [treeDeg_branch] at hd₂
      exact absurd (hkU (eq_leaf_k_of_isSubtreeValid_deg_two hvU₁ (by omega))) (by decide)
private lemma adm_deg_six_circ_cases {T : DecoratedTree} (hT : IsAdmissibleTree T)
    (hc : rootDec T = .circ) (hdeg : treeDeg T = 6) :
    T = exampleTreeT ∨ T = .branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n) := by
  cases T with
  | leaf d => cases d <;> simp_all
  | branch _ T₁ T₂ =>
    cases hc; obtain ⟨_, hr₂, hr₁, _, _, hr_lt, hv₁, hv₂⟩ := hT.2.2
    have := four_le_treeDeg_of_isSubtreeValid hv₁ (fun h ↦ hT.2.1 .circ T₂ (h ▸ rfl))
    have := four_le_treeDeg_of_isSubtreeValid hv₂ (fun h ↦ by rw [h] at hr₂; cases hr₂)
    rw [treeDeg_branch] at hdeg
    have hT₂ : T₂ = .leaf .n := by
      rcases valid_deg_four_cases hv₂ (by omega) with rfl | rfl | rfl | rfl <;> simp_all
    subst hT₂; rcases valid_deg_four_cases hv₁ (by omega) with rfl | rfl | rfl | rfl <;>
      [exact Or.inl rfl; exact absurd rfl hr₁; exact absurd (hr_lt rfl) (by simp);
       exact Or.inr rfl]

/-- Explicit enumeration `𝒯_∘^2 = {.leaf .circ}` representing `H₁`. -/
theorem treesCircleEq_two : treesCircleEq 2 = {.leaf .circ} := by
  ext T; simp only [mem_treesCircleEq_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hT, hc, hdeg⟩ ↦ ?_, fun h ↦ h ▸ by decide⟩
  rcases valid_deg_four_cases hT.2.2 hdeg with rfl | rfl | rfl | rfl <;>
    [rfl; cases hc; cases hc; exact absurd rfl (hT.2.1 .circ (.leaf .n))]
/-- Explicit enumeration `𝒯_n^2 = {.leaf .n}` representing the first generator `F₁`. -/
theorem treesNonResEq_two : treesNonResEq 2 = {.leaf .n} := by
  rw [treesNonResEq_eq_image_relabelRoot, treesCircleEq_two, Finset.image_singleton]; rfl
/-- Explicit enumeration `𝒯_r^{< 3} = {.leaf .r}`. -/
theorem treesResLt_three : treesResLt 3 = {.leaf .r} := by
  have h₂ : treesResLt 2 = ∅ := by
    ext T; simp only [mem_treesResLt_iff, Finset.notMem_empty, iff_false, not_and]
    intro hT _; have := four_le_treeDeg_of_isAdmissibleTree hT; omega
  rw [treesResLt_succ_eq_disjUnion 2, h₂, treesCircleEq_two, Finset.empty_union,
    Finset.image_singleton]; rfl
/-- Explicit enumeration of the two degree-`6` `∘`-rooted trees in `𝒯_∘^3`. -/
theorem treesCircleEq_three :
    treesCircleEq 3 =
      {exampleTreeT, .branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n)} := by
  ext T; simp only [mem_treesCircleEq_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hT, hc, hdeg⟩ ↦ adm_deg_six_circ_cases hT hc hdeg,
    fun h ↦ by rcases h with rfl | rfl <;> decide⟩
/-- Explicit enumeration of the two degree-`6` `n`-rooted trees in `𝒯_n^3` representing `F₂`. -/
theorem treesNonResEq_three :
    treesNonResEq 3 =
      {.branch .n (.leaf .circ) (.leaf .n),
        .branch .n (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n)} := by
  rw [treesNonResEq_eq_image_relabelRoot, treesCircleEq_three, Finset.image_insert,
    Finset.image_singleton]; rfl
/-- Explicit enumeration of the three resonant trees in `𝒯_r^{< 4}`. -/
theorem treesResLt_four :
    treesResLt 4 = {.leaf .r, .branch .r (.leaf .circ) (.leaf .n), exampleTreeBar} := by
  rw [treesResLt_succ_eq_disjUnion 3, treesResLt_three, treesCircleEq_three, Finset.image_insert,
    Finset.image_singleton]
  ext T; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, exampleTreeT,
    exampleTreeBar, relabelRoot_branch]
/-- Explicit enumeration of the four degree-`8` `∘`-rooted trees in `𝒯_∘^4`. -/
theorem treesCircleEq_four :
    treesCircleEq 4 =
      {.branch .circ (.branch .circ (.leaf .circ) (.leaf .n)) (.leaf .n),
        .branch .circ (.leaf .r) (.branch .n (.leaf .circ) (.leaf .n)),
        .branch .circ (.leaf .r) (.branch .n (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n)),
        .branch .circ
          (.branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n)) (.leaf .n)} := by
  ext T; simp only [mem_treesCircleEq_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> decide⟩
  rintro ⟨hT, hc, hdeg⟩; cases T with
  | leaf d => cases d <;> simp_all
  | branch _ T₁ T₂ =>
    cases hc; have hT₁_ne : T₁ ≠ .leaf .k := fun h ↦ hT.2.1 .circ T₂ (h ▸ rfl)
    obtain ⟨_, hr₂, hr₁, _, hcirc, hr_lt, hv₁, hv₂⟩ := hT.2.2
    have hT₂_ne : T₂ ≠ .leaf .k := fun h ↦ by rw [h] at hr₂; cases hr₂
    have := four_le_treeDeg_of_isSubtreeValid hv₁ hT₁_ne
    have := four_le_treeDeg_of_isSubtreeValid hv₂ hT₂_ne
    obtain ⟨k₁, hk₁⟩ := even_treeDeg T₁; obtain ⟨k₂, hk₂⟩ := even_treeDeg T₂
    have hnk₁ : rootDec T₁ ≠ .k := by
      cases T₁ with | leaf _ => exact fun h ↦ hT₁_ne (h ▸ rfl) | branch _ _ _ => exact hv₁.1
    rw [treeDeg_branch] at hdeg
    rcases (show (treeDeg T₁ = 6 ∧ treeDeg T₂ = 4) ∨ (treeDeg T₁ = 4 ∧ treeDeg T₂ = 6) by
      omega) with ⟨hd₁, hd₂⟩ | ⟨hd₁, hd₂⟩
    · have hT₂_eq : T₂ = .leaf .n := by
        rcases valid_deg_four_cases hv₂ hd₂ with rfl | rfl | rfl | rfl <;> simp_all
      subst hT₂_eq
      have hc₁ : rootDec T₁ = .circ := by
        cases hdec : rootDec T₁ <;> [rfl; exact absurd hdec hnk₁; exact absurd hdec hr₁;
          (have := hr_lt hdec; simp [hd₁] at this)]
      have hT₁_adm : IsAdmissibleTree T₁ := ⟨hT₁_ne, fun _ B hB ↦ by
        subst hB; cases hc₁; have hle := (hcirc rfl).2 .circ (.leaf .k) B rfl
        rw [treeDeg_branch, treeDeg_leaf_k] at hd₁; have := two_le_treeDeg B
        simp only [treeDeg_leaf_n] at hle; omega, hv₁⟩
      rcases adm_deg_six_circ_cases hT₁_adm hc₁ hd₁ with rfl | rfl <;>
        [exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl))]
    · have hr₁_eq : rootDec T₁ = .r := by
        cases hdec : rootDec T₁ <;> [(have := (hcirc hdec).1; omega); exact absurd hdec hnk₁;
          exact absurd hdec hr₁; rfl]
      have hT₁_eq : T₁ = .leaf .r := by
        rcases valid_deg_four_cases hv₁ hd₁ with rfl | rfl | rfl | rfl <;> simp_all
      subst hT₁_eq
      have hc_adm := isAdmissibleTree_relabelRoot (d := .circ)
        (isAdmissibleTree_of_rootDec_ne hv₂ (by simp [hr₂]) (by simp [hr₂])) (by decide)
      have hdeg_c := (treeDeg_relabelRoot_of_ne_k (d := .circ) (by decide) hT₂_ne).trans hd₂
      have heq_T₂ : ∀ U, relabelRoot .circ T₂ = U → T₂ = relabelRoot .n U := fun U hU ↦ by
        rw [← hU, relabelRoot_relabelRoot, ← hr₂, relabelRoot_rootDec]
      rcases adm_deg_six_circ_cases hc_adm (rootDec_relabelRoot .circ T₂) hdeg_c with hU | hU <;>
        [(rw [heq_T₂ _ hU]; exact Or.inr (Or.inl rfl));
         (rw [heq_T₂ _ hU]; exact Or.inr (Or.inr (Or.inl rfl)))]
/-- Explicit enumeration of the two degree-`8` comb trees in `𝒯_∘^{3, 4}`. -/
theorem treesCircleRange_three_four :
    treesCircleRange 3 4 =
      {.branch .circ (.branch .circ (.leaf .circ) (.leaf .n)) (.leaf .n),
        .branch .circ
          (.branch .circ (.branch .circ (.leaf .k) (.leaf .n)) (.leaf .n)) (.leaf .n)} := by
  ext T; rw [mem_treesCircleRange_succ_iff, treesCircleEq_four]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl <;> decide⟩
  rintro ⟨rfl | rfl | rfl | rfl, hno⟩ <;> [exact Or.inl rfl; exact absurd hno (by decide);
    exact absurd hno (by decide); exact Or.inr rfl]

end Papers.arxiv_2505_04547

end
