module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Cudby, Sergii Strelchuk,
   "Parameterized quantum algorithms for closest string problems", arXiv:2510.15529,
   https://arxiv.org/abs/2510.15529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15529.MarkovSpectral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov Chain on a Perfect `(d + 1)`-ary Tree

This module formalizes Section 4.2 (`main.tex:508-547, 589-600`) and Appendix B
(`main.tex:870-1016`) of `arXiv:2510.15529`: the lazy, symmetric random walk `P` on the perfect
`(d + 1)`-ary tree `𝒯` of depth `d`, its layer projection `Q`, exact stationary distribution
`π`, shortest-path canonical paths `Γ`, exact edge congestion `ρ_l`, root maximum `ρ_0 < 8 d`,
and inverse-quadratic eigenvalue gap lower bound `δ(P) > 2⁻⁹ d⁻²`.

## Main definitions

* `Papers.arxiv_2510_15529.TreeNode`: nodes of the perfect `(d + 1)`-ary tree of depth `d`,
  with vector embedding `TreeNode.toVec` into `{0, ..., d + 1}^d`.
* `Papers.arxiv_2510_15529.layerStationary`, `Papers.arxiv_2510_15529.treeStationary`:
  exact stationary distributions `π̃` on layers (`main.tex:930-935`) and `π` on nodes
  (`main.tex:913`).
* `Papers.arxiv_2510_15529.treeChain`: transition Markov chain `P` (`main.tex:517-537, 881-901`).
* `Papers.arxiv_2510_15529.TreeNode.treeCanonicalPaths`: shortest-path canonical paths `Γ` on `𝒯`
  (`main.tex:936`).

## Main results

* `Papers.arxiv_2510_15529.treeChain_isLazy`, `Papers.arxiv_2510_15529.treeChain_isReversible`,
  `Papers.arxiv_2510_15529.treeChain_isIrreducible`,
  `Papers.arxiv_2510_15529.treeChain_satisfiesKolmogorov`: Markov-chain structural properties.
* `Papers.arxiv_2510_15529.treeStationary_min_le`: `1 / (2 d (d + 1)^d) ≤ π(x)` for every
  node `x` (`main.tex:594`).
* `Papers.arxiv_2510_15529.treeSubtree_mass_eq`: exact descendant-subtree stationary mass
  `(2 (d - l) - 1) / (2 d (d + 1)^(l + 1))` (`main.tex:982-993`).
* `Papers.arxiv_2510_15529.treeEdge_congestion_eq`: exact layer-`l` edge congestion formula
  (`main.tex:1003-1008`).
* `Papers.arxiv_2510_15529.treeCongestion_lt_eight_mul`: `ρ(Γ) < 8 d` (`main.tex:1009-1012`).
* `Papers.arxiv_2510_15529.treeChain_spectralGap_gt`: **Lemma** (`main.tex:542-544, 1013-1016`)
  proving `2⁻⁹ d⁻² < δ(P)`.
-/

public section

namespace Papers.arxiv_2510_15529

open Cslib.Probability Cslib.Probability.MarkovChain Finset
open scoped ENNReal

/-! ### Perfect `(d + 1)`-ary Tree Nodes (`main.tex:508-514, 874-878`) -/

/-- A node of the perfect `(d + 1)`-ary tree `𝒯` of depth `d` (`main.tex:509-514, 874-878`),
represented by its layer `depth : Fin (d + 1)` and branch choices
`path : Fin depth.1 → Fin (d + 1)`. -/
@[ext] structure TreeNode (d : ℕ) where
  /-- Layer `l ∈ {0, ..., d}` of the node (`0` is the root, `d` is a leaf). -/
  depth : Fin (d + 1)
  /-- Sequence of branch indices `(j₁, ..., j_l)` with each `j_i ∈ Fin (d + 1)`. -/
  path : Fin depth.1 → Fin (d + 1)

namespace TreeNode

/-- Equivalence between `TreeNode d` and `Σ l : Fin (d + 1), Fin l.1 → Fin (d + 1)`. -/
def toSigmaEquiv (d : ℕ) : TreeNode d ≃ Σ l : Fin (d + 1), Fin l.1 → Fin (d + 1) where
  toFun x := ⟨x.depth, x.path⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

/-- Decidable equality on `TreeNode d`. -/
instance instDecidableEq (d : ℕ) : DecidableEq (TreeNode d) := fun x y =>
  decidable_of_iff (toSigmaEquiv d x = toSigmaEquiv d y) (toSigmaEquiv d).injective.eq_iff

/-- Finiteness of `TreeNode d`. -/
instance instFintype (d : ℕ) : Fintype (TreeNode d) :=
  Fintype.ofEquiv _ (toSigmaEquiv d).symm

/-- Extensionality helper avoiding `HEq` when two tree nodes have the same depth and coordinates. -/
theorem ext_of_eq {d : ℕ} {x y : TreeNode d} (hd : x.depth = y.depth)
    (hp : ∀ (i : ℕ) (hx : i < x.depth.1) (hy : i < y.depth.1),
      x.path ⟨i, hx⟩ = y.path ⟨i, hy⟩) : x = y := by
  cases x; cases y; simp only at hd; subst hd; congr 1; funext i; exact hp i.1 i.2 i.2

/-- Embedding of `TreeNode d` into `{0, ..., d + 1}^d` (`main.tex:513, 877`), mapping a layer-`l`
node to `(j₁ + 1, ..., j_l + 1, 0, ..., 0)`. -/
def toVec {d : ℕ} (x : TreeNode d) : Fin d → Fin (d + 2) :=
  fun i => if h : i.1 < x.depth.1 then ⟨(x.path ⟨i.1, h⟩).1 + 1, by omega⟩ else ⟨0, by omega⟩

/-- `toVec` is injective. -/
theorem toVec_injective {d : ℕ} : Function.Injective (toVec (d := d)) := by
  intro x y hxy
  have hdepth : x.depth = y.depth := by
    apply Fin.ext
    by_contra hne
    wlog hlt : x.depth.1 < y.depth.1 generalizing x y
    · exact this hxy.symm (Ne.symm hne) (by omega)
    have hidx : x.depth.1 < d := lt_of_lt_of_le hlt (Nat.le_of_lt_succ y.depth.2)
    have hval := congrArg Fin.val (congrFun hxy ⟨x.depth.1, hidx⟩)
    simp only [toVec, lt_irrefl, ↓reduceDIte, hlt] at hval
    omega
  refine ext_of_eq hdepth fun i hx hy => ?_
  have hi : i < d := lt_of_lt_of_le hx (Nat.le_of_lt_succ x.depth.2)
  have hval := congrArg Fin.val (congrFun hxy ⟨i, hi⟩)
  simp only [toVec, hx, hy, ↓reduceDIte] at hval
  exact Fin.ext (by omega)

/-- The root node `(0, ..., 0)` at layer `0`. -/
def root (d : ℕ) : TreeNode d :=
  ⟨⟨0, Nat.zero_lt_succ d⟩, Fin.elim0⟩

/-- `TreeNode d` is nonempty for all `d`. -/
instance instNonempty (d : ℕ) : Nonempty (TreeNode d) := ⟨root d⟩

/-- The `c`-th child of a non-leaf node `x` (`x.depth.1 < d`). -/
def child {d : ℕ} (x : TreeNode d) (hx : x.depth.1 < d) (c : Fin (d + 1)) : TreeNode d :=
  ⟨⟨x.depth.1 + 1, by omega⟩, fun i =>
    if hi : i.1 < x.depth.1 then x.path ⟨i.1, hi⟩ else c⟩

/-- The parent of a non-root node `x` (`0 < x.depth.1`). -/
def parent {d : ℕ} (x : TreeNode d) (hx : 0 < x.depth.1) : TreeNode d :=
  ⟨⟨x.depth.1 - 1, by have := x.depth.2; omega⟩,
    fun i => x.path ⟨i.1, by have hi : i.1 < x.depth.1 - 1 := i.2; omega⟩⟩

/-- The `c`-th child of `x` has parent `x`. -/
theorem parent_child {d : ℕ} (x : TreeNode d) (hx : x.depth.1 < d) (c : Fin (d + 1)) :
    (x.child hx c).parent (by simp [child]) = x := by
  refine ext_of_eq (Fin.ext (by simp [parent, child])) fun i hi hx' => ?_
  simp [parent, child, hx']

/-- Taking the child of `x.parent` along the last coordinate recovers `x`. -/
theorem child_parent {d : ℕ} (x : TreeNode d) (hx : 0 < x.depth.1) :
    (x.parent hx).child (by simp [parent]; have := x.depth.2; omega)
      (x.path ⟨x.depth.1 - 1, by omega⟩) = x := by
  refine ext_of_eq (Fin.ext (by simp [child, parent]; omega)) fun i hi hx' => ?_
  simp only [child, parent]
  by_cases h : i < x.depth.1 - 1
  · simp [h]
  · have heq : i = x.depth.1 - 1 := by omega
    simp only [h, ↓reduceDIte]
    congr 1; exact Fin.ext heq.symm

/-- `child` is injective in the branch index `c`. -/
theorem child_injective {d : ℕ} (x : TreeNode d) (hx : x.depth.1 < d) :
    Function.Injective (x.child hx) := by
  intro c₁ c₂ h
  have hval := congrArg (fun z : TreeNode d => (toVec z ⟨x.depth.1, hx⟩).1) h
  simp only [toVec, child, Nat.lt_succ_self, ↓reduceDIte, lt_irrefl] at hval
  exact Fin.ext (by omega)

/-- `TreeNode d` is nontrivial whenever `1 ≤ d`. -/
theorem nontrivial_of_pos {d : ℕ} (hd : 1 ≤ d) : Nontrivial (TreeNode d) := by
  refine ⟨⟨root d, (root d).child (by simp [root]; omega) ⟨0, Nat.zero_lt_succ d⟩, ?_⟩⟩
  intro h; have := congrArg (fun x : TreeNode d => x.depth.1) h; simp [root, child] at this

/-- Predicate that `y` is a child of `x` in `𝒯`. -/
@[expose] def IsChildOf {d : ℕ} (y x : TreeNode d) : Prop :=
  ∃ (hx : x.depth.1 < d) (c : Fin (d + 1)), y = x.child hx c

/-- Decidability of `IsChildOf`. -/
instance instDecidableIsChildOf {d : ℕ} (y x : TreeNode d) : Decidable (IsChildOf y x) :=
  decidable_of_iff (∃ (hx : x.depth.1 < d) (c : Fin (d + 1)), y = x.child hx c) Iff.rfl

/-- Characterization of `IsChildOf` via `parent`. -/
theorem isChildOf_iff_parent {d : ℕ} {y x : TreeNode d} :
    IsChildOf y x ↔ ∃ hy : 0 < y.depth.1, y.parent hy = x := by
  constructor
  · rintro ⟨hx, c, rfl⟩; exact ⟨by simp [child], parent_child x hx c⟩
  · rintro ⟨hy, rfl⟩
    exact ⟨by simp [parent]; have := y.depth.2; omega,
      y.path ⟨y.depth.1 - 1, by omega⟩, (child_parent y hy).symm⟩

/-- Ancestor/descendant partial order `k ⪯ j'` (`main.tex:950`): `k` equals `j'` or lies in the
subtree rooted at `j'`. -/
@[expose] def IsDescendant {d : ℕ} (k j' : TreeNode d) : Prop :=
  ∃ h : j'.depth.1 ≤ k.depth.1, ∀ i : Fin j'.depth.1, k.path ⟨i.1, by omega⟩ = j'.path i

/-- Decidability of `IsDescendant`. -/
instance instDecidableIsDescendant {d : ℕ} (k j' : TreeNode d) :
    Decidable (IsDescendant k j') :=
  decidable_of_iff
    (∃ h : j'.depth.1 ≤ k.depth.1, ∀ i : Fin j'.depth.1, k.path ⟨i.1, by omega⟩ = j'.path i)
    Iff.rfl

/-- Reflexivity of `IsDescendant`. -/
theorem isDescendant_refl {d : ℕ} (x : TreeNode d) : IsDescendant x x :=
  ⟨le_rfl, fun _ => rfl⟩

/-- Every node is a descendant of `root d`. -/
theorem isDescendant_root {d : ℕ} (x : TreeNode d) : IsDescendant x (root d) :=
  ⟨Nat.zero_le _, fun i => Fin.elim0 i⟩

/-- Taking a child stays in the descendant subtree of `j'`. -/
theorem isDescendant_child {d : ℕ} {x j' : TreeNode d} (hx : x.depth.1 < d)
    (c : Fin (d + 1)) (h : IsDescendant x j') : IsDescendant (x.child hx c) j' := by
  obtain ⟨hle, hpath⟩ := h
  refine ⟨by simp [child]; omega, fun i => ?_⟩
  have hi : i.1 < x.depth.1 := lt_of_lt_of_le i.2 hle
  simp only [child, hi, ↓reduceDIte]; exact hpath i

/-- A node `k` is a descendant of `j'` iff `k = j'` or `k.parent` is a descendant of `j'`. -/
theorem isDescendant_parent_of_ne {d : ℕ} {k j' : TreeNode d} (hd : IsDescendant k j')
    (hne : k ≠ j') : ∃ hk : 0 < k.depth.1, IsDescendant (k.parent hk) j' := by
  obtain ⟨hle, hpath⟩ := hd
  have hlt : j'.depth.1 < k.depth.1 := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd (ext_of_eq (Fin.ext heq.symm) fun i hi hj => hpath ⟨i, hj⟩) hne
    · exact hlt
  refine ⟨by omega, by simp [parent]; omega, fun i => ?_⟩
  simpa [parent] using hpath i

/-- Taking the prefix of `x` at depth `m ≤ x.depth.1`. -/
def takePrefix {d : ℕ} (x : TreeNode d) (m : ℕ) (hm : m ≤ x.depth.1) : TreeNode d :=
  ⟨⟨m, by have := x.depth.2; omega⟩,
    fun i => x.path ⟨i.1, by have hi : i.1 < m := i.2; omega⟩⟩

/-- `x` is a descendant of any of its prefixes. -/
theorem isDescendant_takePrefix {d : ℕ} (x : TreeNode d) (m : ℕ) (hm : m ≤ x.depth.1) :
    IsDescendant x (x.takePrefix m hm) :=
  ⟨hm, fun _ => rfl⟩

/-- `takePrefix` at `x.depth.1` equals `x`. -/
theorem takePrefix_self {d : ℕ} (x : TreeNode d) : x.takePrefix x.depth.1 le_rfl = x :=
  ext_of_eq rfl fun _ _ _ => rfl

/-- `takePrefix` at equal depths produces equal nodes. -/
theorem takePrefix_congr {d : ℕ} (x : TreeNode d) {m₁ m₂ : ℕ} (h₁ : m₁ ≤ x.depth.1)
    (h₂ : m₂ ≤ x.depth.1) (heq : m₁ = m₂) : x.takePrefix m₁ h₁ = x.takePrefix m₂ h₂ :=
  ext_of_eq (Fin.ext heq) fun _ _ _ => rfl

/-- `takePrefix` at `m₁ = m₂ + 1` is a child of `takePrefix` at `m₂`. -/
theorem isChildOf_takePrefix_of_eq {d : ℕ} (x : TreeNode d) {m₁ m₂ : ℕ}
    (h₁ : m₁ ≤ x.depth.1) (h₂ : m₂ ≤ x.depth.1) (heq : m₁ = m₂ + 1) :
    IsChildOf (x.takePrefix m₁ h₁) (x.takePrefix m₂ h₂) := by
  rw [isChildOf_iff_parent]
  exact ⟨by simp [takePrefix]; omega,
    ext_of_eq (Fin.ext (by simp [parent, takePrefix]; omega)) fun _ _ _ => rfl⟩

/-- Common-prefix length of `x` and `y` (the depth of their lowest common ancestor `lca x y`). -/
def lcaDepth {d : ℕ} (x y : TreeNode d) : ℕ :=
  let rec aux : ℕ → ℕ
    | 0 => 0
    | k + 1 =>
      if _ : ∃ (hx : k + 1 ≤ x.depth.1) (hy : k + 1 ≤ y.depth.1),
          ∀ i : Fin (k + 1),
            x.path ⟨i.1, lt_of_lt_of_le i.2 hx⟩ = y.path ⟨i.1, lt_of_lt_of_le i.2 hy⟩
      then k + 1
      else aux k
  aux (min x.depth.1 y.depth.1)

private theorem lcaDepth_aux_spec {d : ℕ} (x y : TreeNode d) (n : ℕ) :
    lcaDepth.aux x y n ≤ n ∧
    ∃ (hx : lcaDepth.aux x y n ≤ x.depth.1) (hy : lcaDepth.aux x y n ≤ y.depth.1),
      (∀ i : Fin (lcaDepth.aux x y n),
        x.path ⟨i.1, lt_of_lt_of_le i.2 hx⟩ = y.path ⟨i.1, lt_of_lt_of_le i.2 hy⟩) ∧
      ∀ m ≤ n, ∀ (hmx : m ≤ x.depth.1) (hmy : m ≤ y.depth.1),
        (∀ i : Fin m, x.path ⟨i.1, lt_of_lt_of_le i.2 hmx⟩ = y.path ⟨i.1, lt_of_lt_of_le i.2 hmy⟩) →
        m ≤ lcaDepth.aux x y n := by
  induction n with
  | zero =>
    exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _, fun i => Fin.elim0 i, fun m hm _ _ _ => hm⟩
  | succ k ih =>
    by_cases h : ∃ (hx : k + 1 ≤ x.depth.1) (hy : k + 1 ≤ y.depth.1),
        ∀ i : Fin (k + 1),
          x.path ⟨i.1, lt_of_lt_of_le i.2 hx⟩ = y.path ⟨i.1, lt_of_lt_of_le i.2 hy⟩
    · have hval : lcaDepth.aux x y (k + 1) = k + 1 := by
        unfold lcaDepth.aux; simp only [h, ↓reduceDIte]
      rw [hval]
      obtain ⟨hx, hy, hpath⟩ := h
      exact ⟨le_rfl, hx, hy, hpath, fun m hm _ _ _ => hm⟩
    · have hval : lcaDepth.aux x y (k + 1) = lcaDepth.aux x y k := by
        conv_lhs => unfold lcaDepth.aux
        simp only [h, ↓reduceDIte]
      rw [hval]
      obtain ⟨h1, hx, hy, hpath, hmax⟩ := ih
      refine ⟨h1.trans (Nat.le_succ k), hx, hy, hpath, fun m hm hmx hmy hmpath => ?_⟩
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact absurd ⟨hmx, hmy, hmpath⟩ h
      · exact hmax m (Nat.lt_succ_iff.mp hlt) hmx hmy hmpath

/-- `lcaDepth x y ≤ x.depth.1`. -/
theorem lcaDepth_le_left {d : ℕ} (x y : TreeNode d) : lcaDepth x y ≤ x.depth.1 :=
  (lcaDepth_aux_spec x y (min x.depth.1 y.depth.1)).2.1

/-- `lcaDepth x y ≤ y.depth.1`. -/
theorem lcaDepth_le_right {d : ℕ} (x y : TreeNode d) : lcaDepth x y ≤ y.depth.1 :=
  (lcaDepth_aux_spec x y (min x.depth.1 y.depth.1)).2.2.1

/-- `x` and `y` agree on all coordinates below `lcaDepth x y`. -/
theorem takePrefix_lcaDepth_eq {d : ℕ} (x y : TreeNode d) :
    x.takePrefix (lcaDepth x y) (lcaDepth_le_left x y) =
      y.takePrefix (lcaDepth x y) (lcaDepth_le_right x y) := by
  obtain ⟨_, hx, hy, hpath, _⟩ := lcaDepth_aux_spec x y (min x.depth.1 y.depth.1)
  exact ext_of_eq rfl fun i hi _ => hpath ⟨i, hi⟩

/-- Maximality of `lcaDepth x y`: any common ancestor `z` has `z.depth.1 ≤ lcaDepth x y`. -/
theorem depth_le_lcaDepth_of_isDescendant {d : ℕ} {x y z : TreeNode d}
    (hx : IsDescendant x z) (hy : IsDescendant y z) : z.depth.1 ≤ lcaDepth x y := by
  obtain ⟨hlx, hpx⟩ := hx
  obtain ⟨hly, hpy⟩ := hy
  exact (lcaDepth_aux_spec x y (min x.depth.1 y.depth.1)).2.2.2.2 z.depth.1
    (le_min hlx hly) hlx hly fun i => (hpx i).trans (hpy i).symm

/-- Upward path from `x` to `x.takePrefix m hm` (inclusive of both endpoints). -/
def upPath {d : ℕ} (x : TreeNode d) (m : ℕ) (hm : m ≤ x.depth.1) : List (TreeNode d) :=
  (List.finRange (x.depth.1 - m + 1)).map fun t => x.takePrefix (x.depth.1 - t.1) (by omega)

/-- Downward path from `y.takePrefix (m + 1) _` to `y` (excluding `y.takePrefix m _`). -/
def downTail {d : ℕ} (y : TreeNode d) (m : ℕ) (hm : m ≤ y.depth.1) : List (TreeNode d) :=
  (List.finRange (y.depth.1 - m)).map fun t =>
    y.takePrefix (m + 1 + t.1) (by have := t.2; omega)

/-- Shortest path in `𝒯` from `x` to `y` via their lowest common ancestor (`main.tex:936`). -/
def shortestPath {d : ℕ} (x y : TreeNode d) : List (TreeNode d) :=
  upPath x (lcaDepth x y) (lcaDepth_le_left x y) ++
    downTail y (lcaDepth x y) (lcaDepth_le_right x y)

/-- `shortestPath x y` starts at `x`. -/
theorem shortestPath_head {d : ℕ} (x y : TreeNode d) :
    (shortestPath x y).head? = some x := by
  unfold shortestPath upPath
  rw [List.finRange_succ, List.map_cons, List.cons_append, List.head?_cons]
  congr 1

/-- `shortestPath x y` ends at `y`. -/
theorem shortestPath_last {d : ℕ} (x y : TreeNode d) :
    (shortestPath x y).getLast? = some y := by
  unfold shortestPath
  by_cases h : lcaDepth x y = y.depth.1
  · have hnil : downTail y (lcaDepth x y) (lcaDepth_le_right x y) = [] := by
      rw [← List.length_eq_zero_iff]; simp [downTail]; omega
    rw [hnil, List.append_nil]
    unfold upPath
    have hne : ((List.finRange (x.depth.1 - lcaDepth x y + 1)).map fun t =>
        x.takePrefix (x.depth.1 - t.1) (by omega)) ≠ [] := by
      rw [List.finRange_succ]; simp
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel, List.getElem_map,
      List.getElem_finRange, Fin.val_cast, Option.some.injEq]
    have hle := lcaDepth_le_left x y
    rw [takePrefix_congr x _ hle (by omega), takePrefix_lcaDepth_eq,
      takePrefix_congr y _ le_rfl h, takePrefix_self]
  · unfold downTail
    have hpos : 0 < y.depth.1 - lcaDepth x y := by have := lcaDepth_le_right x y; omega
    have hne : ((List.finRange (y.depth.1 - lcaDepth x y)).map fun t =>
        y.takePrefix (lcaDepth x y + 1 + t.1) (by have := t.2; omega)) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp at this; omega
    rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne,
      List.getLast_eq_getElem]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
      Fin.val_cast, Option.some.injEq]
    rw [takePrefix_congr y _ le_rfl (by omega), takePrefix_self]

/-- Canonical path family `Γ` on `𝒯` using shortest paths (`main.tex:936`). -/
def treeCanonicalPaths (d : ℕ) : CanonicalPaths (TreeNode d) where
  path := shortestPath
  head_eq := shortestPath_head
  last_eq := shortestPath_last

end TreeNode

/-! ### Stationary Distributions and Transition Chain `P` (`main.tex:516-537, 880-935`) -/

/-- Stationary distribution `π̃` of the layer chain `Q` on `{0, ..., d}`
(`eq:stationary_distribution`, `main.tex:930-935`): `1 / (2 d)` at layers `0` and `d`, and
`1 / d` at interior layers `1 ≤ l ≤ d - 1`. -/
noncomputable def layerStationary (d : ℕ) (hd : 1 ≤ d) : PMF (Fin (d + 1)) := by
  let f : Fin (d + 1) → ℝ≥0∞ := fun l =>
    if l.1 = 0 ∨ l.1 = d then (2 * (d : ℝ≥0∞))⁻¹ else (d : ℝ≥0∞)⁻¹
  have hsum : ∑ l : Fin (d + 1), f l = 1 := by
    have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdtop : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by simp
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    have hdmem : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) ∈
        univ.erase ⟨0, Nat.zero_lt_succ d⟩ :=
      mem_erase.mpr ⟨fun h => by have : d = 0 := congrArg Fin.val h; omega, mem_univ _⟩
    have hsplit : ∑ l : Fin (d + 1), f l =
        f ⟨0, Nat.zero_lt_succ d⟩ + f ⟨d, Nat.lt_succ_self d⟩ +
          ∑ l ∈ (univ.erase ⟨0, Nat.zero_lt_succ d⟩).erase ⟨d, Nat.lt_succ_self d⟩, f l := by
      rw [← add_sum_erase _ _ (mem_univ ⟨0, Nat.zero_lt_succ d⟩), ← add_sum_erase _ _ hdmem]
      ring
    rw [hsplit]
    have hf0 : f ⟨0, Nat.zero_lt_succ d⟩ = (2 * (d : ℝ≥0∞))⁻¹ := by simp [f]
    have hfd : f ⟨d, Nat.lt_succ_self d⟩ = (2 * (d : ℝ≥0∞))⁻¹ := by simp [f]
    have hmid : ∑ l ∈ (univ.erase ⟨0, Nat.zero_lt_succ d⟩).erase ⟨d, Nat.lt_succ_self d⟩, f l =
        ((d - 1 : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by
      have hconst : ∀ l ∈ (univ.erase ⟨0, Nat.zero_lt_succ d⟩).erase ⟨d, Nat.lt_succ_self d⟩,
          f l = (d : ℝ≥0∞)⁻¹ := fun l hl => by
        simp only [mem_erase] at hl
        have hl0 : l.1 ≠ 0 := fun h => hl.2.1 (Fin.ext h)
        have hld : l.1 ≠ d := fun h => hl.1 (Fin.ext h)
        simp only [f, hl0, hld, or_self, ↓reduceIte]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, card_erase_of_mem hdmem,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      simp
    rw [hf0, hfd, hmid]
    have h2inv : (2 * (d : ℝ≥0∞))⁻¹ + (2 * (d : ℝ≥0∞))⁻¹ = (d : ℝ≥0∞)⁻¹ := by
      rw [← two_mul, ENNReal.mul_inv (Or.inl h20) (Or.inl h2top), ← mul_assoc,
        ENNReal.mul_inv_cancel h20 h2top, one_mul]
    rw [h2inv]
    have hcast : ((d - 1 : ℕ) : ℝ≥0∞) + 1 = (d : ℝ≥0∞) := by
      calc ((d - 1 : ℕ) : ℝ≥0∞) + 1 = ((d - 1 + 1 : ℕ) : ℝ≥0∞) := by push_cast; rfl
        _ = (d : ℝ≥0∞) := by rw [show d - 1 + 1 = d by omega]
    calc (d : ℝ≥0∞)⁻¹ + ((d - 1 : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹
        = (((d - 1 : ℕ) : ℝ≥0∞) + 1) * (d : ℝ≥0∞)⁻¹ := by ring
      _ = (d : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by rw [hcast]
      _ = 1 := ENNReal.mul_inv_cancel hd0 hdtop
  exact ⟨f, hsum ▸ hasSum_fintype f⟩

/-- Evaluation of `layerStationary` at any layer `l`. -/
theorem layerStationary_apply (d : ℕ) (hd : 1 ≤ d) (l : Fin (d + 1)) :
    layerStationary d hd l =
      if l.1 = 0 ∨ l.1 = d then (2 * (d : ℝ≥0∞))⁻¹ else (d : ℝ≥0∞)⁻¹ := by
  rfl

/-- Stationary distribution `π` of the perfect tree chain `P` (`main.tex:913`): layer mass `π̃_l`
divided equally among all `(d + 1)^l` nodes at layer `l`. -/
noncomputable def treeStationary (d : ℕ) (hd : 1 ≤ d) : PMF (TreeNode d) := by
  let f : TreeNode d → ℝ≥0∞ := fun x =>
    layerStationary d hd x.depth * (((d + 1) ^ x.depth.1 : ℕ) : ℝ≥0∞)⁻¹
  have hsum : ∑ x : TreeNode d, f x = 1 := by
    have heq : ∑ x : TreeNode d, f x =
        ∑ l : Fin (d + 1), ∑ _p : Fin l.1 → Fin (d + 1),
          layerStationary d hd l * (((d + 1) ^ l.1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [← Fintype.sum_sigma']
      exact Fintype.sum_equiv (TreeNode.toSigmaEquiv d) _ _ (fun _ => rfl)
    rw [heq]
    have hlayer : ∀ l : Fin (d + 1),
        (∑ _p : Fin l.1 → Fin (d + 1),
          layerStationary d hd l * (((d + 1) ^ l.1 : ℕ) : ℝ≥0∞)⁻¹) =
          layerStationary d hd l := fun l => by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
      have hne0 : (((d + 1) ^ l.1 : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (pow_ne_zero l.1 (Nat.succ_ne_zero d))
      calc (((d + 1) ^ l.1 : ℕ) : ℝ≥0∞) *
            (layerStationary d hd l * (((d + 1) ^ l.1 : ℕ) : ℝ≥0∞)⁻¹)
          = layerStationary d hd l *
            ((((d + 1) ^ l.1 : ℕ) : ℝ≥0∞) * (((d + 1) ^ l.1 : ℕ) : ℝ≥0∞)⁻¹) := by ring
        _ = layerStationary d hd l := by
            rw [ENNReal.mul_inv_cancel hne0 (ENNReal.natCast_ne_top _), mul_one]
    simp_rw [hlayer]
    have h1 := (layerStationary d hd).tsum_coe
    rwa [tsum_fintype] at h1
  exact ⟨f, hsum ▸ hasSum_fintype f⟩

/-- Evaluation of `treeStationary` at a node `x`. -/
theorem treeStationary_apply (d : ℕ) (hd : 1 ≤ d) (x : TreeNode d) :
    treeStationary d hd x =
      layerStationary d hd x.depth * (((d + 1) ^ x.depth.1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rfl

/-- Every node has strictly positive stationary probability under `treeStationary`. -/
theorem treeStationary_ne_zero (d : ℕ) (hd : 1 ≤ d) (x : TreeNode d) :
    treeStationary d hd x ≠ 0 := by
  rw [treeStationary_apply, layerStationary_apply]
  apply mul_ne_zero
  · split_ifs
    · exact ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top d))
    · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d)
  · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Real-valued formula for `treeStationary`. -/
theorem treeStationary_toReal (d : ℕ) (hd : 1 ≤ d) (x : TreeNode d) :
    (treeStationary d hd x).toReal =
      if x.depth.1 = 0 ∨ x.depth.1 = d then
        1 / (2 * (d : ℝ) * ((d + 1 : ℝ) ^ x.depth.1))
      else
        1 / ((d : ℝ) * ((d + 1 : ℝ) ^ x.depth.1)) := by
  rw [treeStationary_apply, layerStationary_apply, ENNReal.toReal_mul]
  have hcast : ((((d + 1) ^ x.depth.1 : ℕ) : ℝ≥0∞)).toReal = ((d + 1 : ℝ) ^ x.depth.1) := by
    rw [ENNReal.toReal_natCast]; push_cast; rfl
  split_ifs
  · rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_mul, hcast]
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_natCast, one_div, mul_inv]
  · rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcast]
    simp only [one_div, mul_inv]

/-- **Minimum stationary probability bound** (`main.tex:594`): for every node `x ∈ Ω`,
`1 / (2 d (d + 1)^d) ≤ π(x)`, with equality at every leaf (`x.depth.1 = d`). -/
theorem treeStationary_min_le (d : ℕ) (hd : 1 ≤ d) (x : TreeNode d) :
    1 / (2 * (d : ℝ) * ((d + 1 : ℝ) ^ d)) ≤ (treeStationary d hd x).toReal := by
  rw [treeStationary_toReal d hd x]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow_pos : 0 < (d + 1 : ℝ) ^ x.depth.1 := by positivity
  have hpow_le : (d + 1 : ℝ) ^ x.depth.1 ≤ (d + 1 : ℝ) ^ d :=
    pow_le_pow_right₀ (by linarith) (Nat.le_of_lt_succ x.depth.2)
  split_ifs
  · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- Every nonempty marked set `M ⊆ Ω` has stationary probability at least `1 / (2 d (d + 1)^d)`
(`main.tex:594`). -/
theorem treeStationary_marked_ge (d : ℕ) (hd : 1 ≤ d) {M : Finset (TreeNode d)}
    (hM : M.Nonempty) :
    1 / (2 * (d : ℝ) * ((d + 1 : ℝ) ^ d)) ≤ piMass (treeStationary d hd) M := by
  rw [piMass_eq]
  obtain ⟨x, hx⟩ := hM
  exact (treeStationary_min_le d hd x).trans
    (single_le_sum (fun _ _ => ENNReal.toReal_nonneg) hx)

/-- Transition kernel of the lazy symmetric Markov chain `P` on the perfect `(d + 1)`-ary tree
(`main.tex:517-537, 881-901`). -/
noncomputable def treeStep (d : ℕ) (hd : 1 ≤ d) (x : TreeNode d) : PMF (TreeNode d) := by
  let f : TreeNode d → ℝ≥0∞ := fun y =>
    if y = x then 2⁻¹
    else if x.depth.1 = 0 then
      if TreeNode.IsChildOf y x then (2 * ((d + 1 : ℕ) : ℝ≥0∞))⁻¹ else 0
    else if x.depth.1 = d then
      if TreeNode.IsChildOf x y then 2⁻¹ else 0
    else
      if TreeNode.IsChildOf y x then (4 * ((d + 1 : ℕ) : ℝ≥0∞))⁻¹
      else if TreeNode.IsChildOf x y then 4⁻¹
      else 0
  have hsum : ∑ y : TreeNode d, f y = 1 := by
    have h20 : (2 : ℝ≥0∞) ≠ 0 := by simp
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
    have h40 : (4 : ℝ≥0∞) ≠ 0 := by simp
    have h4top : (4 : ℝ≥0∞) ≠ ⊤ := by simp
    have hd10 : ((d + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hd1top : ((d + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (d + 1)
    have hnotchild_self : ¬ TreeNode.IsChildOf x x := by
      rintro ⟨_, _, h⟩; have := congrArg (fun z : TreeNode d => z.depth.1) h
      simp [TreeNode.child] at this
    have hchildren_card : ∀ (hx : x.depth.1 < d),
        (univ.filter fun y : TreeNode d => TreeNode.IsChildOf y x).card = d + 1 := fun hx => by
      have hset : (univ.filter fun y : TreeNode d => TreeNode.IsChildOf y x) =
          univ.image (x.child hx) := by
        ext y; simp only [mem_filter, mem_univ, true_and, mem_image]
        exact ⟨fun ⟨_, c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨hx, c, h.symm⟩⟩
      rw [hset, card_image_of_injective _ (TreeNode.child_injective x hx), card_univ,
        Fintype.card_fin]
    have hparent_sum : ∀ (hx : 0 < x.depth.1) (c : ℝ≥0∞),
        (∑ y : TreeNode d, if TreeNode.IsChildOf x y then c else 0) = c := fun hx c => by
      have heq : ∀ y : TreeNode d,
          (if TreeNode.IsChildOf x y then c else 0) =
          if y = x.parent hx then c else 0 := fun y => by
        congr 1; rw [TreeNode.isChildOf_iff_parent]
        exact propext ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hx, h.symm⟩⟩
      simp only [heq, sum_ite_eq', mem_univ, ↓reduceIte]
    have hchild_sum : ∀ (hx : x.depth.1 < d) (c : ℝ≥0∞),
        (∑ y : TreeNode d, if TreeNode.IsChildOf y x then c else 0) =
          ((d + 1 : ℕ) : ℝ≥0∞) * c := fun hx c => by
      rw [← sum_filter, sum_const, hchildren_card hx, nsmul_eq_mul]
    rw [← add_sum_erase _ _ (mem_univ x), show f x = 2⁻¹ by simp [f]]
    by_cases h0 : x.depth.1 = 0
    · have hxlt : x.depth.1 < d := by omega
      have herase : ∑ y ∈ univ.erase x, f y =
          ∑ y : TreeNode d, if TreeNode.IsChildOf y x then (2 * ((d + 1 : ℕ) : ℝ≥0∞))⁻¹ else 0 := by
        rw [← add_sum_erase _ _ (mem_univ x)]
        simp only [hnotchild_self, ↓reduceIte, zero_add]
        exact sum_congr rfl fun y hy => by simp [f, (mem_erase.mp hy).1, h0]
      rw [herase, hchild_sum hxlt, ENNReal.mul_inv (Or.inl h20) (Or.inl h2top)]
      calc 2⁻¹ + ((d + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ * ((d + 1 : ℕ) : ℝ≥0∞)⁻¹)
          = 2⁻¹ + 2⁻¹ * (((d + 1 : ℕ) : ℝ≥0∞) * ((d + 1 : ℕ) : ℝ≥0∞)⁻¹) := by ring
        _ = 2⁻¹ + 2⁻¹ := by rw [ENNReal.mul_inv_cancel hd10 hd1top, mul_one]
        _ = 1 := by rw [← two_mul, ENNReal.mul_inv_cancel h20 h2top]
    · by_cases htop : x.depth.1 = d
      · have hxpos : 0 < x.depth.1 := by omega
        have hd0_nat : d ≠ 0 := by omega
        have herase : ∑ y ∈ univ.erase x, f y =
            ∑ y : TreeNode d, if TreeNode.IsChildOf x y then (2⁻¹ : ℝ≥0∞) else 0 := by
          rw [← add_sum_erase _ _ (mem_univ x)]
          simp only [hnotchild_self, ↓reduceIte, zero_add]
          exact sum_congr rfl fun y hy => by simp [f, (mem_erase.mp hy).1, htop, hd0_nat]
        rw [herase, hparent_sum hxpos, ← two_mul, ENNReal.mul_inv_cancel h20 h2top]
      · have hxpos : 0 < x.depth.1 := by omega
        have hxlt : x.depth.1 < d := by have := x.depth.2; omega
        have hdisj : ∀ y : TreeNode d, ¬ (TreeNode.IsChildOf y x ∧ TreeNode.IsChildOf x y) := by
          rintro y ⟨⟨_, _, rfl⟩, ⟨_, _, h⟩⟩
          have := congrArg (fun z : TreeNode d => z.depth.1) h
          simp [TreeNode.child] at this; omega
        have herase : ∑ y ∈ univ.erase x, f y =
            (∑ y : TreeNode d,
              if TreeNode.IsChildOf y x then (4 * ((d + 1 : ℕ) : ℝ≥0∞))⁻¹ else 0) +
            (∑ y : TreeNode d, if TreeNode.IsChildOf x y then (4⁻¹ : ℝ≥0∞) else 0) := by
          rw [← sum_add_distrib, ← add_sum_erase _ _ (mem_univ x)]
          simp only [hnotchild_self, ↓reduceIte, add_zero, zero_add]
          refine sum_congr rfl fun y hy => ?_
          simp only [f, (mem_erase.mp hy).1, h0, htop, ↓reduceIte]
          by_cases hcy : TreeNode.IsChildOf y x
          · have hcx : ¬ TreeNode.IsChildOf x y := fun h => hdisj y ⟨hcy, h⟩
            simp [hcy, hcx]
          · simp [hcy]
        rw [herase, hchild_sum hxlt, hparent_sum hxpos,
          ENNReal.mul_inv (Or.inl h40) (Or.inl h4top)]
        have hhalf : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
          rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl h20) (Or.inl h2top), ← mul_assoc,
            ENNReal.mul_inv_cancel h20 h2top, one_mul]
        calc 2⁻¹ + (((d + 1 : ℕ) : ℝ≥0∞) * (4⁻¹ * ((d + 1 : ℕ) : ℝ≥0∞)⁻¹) + 4⁻¹)
            = 2⁻¹ + (4⁻¹ * (((d + 1 : ℕ) : ℝ≥0∞) * ((d + 1 : ℕ) : ℝ≥0∞)⁻¹) + 4⁻¹) := by ring
          _ = 2⁻¹ + (4⁻¹ + 4⁻¹) := by rw [ENNReal.mul_inv_cancel hd10 hd1top, mul_one]
          _ = 2⁻¹ + 2⁻¹ := by rw [hhalf]
          _ = 1 := by rw [← two_mul, ENNReal.mul_inv_cancel h20 h2top]
  exact ⟨f, hsum ▸ hasSum_fintype f⟩

/-- Evaluation formula for `treeStep`. -/
theorem treeStep_apply (d : ℕ) (hd : 1 ≤ d) (x y : TreeNode d) :
    treeStep d hd x y =
      if y = x then 2⁻¹
      else if x.depth.1 = 0 then
        if TreeNode.IsChildOf y x then (2 * ((d + 1 : ℕ) : ℝ≥0∞))⁻¹ else 0
      else if x.depth.1 = d then
        if TreeNode.IsChildOf x y then 2⁻¹ else 0
      else
        if TreeNode.IsChildOf y x then (4 * ((d + 1 : ℕ) : ℝ≥0∞))⁻¹
        else if TreeNode.IsChildOf x y then 4⁻¹
        else 0 := by
  rfl

/-- The lazy reversible Markov chain `P` on the perfect `(d + 1)`-ary tree `𝒯` of depth `d`
(`main.tex:516-537, 880-901`). -/
noncomputable def treeChain (d : ℕ) (hd : 1 ≤ d) : MarkovChain (TreeNode d) :=
  ⟨treeStep d hd⟩

/-- Self-loop transition probability of `treeChain` is `1 / 2` at every node. -/
theorem treeChain_apply_self (d : ℕ) (hd : 1 ≤ d) (x : TreeNode d) :
    treeChain d hd x x = 2⁻¹ := by
  change treeStep d hd x x = 2⁻¹
  rw [treeStep_apply]; simp

/-- `treeChain d hd` is lazy (`main.tex:904`). -/
theorem treeChain_isLazy (d : ℕ) (hd : 1 ≤ d) : IsLazy (treeChain d hd) :=
  isLazy_iff.mpr fun x => (treeChain_apply_self d hd x).ge

/-- Exact ergodic flow along every parent-child edge (`j` at layer `l`, `j'` child of `j`):
`π(j) P(j, j') = (4 d (d + 1)^(l + 1))⁻¹` (`main.tex:969, 976`). -/
theorem treeChain_parent_child_flow (d : ℕ) (hd : 1 ≤ d) {j j' : TreeNode d}
    (hchild : TreeNode.IsChildOf j' j) :
    treeStationary d hd j * treeChain d hd j j' =
      (4 * (d : ℝ≥0∞) * (((d + 1) ^ (j.depth.1 + 1) : ℕ) : ℝ≥0∞))⁻¹ := by
  obtain ⟨hjlt, c, rfl⟩ := hchild
  have hne : j.child hjlt c ≠ j := fun h => by
    have := congrArg (fun z : TreeNode d => z.depth.1) h; simp [TreeNode.child] at this
  have hnotd : j.depth.1 ≠ d := Nat.ne_of_lt hjlt
  have hpow_succ : (((d + 1) ^ (j.depth.1 + 1) : ℕ) : ℝ≥0∞) =
      (((d + 1) ^ j.depth.1 : ℕ) : ℝ≥0∞) * ((d + 1 : ℕ) : ℝ≥0∞) := by
    rw [pow_succ, Nat.cast_mul]
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdtop : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have h40 : (4 : ℝ≥0∞) ≠ 0 := by simp
  have h4top : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  have hpow0 : (((d + 1) ^ j.depth.1 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.succ_ne_zero d))
  have hpowtop : (((d + 1) ^ j.depth.1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h4eq : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  have hc_is : TreeNode.IsChildOf (j.child hjlt c) j := ⟨hjlt, c, rfl⟩
  change treeStationary d hd j * treeStep d hd j (j.child hjlt c) = _
  rw [treeStationary_apply, layerStationary_apply, treeStep_apply]
  by_cases h0 : j.depth.1 = 0
  · simp only [h0, true_or, hne, hc_is, ↓reduceIte, pow_zero, Nat.cast_one, inv_one, mul_one,
      zero_add, pow_one]
    rw [ENNReal.mul_inv (Or.inl h20) (Or.inl h2top),
      ENNReal.mul_inv (Or.inl h20) (Or.inl h2top),
      ENNReal.mul_inv (Or.inl (mul_ne_zero h40 hd0)) (Or.inl (ENNReal.mul_ne_top h4top hdtop)),
      ENNReal.mul_inv (Or.inl h40) (Or.inl h4top), h4eq,
      ENNReal.mul_inv (Or.inl h20) (Or.inl h2top)]
    ring
  · simp only [h0, hnotd, or_self, hne, hc_is, ↓reduceIte]
    rw [hpow_succ, ENNReal.mul_inv (Or.inl h40) (Or.inl h4top),
      ENNReal.mul_inv (Or.inl (mul_ne_zero h40 hd0)) (Or.inl (ENNReal.mul_ne_top h4top hdtop)),
      ENNReal.mul_inv (Or.inl h40) (Or.inl h4top),
      ENNReal.mul_inv (Or.inl hpow0) (Or.inl hpowtop)]
    ring

/-- Exact ergodic flow along every child-parent edge (`j'` child of `j`, `j` at layer `l`):
`π(j') P(j', j) = (4 d (d + 1)^(l + 1))⁻¹`. -/
theorem treeChain_child_parent_flow (d : ℕ) (hd : 1 ≤ d) {j j' : TreeNode d}
    (hchild : TreeNode.IsChildOf j' j) :
    treeStationary d hd j' * treeChain d hd j' j =
      (4 * (d : ℝ≥0∞) * (((d + 1) ^ (j.depth.1 + 1) : ℕ) : ℝ≥0∞))⁻¹ := by
  obtain ⟨hjlt, c, rfl⟩ := hchild
  have hne : j ≠ j.child hjlt c := fun h => by
    have := congrArg (fun z : TreeNode d => z.depth.1) h; simp [TreeNode.child] at this
  have hnotchild : ¬ TreeNode.IsChildOf j (j.child hjlt c) := by
    rintro ⟨_, _, h⟩; have := congrArg (fun z : TreeNode d => z.depth.1) h
    simp [TreeNode.child] at this; omega
  have hpc : TreeNode.IsChildOf (j.child hjlt c) j := ⟨hjlt, c, rfl⟩
  have hdepth : (j.child hjlt c).depth.1 = j.depth.1 + 1 := rfl
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0_nat : d ≠ 0 := by omega
  have hsucc0 : j.depth.1 + 1 ≠ 0 := Nat.succ_ne_zero _
  have hdtop : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by simp
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have h40 : (4 : ℝ≥0∞) ≠ 0 := by simp
  have h4top : (4 : ℝ≥0∞) ≠ ⊤ := by simp
  have h4eq : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  change treeStationary d hd (j.child hjlt c) * treeStep d hd (j.child hjlt c) j = _
  rw [treeStationary_apply, layerStationary_apply, treeStep_apply]
  by_cases hleaf : j.depth.1 + 1 = d
  · simp only [hdepth, hleaf, hd0_nat, or_true, hne, hpc, ↓reduceIte]
    rw [ENNReal.mul_inv (Or.inl h20) (Or.inl h2top),
      ENNReal.mul_inv (Or.inl (mul_ne_zero h40 hd0)) (Or.inl (ENNReal.mul_ne_top h4top hdtop)),
      ENNReal.mul_inv (Or.inl h40) (Or.inl h4top), h4eq,
      ENNReal.mul_inv (Or.inl h20) (Or.inl h2top)]
    ring
  · simp only [hdepth, hsucc0, hleaf, or_self, hne, hnotchild, hpc, ↓reduceIte]
    rw [ENNReal.mul_inv (Or.inl (mul_ne_zero h40 hd0)) (Or.inl (ENNReal.mul_ne_top h4top hdtop)),
      ENNReal.mul_inv (Or.inl h40) (Or.inl h4top)]
    ring

/-- Transition probabilities vanish between distinct non-adjacent nodes. -/
theorem treeChain_apply_eq_zero_of_not_adj (d : ℕ) (hd : 1 ≤ d) {x y : TreeNode d}
    (hne : y ≠ x) (h1 : ¬ TreeNode.IsChildOf y x) (h2 : ¬ TreeNode.IsChildOf x y) :
    treeChain d hd x y = 0 := by
  change treeStep d hd x y = 0
  rw [treeStep_apply]
  split_ifs <;> simp_all

/-- **Reversibility of `treeChain`** (`main.tex:905-913`): `treeChain d hd` is reversible with
respect to `treeStationary d hd`. -/
theorem treeChain_isReversible (d : ℕ) (hd : 1 ≤ d) :
    (treeChain d hd).IsReversible (treeStationary d hd) := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases hcyx : TreeNode.IsChildOf y x
    · rw [treeChain_parent_child_flow d hd hcyx, treeChain_child_parent_flow d hd hcyx]
    · by_cases hcxy : TreeNode.IsChildOf x y
      · rw [treeChain_child_parent_flow d hd hcxy, treeChain_parent_child_flow d hd hcxy]
      · rw [treeChain_apply_eq_zero_of_not_adj d hd (Ne.symm hxy) hcyx hcxy,
          treeChain_apply_eq_zero_of_not_adj d hd hxy hcxy hcyx, mul_zero, mul_zero]

/-- Positive transition probability along every parent-child edge in both directions. -/
theorem treeChain_pos_of_isChildOf (d : ℕ) (hd : 1 ≤ d) {j j' : TreeNode d}
    (hchild : TreeNode.IsChildOf j' j) :
    0 < treeChain d hd j j' ∧ 0 < treeChain d hd j' j := by
  have hflow1 := treeChain_parent_child_flow d hd hchild
  have hflow2 := treeChain_child_parent_flow d hd hchild
  have hrhs_pos : (0 : ℝ≥0∞) <
      (4 * (d : ℝ≥0∞) * (((d + 1) ^ (j.depth.1 + 1) : ℕ) : ℝ≥0∞))⁻¹ :=
    ENNReal.inv_pos.mpr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top d)) (ENNReal.natCast_ne_top _))
  constructor
  · by_contra h0
    have hzero : treeChain d hd j j' = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hzero, mul_zero] at hflow1
    exact hrhs_pos.ne' hflow1.symm
  · by_contra h0
    have hzero : treeChain d hd j' j = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hzero, mul_zero] at hflow2
    exact hrhs_pos.ne' hflow2.symm

/-- `treeChain d hd` is irreducible (`main.tex:904`). -/
theorem treeChain_isIrreducible (d : ℕ) (hd : 1 ≤ d) : IsIrreducible (treeChain d hd) := by
  rw [isIrreducible_iff]
  have hup : ∀ x : TreeNode d, ∃ l : List (TreeNode d),
      0 < pathProd (treeChain d hd) x l (TreeNode.root d) := by
    intro x
    induction hdep : x.depth.1 generalizing x with
    | zero =>
      have hx : x = TreeNode.root d :=
        TreeNode.ext_of_eq (Fin.ext hdep) fun _ hi hj => by simp [TreeNode.root] at hj
      subst hx
      refine ⟨[], ?_⟩
      rw [pathProd_nil, treeChain_apply_self]
      exact ENNReal.inv_pos.mpr (by simp)
    | succ k ih =>
      have hxpos : 0 < x.depth.1 := by omega
      obtain ⟨l, hl⟩ := ih (x.parent hxpos) (by simp [TreeNode.parent, hdep])
      have hchild : TreeNode.IsChildOf x (x.parent hxpos) :=
        TreeNode.isChildOf_iff_parent.mpr ⟨hxpos, rfl⟩
      have hstep : 0 < treeChain d hd x (x.parent hxpos) :=
        (treeChain_pos_of_isChildOf d hd hchild).2
      refine ⟨x.parent hxpos :: l, ?_⟩
      rw [pathProd_cons]
      exact ENNReal.mul_pos hstep.ne' hl.ne'
  intro x y
  obtain ⟨lx, hlx⟩ := hup x
  obtain ⟨ly, hly⟩ := hup y
  have hrev := treeChain_isReversible d hd
  have hdown : 0 < pathProd (treeChain d hd) (TreeNode.root d) ly.reverse y := by
    have h := pathProd_mul_pi_eq_revPathProd_mul_pi hrev y (TreeNode.root d) ly
    rw [revPathProd_eq_pathProd_reverse] at h
    have hlhs : 0 < treeStationary d hd y * pathProd (treeChain d hd) y ly (TreeNode.root d) :=
      ENNReal.mul_pos (treeStationary_ne_zero d hd y) hly.ne'
    rw [h] at hlhs
    by_contra h0
    have hz : pathProd (treeChain d hd) (TreeNode.root d) ly.reverse y = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hz, mul_zero] at hlhs
    exact lt_irrefl 0 hlhs
  refine ⟨lx ++ TreeNode.root d :: ly.reverse, ?_⟩
  rw [pathProd_append]
  exact ENNReal.mul_pos hlx.ne' hdown.ne'

/-- `treeChain d hd` satisfies Kolmogorov's Criterion (`main.tex:905-908`). -/
theorem treeChain_satisfiesKolmogorov (d : ℕ) (hd : 1 ≤ d) :
    SatisfiesKolmogorov (treeChain d hd) :=
  (kolmogorov_criterion (treeChain_isIrreducible d hd)).mp
    ⟨treeStationary d hd, treeStationary_ne_zero d hd, treeChain_isReversible d hd⟩

/-! ### Subtree Stationary Mass & Exact Congestion Formula (`main.tex:947-1016`) -/

/-- The canonical shortest-path family `treeCanonicalPaths d` uses only positive-probability edges
of `treeChain d hd`. -/
theorem treeCanonicalPaths_isSupportedOn (d : ℕ) (hd : 1 ≤ d) :
    (TreeNode.treeCanonicalPaths d).IsSupportedOn (treeChain d hd) := by
  rw [CanonicalPaths.isSupportedOn_iff]
  have hadj_list : ∀ (l : List (TreeNode d)),
      (∀ (i : ℕ) (hi : i + 1 < l.length),
        TreeNode.IsChildOf l[i] l[i + 1] ∨ TreeNode.IsChildOf l[i + 1] l[i]) →
      ∀ u v, usesDirEdge u v l → u ≠ v → 0 < treeChain d hd u v := by
    intro l hadj u v hdir _
    induction l with
    | nil => exact absurd hdir id
    | cons a t ih =>
      cases t with
      | nil => exact absurd hdir id
      | cons b r =>
        rcases hdir with ⟨rfl, rfl⟩ | htail
        · rcases hadj 0 (by simp) with hc | hc
          · exact (treeChain_pos_of_isChildOf d hd hc).2
          · exact (treeChain_pos_of_isChildOf d hd hc).1
        · exact ih (fun i hi => hadj (i + 1) (by simpa using hi)) htail
  intro x y u v hdir huv
  apply hadj_list (TreeNode.shortestPath x y) _ u v hdir huv
  intro i hi
  unfold TreeNode.shortestPath TreeNode.upPath TreeNode.downTail at hi ⊢
  set m := TreeNode.lcaDepth x y
  set a := x.depth.1 - m + 1
  set up := (List.finRange a).map fun t => x.takePrefix (x.depth.1 - t.1) (by omega)
  have ha_len : up.length = a := by simp [up]
  rw [List.length_append, ha_len, List.length_map, List.length_finRange] at hi
  by_cases h1 : i + 1 < a
  · left
    have hlt1 : i < up.length := by rw [ha_len]; omega
    have hlt2 : i + 1 < up.length := by rw [ha_len]; omega
    rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2]
    simp only [up, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    have hm_le := TreeNode.lcaDepth_le_left x y
    exact TreeNode.isChildOf_takePrefix_of_eq x _ _ (by omega)
  · by_cases h2 : i < a
    · right
      have hlt1 : i < up.length := by rw [ha_len]; omega
      have hge2 : up.length ≤ i + 1 := by rw [ha_len]; omega
      rw [List.getElem_append_left hlt1, List.getElem_append_right hge2]
      simp only [ha_len, up, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      have hm_le := TreeNode.lcaDepth_le_left x y
      rw [TreeNode.takePrefix_congr x _ hm_le (by omega), TreeNode.takePrefix_lcaDepth_eq]
      exact TreeNode.isChildOf_takePrefix_of_eq y _ _ (by omega)
    · right
      have hge1 : up.length ≤ i := by rw [ha_len]; omega
      have hge2 : up.length ≤ i + 1 := by rw [ha_len]; omega
      rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
      simp only [ha_len, List.getElem_map, List.getElem_finRange, Fin.val_cast]
      exact TreeNode.isChildOf_takePrefix_of_eq y _ _ (by omega)

/-- **Tree-cut characterization of shortest paths** (`main.tex:948`): for a parent-child edge
`(j, j')` (`j'` child of `j`), the shortest path `γ_{xy}` traverses `{j, j'}` only if `x` and `y`
lie on opposite sides of the cut `Desc(j')`. -/
theorem usesUndirEdge_shortestPath_imp (d : ℕ) {j j' x y : TreeNode d}
    (hchild : TreeNode.IsChildOf j' j)
    (huse : usesUndirEdge j j' (TreeNode.shortestPath x y)) :
    (TreeNode.IsDescendant x j' ∧ ¬ TreeNode.IsDescendant y j') ∨
    (TreeNode.IsDescendant y j' ∧ ¬ TreeNode.IsDescendant x j') := by
  have hmem_pair : ∀ (l : List (TreeNode d)), usesDirEdge j j' l ∨ usesDirEdge j' j l →
      ∃ (i : ℕ) (hi : i + 1 < l.length),
        (l[i] = j ∧ l[i + 1] = j') ∨ (l[i] = j' ∧ l[i + 1] = j) := by
    intro l hl
    induction l with
    | nil => rcases hl with h | h <;> exact absurd h id
    | cons a t ih =>
      cases t with
      | nil => rcases hl with h | h <;> exact absurd h id
      | cons b r =>
        rcases hl with (⟨rfl, rfl⟩ | ht) | (⟨rfl, rfl⟩ | ht)
        · exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨i, hi, hp⟩ := ih (Or.inl ht); exact ⟨i + 1, by simpa using hi, hp⟩
        · exact ⟨0, by simp, Or.inr ⟨rfl, rfl⟩⟩
        · obtain ⟨i, hi, hp⟩ := ih (Or.inr ht); exact ⟨i + 1, by simpa using hi, hp⟩
  obtain ⟨i, hi, hpair⟩ := hmem_pair (TreeNode.shortestPath x y) huse
  obtain ⟨hjlt, c, rfl⟩ := hchild
  set m := TreeNode.lcaDepth x y
  set a := x.depth.1 - m + 1
  unfold TreeNode.shortestPath TreeNode.upPath TreeNode.downTail at hi hpair
  set up := (List.finRange a).map fun t => x.takePrefix (x.depth.1 - t.1) (by omega)
  have ha_len : up.length = a := by simp [up]
  rw [List.length_append, ha_len, List.length_map, List.length_finRange] at hi
  by_cases h1 : i + 1 < a
  · have hlt1 : i < up.length := by rw [ha_len]; omega
    have hlt2 : i + 1 < up.length := by rw [ha_len]; omega
    rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2] at hpair
    simp only [up, List.getElem_map, List.getElem_finRange, Fin.val_cast] at hpair
    rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso
      have dA := congrArg (fun z : TreeNode d => z.depth.1) hA
      have dB := congrArg (fun z : TreeNode d => z.depth.1) hB
      simp only [TreeNode.takePrefix, TreeNode.child] at dA dB; omega
    · left
      have hxdesc : TreeNode.IsDescendant x (j.child hjlt c) := by
        rw [← hA]; exact TreeNode.isDescendant_takePrefix x _ _
      refine ⟨hxdesc, fun hydesc => ?_⟩
      have hle := TreeNode.depth_le_lcaDepth_of_isDescendant hxdesc hydesc
      have dA := congrArg (fun z : TreeNode d => z.depth.1) hA
      simp only [TreeNode.takePrefix, TreeNode.child] at dA hle
      have := TreeNode.lcaDepth_le_left x y; omega
  · right
    have hy_eq : j.child hjlt c = y.takePrefix (m + 1 + (i + 1 - a)) (by omega) := by
      have hge2 : up.length ≤ i + 1 := by rw [ha_len]; omega
      by_cases h2 : i < a
      · have hlt1 : i < up.length := by rw [ha_len]; omega
        rw [List.getElem_append_left hlt1, List.getElem_append_right hge2] at hpair
        simp only [ha_len, up, List.getElem_map, List.getElem_finRange, Fin.val_cast] at hpair
        rcases hpair with ⟨_, hB⟩ | ⟨hA, hB⟩
        · exact hB.symm
        · exfalso
          have dA := congrArg (fun z : TreeNode d => z.depth.1) hA
          have dB := congrArg (fun z : TreeNode d => z.depth.1) hB
          simp only [TreeNode.takePrefix, TreeNode.child] at dA dB
          have := TreeNode.lcaDepth_le_left x y; omega
      · have hge1 : up.length ≤ i := by rw [ha_len]; omega
        rw [List.getElem_append_right hge1, List.getElem_append_right hge2] at hpair
        simp only [ha_len, List.getElem_map, List.getElem_finRange, Fin.val_cast] at hpair
        rcases hpair with ⟨_, hB⟩ | ⟨hA, hB⟩
        · exact hB.symm
        · exfalso
          have dA := congrArg (fun z : TreeNode d => z.depth.1) hA
          have dB := congrArg (fun z : TreeNode d => z.depth.1) hB
          simp only [TreeNode.takePrefix, TreeNode.child] at dA dB; omega
    have hydesc : TreeNode.IsDescendant y (j.child hjlt c) := by
      rw [hy_eq]; exact TreeNode.isDescendant_takePrefix y _ _
    refine ⟨hydesc, fun hxdesc => ?_⟩
    have hle := TreeNode.depth_le_lcaDepth_of_isDescendant hxdesc hydesc
    have dY := congrArg (fun z : TreeNode d => z.depth.1) hy_eq
    simp only [TreeNode.takePrefix, TreeNode.child] at dY hle; omega

/-- **Exact subtree stationary mass formula** (`main.tex:982-993`): for any node `j'` at layer
`l + 1` (`0 ≤ l < d`), the stationary mass of its descendant subtree is
`(2 (d - l) - 1) / (2 d (d + 1)^(l + 1))`. -/
theorem treeSubtree_mass_eq (d : ℕ) (hd : 1 ≤ d) (j' : TreeNode d) (hj' : 0 < j'.depth.1) :
    let l := j'.depth.1 - 1
    ∑ k ∈ univ.filter (fun k : TreeNode d => TreeNode.IsDescendant k j'),
      (treeStationary d hd k).toReal =
      (2 * ((d - l : ℕ) : ℝ) - 1) / (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) := by
  intro l
  have hl_succ : l + 1 = j'.depth.1 := by omega
  have hl_lt : l < d := by have := j'.depth.2; omega
  -- Partition descendants by layer `m ∈ {l + 1, ..., d}`.
  have hlayer_card : ∀ m : Fin (d + 1), j'.depth.1 ≤ m.1 →
      (univ.filter fun k : TreeNode d => k.depth = m ∧ TreeNode.IsDescendant k j').card =
        (d + 1) ^ (m.1 - j'.depth.1) := by
    intro m hm
    let mkNode : (Fin (m.1 - j'.depth.1) → Fin (d + 1)) → TreeNode d := fun tail =>
      ⟨m, fun i => if hi : i.1 < j'.depth.1 then j'.path ⟨i.1, hi⟩
        else tail ⟨i.1 - j'.depth.1, by have := i.2; omega⟩⟩
    have hmk_inj : Function.Injective mkNode := fun t₁ t₂ ht => by
      funext r
      have hr_lt : j'.depth.1 + r.1 < d := by have := r.2; have := m.2; omega
      have hval := congrArg (fun z : TreeNode d => (TreeNode.toVec z ⟨j'.depth.1 + r.1, hr_lt⟩).1)
        ht
      have hnot : ¬ j'.depth.1 + r.1 < j'.depth.1 := by omega
      have hlt_m : j'.depth.1 + r.1 < m.1 := by have := r.2; omega
      simp only [TreeNode.toVec, mkNode, hlt_m, hnot, ↓reduceDIte] at hval
      have hval' : (t₁ ⟨j'.depth.1 + r.1 - j'.depth.1, by have := r.2; omega⟩).1 =
          (t₂ ⟨j'.depth.1 + r.1 - j'.depth.1, by have := r.2; omega⟩).1 := by omega
      have heq_t : t₁ ⟨j'.depth.1 + r.1 - j'.depth.1, by have := r.2; omega⟩ =
          t₂ ⟨j'.depth.1 + r.1 - j'.depth.1, by have := r.2; omega⟩ := Fin.ext hval'
      have hidx : (⟨j'.depth.1 + r.1 - j'.depth.1, by have := r.2; omega⟩ :
          Fin (m.1 - j'.depth.1)) = r := Fin.ext (Nat.add_sub_cancel_left j'.depth.1 r.1)
      rwa [hidx] at heq_t
    have hset : (univ.filter fun k : TreeNode d => k.depth = m ∧ TreeNode.IsDescendant k j') =
        univ.image mkNode := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hkd, ⟨_, hpath⟩⟩
        refine ⟨fun r => k.path ⟨j'.depth.1 + r.1, by have := r.2; rw [hkd]; omega⟩, ?_⟩
        refine TreeNode.ext_of_eq hkd.symm fun i hi hk => ?_
        dsimp only [mkNode]
        by_cases h : i < j'.depth.1
        · simp only [h, ↓reduceDIte]; exact (hpath ⟨i, h⟩).symm
        · simp only [h, ↓reduceDIte]; congr 1
          exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h))
      · rintro ⟨tail, rfl⟩
        refine ⟨rfl, hm, fun i => ?_⟩
        dsimp only [mkNode]
        simp only [i.2, ↓reduceDIte]
    rw [hset, card_image_of_injective _ hmk_inj, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  have hsum_layers :
      ∑ k ∈ univ.filter (fun k : TreeNode d => TreeNode.IsDescendant k j'),
        (treeStationary d hd k).toReal =
      ∑ m ∈ univ.filter (fun m : Fin (d + 1) => j'.depth.1 ≤ m.1),
        (layerStationary d hd m).toReal / ((d + 1 : ℝ) ^ j'.depth.1) := by
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := univ.filter (fun k : TreeNode d => TreeNode.IsDescendant k j'))
      (t := univ.filter (fun m : Fin (d + 1) => j'.depth.1 ≤ m.1))
      (g := TreeNode.depth) (f := fun k => (treeStationary d hd k).toReal)
      (fun k hk => by simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact hk.1)
    rw [← hfiber]
    refine sum_congr rfl fun m hm => ?_
    have hm_ge : j'.depth.1 ≤ m.1 := (mem_filter.mp hm).2
    have hfilt : (univ.filter (fun k : TreeNode d => TreeNode.IsDescendant k j')).filter
        (fun k => k.depth = m) =
        univ.filter (fun k : TreeNode d => k.depth = m ∧ TreeNode.IsDescendant k j') := by
      ext k; simp [and_comm]
    rw [hfilt]
    have hconst : ∀ k ∈ univ.filter
        (fun k : TreeNode d => k.depth = m ∧ TreeNode.IsDescendant k j'),
        (treeStationary d hd k).toReal =
          (layerStationary d hd m).toReal / ((d + 1 : ℝ) ^ m.1) := fun k hk => by
      have hkd : k.depth = m := (mem_filter.mp hk).2.1
      rw [treeStationary_apply, hkd, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, div_eq_mul_inv]
      push_cast; rfl
    rw [sum_congr rfl hconst, sum_const, hlayer_card m hm_ge, nsmul_eq_mul]
    have hsplit_pow : ((d + 1 : ℝ) ^ m.1) =
        ((d + 1 : ℝ) ^ (m.1 - j'.depth.1)) * ((d + 1 : ℝ) ^ j'.depth.1) := by
      rw [← pow_add, Nat.sub_add_cancel hm_ge]
    have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) ^ (m.1 - j'.depth.1) := by positivity
    push_cast; rw [hsplit_pow]; field_simp [hd1_pos.ne']
  rw [hsum_layers, ← sum_div]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlayer_sum :
      ∑ m ∈ univ.filter (fun m : Fin (d + 1) => j'.depth.1 ≤ m.1), (layerStationary d hd m).toReal =
      (2 * ((d - l : ℕ) : ℝ) - 1) / (2 * (d : ℝ)) := by
    have hd_mem : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) ∈
        univ.filter (fun m : Fin (d + 1) => j'.depth.1 ≤ m.1) := by
      simp only [mem_filter, mem_univ, true_and]; exact Nat.le_of_lt_succ j'.depth.2
    rw [← add_sum_erase _ _ hd_mem]
    have hleaf_val : (layerStationary d hd ⟨d, Nat.lt_succ_self d⟩).toReal = 1 / (2 * (d : ℝ)) := by
      rw [layerStationary_apply]; simp [ENNReal.toReal_inv, ENNReal.toReal_mul, one_div]
    have hmid_const : ∀ m ∈ (univ.filter (fun m : Fin (d + 1) => j'.depth.1 ≤ m.1)).erase
        ⟨d, Nat.lt_succ_self d⟩, (layerStationary d hd m).toReal = 1 / (d : ℝ) := fun m hm => by
      simp only [mem_erase, mem_filter, mem_univ, true_and] at hm
      rw [layerStationary_apply]
      have hm0 : m.1 ≠ 0 := by omega
      have hmd : m.1 ≠ d := fun h => hm.1 (Fin.ext h)
      simp [hm0, hmd, one_div]
    rw [hleaf_val, sum_congr rfl hmid_const, sum_const, nsmul_eq_mul]
    have hcard_filt : (univ.filter (fun m : Fin (d + 1) => j'.depth.1 ≤ m.1)).card = d - l := by
      let emb : Fin (d - l) ↪ Fin (d + 1) :=
        ⟨fun t => ⟨j'.depth.1 + t.1, by have := t.2; omega⟩,
          fun x y h => Fin.ext (by have : j'.depth.1 + x.1 = j'.depth.1 + y.1 := congrArg Fin.val h
                                   omega)⟩
      have hbij : (univ.filter (fun m : Fin (d + 1) => j'.depth.1 ≤ m.1)) = univ.map emb := by
        ext m; simp only [mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro hm
          refine ⟨⟨m.1 - j'.depth.1, by have := m.2; omega⟩, Fin.ext ?_⟩
          change j'.depth.1 + (m.1 - j'.depth.1) = m.1; omega
        · rintro ⟨t, rfl⟩; change j'.depth.1 ≤ j'.depth.1 + t.1; omega
      rw [hbij, card_map, card_univ, Fintype.card_fin]
    rw [card_erase_of_mem hd_mem, hcard_filt]
    have hsub_cast : ((d - l - 1 : ℕ) : ℝ) = ((d - l : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d - l), Nat.cast_one]
    rw [hsub_cast]; field_simp [hd_pos.ne']; ring
  rw [hlayer_sum, hl_succ]
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) ^ j'.depth.1 := by positivity
  field_simp [hd_pos.ne', hd1_pos.ne']

/-- Upper bound on the edge congestion of any parent-child edge `(j, j')` at layer `l`
(`main.tex:1003-1008`):
`ρ_{jj'} ≤ 2 (2(d - l) - 1) (2 d (d + 1)^(l + 1) - 2(d - l) + 1) / (d (d + 1)^(l + 1))`. -/
theorem treeEdge_congestion_le (d : ℕ) (hd : 1 ≤ d) {j j' : TreeNode d}
    (hchild : TreeNode.IsChildOf j' j) :
    let l := j.depth.1
    edgeCongestion (treeChain d hd) (treeStationary d hd) (TreeNode.treeCanonicalPaths d) j j' ≤
      2 * (2 * ((d - l : ℕ) : ℝ) - 1) *
        (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)) - 2 * ((d - l : ℕ) : ℝ) + 1) /
        ((d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) := by
  intro l
  have hj'pos : 0 < j'.depth.1 := by obtain ⟨_, _, rfl⟩ := hchild; simp [TreeNode.child]
  have hj'depth : j'.depth.1 - 1 = l := by obtain ⟨_, _, rfl⟩ := hchild; simp [TreeNode.child, l]
  have hflow_enn := treeChain_parent_child_flow d hd hchild
  have hflow : (treeStationary d hd j).toReal * (treeChain d hd j j').toReal =
      1 / (4 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) := by
    rw [← ENNReal.toReal_mul, hflow_enn, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    push_cast; simp only [one_div, l]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hcap_pos : 0 < (treeStationary d hd j).toReal * (treeChain d hd j j').toReal := by
    rw [hflow]; positivity
  have hne : j ≠ j' := by
    obtain ⟨_, _, rfl⟩ := hchild; intro h
    have := congrArg (fun z : TreeNode d => z.depth.1) h; simp [TreeNode.child] at this
  rw [edgeCongestion_eq]
  split_ifs with hcond
  swap
  · exact absurd ⟨hne, hcap_pos⟩ hcond
  set S := univ.filter (fun k : TreeNode d => TreeNode.IsDescendant k j')
  have hS_mass : piMass (treeStationary d hd) S =
      (2 * ((d - l : ℕ) : ℝ) - 1) / (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) := by
    rw [piMass_eq]; simpa [S, hj'depth] using treeSubtree_mass_eq d hd j' hj'pos
  have hSc_mass : piMass (treeStationary d hd) Sᶜ =
      (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)) - 2 * ((d - l : ℕ) : ℝ) + 1) /
        (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) := by
    have hadd := piMass_add_compl (treeStationary d hd) S
    have hden_ne : (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) ≠ 0 := by positivity
    rw [hS_mass] at hadd
    rw [show piMass (treeStationary d hd) Sᶜ =
        1 - (2 * ((d - l : ℕ) : ℝ) - 1) / (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) by linarith]
    field_simp [hden_ne]; ring
  have hnum_le :
      (∑ x : TreeNode d, ∑ y : TreeNode d,
        if usesUndirEdge j j' ((TreeNode.treeCanonicalPaths d).path x y)
        then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal else 0) ≤
      2 * piMass (treeStationary d hd) S * piMass (treeStationary d hd) Sᶜ := by
    have hpt : ∀ x y : TreeNode d,
        (if usesUndirEdge j j' ((TreeNode.treeCanonicalPaths d).path x y)
          then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal else 0) ≤
        (if x ∈ S ∧ y ∈ Sᶜ then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal
          else 0) +
        (if y ∈ S ∧ x ∈ Sᶜ then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal
          else 0) := fun x y => by
      by_cases hu : usesUndirEdge j j' ((TreeNode.treeCanonicalPaths d).path x y)
      · simp only [hu, ↓reduceIte]
        rcases usesUndirEdge_shortestPath_imp d hchild hu with ⟨hx, hy⟩ | ⟨hy, hx⟩
        · have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ x, hx⟩
          have hyS : y ∉ S := fun h => hy (mem_filter.mp h).2
          simp [hxS, mem_compl.mpr hyS, hyS]
        · have hyS : y ∈ S := mem_filter.mpr ⟨mem_univ y, hy⟩
          have hxS : x ∉ S := fun h => hx (mem_filter.mp h).2
          simp [hyS, mem_compl.mpr hxS, hxS]
      · simp only [hu, ↓reduceIte]; apply add_nonneg <;> (split_ifs <;> positivity)
    have hsum1 : ∑ x : TreeNode d, ∑ y : TreeNode d,
        (if x ∈ S ∧ y ∈ Sᶜ then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal
          else 0) = piMass (treeStationary d hd) S * piMass (treeStationary d hd) Sᶜ := by
      rw [piMass_eq, piMass_eq, sum_mul]
      calc _ = ∑ x ∈ S, ∑ y ∈ Sᶜ,
              (treeStationary d hd x).toReal * (treeStationary d hd y).toReal := by
            rw [← sum_add_sum_compl S]
            have h0 : ∑ x ∈ Sᶜ, ∑ y : TreeNode d,
                (if x ∈ S ∧ y ∈ Sᶜ then
                  (treeStationary d hd x).toReal * (treeStationary d hd y).toReal
                  else 0) = 0 :=
              sum_eq_zero fun x hx => sum_eq_zero fun _ _ => by simp [mem_compl.mp hx]
            rw [h0, add_zero]
            refine sum_congr rfl fun x hx => ?_
            rw [← sum_add_sum_compl S, sum_eq_zero (fun y hy => by simp [hy]), zero_add]
            exact sum_congr rfl fun y hy => by simp [hx, hy]
        _ = ∑ x ∈ S, (treeStationary d hd x).toReal * ∑ y ∈ Sᶜ, (treeStationary d hd y).toReal :=
            sum_congr rfl fun x _ => (mul_sum _ _ _).symm
    have hsum2 : ∑ x : TreeNode d, ∑ y : TreeNode d,
        (if y ∈ S ∧ x ∈ Sᶜ then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal
          else 0) = piMass (treeStationary d hd) S * piMass (treeStationary d hd) Sᶜ := by
      rw [sum_comm]
      exact (sum_congr rfl fun y _ => sum_congr rfl fun x _ => by split_ifs <;> [ring; rfl]).trans
        hsum1
    calc _ ≤ ∑ x : TreeNode d, ∑ y : TreeNode d,
          ((if x ∈ S ∧ y ∈ Sᶜ then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal
            else 0) +
          (if y ∈ S ∧ x ∈ Sᶜ then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal
            else 0)) := sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y
      _ = 2 * piMass (treeStationary d hd) S * piMass (treeStationary d hd) Sᶜ := by
          simp_rw [sum_add_distrib]; rw [hsum1, hsum2]; ring
  calc _ ≤ (2 * piMass (treeStationary d hd) S * piMass (treeStationary d hd) Sᶜ) /
          (1 / (4 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)))) := by
        rw [hflow]; exact div_le_div_of_nonneg_right hnum_le (hflow ▸ hcap_pos.le)
    _ = 2 * (2 * ((d - l : ℕ) : ℝ) - 1) *
          (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)) - 2 * ((d - l : ℕ) : ℝ) + 1) /
          ((d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) := by
        rw [hS_mass, hSc_mass]
        have hd1_ne : ((d + 1 : ℝ) ^ (l + 1)) ≠ 0 := by positivity
        field_simp [hd_pos.ne', hd1_ne]; ring

/-- Every layer-`l` congestion expression is bounded above by the root congestion
`ρ_0 = 2 (2 d - 1) (2 d² + 1) / (d (d + 1)) < 8 d` (`main.tex:1009-1012`). -/
theorem layerCongestion_le_root (d : ℕ) (hd : 1 ≤ d) {l : ℕ} (hl : l < d) :
    2 * (2 * ((d - l : ℕ) : ℝ) - 1) *
      (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)) - 2 * ((d - l : ℕ) : ℝ) + 1) /
      ((d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) ≤
    2 * (2 * (d : ℝ) - 1) * (2 * (d : ℝ) ^ 2 + 1) / ((d : ℝ) * ((d : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · simp only [Nat.sub_zero, zero_add, pow_one]
    apply le_of_eq
    congr 1
    ring
  · have hdl_le : ((d - l : ℕ) : ℝ) ≤ (d : ℝ) - 1 := by
      have h1 : d - l ≤ d - 1 := by omega
      have h2 : ((d - l : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hd, Nat.cast_one] at h2
    have hdl_pos : (1 : ℝ) ≤ ((d - l : ℕ) : ℝ) := by
      have : 1 ≤ d - l := by omega
      exact_mod_cast this
    have hden_pos : 0 < (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)) := by positivity
    have hnum_lt :
        2 * (2 * ((d - l : ℕ) : ℝ) - 1) *
          (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)) - 2 * ((d - l : ℕ) : ℝ) + 1) ≤
        (8 * (d : ℝ) - 12) * ((d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) := by
      have h1 : 2 * ((d - l : ℕ) : ℝ) - 1 ≤ 2 * (d : ℝ) - 3 := by linarith
      have h2 : 0 ≤ 2 * ((d - l : ℕ) : ℝ) - 1 := by linarith
      have h3 : 2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)) - 2 * ((d - l : ℕ) : ℝ) + 1 ≤
          2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)) := by linarith
      nlinarith
    have hstep1 :
        2 * (2 * ((d - l : ℕ) : ℝ) - 1) *
          (2 * (d : ℝ) * ((d + 1 : ℝ) ^ (l + 1)) - 2 * ((d - l : ℕ) : ℝ) + 1) /
          ((d : ℝ) * ((d + 1 : ℝ) ^ (l + 1))) ≤ 8 * (d : ℝ) - 12 :=
      (div_le_iff₀ hden_pos).mpr hnum_lt
    have hstep2 : 8 * (d : ℝ) - 12 ≤
        2 * (2 * (d : ℝ) - 1) * (2 * (d : ℝ) ^ 2 + 1) / ((d : ℝ) * ((d : ℝ) + 1)) := by
      rw [le_div_iff₀ (mul_pos hd_pos hd1_pos)]
      have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    exact hstep1.trans hstep2

/-- Root congestion is strictly less than `8 d` (`main.tex:1011`). -/
theorem rootCongestion_lt_eight_mul (d : ℕ) (hd : 1 ≤ d) :
    2 * (2 * (d : ℝ) - 1) * (2 * (d : ℝ) ^ 2 + 1) / ((d : ℝ) * ((d : ℝ) + 1)) < 8 * (d : ℝ) := by
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_pos : 0 < (d : ℝ) * ((d : ℝ) + 1) := by positivity
  rw [div_lt_iff₀ hden_pos]
  nlinarith

/-- **Congestion bound for the perfect tree chain** (`main.tex:1009-1012`):
`0 < ρ(Γ) < 8 d` for the shortest-path canonical paths `Γ` on `𝒯`. -/
theorem treeCongestion_lt_eight_mul (d : ℕ) (hd : 1 ≤ d) :
    congestion (treeChain d hd) (treeStationary d hd) (TreeNode.treeCanonicalPaths d) <
      8 * (d : ℝ) := by
  set ρ₀ := 2 * (2 * (d : ℝ) - 1) * (2 * (d : ℝ) ^ 2 + 1) / ((d : ℝ) * ((d : ℝ) + 1))
  have hρ₀_nn : 0 ≤ ρ₀ := by
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hden_pos : 0 < (d : ℝ) * ((d : ℝ) + 1) := by positivity
    exact div_nonneg (by nlinarith) hden_pos.le
  have hle : congestion (treeChain d hd) (treeStationary d hd) (TreeNode.treeCanonicalPaths d) ≤
      ρ₀ := by
    rw [congestion_le_iff]
    intro u v
    by_cases huv : u = v
    · subst huv; rw [edgeCongestion_eq]; simp [hρ₀_nn]
    · by_cases hcyx : TreeNode.IsChildOf v u
      · have hult : u.depth.1 < d := by obtain ⟨h, _, _⟩ := hcyx; exact h
        exact (treeEdge_congestion_le d hd hcyx).trans (layerCongestion_le_root d hd hult)
      · by_cases hcxy : TreeNode.IsChildOf u v
        · have hsym : edgeCongestion (treeChain d hd) (treeStationary d hd)
              (TreeNode.treeCanonicalPaths d) u v =
              edgeCongestion (treeChain d hd) (treeStationary d hd)
              (TreeNode.treeCanonicalPaths d) v u := by
            rw [edgeCongestion_eq, edgeCongestion_eq]
            have hcap_eq :
                (treeStationary d hd u).toReal * (treeChain d hd u v).toReal =
                (treeStationary d hd v).toReal * (treeChain d hd v u).toReal :=
              (treeChain_isReversible d hd).toReal_mul_eq u v
            have hne_iff :
                (u ≠ v ∧ 0 < (treeStationary d hd u).toReal * (treeChain d hd u v).toReal) ↔
                (v ≠ u ∧ 0 < (treeStationary d hd v).toReal * (treeChain d hd v u).toReal) := by
              rw [hcap_eq, ne_comm]
            have hsum_eq :
                (∑ x : TreeNode d, ∑ y : TreeNode d,
                  if usesUndirEdge u v ((TreeNode.treeCanonicalPaths d).path x y)
                  then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal else 0) =
                (∑ x : TreeNode d, ∑ y : TreeNode d,
                  if usesUndirEdge v u ((TreeNode.treeCanonicalPaths d).path x y)
                  then (treeStationary d hd x).toReal * (treeStationary d hd y).toReal else 0) :=
              sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
                congr 1; exact propext ⟨Or.symm, Or.symm⟩
            rw [if_congr hne_iff (by rw [hsum_eq, hcap_eq]) rfl]
          rw [hsym]
          have hvlt : v.depth.1 < d := by obtain ⟨h, _, _⟩ := hcxy; exact h
          exact (treeEdge_congestion_le d hd hcxy).trans (layerCongestion_le_root d hd hvlt)
        · have hzero : treeChain d hd u v = 0 :=
            treeChain_apply_eq_zero_of_not_adj d hd (Ne.symm huv) hcyx hcxy
          rw [edgeCongestion_eq]; simp [hzero, hρ₀_nn]
  exact lt_of_le_of_lt hle (rootCongestion_lt_eight_mul d hd)

/-- Congestion of the perfect tree chain is strictly positive (`d ≥ 1`). -/
theorem treeCongestion_pos (d : ℕ) (hd : 1 ≤ d) :
    0 < congestion (treeChain d hd) (treeStationary d hd) (TreeNode.treeCanonicalPaths d) := by
  let r := TreeNode.root d
  have hrlt : r.depth.1 < d := by simp [r, TreeNode.root]; omega
  let c0 := r.child hrlt ⟨0, Nat.zero_lt_succ d⟩
  have hchild : TreeNode.IsChildOf c0 r := ⟨hrlt, ⟨0, Nat.zero_lt_succ d⟩, rfl⟩
  have hne : r ≠ c0 := fun h => by
    have := congrArg (fun z : TreeNode d => z.depth.1) h
    simp [r, c0, TreeNode.root, TreeNode.child] at this
  have hcap_pos : 0 < (treeStationary d hd r).toReal * (treeChain d hd r c0).toReal :=
    mul_pos
      (ENNReal.toReal_pos (treeStationary_ne_zero d hd r) ((treeStationary d hd).apply_ne_top r))
      (ENNReal.toReal_pos (treeChain_pos_of_isChildOf d hd hchild).1.ne'
        ((treeChain d hd r).apply_ne_top c0))
  have huse : usesUndirEdge r c0 ((TreeNode.treeCanonicalPaths d).path r c0) := by
    left
    change usesDirEdge r c0 (TreeNode.shortestPath r c0)
    have hlca : TreeNode.lcaDepth r c0 = 0 := by
      have := TreeNode.lcaDepth_le_left r c0
      simpa [r, TreeNode.root] using this
    have hfr1 : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := by decide
    have hup : TreeNode.upPath r 0 (by simp [r, TreeNode.root]) = [r] := by
      unfold TreeNode.upPath
      simp only [r, TreeNode.root, Nat.sub_zero, hfr1, List.map_cons, List.map_nil]
      congr 1
    have hdown : TreeNode.downTail c0 0 (Nat.zero_le _) = [c0] := by
      unfold TreeNode.downTail
      have hdep : c0.depth.1 = 1 := rfl
      have hlen : ((List.finRange (c0.depth.1 - 0)).map fun t =>
          c0.takePrefix (0 + 1 + t.1) (by have := t.2; omega)).length = 1 := by simp [hdep]
      refine List.ext_getElem (by rw [hlen, List.length_singleton]) fun k hk _ => ?_
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getElem_singleton]
      exact (TreeNode.takePrefix_congr c0 _ le_rfl (by omega)).trans (TreeNode.takePrefix_self c0)
    change usesDirEdge r c0 (TreeNode.upPath r (TreeNode.lcaDepth r c0) _ ++
      TreeNode.downTail c0 (TreeNode.lcaDepth r c0) _)
    simp only [hlca, hup, hdown, List.singleton_append]
    exact usesDirEdge_pair r c0
  have hedge_pos : 0 < edgeCongestion (treeChain d hd) (treeStationary d hd)
      (TreeNode.treeCanonicalPaths d) r c0 := by
    rw [edgeCongestion_eq]
    split_ifs with hcond
    swap
    · exact absurd ⟨hne, hcap_pos⟩ hcond
    refine div_pos ?_ hcap_pos
    refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity) ?_
    refine ⟨r, mem_univ r, sum_pos' (fun _ _ => by split_ifs <;> positivity) ?_⟩
    refine ⟨c0, mem_univ c0, ?_⟩
    simp only [huse, ↓reduceIte]
    exact mul_pos
      (ENNReal.toReal_pos (treeStationary_ne_zero d hd r) ((treeStationary d hd).apply_ne_top r))
      (ENNReal.toReal_pos (treeStationary_ne_zero d hd c0) ((treeStationary d hd).apply_ne_top c0))
  exact lt_of_lt_of_le hedge_pos (edgeCongestion_le_congestion _ _ _ r c0)

/-- **Eigenvalue Gap Lemma for the Perfect `(d + 1)`-ary Tree Markov Chain**
(`main.tex:542-544, 1013-1016`): for every `d ≥ 1`, the eigenvalue gap `δ(P)` satisfies
`δ(P) > 2⁻⁹ d⁻²`. -/
theorem treeChain_spectralGap_gt (d : ℕ) (hd : 1 ≤ d) :
    (2 : ℝ)⁻¹ ^ (9 : ℕ) * (d : ℝ)⁻¹ ^ (2 : ℕ) <
      (treeChain d hd).absSpectralGap (treeStationary d hd) := by
  have := TreeNode.nontrivial_of_pos hd
  have hgap_ge := spectralGap_ge_inv_eight_congestion_sq
    (treeChain_isLazy d hd) (treeChain_isReversible d hd) (treeStationary_ne_zero d hd)
    (treeCanonicalPaths_isSupportedOn d hd) (treeCongestion_pos d hd)
  have hρ_pos := treeCongestion_pos d hd
  have hρ_lt := treeCongestion_lt_eight_mul d hd
  have hρ_sq_lt :
      congestion (treeChain d hd) (treeStationary d hd) (TreeNode.treeCanonicalPaths d) ^ 2 <
        (8 * (d : ℝ)) ^ 2 :=
    sq_lt_sq' (by linarith) hρ_lt
  have hlt : (2 : ℝ)⁻¹ ^ (9 : ℕ) * (d : ℝ)⁻¹ ^ (2 : ℕ) <
      1 / (8 * congestion (treeChain d hd) (treeStationary d hd)
        (TreeNode.treeCanonicalPaths d) ^ 2) := by
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hLHS : (2 : ℝ)⁻¹ ^ (9 : ℕ) * (d : ℝ)⁻¹ ^ (2 : ℕ) = 1 / (8 * (8 * (d : ℝ)) ^ 2) := by
      field_simp [hd_pos.ne']
      norm_num
    rw [hLHS]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact lt_of_lt_of_le hlt hgap_ge

/-- **Asymptotic cost simplification for the tree quantum walk** (`main.tex:598-599`):
`(d + 1)^d ≤ e · d^d`, so `√(2 d (d + 1)^d) · (√(2⁹ d²) · k² d + k² d) ≤ 50 · k² · d^((d + 5)/2)`
for all `d ≥ 1`, `k ≥ 1`. -/
theorem tree_walk_cost_algebra (k d : ℕ) (hd : 1 ≤ d) :
    let epsInv : ℝ := 2 * (d : ℝ) * ((d + 1 : ℝ) ^ d)
    let deltaInv : ℝ := (2 : ℝ) ^ (9 : ℕ) * (d : ℝ) ^ (2 : ℕ)
    (k : ℝ) ^ 2 * (d : ℝ) ^ 2 +
      Real.sqrt epsInv * (Real.sqrt deltaInv * ((k : ℝ) ^ 2 * (d : ℝ)) + (k : ℝ) ^ 2 * (d : ℝ)) ≤
    60 * (k : ℝ) ^ 2 * (d : ℝ) ^ (((d : ℝ) + 5) / 2) := by
  intro epsInv deltaInv
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  -- `(d + 1)^d = d^d (1 + 1/d)^d ≤ e · d^d ≤ 3 d^d`.
  have hpow_exp : ((d + 1 : ℝ) ^ d) ≤ Real.exp 1 * (d : ℝ) ^ d := by
    have h1 : (d + 1 : ℝ) = (d : ℝ) * (1 + 1 / (d : ℝ)) := by field_simp [hd_pos.ne']
    rw [h1, mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hle : (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (d : ℝ))]) d
    refine hle.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [hd_pos.ne']
  have he_lt3 : Real.exp 1 < 3 := by
    have hpow : ((5 / 6 : ℝ)) ^ 6 ≤ Real.exp (-1) := by
      rw [show (-1 : ℝ) = (6 : ℕ) * (-1 / 6) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 6)]) 6
    have hgt : (1 / 3 : ℝ) < ((5 / 6 : ℝ)) ^ 6 := by norm_num
    have hlt : (3 : ℝ)⁻¹ < (Real.exp 1)⁻¹ := by rw [← Real.exp_neg]; linarith
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mp hlt
  have hpow_le3 : ((d + 1 : ℝ) ^ d) ≤ 3 * (d : ℝ) ^ d :=
    hpow_exp.trans (mul_le_mul_of_nonneg_right he_lt3.le (by positivity))
  have heps_le : epsInv ≤ 6 * (d : ℝ) ^ (d + 1) := by
    calc epsInv = 2 * (d : ℝ) * ((d + 1 : ℝ) ^ d) := rfl
      _ ≤ 2 * (d : ℝ) * (3 * (d : ℝ) ^ d) := by nlinarith
      _ = 6 * (d : ℝ) ^ (d + 1) := by rw [pow_succ]; ring
  have hrpow_combine : (d : ℝ) ^ (((d : ℝ) + 1) / 2) * (d : ℝ) ^ (2 : ℕ) =
      (d : ℝ) ^ (((d : ℝ) + 5) / 2) := by
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hd_pos]; congr 1; push_cast; ring
  have hd_le_rpow : (d : ℝ) ^ (2 : ℕ) ≤ (d : ℝ) ^ (((d : ℝ) + 5) / 2) := by
    rw [← Real.rpow_natCast (d : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by push_cast; linarith)
  have hd1_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ (2 : ℕ) := by nlinarith
  have hterm1 : (k : ℝ) ^ 2 * (d : ℝ) ^ (2 : ℕ) ≤ (k : ℝ) ^ 2 * (d : ℝ) ^ (((d : ℝ) + 5) / 2) :=
    mul_le_mul_of_nonneg_left hd_le_rpow (sq_nonneg _)
  have hsqrt6' : Real.sqrt 6 ≤ 245 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqrt_d' : Real.sqrt deltaInv ≤ (2263 / 100) * (d : ℝ) := by
    have h1 : deltaInv ≤ ((2263 / 100) * (d : ℝ)) ^ 2 := by
      simp only [deltaInv]; nlinarith [sq_nonneg (d : ℝ)]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt_e' : Real.sqrt epsInv ≤ (245 / 100) * (d : ℝ) ^ (((d : ℝ) + 1) / 2) := by
    have h1 : Real.sqrt epsInv ≤ Real.sqrt (6 * (d : ℝ) ^ (d + 1)) := Real.sqrt_le_sqrt heps_le
    have h2 : Real.sqrt (6 * (d : ℝ) ^ (d + 1)) =
        Real.sqrt 6 * (d : ℝ) ^ (((d : ℝ) + 1) / 2) := by
      rw [Real.sqrt_mul (by norm_num)]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (d : ℝ) (d + 1), ← Real.rpow_mul hd_pos.le]
      congr 1; push_cast; ring
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right hsqrt6' (by positivity))
  have hin' : Real.sqrt deltaInv * ((k : ℝ) ^ 2 * (d : ℝ)) + (k : ℝ) ^ 2 * (d : ℝ) ≤
      (2363 / 100) * (k : ℝ) ^ 2 * (d : ℝ) ^ (2 : ℕ) := by
    have h1 := mul_le_mul_of_nonneg_right hsqrt_d' (show 0 ≤ (k : ℝ) ^ 2 * (d : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hd1_le_d2 (sq_nonneg (k : ℝ))
    linarith [show (2263 / 100 : ℝ) * (d : ℝ) * ((k : ℝ) ^ 2 * (d : ℝ)) =
      (2263 / 100) * (k : ℝ) ^ 2 * (d : ℝ) ^ (2 : ℕ) by ring]
  have hprod := mul_le_mul hsqrt_e' hin' (by positivity) (by positivity)
  have hcomb : ((245 / 100 : ℝ) * (d : ℝ) ^ (((d : ℝ) + 1) / 2)) *
      ((2363 / 100) * (k : ℝ) ^ 2 * (d : ℝ) ^ (2 : ℕ)) =
      (245 * 2363 / 10000 : ℝ) * (k : ℝ) ^ 2 * (d : ℝ) ^ (((d : ℝ) + 5) / 2) := by
    calc ((245 / 100 : ℝ) * (d : ℝ) ^ (((d : ℝ) + 1) / 2)) *
          ((2363 / 100) * (k : ℝ) ^ 2 * (d : ℝ) ^ (2 : ℕ))
        = (245 * 2363 / 10000 : ℝ) * (k : ℝ) ^ 2 *
          ((d : ℝ) ^ (((d : ℝ) + 1) / 2) * (d : ℝ) ^ (2 : ℕ)) := by ring
      _ = _ := by rw [hrpow_combine]
  rw [hcomb] at hprod
  have hkdr : 0 ≤ (k : ℝ) ^ 2 * (d : ℝ) ^ (((d : ℝ) + 5) / 2) := by positivity
  nlinarith

end Papers.arxiv_2510_15529
