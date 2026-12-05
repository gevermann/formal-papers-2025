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

public import Papers.arxiv_2502_12939.ArithmeticCircuits
public import Papers.arxiv_2502_12939.SemiringFOExt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Layered-Tree Node Combinatorics & Tuple-Quantifier Formula Combinators

Support infrastructure for Direction 2 (`FAC⁰_K[O] ⊆ FO_K(O, Arb_K)`) of Theorem `thm:fo_aco`
(`main.tex:1795-1863`):

* Inductive node type `LayeredTree.Nodes t` with `Fintype` and `DecidableEq` instances,
  `LayeredTree.card_nodes`, `LayeredTree.rootNode`, `LayeredTree.nodeDepth`,
  `LayeredTree.nodeKind`, `LayeredTree.isChild`, `LayeredTree.isLeftChild`,
  `LayeredTree.isRightChild`, and evaluation laws (`sum_isChild_eq`, `prod_isChild_eq`,
  `rel_eval_via_children`).
* Tuple quantifier blocks `FOExtFormula.existsBlock`, `FOExtFormula.forallBlock`, and finite
  disjunction/conjunction combinators `FOExtFormula.bigOr`, `FOExtFormula.bigAnd`.
* `decodeLiteralIndex` inverting `encodeInterpFin` coordinatewise.
* `treeOnFinOneToSentence`, directly translating any fixed layered tree on domain `Fin 1` into an
  `FOExtFormula` sentence.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Inductive Node Representation for `LayeredTree` -/

/-- Inductive node paths inside a `LayeredTree K O n d`, in canonical bijection with
`Fin t.nodeCount`. -/
inductive LayeredTree.Nodes {K : Type u} {O : Set RelOp} {n : ℕ} :
    ∀ {d : ℕ}, LayeredTree K O n d → Type u
  /-- The root node of `t`. -/
  | root {d : ℕ} {t : LayeredTree K O n d} : Nodes t
  /-- A node inside child `j` of an `.add` gate. -/
  | addChild {d k : ℕ} {args : Fin k → LayeredTree K O n d} (j : Fin k)
      (u : Nodes (args j)) : Nodes (.add k args)
  /-- A node inside child `j` of a `.mul` gate. -/
  | mulChild {d k : ℕ} {args : Fin k → LayeredTree K O n d} (j : Fin k)
      (u : Nodes (args j)) : Nodes (.mul k args)
  /-- A node inside the left child of a `.rel` gate. -/
  | leftChild {d : ℕ} {op : RelOp} {hop : op ∈ O} {lhs rhs : LayeredTree K O n d}
      (u : Nodes lhs) : Nodes (.rel op hop lhs rhs)
  /-- A node inside the right child of a `.rel` gate. -/
  | rightChild {d : ℕ} {op : RelOp} {hop : op ∈ O} {lhs rhs : LayeredTree K O n d}
      (u : Nodes rhs) : Nodes (.rel op hop lhs rhs)

/-- Gate classification of a node in a `LayeredTree`. -/
inductive TreeNodeKind (K : Type u) (n : ℕ) : Type u
  | input (i : Fin n)
  | const (c : K)
  | add
  | mul
  | rel (op : RelOp)

section TreeNodesStruct

variable {K : Type u} {O : Set RelOp} {n : ℕ}

/-- Structural equivalence decomposing `Nodes (.input i)` as `Unit`. -/
def LayeredTree.nodesInputEquiv (i : Fin n) :
    (LayeredTree.input (K := K) (O := O) i).Nodes ≃ Unit where
  toFun _ := ()
  invFun _ := .root
  left_inv u := by cases u; rfl
  right_inv _ := rfl

/-- Structural equivalence decomposing `Nodes (.const c)` as `Unit`. -/
def LayeredTree.nodesConstEquiv {d : ℕ} (c : K) :
    (LayeredTree.const (O := O) (n := n) (d := d) c).Nodes ≃ Unit where
  toFun _ := ()
  invFun _ := .root
  left_inv u := by cases u; rfl
  right_inv _ := rfl

/-- Structural equivalence decomposing `Nodes (.add k args)` as `Unit ⊕ Σ j, (args j).Nodes`. -/
def LayeredTree.nodesAddEquiv {d k : ℕ} (args : Fin k → LayeredTree K O n d) :
    (LayeredTree.add k args).Nodes ≃ Unit ⊕ Σ j : Fin k, (args j).Nodes where
  toFun
    | .root => Sum.inl ()
    | .addChild j u => Sum.inr ⟨j, u⟩
  invFun
    | Sum.inl () => .root
    | Sum.inr ⟨j, u⟩ => .addChild j u
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨j, u⟩ <;> rfl

/-- Structural equivalence decomposing `Nodes (.mul k args)` as `Unit ⊕ Σ j, (args j).Nodes`. -/
def LayeredTree.nodesMulEquiv {d k : ℕ} (args : Fin k → LayeredTree K O n d) :
    (LayeredTree.mul k args).Nodes ≃ Unit ⊕ Σ j : Fin k, (args j).Nodes where
  toFun
    | .root => Sum.inl ()
    | .mulChild j u => Sum.inr ⟨j, u⟩
  invFun
    | Sum.inl () => .root
    | Sum.inr ⟨j, u⟩ => .mulChild j u
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨j, u⟩ <;> rfl

/-- Structural equivalence decomposing `Nodes (.rel op hop lhs rhs)` as
`Unit ⊕ (lhs.Nodes ⊕ rhs.Nodes)`. -/
def LayeredTree.nodesRelEquiv {d : ℕ} (op : RelOp) (hop : op ∈ O)
    (lhs rhs : LayeredTree K O n d) :
    (LayeredTree.rel op hop lhs rhs).Nodes ≃ Unit ⊕ (lhs.Nodes ⊕ rhs.Nodes) where
  toFun
    | .root => Sum.inl ()
    | .leftChild u => Sum.inr (Sum.inl u)
    | .rightChild u => Sum.inr (Sum.inr u)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl u) => .leftChild u
    | Sum.inr (Sum.inr u) => .rightChild u
  left_inv u := by cases u <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (u | u) <;> rfl

/-- `Fintype` instance on `LayeredTree.Nodes`. -/
@[instance_reducible]
def LayeredTree.instFintypeNodes : ∀ {d : ℕ} (t : LayeredTree K O n d), Fintype t.Nodes
  | _, .input i => Fintype.ofEquiv Unit (LayeredTree.nodesInputEquiv i).symm
  | _, .const c => Fintype.ofEquiv Unit (LayeredTree.nodesConstEquiv c).symm
  | _, .add k args =>
    let _ (j : Fin k) : Fintype (args j).Nodes := LayeredTree.instFintypeNodes (args j)
    Fintype.ofEquiv (Unit ⊕ Σ j : Fin k, (args j).Nodes) (LayeredTree.nodesAddEquiv args).symm
  | _, .mul k args =>
    let _ (j : Fin k) : Fintype (args j).Nodes := LayeredTree.instFintypeNodes (args j)
    Fintype.ofEquiv (Unit ⊕ Σ j : Fin k, (args j).Nodes) (LayeredTree.nodesMulEquiv args).symm
  | _, .rel op hop lhs rhs =>
    let _ := LayeredTree.instFintypeNodes lhs
    let _ := LayeredTree.instFintypeNodes rhs
    Fintype.ofEquiv (Unit ⊕ (lhs.Nodes ⊕ rhs.Nodes)) (LayeredTree.nodesRelEquiv op hop lhs rhs).symm

/-- `DecidableEq` instance on `LayeredTree.Nodes`. -/
@[instance_reducible]
def LayeredTree.instDecidableEqNodes : ∀ {d : ℕ} (t : LayeredTree K O n d), DecidableEq t.Nodes
  | _, .input i => (LayeredTree.nodesInputEquiv i).decidableEq
  | _, .const c => (LayeredTree.nodesConstEquiv c).decidableEq
  | _, .add k args =>
    let _ (j : Fin k) : DecidableEq (args j).Nodes := LayeredTree.instDecidableEqNodes (args j)
    (LayeredTree.nodesAddEquiv args).decidableEq
  | _, .mul k args =>
    let _ (j : Fin k) : DecidableEq (args j).Nodes := LayeredTree.instDecidableEqNodes (args j)
    (LayeredTree.nodesMulEquiv args).decidableEq
  | _, .rel op hop lhs rhs =>
    let _ := LayeredTree.instDecidableEqNodes lhs
    let _ := LayeredTree.instDecidableEqNodes rhs
    (LayeredTree.nodesRelEquiv op hop lhs rhs).decidableEq

attribute [local instance] LayeredTree.instFintypeNodes LayeredTree.instDecidableEqNodes

theorem LayeredTree.card_nodes :
    ∀ {d : ℕ} (t : LayeredTree K O n d),
      @Fintype.card t.Nodes (LayeredTree.instFintypeNodes t) = t.nodeCount
  | _, .input i => by
    rw [LayeredTree.nodeCount_input, Fintype.card_congr (LayeredTree.nodesInputEquiv i),
      Fintype.card_unit]
  | _, .const c => by
    rw [LayeredTree.nodeCount_const, Fintype.card_congr (LayeredTree.nodesConstEquiv c),
      Fintype.card_unit]
  | _, .add k args => by
    let _ (j : Fin k) : Fintype (args j).Nodes := LayeredTree.instFintypeNodes (args j)
    rw [LayeredTree.nodeCount_add, Fintype.card_congr (LayeredTree.nodesAddEquiv args),
      Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
    congr 1
    exact Finset.sum_congr rfl fun j _ => LayeredTree.card_nodes (args j)
  | _, .mul k args => by
    let _ (j : Fin k) : Fintype (args j).Nodes := LayeredTree.instFintypeNodes (args j)
    rw [LayeredTree.nodeCount_mul, Fintype.card_congr (LayeredTree.nodesMulEquiv args),
      Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma]
    congr 1
    exact Finset.sum_congr rfl fun j _ => LayeredTree.card_nodes (args j)
  | _, .rel op hop lhs rhs => by
    let _ := LayeredTree.instFintypeNodes lhs
    let _ := LayeredTree.instFintypeNodes rhs
    rw [LayeredTree.nodeCount_rel, Fintype.card_congr (LayeredTree.nodesRelEquiv op hop lhs rhs),
      Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
      LayeredTree.card_nodes lhs, LayeredTree.card_nodes rhs]
    omega

/-- The root node of a `LayeredTree`. -/
def LayeredTree.rootNode {d : ℕ} (t : LayeredTree K O n d) : t.Nodes := .root

/-- The exact layer (depth) of a node `u : t.Nodes`. -/
@[expose]
def LayeredTree.nodeDepth : ∀ {d : ℕ} {t : LayeredTree K O n d}, t.Nodes → ℕ
  | d, _, .root => d
  | _, _, .addChild _ u => nodeDepth u
  | _, _, .mulChild _ u => nodeDepth u
  | _, _, .leftChild u => nodeDepth u
  | _, _, .rightChild u => nodeDepth u

/-- The subtree rooted at node `u : t.Nodes`. -/
def LayeredTree.nodeSubtree :
    ∀ {d : ℕ} {t : LayeredTree K O n d} (u : t.Nodes), LayeredTree K O n (nodeDepth u)
  | _, t, .root => t
  | _, _, .addChild _ u => nodeSubtree u
  | _, _, .mulChild _ u => nodeSubtree u
  | _, _, .leftChild u => nodeSubtree u
  | _, _, .rightChild u => nodeSubtree u

/-- Gate kind of a node `u : t.Nodes`. -/
def LayeredTree.nodeKind : ∀ {d : ℕ} {t : LayeredTree K O n d}, t.Nodes → TreeNodeKind K n
  | _, .input i, .root => .input i
  | _, .const c, .root => .const c
  | _, .add _ _, .root => .add
  | _, .mul _ _, .root => .mul
  | _, .rel op _ _ _, .root => .rel op
  | _, _, .addChild _ u => nodeKind u
  | _, _, .mulChild _ u => nodeKind u
  | _, _, .leftChild u => nodeKind u
  | _, _, .rightChild u => nodeKind u

/-- Direct child edge `u → v` in a `LayeredTree` (for `add` and `mul` gates). -/
def LayeredTree.isChild : ∀ {d : ℕ} {t : LayeredTree K O n d}, t.Nodes → t.Nodes → Prop
  | _, _, .addChild _ u, .root => u = .root
  | _, _, .addChild j₁ u, .addChild j₂ v => ∃ h : j₁ = j₂, isChild (h ▸ u) v
  | _, _, .mulChild _ u, .root => u = .root
  | _, _, .mulChild j₁ u, .mulChild j₂ v => ∃ h : j₁ = j₂, isChild (h ▸ u) v
  | _, _, .leftChild u, .leftChild v => isChild u v
  | _, _, .rightChild u, .rightChild v => isChild u v
  | _, _, _, _ => False

/-- Direct left-child edge `u →_L v` for a `rel` gate `v`. -/
def LayeredTree.isLeftChild : ∀ {d : ℕ} {t : LayeredTree K O n d}, t.Nodes → t.Nodes → Prop
  | _, _, .leftChild u, .root => u = .root
  | _, _, .addChild j₁ u, .addChild j₂ v => ∃ h : j₁ = j₂, isLeftChild (h ▸ u) v
  | _, _, .mulChild j₁ u, .mulChild j₂ v => ∃ h : j₁ = j₂, isLeftChild (h ▸ u) v
  | _, _, .leftChild u, .leftChild v => isLeftChild u v
  | _, _, .rightChild u, .rightChild v => isLeftChild u v
  | _, _, _, _ => False

/-- Direct right-child edge `u →_R v` for a `rel` gate `v`. -/
def LayeredTree.isRightChild : ∀ {d : ℕ} {t : LayeredTree K O n d}, t.Nodes → t.Nodes → Prop
  | _, _, .rightChild u, .root => u = .root
  | _, _, .addChild j₁ u, .addChild j₂ v => ∃ h : j₁ = j₂, isRightChild (h ▸ u) v
  | _, _, .mulChild j₁ u, .mulChild j₂ v => ∃ h : j₁ = j₂, isRightChild (h ▸ u) v
  | _, _, .leftChild u, .leftChild v => isRightChild u v
  | _, _, .rightChild u, .rightChild v => isRightChild u v
  | _, _, _, _ => False

theorem LayeredTree.nodeDepth_rootNode {d : ℕ} (t : LayeredTree K O n d) :
    t.nodeDepth t.rootNode = d := by rfl

private theorem LayeredTree.nodeDepth_of_childRel
    (R : ∀ {d : ℕ} (t : LayeredTree K O n d), t.Nodes → t.Nodes → Prop)
    (hLeaf : ∀ (i : Fin n) (u v : (LayeredTree.input (K := K) (O := O) i).Nodes),
      ¬ R (LayeredTree.input i) u v)
    (hConst : ∀ {d : ℕ} (c : K) (u v : (LayeredTree.const (O := O) (n := n) (d := d) c).Nodes),
      ¬ R (LayeredTree.const (O := O) (n := n) (d := d) c) u v)
    (hAdd : ∀ {d k : ℕ} {args : Fin k → LayeredTree K O n d} {u v : (LayeredTree.add k args).Nodes},
      R (LayeredTree.add k args) u v →
        (∃ (j : Fin k) (u' : (args j).Nodes), u = .addChild j u' ∧ v = .root ∧ u' = .root) ∨
        (∃ (j : Fin k) (u' v' : (args j).Nodes),
          u = .addChild j u' ∧ v = .addChild j v' ∧ R (args j) u' v'))
    (hMul : ∀ {d k : ℕ} {args : Fin k → LayeredTree K O n d} {u v : (LayeredTree.mul k args).Nodes},
      R (LayeredTree.mul k args) u v →
        (∃ (j : Fin k) (u' : (args j).Nodes), u = .mulChild j u' ∧ v = .root ∧ u' = .root) ∨
        (∃ (j : Fin k) (u' v' : (args j).Nodes),
          u = .mulChild j u' ∧ v = .mulChild j v' ∧ R (args j) u' v'))
    (hRel : ∀ {d : ℕ} {op : RelOp} {hop : op ∈ O} {lhs rhs : LayeredTree K O n d}
      {u v : (LayeredTree.rel op hop lhs rhs).Nodes},
      R (LayeredTree.rel op hop lhs rhs) u v →
        (∃ u' : lhs.Nodes, u = .leftChild u' ∧ v = .root ∧ u' = .root) ∨
        (∃ u' : rhs.Nodes, u = .rightChild u' ∧ v = .root ∧ u' = .root) ∨
        (∃ u' v' : lhs.Nodes, u = .leftChild u' ∧ v = .leftChild v' ∧ R lhs u' v') ∨
        (∃ u' v' : rhs.Nodes, u = .rightChild u' ∧ v = .rightChild v' ∧ R rhs u' v')) :
    ∀ {d : ℕ} {t : LayeredTree K O n d} {u v : t.Nodes},
      R t u v → t.nodeDepth u + 1 = t.nodeDepth v := by
  intro d t
  induction t with
  | input i => intro u v h; exact False.elim (hLeaf i u v h)
  | const c => intro u v h; exact False.elim (hConst c u v h)
  | add k args ih =>
    intro u v h
    rcases hAdd h with ⟨j, u', rfl, rfl, rfl⟩ | ⟨j, u', v', rfl, rfl, hc⟩
    · rfl
    · exact ih j hc
  | mul k args ih =>
    intro u v h
    rcases hMul h with ⟨j, u', rfl, rfl, rfl⟩ | ⟨j, u', v', rfl, rfl, hc⟩
    · rfl
    · exact ih j hc
  | rel op hop lhs rhs ihL ihR =>
    intro u v h
    rcases hRel h with
      ⟨u', rfl, rfl, rfl⟩ | ⟨u', rfl, rfl, rfl⟩ | ⟨u', v', rfl, rfl, hc⟩ | ⟨u', v', rfl, rfl, hc⟩
    · rfl
    · rfl
    · exact ihL hc
    · exact ihR hc

theorem LayeredTree.nodeDepth_of_isChild :
    ∀ {d : ℕ} {t : LayeredTree K O n d} {u v : t.Nodes},
      t.isChild u v → t.nodeDepth u + 1 = t.nodeDepth v :=
  LayeredTree.nodeDepth_of_childRel (fun t => t.isChild)
    (fun _ .root .root h => h)
    (fun _ .root .root h => h)
    (fun {d k args u v} h => by
      match u, v with
      | .addChild j₁ u', .root => exact Or.inl ⟨j₁, u', rfl, rfl, h⟩
      | .addChild j₁ u', .addChild j₂ v' =>
        rcases (show ∃ heq : j₁ = j₂, (args j₂).isChild (heq ▸ u') v' from h) with ⟨rfl, hc⟩
        exact Or.inr ⟨j₁, u', v', rfl, rfl, hc⟩
      | .root, .root | .root, .addChild _ _ => exact False.elim h)
    (fun {d k args u v} h => by
      match u, v with
      | .mulChild j₁ u', .root => exact Or.inl ⟨j₁, u', rfl, rfl, h⟩
      | .mulChild j₁ u', .mulChild j₂ v' =>
        rcases (show ∃ heq : j₁ = j₂, (args j₂).isChild (heq ▸ u') v' from h) with ⟨rfl, hc⟩
        exact Or.inr ⟨j₁, u', v', rfl, rfl, hc⟩
      | .root, .root | .root, .mulChild _ _ => exact False.elim h)
    (fun {d op hop lhs rhs u v} h => by
      match u, v with
      | .leftChild u', .leftChild v' => exact Or.inr (Or.inr (Or.inl ⟨u', v', rfl, rfl, h⟩))
      | .rightChild u', .rightChild v' => exact Or.inr (Or.inr (Or.inr ⟨u', v', rfl, rfl, h⟩))
      | .root, .root | .root, .leftChild _ | .root, .rightChild _
      | .leftChild _, .root | .leftChild _, .rightChild _
      | .rightChild _, .root | .rightChild _, .leftChild _ => exact False.elim h)

theorem LayeredTree.nodeDepth_of_isLeftChild :
    ∀ {d : ℕ} {t : LayeredTree K O n d} {u v : t.Nodes},
      t.isLeftChild u v → t.nodeDepth u + 1 = t.nodeDepth v :=
  LayeredTree.nodeDepth_of_childRel (fun t => t.isLeftChild)
    (fun _ .root .root h => h)
    (fun _ .root .root h => h)
    (fun {d k args u v} h => by
      match u, v with
      | .addChild j₁ u', .addChild j₂ v' =>
        rcases (show ∃ heq : j₁ = j₂, (args j₂).isLeftChild (heq ▸ u') v' from h) with ⟨rfl, hc⟩
        exact Or.inr ⟨j₁, u', v', rfl, rfl, hc⟩
      | .root, .root | .root, .addChild _ _ | .addChild _ _, .root => exact False.elim h)
    (fun {d k args u v} h => by
      match u, v with
      | .mulChild j₁ u', .mulChild j₂ v' =>
        rcases (show ∃ heq : j₁ = j₂, (args j₂).isLeftChild (heq ▸ u') v' from h) with ⟨rfl, hc⟩
        exact Or.inr ⟨j₁, u', v', rfl, rfl, hc⟩
      | .root, .root | .root, .mulChild _ _ | .mulChild _ _, .root => exact False.elim h)
    (fun {d op hop lhs rhs u v} h => by
      match u, v with
      | .leftChild u', .root => exact Or.inl ⟨u', rfl, rfl, h⟩
      | .leftChild u', .leftChild v' => exact Or.inr (Or.inr (Or.inl ⟨u', v', rfl, rfl, h⟩))
      | .rightChild u', .rightChild v' => exact Or.inr (Or.inr (Or.inr ⟨u', v', rfl, rfl, h⟩))
      | .root, .root | .root, .leftChild _ | .root, .rightChild _
      | .leftChild _, .rightChild _ | .rightChild _, .root
      | .rightChild _, .leftChild _ => exact False.elim h)

theorem LayeredTree.nodeDepth_of_isRightChild :
    ∀ {d : ℕ} {t : LayeredTree K O n d} {u v : t.Nodes},
      t.isRightChild u v → t.nodeDepth u + 1 = t.nodeDepth v :=
  LayeredTree.nodeDepth_of_childRel (fun t => t.isRightChild)
    (fun _ .root .root h => h)
    (fun _ .root .root h => h)
    (fun {d k args u v} h => by
      match u, v with
      | .addChild j₁ u', .addChild j₂ v' =>
        rcases (show ∃ heq : j₁ = j₂, (args j₂).isRightChild (heq ▸ u') v' from h) with ⟨rfl, hc⟩
        exact Or.inr ⟨j₁, u', v', rfl, rfl, hc⟩
      | .root, .root | .root, .addChild _ _ | .addChild _ _, .root => exact False.elim h)
    (fun {d k args u v} h => by
      match u, v with
      | .mulChild j₁ u', .mulChild j₂ v' =>
        rcases (show ∃ heq : j₁ = j₂, (args j₂).isRightChild (heq ▸ u') v' from h) with ⟨rfl, hc⟩
        exact Or.inr ⟨j₁, u', v', rfl, rfl, hc⟩
      | .root, .root | .root, .mulChild _ _ | .mulChild _ _, .root => exact False.elim h)
    (fun {d op hop lhs rhs u v} h => by
      match u, v with
      | .leftChild u', .leftChild v' => exact Or.inr (Or.inr (Or.inl ⟨u', v', rfl, rfl, h⟩))
      | .rightChild u', .root => exact Or.inr (Or.inl ⟨u', rfl, rfl, h⟩)
      | .rightChild u', .rightChild v' => exact Or.inr (Or.inr (Or.inr ⟨u', v', rfl, rfl, h⟩))
      | .root, .root | .root, .leftChild _ | .root, .rightChild _
      | .leftChild _, .root | .leftChild _, .rightChild _
      | .rightChild _, .leftChild _ => exact False.elim h)

/-- Every depth-0 node of a `LayeredTree` is an input node. -/
theorem LayeredTree.exists_input_of_nodeDepth_zero :
    ∀ {d : ℕ} (t : LayeredTree K O n d) (v : t.Nodes),
      t.nodeDepth v = 0 → ∃ i : Fin n, t.nodeKind v = .input i
  | _, .input i, .root, _ => ⟨i, rfl⟩
  | _, .const _, .root, h => by simp [nodeDepth] at h
  | _, .add _ _, .root, h => by simp [nodeDepth] at h
  | _, .mul _ _, .root, h => by simp [nodeDepth] at h
  | _, .rel _ _ _ _, .root, h => by simp [nodeDepth] at h
  | _, .add _ args, .addChild j v, h => exists_input_of_nodeDepth_zero (args j) v h
  | _, .mul _ args, .mulChild j v, h => exists_input_of_nodeDepth_zero (args j) v h
  | _, .rel _ _ lhs _, .leftChild v, h => exists_input_of_nodeDepth_zero lhs v h
  | _, .rel _ _ _ rhs, .rightChild v, h => exists_input_of_nodeDepth_zero rhs v h

/-- Every positive-depth node of a `LayeredTree` is not an input node, and its `rel` op (if any)
lies in `O`. -/
theorem LayeredTree.nodeKind_mem_of_nodeDepth_pos :
    ∀ {d : ℕ} (t : LayeredTree K O n d) (v : t.Nodes),
      0 < t.nodeDepth v →
      (∃ c, t.nodeKind v = .const c) ∨ t.nodeKind v = .add ∨ t.nodeKind v = .mul ∨
        ∃ op ∈ O, t.nodeKind v = .rel op
  | _, .input _, .root, h => by simp [nodeDepth] at h
  | _, .const c, .root, _ => Or.inl ⟨c, rfl⟩
  | _, .add _ _, .root, _ => Or.inr (Or.inl rfl)
  | _, .mul _ _, .root, _ => Or.inr (Or.inr (Or.inl rfl))
  | _, .rel op hop _ _, .root, _ => Or.inr (Or.inr (Or.inr ⟨op, hop, rfl⟩))
  | _, .add _ args, .addChild j v, h => nodeKind_mem_of_nodeDepth_pos (args j) v h
  | _, .mul _ args, .mulChild j v, h => nodeKind_mem_of_nodeDepth_pos (args j) v h
  | _, .rel _ _ lhs _, .leftChild v, h => nodeKind_mem_of_nodeDepth_pos lhs v h
  | _, .rel _ _ _ rhs, .rightChild v, h => nodeKind_mem_of_nodeDepth_pos rhs v h

end TreeNodesStruct

section TreeNodesEval

variable {K : Type u} [CommSemiring K] (bo : BranchOrder K)

attribute [local instance] LayeredTree.instFintypeNodes LayeredTree.instDecidableEqNodes

theorem LayeredTree.eval_nodeSubtree_rootNode {O : Set RelOp} {n d : ℕ}
    (t : LayeredTree K O n d) (x : Fin n → K) :
    (t.nodeSubtree t.rootNode).eval bo x = t.eval bo x := by rfl

/-- Evaluate a `const` node `v` directly from its `nodeKind`. -/
theorem LayeredTree.eval_of_nodeKind_const {O : Set RelOp} {n : ℕ} :
    ∀ {d : ℕ} (t : LayeredTree K O n d) (v : t.Nodes) (c : K) (x : Fin n → K),
      t.nodeKind v = .const c → (t.nodeSubtree v).eval bo x = c
  | _, .input _, .root, _, _, h => by simp [nodeKind] at h
  | _, .const c', .root, c, x, h => by
    have : c' = c := by simpa [nodeKind] using h
    subst this; exact LayeredTree.eval_const bo c' x
  | _, .add _ _, .root, _, _, h => by simp [nodeKind] at h
  | _, .mul _ _, .root, _, _, h => by simp [nodeKind] at h
  | _, .rel _ _ _ _, .root, _, _, h => by simp [nodeKind] at h
  | _, .add _ args, .addChild j v, c, x, h => eval_of_nodeKind_const (args j) v c x h
  | _, .mul _ args, .mulChild j v, c, x, h => eval_of_nodeKind_const (args j) v c x h
  | _, .rel _ _ lhs _, .leftChild v, c, x, h => eval_of_nodeKind_const lhs v c x h
  | _, .rel _ _ _ rhs, .rightChild v, c, x, h => eval_of_nodeKind_const rhs v c x h

/-- Evaluate an `input` node `v` directly from its `nodeKind`. -/
theorem LayeredTree.eval_of_nodeKind_input {O : Set RelOp} {n : ℕ} :
    ∀ {d : ℕ} (t : LayeredTree K O n d) (v : t.Nodes) (i : Fin n) (x : Fin n → K),
      t.nodeKind v = .input i → (t.nodeSubtree v).eval bo x = x i
  | _, .input i', .root, i, x, h => by
    have : i' = i := by simpa [nodeKind] using h
    subst this; exact LayeredTree.eval_input bo i' x
  | _, .const _, .root, _, _, h => by simp [nodeKind] at h
  | _, .add _ _, .root, _, _, h => by simp [nodeKind] at h
  | _, .mul _ _, .root, _, _, h => by simp [nodeKind] at h
  | _, .rel _ _ _ _, .root, _, _, h => by simp [nodeKind] at h
  | _, .add _ args, .addChild j v, i, x, h => eval_of_nodeKind_input (args j) v i x h
  | _, .mul _ args, .mulChild j v, i, x, h => eval_of_nodeKind_input (args j) v i x h
  | _, .rel _ _ lhs _, .leftChild v, i, x, h => eval_of_nodeKind_input lhs v i x h
  | _, .rel _ _ _ rhs, .rightChild v, i, x, h => eval_of_nodeKind_input rhs v i x h

/-- Sum over all `u : t.Nodes` satisfying `t.isChild u v` equals the sum over the children of an
`.add` node `v`. -/
theorem LayeredTree.sum_isChild_eq {O : Set RelOp} {n : ℕ} :
    ∀ {d : ℕ} (t : LayeredTree K O n d) (v : t.Nodes) (f : t.Nodes → K)
      (_hv : t.nodeKind v = .add) (x : Fin n → K),
      (∀ u, t.isChild u v → f u = (t.nodeSubtree u).eval bo x) →
      (∑ u : t.Nodes, by classical exact if t.isChild u v then f u else 0) =
        (t.nodeSubtree v).eval bo x
  | _, .input _, .root, _, hv, _, _ => by simp [nodeKind] at hv
  | _, .const _, .root, _, hv, _, _ => by simp [nodeKind] at hv
  | _, .add k args, .root, f, _, x, hf => by
    classical
    let _ (j : Fin k) : Fintype (args j).Nodes := LayeredTree.instFintypeNodes (args j)
    rw [Fintype.sum_equiv (LayeredTree.nodesAddEquiv args) _ (fun p =>
        match p with
        | Sum.inl () => 0
        | Sum.inr ⟨j, u⟩ => if u = .root then f (.addChild j u) else 0)]
    · rw [Fintype.sum_sum_type, Fintype.sum_unique, zero_add, Fintype.sum_sigma]
      change _ = (LayeredTree.add k args).eval bo x
      rw [LayeredTree.eval_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single .root]
      · simp only [↓reduceIte]
        exact hf (.addChild j .root) rfl
      · intro u _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro u
      cases u with
      | root => simp [nodesAddEquiv, isChild]
      | addChild j u' => by_cases hu : u' = .root <;> simp [nodesAddEquiv, isChild, hu]
  | _, .add k args, .addChild j v, f, hv, x, hf => by
    classical
    let _ (i : Fin k) : Fintype (args i).Nodes := LayeredTree.instFintypeNodes (args i)
    rw [Fintype.sum_equiv (LayeredTree.nodesAddEquiv args) _ (fun p =>
        match p with
        | Sum.inl () => 0
        | Sum.inr ⟨i, u⟩ =>
          if h : i = j then if (args j).isChild (h ▸ u) v then f (.addChild i u) else 0 else 0)]
    · rw [Fintype.sum_sum_type, Fintype.sum_unique, zero_add, Fintype.sum_sigma]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceDIte]
        exact sum_isChild_eq (args j) v (fun u => f (.addChild j u)) hv x
          (fun u hu => hf (.addChild j u) ⟨rfl, hu⟩)
      · intro i _ hij; exact Finset.sum_eq_zero fun u _ => by simp [hij]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro u
      cases u with
      | root => simp [nodesAddEquiv, isChild]
      | addChild i u' =>
        simp only [nodesAddEquiv, isChild]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
  | _, .mul _ _, .root, _, hv, _, _ => by simp [nodeKind] at hv
  | _, .mul k args, .mulChild j v, f, hv, x, hf => by
    classical
    let _ (i : Fin k) : Fintype (args i).Nodes := LayeredTree.instFintypeNodes (args i)
    rw [Fintype.sum_equiv (LayeredTree.nodesMulEquiv args) _ (fun p =>
        match p with
        | Sum.inl () => 0
        | Sum.inr ⟨i, u⟩ =>
          if h : i = j then if (args j).isChild (h ▸ u) v then f (.mulChild i u) else 0 else 0)]
    · rw [Fintype.sum_sum_type, Fintype.sum_unique, zero_add, Fintype.sum_sigma]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceDIte]
        exact sum_isChild_eq (args j) v (fun u => f (.mulChild j u)) hv x
          (fun u hu => hf (.mulChild j u) ⟨rfl, hu⟩)
      · intro i _ hij; exact Finset.sum_eq_zero fun u _ => by simp [hij]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro u
      cases u with
      | root => simp [nodesMulEquiv, isChild]
      | mulChild i u' =>
        simp only [nodesMulEquiv, isChild]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
  | _, .rel _ _ _ _, .root, _, hv, _, _ => by simp [nodeKind] at hv
  | _, .rel op hop lhs rhs, .leftChild v, f, hv, x, hf => by
    classical
    let _ := LayeredTree.instFintypeNodes lhs
    let _ := LayeredTree.instFintypeNodes rhs
    rw [Fintype.sum_equiv (LayeredTree.nodesRelEquiv op hop lhs rhs) _ (fun p =>
        match p with
        | Sum.inl () => 0
        | Sum.inr (Sum.inl u) => if lhs.isChild u v then f (.leftChild u) else 0
        | Sum.inr (Sum.inr _) => 0)]
    · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, zero_add,
        Finset.sum_const_zero, add_zero]
      exact sum_isChild_eq lhs v (fun u => f (.leftChild u)) hv x
        (fun u hu => hf (.leftChild u) hu)
    · intro u; cases u <;> simp [nodesRelEquiv, isChild]
  | _, .rel op hop lhs rhs, .rightChild v, f, hv, x, hf => by
    classical
    let _ := LayeredTree.instFintypeNodes lhs
    let _ := LayeredTree.instFintypeNodes rhs
    rw [Fintype.sum_equiv (LayeredTree.nodesRelEquiv op hop lhs rhs) _ (fun p =>
        match p with
        | Sum.inl () => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr u) => if rhs.isChild u v then f (.rightChild u) else 0)]
    · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, zero_add,
        Finset.sum_const_zero, zero_add]
      exact sum_isChild_eq rhs v (fun u => f (.rightChild u)) hv x
        (fun u hu => hf (.rightChild u) hu)
    · intro u; cases u <;> simp [nodesRelEquiv, isChild]

/-- Product version of `sum_isChild_eq` for `.mul` nodes. -/
theorem LayeredTree.prod_isChild_eq {O : Set RelOp} {n : ℕ} :
    ∀ {d : ℕ} (t : LayeredTree K O n d) (v : t.Nodes) (f : t.Nodes → K)
      (_hv : t.nodeKind v = .mul) (x : Fin n → K),
      (∀ u, t.isChild u v → f u = (t.nodeSubtree u).eval bo x) →
      (∏ u : t.Nodes, by classical exact if t.isChild u v then f u else 1) =
        (t.nodeSubtree v).eval bo x
  | _, .input _, .root, _, hv, _, _ => by simp [nodeKind] at hv
  | _, .const _, .root, _, hv, _, _ => by simp [nodeKind] at hv
  | _, .add _ _, .root, _, hv, _, _ => by simp [nodeKind] at hv
  | _, .add k args, .addChild j v, f, hv, x, hf => by
    classical
    let _ (i : Fin k) : Fintype (args i).Nodes := LayeredTree.instFintypeNodes (args i)
    rw [Fintype.prod_equiv (LayeredTree.nodesAddEquiv args) _ (fun p =>
        match p with
        | Sum.inl () => 1
        | Sum.inr ⟨i, u⟩ =>
          if h : i = j then if (args j).isChild (h ▸ u) v then f (.addChild i u) else 1 else 1)]
    · rw [Fintype.prod_sum_type, Fintype.prod_unique, one_mul, Fintype.prod_sigma]
      rw [Finset.prod_eq_single j]
      · simp only [↓reduceDIte]
        exact prod_isChild_eq (args j) v (fun u => f (.addChild j u)) hv x
          (fun u hu => hf (.addChild j u) ⟨rfl, hu⟩)
      · intro i _ hij; exact Finset.prod_eq_one fun u _ => by simp [hij]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro u
      cases u with
      | root => simp [nodesAddEquiv, isChild]
      | addChild i u' =>
        simp only [nodesAddEquiv, isChild]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
  | _, .mul k args, .root, f, _, x, hf => by
    classical
    let _ (j : Fin k) : Fintype (args j).Nodes := LayeredTree.instFintypeNodes (args j)
    rw [Fintype.prod_equiv (LayeredTree.nodesMulEquiv args) _ (fun p =>
        match p with
        | Sum.inl () => 1
        | Sum.inr ⟨j, u⟩ => if u = .root then f (.mulChild j u) else 1)]
    · rw [Fintype.prod_sum_type, Fintype.prod_unique, one_mul, Fintype.prod_sigma]
      change _ = (LayeredTree.mul k args).eval bo x
      rw [LayeredTree.eval_mul]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.prod_eq_single .root]
      · simp only [↓reduceIte]
        exact hf (.mulChild j .root) rfl
      · intro u _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro u
      cases u with
      | root => simp [nodesMulEquiv, isChild]
      | mulChild j u' => by_cases hu : u' = .root <;> simp [nodesMulEquiv, isChild, hu]
  | _, .mul k args, .mulChild j v, f, hv, x, hf => by
    classical
    let _ (i : Fin k) : Fintype (args i).Nodes := LayeredTree.instFintypeNodes (args i)
    rw [Fintype.prod_equiv (LayeredTree.nodesMulEquiv args) _ (fun p =>
        match p with
        | Sum.inl () => 1
        | Sum.inr ⟨i, u⟩ =>
          if h : i = j then if (args j).isChild (h ▸ u) v then f (.mulChild i u) else 1 else 1)]
    · rw [Fintype.prod_sum_type, Fintype.prod_unique, one_mul, Fintype.prod_sigma]
      rw [Finset.prod_eq_single j]
      · simp only [↓reduceDIte]
        exact prod_isChild_eq (args j) v (fun u => f (.mulChild j u)) hv x
          (fun u hu => hf (.mulChild j u) ⟨rfl, hu⟩)
      · intro i _ hij; exact Finset.prod_eq_one fun u _ => by simp [hij]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro u
      cases u with
      | root => simp [nodesMulEquiv, isChild]
      | mulChild i u' =>
        simp only [nodesMulEquiv, isChild]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
  | _, .rel _ _ _ _, .root, _, hv, _, _ => by simp [nodeKind] at hv
  | _, .rel op hop lhs rhs, .leftChild v, f, hv, x, hf => by
    classical
    let _ := LayeredTree.instFintypeNodes lhs
    let _ := LayeredTree.instFintypeNodes rhs
    rw [Fintype.prod_equiv (LayeredTree.nodesRelEquiv op hop lhs rhs) _ (fun p =>
        match p with
        | Sum.inl () => 1
        | Sum.inr (Sum.inl u) => if lhs.isChild u v then f (.leftChild u) else 1
        | Sum.inr (Sum.inr _) => 1)]
    · rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, one_mul,
        Finset.prod_const_one, mul_one]
      exact prod_isChild_eq lhs v (fun u => f (.leftChild u)) hv x
        (fun u hu => hf (.leftChild u) hu)
    · intro u; cases u <;> simp [nodesRelEquiv, isChild]
  | _, .rel op hop lhs rhs, .rightChild v, f, hv, x, hf => by
    classical
    let _ := LayeredTree.instFintypeNodes lhs
    let _ := LayeredTree.instFintypeNodes rhs
    rw [Fintype.prod_equiv (LayeredTree.nodesRelEquiv op hop lhs rhs) _ (fun p =>
        match p with
        | Sum.inl () => 1
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr u) => if rhs.isChild u v then f (.rightChild u) else 1)]
    · rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, one_mul,
        Finset.prod_const_one, one_mul]
      exact prod_isChild_eq rhs v (fun u => f (.rightChild u)) hv x
        (fun u hu => hf (.rightChild u) hu)
    · intro u; cases u <;> simp [nodesRelEquiv, isChild]

/-- Evaluating a `rel` node `v` via its unique left and right children. -/
theorem LayeredTree.rel_eval_via_children {O : Set RelOp} {n : ℕ} :
    ∀ {d : ℕ} (t : LayeredTree K O n d) (v : t.Nodes) (op : RelOp) (f : t.Nodes → K)
      (_hv : t.nodeKind v = .rel op) (x : Fin n → K),
      (∀ u, t.isLeftChild u v → f u = (t.nodeSubtree u).eval bo x) →
      (∀ u, t.isRightChild u v → f u = (t.nodeSubtree u).eval bo x) →
      bo.relChar op
        (∑ u : t.Nodes, by classical exact if t.isLeftChild u v then f u else 0)
        (∑ u : t.Nodes, by classical exact if t.isRightChild u v then f u else 0) =
        (t.nodeSubtree v).eval bo x
  | _, .input _, .root, _, _, hv, _, _, _ => by simp [nodeKind] at hv
  | _, .const _, .root, _, _, hv, _, _, _ => by simp [nodeKind] at hv
  | _, .add _ _, .root, _, _, hv, _, _, _ => by simp [nodeKind] at hv
  | _, .add k args, .addChild j v, op, f, hv, x, hL, hR => by
    classical
    let _ (i : Fin k) : Fintype (args i).Nodes := LayeredTree.instFintypeNodes (args i)
    have hLsum : (∑ u : (LayeredTree.add k args).Nodes,
        if (LayeredTree.add k args).isLeftChild u (.addChild j v) then f u else 0) =
        ∑ u : (args j).Nodes, if (args j).isLeftChild u v then f (.addChild j u) else 0 := by
      rw [Fintype.sum_equiv (LayeredTree.nodesAddEquiv args) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr ⟨i, u⟩ =>
            if h : i = j then
              if (args j).isLeftChild (h ▸ u) v then f (.addChild i u) else 0
            else 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_unique, zero_add, Fintype.sum_sigma,
          Finset.sum_eq_single j]
        · simp
        · intro i _ hij; exact Finset.sum_eq_zero fun u _ => by simp [hij]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro u; cases u with
        | root => simp [nodesAddEquiv, isLeftChild]
        | addChild i u' =>
          simp only [nodesAddEquiv, isLeftChild]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
    have hRsum : (∑ u : (LayeredTree.add k args).Nodes,
        if (LayeredTree.add k args).isRightChild u (.addChild j v) then f u else 0) =
        ∑ u : (args j).Nodes, if (args j).isRightChild u v then f (.addChild j u) else 0 := by
      rw [Fintype.sum_equiv (LayeredTree.nodesAddEquiv args) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr ⟨i, u⟩ =>
            if h : i = j then
              if (args j).isRightChild (h ▸ u) v then f (.addChild i u) else 0
            else 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_unique, zero_add, Fintype.sum_sigma,
          Finset.sum_eq_single j]
        · simp
        · intro i _ hij; exact Finset.sum_eq_zero fun u _ => by simp [hij]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro u; cases u with
        | root => simp [nodesAddEquiv, isRightChild]
        | addChild i u' =>
          simp only [nodesAddEquiv, isRightChild]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
    rw [hLsum, hRsum]
    exact rel_eval_via_children (args j) v op (fun u => f (.addChild j u)) hv x
      (fun u hu => hL (.addChild j u) ⟨rfl, hu⟩) (fun u hu => hR (.addChild j u) ⟨rfl, hu⟩)
  | _, .mul _ _, .root, _, _, hv, _, _, _ => by simp [nodeKind] at hv
  | _, .mul k args, .mulChild j v, op, f, hv, x, hL, hR => by
    classical
    let _ (i : Fin k) : Fintype (args i).Nodes := LayeredTree.instFintypeNodes (args i)
    have hLsum : (∑ u : (LayeredTree.mul k args).Nodes,
        if (LayeredTree.mul k args).isLeftChild u (.mulChild j v) then f u else 0) =
        ∑ u : (args j).Nodes, if (args j).isLeftChild u v then f (.mulChild j u) else 0 := by
      rw [Fintype.sum_equiv (LayeredTree.nodesMulEquiv args) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr ⟨i, u⟩ =>
            if h : i = j then
              if (args j).isLeftChild (h ▸ u) v then f (.mulChild i u) else 0
            else 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_unique, zero_add, Fintype.sum_sigma,
          Finset.sum_eq_single j]
        · simp
        · intro i _ hij; exact Finset.sum_eq_zero fun u _ => by simp [hij]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro u; cases u with
        | root => simp [nodesMulEquiv, isLeftChild]
        | mulChild i u' =>
          simp only [nodesMulEquiv, isLeftChild]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
    have hRsum : (∑ u : (LayeredTree.mul k args).Nodes,
        if (LayeredTree.mul k args).isRightChild u (.mulChild j v) then f u else 0) =
        ∑ u : (args j).Nodes, if (args j).isRightChild u v then f (.mulChild j u) else 0 := by
      rw [Fintype.sum_equiv (LayeredTree.nodesMulEquiv args) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr ⟨i, u⟩ =>
            if h : i = j then
              if (args j).isRightChild (h ▸ u) v then f (.mulChild i u) else 0
            else 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_unique, zero_add, Fintype.sum_sigma,
          Finset.sum_eq_single j]
        · simp
        · intro i _ hij; exact Finset.sum_eq_zero fun u _ => by simp [hij]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro u; cases u with
        | root => simp [nodesMulEquiv, isRightChild]
        | mulChild i u' =>
          simp only [nodesMulEquiv, isRightChild]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
    rw [hLsum, hRsum]
    exact rel_eval_via_children (args j) v op (fun u => f (.mulChild j u)) hv x
      (fun u hu => hL (.mulChild j u) ⟨rfl, hu⟩) (fun u hu => hR (.mulChild j u) ⟨rfl, hu⟩)
  | _, .rel op₀ hop lhs rhs, .root, op, f, hv, x, hL, hR => by
    classical
    let _ := LayeredTree.instFintypeNodes lhs
    let _ := LayeredTree.instFintypeNodes rhs
    have hop_eq : op₀ = op := by simpa [nodeKind] using hv
    subst hop_eq
    have hLsum : (∑ u : (LayeredTree.rel op₀ hop lhs rhs).Nodes,
        if (LayeredTree.rel op₀ hop lhs rhs).isLeftChild u .root then f u else 0) =
        lhs.eval bo x := by
      rw [Fintype.sum_equiv (LayeredTree.nodesRelEquiv op₀ hop lhs rhs) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr (Sum.inl u) => if u = .root then f (.leftChild u) else 0
          | Sum.inr (Sum.inr _) => 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, zero_add,
          Finset.sum_const_zero, add_zero, Finset.sum_eq_single .root]
        · simp only [↓reduceIte]; exact hL (.leftChild .root) rfl
        · intro u _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro u; cases u with
        | root => simp [nodesRelEquiv, isLeftChild]
        | leftChild u' => by_cases hu : u' = .root <;> simp [nodesRelEquiv, isLeftChild, hu]
        | rightChild _ => simp [nodesRelEquiv, isLeftChild]
    have hRsum : (∑ u : (LayeredTree.rel op₀ hop lhs rhs).Nodes,
        if (LayeredTree.rel op₀ hop lhs rhs).isRightChild u .root then f u else 0) =
        rhs.eval bo x := by
      rw [Fintype.sum_equiv (LayeredTree.nodesRelEquiv op₀ hop lhs rhs) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr u) => if u = .root then f (.rightChild u) else 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, zero_add,
          Finset.sum_const_zero, zero_add, Finset.sum_eq_single .root]
        · simp only [↓reduceIte]; exact hR (.rightChild .root) rfl
        · intro u _ hne; simp [hne]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro u; cases u with
        | root => simp [nodesRelEquiv, isRightChild]
        | leftChild _ => simp [nodesRelEquiv, isRightChild]
        | rightChild u' => by_cases hu : u' = .root <;> simp [nodesRelEquiv, isRightChild, hu]
    change bo.relChar op₀ _ _ = (LayeredTree.rel op₀ hop lhs rhs).eval bo x
    rw [LayeredTree.eval_rel, hLsum, hRsum]
  | _, .rel op₀ hop lhs rhs, .leftChild v, op, f, hv, x, hL, hR => by
    classical
    let _ := LayeredTree.instFintypeNodes lhs
    let _ := LayeredTree.instFintypeNodes rhs
    have hLsum : (∑ u : (LayeredTree.rel op₀ hop lhs rhs).Nodes,
        if (LayeredTree.rel op₀ hop lhs rhs).isLeftChild u (.leftChild v) then f u else 0) =
        ∑ u : lhs.Nodes, if lhs.isLeftChild u v then f (.leftChild u) else 0 := by
      rw [Fintype.sum_equiv (LayeredTree.nodesRelEquiv op₀ hop lhs rhs) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr (Sum.inl u) => if lhs.isLeftChild u v then f (.leftChild u) else 0
          | Sum.inr (Sum.inr _) => 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, zero_add,
          Finset.sum_const_zero, add_zero]
      · intro u; cases u <;> simp [nodesRelEquiv, isLeftChild]
    have hRsum : (∑ u : (LayeredTree.rel op₀ hop lhs rhs).Nodes,
        if (LayeredTree.rel op₀ hop lhs rhs).isRightChild u (.leftChild v) then f u else 0) =
        ∑ u : lhs.Nodes, if lhs.isRightChild u v then f (.leftChild u) else 0 := by
      rw [Fintype.sum_equiv (LayeredTree.nodesRelEquiv op₀ hop lhs rhs) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr (Sum.inl u) => if lhs.isRightChild u v then f (.leftChild u) else 0
          | Sum.inr (Sum.inr _) => 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, zero_add,
          Finset.sum_const_zero, add_zero]
      · intro u; cases u <;> simp [nodesRelEquiv, isRightChild]
    rw [hLsum, hRsum]
    exact rel_eval_via_children lhs v op (fun u => f (.leftChild u)) hv x
      (fun u hu => hL (.leftChild u) (by simpa [isLeftChild] using hu))
      (fun u hu => hR (.leftChild u) (by simpa [isRightChild] using hu))
  | _, .rel op₀ hop lhs rhs, .rightChild v, op, f, hv, x, hL, hR => by
    classical
    let _ := LayeredTree.instFintypeNodes lhs
    let _ := LayeredTree.instFintypeNodes rhs
    have hLsum : (∑ u : (LayeredTree.rel op₀ hop lhs rhs).Nodes,
        if (LayeredTree.rel op₀ hop lhs rhs).isLeftChild u (.rightChild v) then f u else 0) =
        ∑ u : rhs.Nodes, if rhs.isLeftChild u v then f (.rightChild u) else 0 := by
      rw [Fintype.sum_equiv (LayeredTree.nodesRelEquiv op₀ hop lhs rhs) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr u) => if rhs.isLeftChild u v then f (.rightChild u) else 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, zero_add,
          Finset.sum_const_zero, zero_add]
      · intro u; cases u <;> simp [nodesRelEquiv, isLeftChild]
    have hRsum : (∑ u : (LayeredTree.rel op₀ hop lhs rhs).Nodes,
        if (LayeredTree.rel op₀ hop lhs rhs).isRightChild u (.rightChild v) then f u else 0) =
        ∑ u : rhs.Nodes, if rhs.isRightChild u v then f (.rightChild u) else 0 := by
      rw [Fintype.sum_equiv (LayeredTree.nodesRelEquiv op₀ hop lhs rhs) _ (fun p =>
          match p with
          | Sum.inl () => 0
          | Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr u) => if rhs.isRightChild u v then f (.rightChild u) else 0)]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, zero_add,
          Finset.sum_const_zero, zero_add]
      · intro u; cases u <;> simp [nodesRelEquiv, isRightChild]
    rw [hLsum, hRsum]
    exact rel_eval_via_children rhs v op (fun u => f (.rightChild u)) hv x
      (fun u hu => hL (.rightChild u) (by simpa [isLeftChild] using hu))
      (fun u hu => hR (.rightChild u) (by simpa [isRightChild] using hu))

/-! ### Formula Combinators for Tuple Quantifiers and Finite Sums/Products -/

/-- Bind `k` consecutive variables `base, ..., base + k - 1` existentially. -/
def FOExtFormula.existsBlock {τ σ : RelVocab} {O : Set RelOp} (base : ℕ) :
    ℕ → FOExtFormula τ σ O → FOExtFormula τ σ O
  | 0, φ => φ
  | k + 1, φ => .exists_ (base + k) (existsBlock base k φ)

/-- Bind `k` consecutive variables `base, ..., base + k - 1` universally. -/
def FOExtFormula.forallBlock {τ σ : RelVocab} {O : Set RelOp} (base : ℕ) :
    ℕ → FOExtFormula τ σ O → FOExtFormula τ σ O
  | 0, φ => φ
  | k + 1, φ => .forall_ (base + k) (forallBlock base k φ)

/-- Update a partial assignment `s` on `base .. base + k - 1` with `a : Fin k → Fin m`. -/
def updateBlock {m : ℕ} (s : ℕ → Option (Fin m)) (base : ℕ) :
    ∀ {k : ℕ}, (Fin k → Fin m) → (ℕ → Option (Fin m))
  | 0, _ => s
  | k + 1, a =>
    Function.update (updateBlock s base (Fin.init a)) (base + k) (some (a (Fin.last k)))

theorem updateBlock_apply_in {m : ℕ} (s : ℕ → Option (Fin m)) (base : ℕ) :
    ∀ {k : ℕ} (a : Fin k → Fin m) (i : Fin k),
      updateBlock s base a (base + i.val) = some (a i)
  | 0, _, i => Fin.elim0 i
  | k + 1, a, i => by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [updateBlock]
    · have hne : base + i'.val ≠ base + k := by have := i'.isLt; omega
      simp only [updateBlock, Fin.val_castSucc, Function.update_of_ne hne]
      exact updateBlock_apply_in s base (Fin.init a) i'

theorem updateBlock_apply_out {m : ℕ} (s : ℕ → Option (Fin m)) (base : ℕ) :
    ∀ {k : ℕ} (a : Fin k → Fin m) {y : ℕ}, (y < base ∨ base + k ≤ y) →
      updateBlock s base a y = s y
  | 0, _, _, _ => by rfl
  | k + 1, a, y, hy => by
    have hne : y ≠ base + k := by omega
    simp only [updateBlock, Function.update_of_ne hne]
    exact updateBlock_apply_out s base (Fin.init a) (by omega)

theorem evalOpt_existsBlock {τ σ : RelVocab} {O : Set RelOp} {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (base : ℕ) : ∀ (k : ℕ) (φ : FOExtFormula τ σ O),
      (FOExtFormula.existsBlock base k φ).evalOpt bo π ρ s =
        ∑ a : Fin k → Fin m, φ.evalOpt bo π ρ (updateBlock s base a)
  | 0, φ => by
    simp [FOExtFormula.existsBlock, updateBlock]
  | k + 1, φ => by
    simp only [FOExtFormula.existsBlock, FOExtFormula.evalOpt_exists_]
    have hstep (b : Fin m) :
        (FOExtFormula.existsBlock base k φ).evalOpt bo π ρ
          (Function.update s (base + k) (some b)) =
        ∑ a : Fin k → Fin m, φ.evalOpt bo π ρ
          (Function.update (updateBlock s base a) (base + k) (some b)) := by
      rw [evalOpt_existsBlock π ρ _ base k φ]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      funext y
      by_cases hy : y = base + k
      · subst hy
        rw [Function.update_self, updateBlock_apply_out _ _ _ (Or.inr le_rfl),
          Function.update_self]
      · rw [Function.update_of_ne hy]
        by_cases hin : base ≤ y ∧ y < base + k
        · let i : Fin k := ⟨y - base, by omega⟩
          have hyi : y = base + i.val := by simp [i]; omega
          rw [hyi, updateBlock_apply_in, updateBlock_apply_in]
        · rw [updateBlock_apply_out _ _ _ (by omega),
            updateBlock_apply_out _ _ _ (by omega), Function.update_of_ne hy]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    let e : (Fin (k + 1) → Fin m) ≃ (Fin k → Fin m) × Fin m :=
      { toFun := fun a => (Fin.init a, a (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun a => Fin.snoc_init_self a
        right_inv := fun p => by ext <;> simp }
    rw [Fintype.sum_equiv e _ (fun p => φ.evalOpt bo π ρ
      (Function.update (updateBlock s base p.1) (base + k) (some p.2)))]
    · rw [Fintype.sum_prod_type]
    · intro a
      rfl

theorem evalOpt_forallBlock {τ σ : RelVocab} {O : Set RelOp} {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    (base : ℕ) : ∀ (k : ℕ) (φ : FOExtFormula τ σ O),
      (FOExtFormula.forallBlock base k φ).evalOpt bo π ρ s =
        ∏ a : Fin k → Fin m, φ.evalOpt bo π ρ (updateBlock s base a)
  | 0, φ => by
    simp [FOExtFormula.forallBlock, updateBlock]
  | k + 1, φ => by
    simp only [FOExtFormula.forallBlock, FOExtFormula.evalOpt_forall_]
    have hstep (b : Fin m) :
        (FOExtFormula.forallBlock base k φ).evalOpt bo π ρ
          (Function.update s (base + k) (some b)) =
        ∏ a : Fin k → Fin m, φ.evalOpt bo π ρ
          (Function.update (updateBlock s base a) (base + k) (some b)) := by
      rw [evalOpt_forallBlock π ρ _ base k φ]
      refine Finset.prod_congr rfl fun a _ => ?_
      congr 1
      funext y
      by_cases hy : y = base + k
      · subst hy
        rw [Function.update_self, updateBlock_apply_out _ _ _ (Or.inr le_rfl),
          Function.update_self]
      · rw [Function.update_of_ne hy]
        by_cases hin : base ≤ y ∧ y < base + k
        · let i : Fin k := ⟨y - base, by omega⟩
          have hyi : y = base + i.val := by simp [i]; omega
          rw [hyi, updateBlock_apply_in, updateBlock_apply_in]
        · rw [updateBlock_apply_out _ _ _ (by omega),
            updateBlock_apply_out _ _ _ (by omega), Function.update_of_ne hy]
    simp_rw [hstep]
    rw [Finset.prod_comm]
    let e : (Fin (k + 1) → Fin m) ≃ (Fin k → Fin m) × Fin m :=
      { toFun := fun a => (Fin.init a, a (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun a => Fin.snoc_init_self a
        right_inv := fun p => by ext <;> simp }
    rw [Fintype.prod_equiv e _ (fun p => φ.evalOpt bo π ρ
      (Function.update (updateBlock s base p.1) (base + k) (some p.2)))]
    · rw [Fintype.prod_prod_type]
    · intro a
      rfl

theorem freeVars_existsBlock {τ σ : RelVocab} {O : Set RelOp} (base : ℕ) :
    ∀ (k : ℕ) (φ : FOExtFormula τ σ O) (x : ℕ),
      x ∈ (FOExtFormula.existsBlock base k φ).freeVars ↔
        x ∈ φ.freeVars ∧ ¬ (base ≤ x ∧ x < base + k)
  | 0, φ, x => by simp [FOExtFormula.existsBlock]
  | k + 1, φ, x => by
    simp only [FOExtFormula.existsBlock, FOExtFormula.freeVars_exists_, Finset.mem_erase,
      freeVars_existsBlock base k φ x]
    constructor
    · rintro ⟨hne, hmem, hnot⟩
      exact ⟨hmem, by omega⟩
    · rintro ⟨hmem, hnot⟩
      exact ⟨by omega, hmem, by omega⟩

theorem freeVars_forallBlock {τ σ : RelVocab} {O : Set RelOp} (base : ℕ) :
    ∀ (k : ℕ) (φ : FOExtFormula τ σ O) (x : ℕ),
      x ∈ (FOExtFormula.forallBlock base k φ).freeVars ↔
        x ∈ φ.freeVars ∧ ¬ (base ≤ x ∧ x < base + k)
  | 0, φ, x => by simp [FOExtFormula.forallBlock]
  | k + 1, φ, x => by
    simp only [FOExtFormula.forallBlock, FOExtFormula.freeVars_forall_, Finset.mem_erase,
      freeVars_forallBlock base k φ x]
    constructor
    · rintro ⟨hne, hmem, hnot⟩
      exact ⟨hmem, by omega⟩
    · rintro ⟨hmem, hnot⟩
      exact ⟨by omega, hmem, by omega⟩

/-- Finite disjunction `⋁_{i : Fin k} fs i` (returning `zeroF` for `k = 0`). -/
def FOExtFormula.bigOr {τ σ : RelVocab} {O : Set RelOp} (zeroF : FOExtFormula τ σ O) :
    ∀ {k : ℕ}, (Fin k → FOExtFormula τ σ O) → FOExtFormula τ σ O
  | 0, _ => zeroF
  | k + 1, fs => .or (bigOr zeroF (Fin.init fs)) (fs (Fin.last k))

/-- Finite conjunction `⋀_{i : Fin k} fs i` (returning `oneF` for `k = 0`). -/
def FOExtFormula.bigAnd {τ σ : RelVocab} {O : Set RelOp} (oneF : FOExtFormula τ σ O) :
    ∀ {k : ℕ}, (Fin k → FOExtFormula τ σ O) → FOExtFormula τ σ O
  | 0, _ => oneF
  | k + 1, fs => .and (bigAnd oneF (Fin.init fs)) (fs (Fin.last k))

theorem evalOpt_bigOr {τ σ : RelVocab} {O : Set RelOp} {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    {zeroF : FOExtFormula τ σ O} (h0 : zeroF.evalOpt bo π ρ s = 0) :
    ∀ {k : ℕ} (fs : Fin k → FOExtFormula τ σ O),
      (FOExtFormula.bigOr zeroF fs).evalOpt bo π ρ s = ∑ i : Fin k, (fs i).evalOpt bo π ρ s
  | 0, _ => by simp [FOExtFormula.bigOr, h0]
  | k + 1, fs => by
    simp only [FOExtFormula.bigOr, FOExtFormula.evalOpt_or, Fin.sum_univ_castSucc]
    rw [evalOpt_bigOr π ρ s h0 (Fin.init fs)]
    rfl

theorem evalOpt_bigAnd {τ σ : RelVocab} {O : Set RelOp} {m : ℕ}
    (π : KInterp τ (Fin m) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin m))
    {oneF : FOExtFormula τ σ O} (h1 : oneF.evalOpt bo π ρ s = 1) :
    ∀ {k : ℕ} (fs : Fin k → FOExtFormula τ σ O),
      (FOExtFormula.bigAnd oneF fs).evalOpt bo π ρ s = ∏ i : Fin k, (fs i).evalOpt bo π ρ s
  | 0, _ => by simp [FOExtFormula.bigAnd, h1]
  | k + 1, fs => by
    simp only [FOExtFormula.bigAnd, FOExtFormula.evalOpt_and, Fin.prod_univ_castSucc]
    rw [evalOpt_bigAnd π ρ s h1 (Fin.init fs)]
    rfl

theorem freeVars_bigOr_subset {τ σ : RelVocab} {O : Set RelOp}
    {zeroF : FOExtFormula τ σ O} {S : Finset ℕ} (h0 : zeroF.freeVars ⊆ S) :
    ∀ {k : ℕ} (fs : Fin k → FOExtFormula τ σ O),
      (∀ i, (fs i).freeVars ⊆ S) → (FOExtFormula.bigOr zeroF fs).freeVars ⊆ S
  | 0, _, _ => h0
  | k + 1, fs, hfs => by
    simp only [FOExtFormula.bigOr, FOExtFormula.freeVars_or]
    exact Finset.union_subset
      (freeVars_bigOr_subset h0 (Fin.init fs) fun i => hfs i.castSucc) (hfs (Fin.last k))

theorem freeVars_bigAnd_subset {τ σ : RelVocab} {O : Set RelOp}
    {oneF : FOExtFormula τ σ O} {S : Finset ℕ} (h1 : oneF.freeVars ⊆ S) :
    ∀ {k : ℕ} (fs : Fin k → FOExtFormula τ σ O),
      (∀ i, (fs i).freeVars ⊆ S) → (FOExtFormula.bigAnd oneF fs).freeVars ⊆ S
  | 0, _, _ => h1
  | k + 1, fs, hfs => by
    simp only [FOExtFormula.bigAnd, FOExtFormula.freeVars_and]
    exact Finset.union_subset
      (freeVars_bigAnd_subset h1 (Fin.init fs) fun i => hfs i.castSucc) (hfs (Fin.last k))

/-! ### Coordinate Decoding of `encodeInterpFin` & Base Translation on `Fin 1` -/

private theorem exists_decodeLiteralIndex (τ : RelVocab) {m : ℕ} (_hm : 0 < m)
    (i : Fin (encLength τ m)) :
    ∃ l : Literal τ (Fin m),
      (encodeInterpFin τ (id : KInterp τ (Fin m) (Literal τ (Fin m))))[i.1]'(by
        rw [encodeInterpFin_length]; exact i.isLt) = l := by
  have hR : ∃ R : Fin τ.numRels, relOffset τ m R ≤ i.1 ∧
      i.1 < relOffset τ m R + m ^ max (τ.arity R) 1 * 2 := by
    have aux : ∀ (N : ℕ) (w : Fin N → ℕ) (x : ℕ), x < ∑ R : Fin N, w R →
        ∃ R : Fin N, (∑ S : Fin N, if S < R then w S else 0) ≤ x ∧
          x < (∑ S : Fin N, if S < R then w S else 0) + w R := by
      intro N w x hx
      induction N generalizing x with
      | zero => simp at hx
      | succ N ih =>
        rw [Fin.sum_univ_succ] at hx
        by_cases hlt : x < w 0
        · refine ⟨0, ?_, ?_⟩
          · simp
          · simp [hlt]
        · obtain ⟨R', h1, h2⟩ := ih (fun j => w j.succ) (x - w 0) (by omega)
          refine ⟨R'.succ, ?_, ?_⟩
          · simp only [Fin.sum_univ_succ, Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]
            omega
          · simp only [Fin.sum_univ_succ, Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff]
            omega
    have hilt : i.1 < ∑ R : Fin τ.numRels, m ^ max (τ.arity R) 1 * 2 := by
      rw [← encLength_eq_sum]; exact i.isLt
    obtain ⟨R, h1, h2⟩ := aux τ.numRels (fun R => m ^ max (τ.arity R) 1 * 2) i.1 hilt
    exact ⟨R, by rw [relOffset_eq_sum]; exact h1, by rw [relOffset_eq_sum]; exact h2⟩
  obtain ⟨R, hlo, hhi⟩ := hR
  set k := i.1 - relOffset τ m R
  set block := m ^ max (τ.arity R) 1
  have hk_lt : k < block * 2 := by omega
  let pos : Bool := decide (k < block)
  let rem : ℕ := if k < block then k else k - block
  have hrem_lt : rem < block := by dsimp [rem]; split_ifs <;> omega
  let args : Fin (τ.arity R) → Fin m :=
    if h0 : τ.arity R = 0 then fun j => Fin.elim0 (h0 ▸ j)
    else
      have hmax : max (τ.arity R) 1 = τ.arity R := max_eq_left (by omega)
      finPowEquiv m (τ.arity R) ⟨rem, by simpa [block, hmax] using hrem_lt⟩
  refine ⟨⟨R, pos, args⟩, ?_⟩
  let f : Fin τ.numRels → List (Literal τ (Fin m)) := fun S =>
    encodeRel τ (id : KInterp τ (Fin m) _) S
  have hk_f : k < (f R).length := by rw [encodeRel_length]; exact hk_lt
  have hoff : relOffset τ m R = ∑ S : Fin τ.numRels, if S < R then (f S).length else 0 := by
    rw [relOffset_eq_sum]
    exact Finset.sum_congr rfl fun S _ => by simp [f, encodeRel_length]
  have hmain := getElem_flatten_ofFn f R k hk_f
  have hi_eq : (∑ S : Fin τ.numRels, if S < R then (f S).length else 0) + k = i.1 := by
    rw [← hoff]; omega
  have hget : (encodeInterpFin τ (id : KInterp τ (Fin m) _))[i.1]'(by
      rw [encodeInterpFin_length]; exact i.isLt) = (f R)[k]'hk_f := by
    have hfl : encodeInterpFin τ (id : KInterp τ (Fin m) _) = (List.ofFn f).flatten :=
      encodeInterpFin_eq_flatten τ _
    simp only [hfl, ← hi_eq]
    exact hmain
  rw [hget]
  dsimp only [f]
  by_cases h0 : τ.arity R = 0
  · have hbm : block = m := by simp [block, h0]
    have heq_rel : encodeRel τ (id : KInterp τ (Fin m) _) R =
        List.replicate m ⟨R, true, fun j => Fin.elim0 (h0 ▸ j)⟩ ++
        List.replicate m ⟨R, false, fun j => Fin.elim0 (h0 ▸ j)⟩ :=
      encodeRel_eq_of_zero τ _ R h0
    have hidx_eq : (encodeRel τ (id : KInterp τ (Fin m) _) R)[k]'hk_f =
        (List.replicate m ⟨R, true, fun j => Fin.elim0 (h0 ▸ j)⟩ ++
          List.replicate m ⟨R, false, fun j => Fin.elim0 (h0 ▸ j)⟩)[k]'(by
            rw [← heq_rel]; exact hk_f) := by
      congr 1
    rw [hidx_eq]
    by_cases hkb : k < block
    · have hpos_t : pos = true := by simp [pos, hkb]
      have hkm : k < m := by omega
      rw [List.getElem_append_left (by simpa using hkm), List.getElem_replicate]
      simp only [hpos_t]
      congr 1; ext j; exact Fin.elim0 (h0 ▸ j)
    · have hpos_f : pos = false := by simp [pos, hkb]
      have hkm : m ≤ k := by omega
      rw [List.getElem_append_right (by simpa using hkm), List.getElem_replicate]
      simp only [hpos_f]
      congr 1; ext j; exact Fin.elim0 (h0 ▸ j)
  · have hmax : max (τ.arity R) 1 = τ.arity R := max_eq_left (by omega)
    have hbpow : block = m ^ τ.arity R := by simp [block, hmax]
    have heq_rel : encodeRel τ (id : KInterp τ (Fin m) _) R =
        List.ofFn (fun idx : Fin (m ^ τ.arity R) =>
          (⟨R, true, finPowEquiv m (τ.arity R) idx⟩ : Literal τ (Fin m))) ++
        List.ofFn (fun idx : Fin (m ^ τ.arity R) =>
          (⟨R, false, finPowEquiv m (τ.arity R) idx⟩ : Literal τ (Fin m))) :=
      encodeRel_eq_of_ne_zero τ _ R h0
    have hidx_eq : (encodeRel τ (id : KInterp τ (Fin m) _) R)[k]'hk_f =
        (List.ofFn (fun idx : Fin (m ^ τ.arity R) =>
            (⟨R, true, finPowEquiv m (τ.arity R) idx⟩ : Literal τ (Fin m))) ++
          List.ofFn (fun idx : Fin (m ^ τ.arity R) =>
            (⟨R, false, finPowEquiv m (τ.arity R) idx⟩ : Literal τ (Fin m))))[k]'(by
            rw [← heq_rel]; exact hk_f) := by
      congr 1
    rw [hidx_eq]
    by_cases hkb : k < block
    · have hpos_t : pos = true := by simp [pos, hkb]
      have hkp : k < m ^ τ.arity R := by omega
      rw [List.getElem_append_left (by simpa using hkp), List.getElem_ofFn]
      simp only [hpos_t, args, h0, ↓reduceDIte, rem, hkb, ↓reduceIte]
    · have hpos_f : pos = false := by simp [pos, hkb]
      have hkp : m ^ τ.arity R ≤ k := by omega
      rw [List.getElem_append_right (by simpa using hkp), List.getElem_ofFn]
      simp only [hpos_f, args, h0, ↓reduceDIte, rem, hkb, ↓reduceIte, List.length_ofFn, ← hbpow]

/-- Decode an index `i : Fin (encLength τ m)` into the literal `⟨R, pos, args⟩` (with `m > 0`)
that occupies coordinate `i` of `encodeInterpFin τ π`. -/
noncomputable def decodeLiteralIndex (τ : RelVocab) {m : ℕ} (hm : 0 < m)
    (i : Fin (encLength τ m)) : Literal τ (Fin m) :=
  (exists_decodeLiteralIndex τ hm i).choose

omit [CommSemiring K] in
theorem getElem_encodeInterpFin_eq_decodeLiteralIndex (τ : RelVocab) {m : ℕ} (hm : 0 < m)
    (i : Fin (encLength τ m)) (π : KInterp τ (Fin m) K) :
    (encodeInterpFin τ π)[i.1]'(by rw [encodeInterpFin_length]; exact i.isLt) =
      π (decodeLiteralIndex τ hm i) := by
  have hid : (encodeInterpFin τ (id : KInterp τ (Fin m) _))[i.1]'(by
      rw [encodeInterpFin_length]; exact i.isLt) = decodeLiteralIndex τ hm i :=
    (exists_decodeLiteralIndex τ hm i).choose_spec
  have hmap : encodeInterpFin τ π =
      (encodeInterpFin τ (id : KInterp τ (Fin m) _)).map π :=
    encodeInterpFin_map τ (id : KInterp τ (Fin m) _) π
  have hlt : i.1 < (encodeInterpFin τ (id : KInterp τ (Fin m) _)).length := by
    rw [encodeInterpFin_length]; exact i.isLt
  calc
    (encodeInterpFin τ π)[i.1]'(by rw [encodeInterpFin_length]; exact i.isLt)
      = ((encodeInterpFin τ (id : KInterp τ (Fin m) _)).map π)[i.1]'(by
          rw [List.length_map]; exact hlt) := by congr 1
    _ = π ((encodeInterpFin τ (id : KInterp τ (Fin m) _))[i.1]'hlt) := List.getElem_map _
    _ = π (decodeLiteralIndex τ hm i) := congrArg π hid

/-- Direct translation of a fixed finite `LayeredTree` on domain `Fin 1` into a sentence of
`FOExtFormula τ σ O`, using 0-ary built-in symbols for constants (`constSym`) and `∃ x, R(x,...,x)`
for input literals. -/
noncomputable def treeOnFinOneToSentence {τ σ : RelVocab} {O : Set RelOp}
    (zeroSym oneSym : Fin σ.numRels)
    (h0 : σ.arity zeroSym = 0) (h1 : σ.arity oneSym = 0) :
    ∀ {d : ℕ} (t : LayeredTree K O (encLength τ 1) d)
      (constSym : t.Nodes → Fin σ.numRels)
      (_hconst : ∀ u, σ.arity (constSym u) = 0),
      FOExtFormula τ σ O
  | _, .input i, _, _ =>
    let l := decodeLiteralIndex τ Nat.one_pos i
    if l.pos then .exists_ 0 (.relAtom l.rel fun _ => 0)
    else .exists_ 0 (.negRelAtom l.rel fun _ => 0)
  | _, .const _, constSym, hconst =>
    .builtInAtom (constSym .root) fun i => Fin.elim0 (hconst .root ▸ i)
  | _, .add _k args, constSym, hconst =>
    FOExtFormula.bigOr (.builtInAtom zeroSym fun i => Fin.elim0 (h0 ▸ i))
      fun j => treeOnFinOneToSentence zeroSym oneSym h0 h1 (args j)
        (fun u => constSym (.addChild j u)) (fun u => hconst (.addChild j u))
  | _, .mul _k args, constSym, hconst =>
    FOExtFormula.bigAnd (.builtInAtom oneSym fun i => Fin.elim0 (h1 ▸ i))
      fun j => treeOnFinOneToSentence zeroSym oneSym h0 h1 (args j)
        (fun u => constSym (.mulChild j u)) (fun u => hconst (.mulChild j u))
  | _, .rel op hop lhs rhs, constSym, hconst =>
    .cmp op hop
      (treeOnFinOneToSentence zeroSym oneSym h0 h1 lhs
        (fun u => constSym (.leftChild u)) (fun u => hconst (.leftChild u)))
      (treeOnFinOneToSentence zeroSym oneSym h0 h1 rhs
        (fun u => constSym (.rightChild u)) (fun u => hconst (.rightChild u)))

omit [CommSemiring K] in
theorem freeVars_treeOnFinOneToSentence {τ σ : RelVocab} {O : Set RelOp}
    (zeroSym oneSym : Fin σ.numRels)
    (h0 : σ.arity zeroSym = 0) (h1 : σ.arity oneSym = 0) :
    ∀ {d : ℕ} (t : LayeredTree K O (encLength τ 1) d)
      (constSym : t.Nodes → Fin σ.numRels)
      (hconst : ∀ u, σ.arity (constSym u) = 0),
      (treeOnFinOneToSentence zeroSym oneSym h0 h1 t constSym hconst).freeVars = ∅
  | _, .input i, _, _ => by
    simp only [treeOnFinOneToSentence]
    split_ifs <;>
    · ext x
      simp only [FOExtFormula.freeVars_exists_, FOExtFormula.freeVars_relAtom,
        FOExtFormula.freeVars_negRelAtom, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hne, _, rfl⟩
      exact hne rfl
  | _, .const _, constSym, hconst => by
    ext x
    simp only [treeOnFinOneToSentence, FOExtFormula.freeVars_builtInAtom, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨j, _⟩
    exact Fin.elim0 (hconst .root ▸ j)
  | _, .add k args, constSym, hconst => by
    rw [Finset.eq_empty_iff_forall_notMem]
    have hsub : (treeOnFinOneToSentence zeroSym oneSym h0 h1 (.add k args)
        constSym hconst).freeVars ⊆ ∅ := by
      refine freeVars_bigOr_subset ?_ _ fun j => ?_
      · intro x hx
        simp only [FOExtFormula.freeVars_builtInAtom, Finset.mem_image, Finset.mem_univ,
          true_and] at hx
        obtain ⟨i, _⟩ := hx
        exact Fin.elim0 (h0 ▸ i)
      · rw [freeVars_treeOnFinOneToSentence zeroSym oneSym h0 h1 (args j)]
    intro x hx
    exact Finset.notMem_empty x (hsub hx)
  | _, .mul k args, constSym, hconst => by
    rw [Finset.eq_empty_iff_forall_notMem]
    have hsub : (treeOnFinOneToSentence zeroSym oneSym h0 h1 (.mul k args)
        constSym hconst).freeVars ⊆ ∅ := by
      refine freeVars_bigAnd_subset ?_ _ fun j => ?_
      · intro x hx
        simp only [FOExtFormula.freeVars_builtInAtom, Finset.mem_image, Finset.mem_univ,
          true_and] at hx
        obtain ⟨i, _⟩ := hx
        exact Fin.elim0 (h1 ▸ i)
      · rw [freeVars_treeOnFinOneToSentence zeroSym oneSym h0 h1 (args j)]
    intro x hx
    exact Finset.notMem_empty x (hsub hx)
  | _, .rel op hop lhs rhs, constSym, hconst => by
    simp only [treeOnFinOneToSentence, FOExtFormula.freeVars_cmp,
      freeVars_treeOnFinOneToSentence zeroSym oneSym h0 h1 lhs,
      freeVars_treeOnFinOneToSentence zeroSym oneSym h0 h1 rhs, Finset.union_empty]

theorem evalOpt_treeOnFinOneToSentence {τ σ : RelVocab} {O : Set RelOp}
    (zeroSym oneSym : Fin σ.numRels)
    (h0 : σ.arity zeroSym = 0) (h1 : σ.arity oneSym = 0)
    (π : KInterp τ (Fin 1) K) (ρ : BuiltInInterp σ K) (s : ℕ → Option (Fin 1))
    (hρ0 : ∀ args, ρ 1 ⟨zeroSym, true, args⟩ = 0)
    (hρ1 : ∀ args, ρ 1 ⟨oneSym, true, args⟩ = 1) :
    ∀ {d : ℕ} (t : LayeredTree K O (encLength τ 1) d)
      (constSym : t.Nodes → Fin σ.numRels)
      (hconst : ∀ u, σ.arity (constSym u) = 0)
      (_hρc : ∀ u c args, t.nodeKind u = .const c → ρ 1 ⟨constSym u, true, args⟩ = c),
      (treeOnFinOneToSentence zeroSym oneSym h0 h1 t constSym hconst).evalOpt bo π ρ s =
        t.eval bo (fun i => (encodeInterpFin τ π)[i.1]'(by
          rw [encodeInterpFin_length]; exact i.isLt))
  | _, .input i, _, _, _ => by
    simp only [treeOnFinOneToSentence, LayeredTree.eval_input]
    rw [getElem_encodeInterpFin_eq_decodeLiteralIndex τ Nat.one_pos i π]
    rcases hlit : decodeLiteralIndex τ Nat.one_pos i with ⟨R, pos, args⟩
    cases pos with
    | true =>
      simp only [↓reduceIte, FOExtFormula.evalOpt_exists_, FOExtFormula.evalOpt_relAtom,
        Fin.sum_univ_one, Function.update_self, Option.isSome_some, implies_true, ↓reduceDIte]
      congr 1; congr 1; funext _; exact Subsingleton.elim _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, FOExtFormula.evalOpt_exists_,
        FOExtFormula.evalOpt_negRelAtom, Fin.sum_univ_one, Function.update_self,
        Option.isSome_some, implies_true, ↓reduceDIte]
      congr 1; congr 1; funext _; exact Subsingleton.elim _ _
  | _, .const c, constSym, hconst, hρc => by
    simp only [treeOnFinOneToSentence, FOExtFormula.evalOpt_builtInAtom, LayeredTree.eval_const]
    have hsome : ∀ i : Fin (σ.arity (constSym .root)), (s (Fin.elim0 (hconst .root ▸ i))).isSome :=
      fun i => Fin.elim0 (hconst .root ▸ i)
    simp only [hsome, implies_true, ↓reduceDIte]
    exact hρc .root c _ rfl
  | _, .add k args, constSym, hconst, hρc => by
    simp only [treeOnFinOneToSentence, LayeredTree.eval_add]
    rw [evalOpt_bigOr bo π ρ s (by
      simp only [FOExtFormula.evalOpt_builtInAtom]
      have hsome : ∀ i : Fin (σ.arity zeroSym), (s (Fin.elim0 (h0 ▸ i))).isSome :=
        fun i => Fin.elim0 (h0 ▸ i)
      simp only [hsome, implies_true, ↓reduceDIte]
      exact hρ0 _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact evalOpt_treeOnFinOneToSentence zeroSym oneSym h0 h1 π ρ s hρ0 hρ1 (args j)
      (fun u => constSym (.addChild j u)) (fun u => hconst (.addChild j u))
      (fun u c as hu => hρc (.addChild j u) c as hu)
  | _, .mul k args, constSym, hconst, hρc => by
    simp only [treeOnFinOneToSentence, LayeredTree.eval_mul]
    rw [evalOpt_bigAnd bo π ρ s (by
      simp only [FOExtFormula.evalOpt_builtInAtom]
      have hsome : ∀ i : Fin (σ.arity oneSym), (s (Fin.elim0 (h1 ▸ i))).isSome :=
        fun i => Fin.elim0 (h1 ▸ i)
      simp only [hsome, implies_true, ↓reduceDIte]
      exact hρ1 _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact evalOpt_treeOnFinOneToSentence zeroSym oneSym h0 h1 π ρ s hρ0 hρ1 (args j)
      (fun u => constSym (.mulChild j u)) (fun u => hconst (.mulChild j u))
      (fun u c as hu => hρc (.mulChild j u) c as hu)
  | _, .rel op hop lhs rhs, constSym, hconst, hρc => by
    simp only [treeOnFinOneToSentence, FOExtFormula.evalOpt_cmp, LayeredTree.eval_rel]
    congr 1
    · exact evalOpt_treeOnFinOneToSentence zeroSym oneSym h0 h1 π ρ s hρ0 hρ1 lhs
        (fun u => constSym (.leftChild u)) (fun u => hconst (.leftChild u))
        (fun u c as hu => hρc (.leftChild u) c as hu)
    · exact evalOpt_treeOnFinOneToSentence zeroSym oneSym h0 h1 π ρ s hρ0 hρ1 rhs
        (fun u => constSym (.rightChild u)) (fun u => hconst (.rightChild u))
        (fun u c as hu => hρc (.rightChild u) c as hu)

end TreeNodesEval

end Papers.arxiv_2502_12939
