module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zunchen Huang, Chenglu Jin, "Approximate
   Optimal Active Learning of Decision Trees", arXiv:2512.03971,
   https://arxiv.org/abs/2512.03971. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ExactOne
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2512_03971.HypothesisSpace
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# General CNF Encoding for Depth-`d` Decision Trees

This module formalizes the propositional CNF encoding of depth-`d` full binary decision trees from
Sections 4.1–4.5 and the two-copy SAT functional-equivalence check from Algorithm 2 (Section 3.2)
of Zunchen Huang and Chenglu Jin, *Approximate Optimal Active Learning of Decision Trees*
(`arXiv:2512.03971`), directly on top of `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.Clause.oneEncoding`,
and `Cslib.Logic.PL.CNF.modelCountOn`.

## Main definitions

* `Papers.arxiv_2512_03971.TreeStructVar`, `DTVar`: propositional variables `S_{u,i}`, `L_{v,c}`,
  and `R_w(x)` (Sections 4.1–4.3).
* `Papers.arxiv_2512_03971.phiSel`, `phiLeaf`, `phiRoot`, `phiProp`, `phiOracle`, `phiAll`:
  exact CNF constraints from Sections 4.1–4.5.
* `Papers.arxiv_2512_03971.phiPropBack`, `phiAllExact`: converse reachability clauses realizing
  both directions of the equivalences `R_{left} ↔ R_u ∧ x_i` and `R_{right} ↔ R_u ∧ ¬x_i` stated
  in Section 4.3.
* `Papers.arxiv_2512_03971.versionSpaceFinset`: finite set of trees in `ℋ_{d,n}` consistent with
  a sample `qs`.
* `Papers.arxiv_2512_03971.phiEquivCheck`: two-copy SAT formula checking whether two consistent
  trees in `V` disagree on an input `x` (Algorithm 2, lines 231–235).

## Main results

* `Papers.arxiv_2512_03971.phiAll_sound` and `phiAll_complete`: soundness and completeness of
  `phiAll` with respect to the version space `V`.
* `Papers.arxiv_2512_03971.projectedModels_phiAll_card_eq_versionSpace`: the projected model
  count of `phiAll` onto `{S_{u,i}, L_{v,c}}` equals `|V|` exactly.
* `Papers.arxiv_2512_03971.modelCountOn_phiAll_ne_versionSpace_counterexample`: formalization-note
  counterexample showing that for the one-directional `phiProp` clauses (Section 4.3), the
  unprojected model count on `d = 1, n = 1, q = 1` is `3 ≠ 2 = |V|`.
* `Papers.arxiv_2512_03971.modelCountOn_phiAllExact_eq_card_versionSpace`: adding the converse
  reachability clauses makes the unprojected `CNF.modelCountOn` equal `|V|` exactly.
* `Papers.arxiv_2512_03971.modelCountOn_phiAll_zero_queries`: before any queries (`q = 0`), the
  model count of `phiAll` equals `n ^ (2 ^ d - 1) * 2 ^ (2 ^ d)`.
* `Papers.arxiv_2512_03971.phiEquivCheck_unsat_iff_functionalEquiv` and
  `computes_oracle_of_phiEquivCheck_unsat`: soundness and completeness of the two-copy SAT check.
-/

public section

namespace Papers.arxiv_2512_03971

open Cslib.Logic.PL

/-- Structural propositional variables encoding a full binary decision tree:
internal feature selections `S_{u,i}` and leaf labels `L_{v,c}` (Sections 4.1–4.2). -/
inductive TreeStructVar (d n : ℕ) (Y : Type*) where
  /-- Variable `S_{u,i}`: internal node `u` tests feature `x_i`. -/
  | sel (u : InternalNode d) (i : Fin n)
  /-- Variable `L_{v,c}`: leaf `v` outputs label `c`. -/
  | leaf (v : Leaf d) (c : Y)
  deriving DecidableEq

/-- Complete variable set for the depth-`d` decision-tree CNF over `q` evaluated inputs
(Sections 4.1–4.3): `S_{u,i}`, `L_{v,c}`, and reachability `R_w(x^{(r)})`. -/
inductive DTVar (d n : ℕ) (Y : Type*) (q : ℕ) where
  /-- Variable `S_{u,i}`: internal node `u` tests feature `x_i`. -/
  | sel (u : InternalNode d) (i : Fin n)
  /-- Variable `L_{v,c}`: leaf `v` outputs label `c`. -/
  | leaf (v : Leaf d) (c : Y)
  /-- Variable `R_w(x^{(r)})`: query input `r` reaches tree node `w`. -/
  | reach (r : Fin q) (w : TreeNode d)
  deriving DecidableEq

/-- Equivalence between `TreeStructVar d n Y` and `(InternalNode d × Fin n) ⊕ (Leaf d × Y)`. -/
def treeStructVarEquiv (d n : ℕ) (Y : Type*) :
    TreeStructVar d n Y ≃ (InternalNode d × Fin n) ⊕ (Leaf d × Y) where
  toFun
    | .sel u i => Sum.inl (u, i)
    | .leaf v c => Sum.inr (v, c)
  invFun
    | Sum.inl (u, i) => .sel u i
    | Sum.inr (v, c) => .leaf v c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨u, i⟩ | ⟨v, c⟩ <;> rfl

/-- Equivalence between `DTVar d n Y q` and `TreeStructVar d n Y ⊕ (Fin q × TreeNode d)`. -/
def dtVarEquiv (d n : ℕ) (Y : Type*) (q : ℕ) :
    DTVar d n Y q ≃ TreeStructVar d n Y ⊕ (Fin q × TreeNode d) where
  toFun
    | .sel u i => Sum.inl (.sel u i)
    | .leaf v c => Sum.inl (.leaf v c)
    | .reach r w => Sum.inr (r, w)
  invFun
    | Sum.inl (.sel u i) => .sel u i
    | Sum.inl (.leaf v c) => .leaf v c
    | Sum.inr (r, w) => .reach r w
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨u, i⟩ | ⟨v, c⟩) | ⟨r, w⟩ <;> rfl

instance instFintypeTreeStructVar {d n : ℕ} {Y : Type*} [Fintype Y] :
    Fintype (TreeStructVar d n Y) :=
  Fintype.ofEquiv _ (treeStructVarEquiv d n Y).symm

instance instFintypeDTVar {d n : ℕ} {Y : Type*} [Fintype Y] {q : ℕ} :
    Fintype (DTVar d n Y q) :=
  Fintype.ofEquiv _ (dtVarEquiv d n Y q).symm

/-- Restrict an assignment on `DTVar d n Y q` to the structural variables `{S_{u,i}, L_{v,c}}`. -/
@[expose] def projectStruct {d n : ℕ} {Y : Type*} {q : ℕ}
    (σ : DTVar d n Y q → Bool) : TreeStructVar d n Y → Bool
  | .sel u i => σ (.sel u i)
  | .leaf v c => σ (.leaf v c)

/-- Sorted list of all labels in a finite linearly ordered label set `Y`. -/
def sortedLabels (Y : Type*) [Fintype Y] [LinearOrder Y] : List Y :=
  (Finset.univ : Finset Y).sort (· ≤ ·)

private theorem sortedLabels_nodup (Y : Type*) [Fintype Y] [LinearOrder Y] :
    (sortedLabels Y).Nodup :=
  Finset.sort_nodup Finset.univ (· ≤ ·)

private theorem mem_sortedLabels {Y : Type*} [Fintype Y] [LinearOrder Y] (c : Y) :
    c ∈ sortedLabels Y :=
  (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ c)

/-! ### CNF components (Sections 4.1–4.5) -/

/-- Section 4.1 (`\phi_{\mathrm{sel}}`): each internal node `u` selects exactly one feature
`i ∈ Fin n`, using `Clause.oneEncoding` (`⋁_i S_{u,i} ∧ ⋀_{i < j} (¬S_{u,i} ∨ ¬S_{u,j})`). -/
def phiSel (d n : ℕ) (Y : Type*) (q : ℕ) : CNF (DTVar d n Y q) :=
  (List.finRange (2 ^ d - 1)).flatMap fun u =>
    Clause.oneEncoding ((List.finRange n).map fun i => (DTVar.sel u i, true))

/-- Section 4.2 (`\phi_{\mathrm{leaf}}`): each leaf `v` receives exactly one label `c ∈ Y`,
using `Clause.oneEncoding` (`⋁_c L_{v,c} ∧ ⋀_{c < c'} (¬L_{v,c} ∨ ¬L_{v,c'})`). -/
def phiLeaf (d n : ℕ) (Y : Type*) [Fintype Y] [LinearOrder Y] (q : ℕ) :
    CNF (DTVar d n Y q) :=
  (List.finRange (2 ^ d)).flatMap fun v =>
    Clause.oneEncoding ((sortedLabels Y).map fun c => (DTVar.leaf v c, true))

/-- Section 4.3 (`\phi_{\mathrm{root}}`): the root node is reachable for every evaluated input
`r : Fin q`. -/
def phiRoot (d n : ℕ) (Y : Type*) (q : ℕ) : CNF (DTVar d n Y q) :=
  (List.finRange q).map fun r => [(DTVar.reach r (rootNode d), true)]

/-- Section 4.3 (`\phi_{\mathrm{prop-left}}` simplified for known constant `x i`):
when `x i = true`, adds `¬S_{u,i} ∨ ¬R_u(x) ∨ R_{left(u)}(x)`. When `x i = false`, the literal
`¬x_i` is true so the clause is tautologically satisfied and omitted. -/
def phiPropLeftClause {d n : ℕ} {Y : Type*} {q : ℕ}
    (r : Fin q) (x : Fin n → Bool) (u : InternalNode d) (i : Fin n) : CNF (DTVar d n Y q) :=
  if x i then
    [[(DTVar.sel u i, false), (DTVar.reach r (internalToNode u), false),
      (DTVar.reach r (leftChild u), true)]]
  else
    []

/-- Section 4.3 (`\phi_{\mathrm{prop-right}}` simplified for known constant `x i`):
when `x i = false`, adds `¬S_{u,i} ∨ ¬R_u(x) ∨ R_{right(u)}(x)`. When `x i = true`, the literal
`x_i` is true so the clause is tautologically satisfied and omitted. -/
def phiPropRightClause {d n : ℕ} {Y : Type*} {q : ℕ}
    (r : Fin q) (x : Fin n → Bool) (u : InternalNode d) (i : Fin n) : CNF (DTVar d n Y q) :=
  if !x i then
    [[(DTVar.sel u i, false), (DTVar.reach r (internalToNode u), false),
      (DTVar.reach r (rightChild u), true)]]
  else
    []

/-- Section 4.3 (`\phi_{\mathrm{prop}}`): full forward reachability propagation constraints across
all queries `r`, internal nodes `u`, and features `i`. -/
def phiProp {d n : ℕ} {Y : Type*} {q : ℕ}
    (xs : Fin q → Fin n → Bool) : CNF (DTVar d n Y q) :=
  (List.finRange q).flatMap fun r =>
    (List.finRange (2 ^ d - 1)).flatMap fun u =>
      (List.finRange n).flatMap fun i =>
        phiPropLeftClause r (xs r) u i ++ phiPropRightClause r (xs r) u i

/-- Converse reachability clauses completing the biconditionals `R_{left} ↔ R_u ∧ x_i` and
`R_{right} ↔ R_u ∧ ¬x_i` stated in Section 4.3:
`R_{left(u)} → R_u ∧ x_i` and `R_{right(u)} → R_u ∧ ¬x_i` whenever `S_{u,i}` holds. -/
def phiPropBackClause {d n : ℕ} {Y : Type*} {q : ℕ}
    (r : Fin q) (x : Fin n → Bool) (u : InternalNode d) (i : Fin n) : CNF (DTVar d n Y q) :=
  let leftParent : Clause (DTVar d n Y q) :=
    [(DTVar.sel u i, false), (DTVar.reach r (leftChild u), false),
      (DTVar.reach r (internalToNode u), true)]
  let rightParent : Clause (DTVar d n Y q) :=
    [(DTVar.sel u i, false), (DTVar.reach r (rightChild u), false),
      (DTVar.reach r (internalToNode u), true)]
  let branchBlock : Clause (DTVar d n Y q) :=
    if x i then
      [(DTVar.sel u i, false), (DTVar.reach r (rightChild u), false)]
    else
      [(DTVar.sel u i, false), (DTVar.reach r (leftChild u), false)]
  [leftParent, rightParent, branchBlock]

/-- Full converse reachability propagation formula across all queries, internal nodes, and
features. -/
def phiPropBack {d n : ℕ} {Y : Type*} {q : ℕ}
    (xs : Fin q → Fin n → Bool) : CNF (DTVar d n Y q) :=
  (List.finRange q).flatMap fun r =>
    (List.finRange (2 ^ d - 1)).flatMap fun u =>
      (List.finRange n).flatMap fun i =>
        phiPropBackClause r (xs r) u i

/-- Section 4.4 (`\phi_{\mathrm{oracle}}`): for every observed pair `(x^*, y^*)` and leaf `v`,
`¬R_v(x^*) ∨ L_{v, y^*}`. -/
def phiOracle {d n : ℕ} {Y : Type*} {q : ℕ}
    (qs : Fin q → (Fin n → Bool) × Y) : CNF (DTVar d n Y q) :=
  (List.finRange q).flatMap fun r =>
    (List.finRange (2 ^ d)).map fun v =>
      [(DTVar.reach r (leafToNode v), false), (DTVar.leaf v (qs r).2, true)]

/-- Section 4.5 (`\phi_{\mathrm{all}}`): the complete CNF encoding combining feature selection,
leaf labeling, root reachability, forward propagation, and oracle consistency. -/
def phiAll (d n : ℕ) (Y : Type*) [Fintype Y] [LinearOrder Y] {q : ℕ}
    (qs : Fin q → (Fin n → Bool) × Y) : CNF (DTVar d n Y q) :=
  phiSel d n Y q ++ phiLeaf d n Y q ++ phiRoot d n Y q ++
    phiProp (fun r => (qs r).1) ++ phiOracle qs

/-- Biconditional CNF encoding (`\phi_{\mathrm{all}} ∧ \phi_{\mathrm{prop-back}}`) realizing both
directions of the Section 4.3 reachability equivalences so that every consistent tree has a unique
satisfying assignment over all variables (exact unprojected model count). -/
def phiAllExact (d n : ℕ) (Y : Type*) [Fintype Y] [LinearOrder Y] {q : ℕ}
    (qs : Fin q → (Fin n → Bool) × Y) : CNF (DTVar d n Y q) :=
  phiAll d n Y qs ++ phiPropBack (fun r => (qs r).1)

/-- Version space `V` of all depth-`d` full binary decision trees consistent with sample `qs`. -/
def versionSpaceFinset (d n : ℕ) (Y : Type*) [Fintype Y] [DecidableEq Y] {q : ℕ}
    (qs : Fin q → (Fin n → Bool) × Y) : Finset (FullDecisionTree d (Fin n) Y) :=
  Finset.univ.filter fun t => ∀ r : Fin q, t.eval (qs r).1 = (qs r).2

theorem mem_versionSpaceFinset_iff {d n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}
    {qs : Fin q → (Fin n → Bool) × Y} {t : FullDecisionTree d (Fin n) Y} :
    t ∈ versionSpaceFinset d n Y qs ↔ ∀ r : Fin q, t.eval (qs r).1 = (qs r).2 := by
  simp [versionSpaceFinset]

/-- Structural variable assignment induced by a full binary decision tree `t`. -/
def structAssign {d n : ℕ} {Y : Type*} [DecidableEq Y]
    (t : FullDecisionTree d (Fin n) Y) : TreeStructVar d n Y → Bool
  | .sel u i => decide (t.featureAt u = i)
  | .leaf v c => decide (t.leafAt v = c)

/-- Canonical full variable assignment induced by a tree `t` and query inputs `xs`. -/
def canonicalAssign {d n : ℕ} {Y : Type*} [DecidableEq Y] {q : ℕ}
    (t : FullDecisionTree d (Fin n) Y) (xs : Fin q → Fin n → Bool) : DTVar d n Y q → Bool
  | .sel u i => decide (t.featureAt u = i)
  | .leaf v c => decide (t.leafAt v = c)
  | .reach r w => t.reaches (xs r) w

@[simp] theorem projectStruct_canonicalAssign {d n : ℕ} {Y : Type*} [DecidableEq Y] {q : ℕ}
    (t : FullDecisionTree d (Fin n) Y) (xs : Fin q → Fin n → Bool) :
    projectStruct (canonicalAssign t xs) = structAssign t := by
  funext v
  cases v <;> rfl

theorem structAssign_injective {d n : ℕ} {Y : Type*} [DecidableEq Y] :
    Function.Injective (structAssign (d := d) (n := n) (Y := Y)) := by
  intro t₁ t₂ h
  apply FullDecisionTree.ext_assignments
  · intro u
    have hu := congrFun h (.sel u (t₁.featureAt u))
    simp only [structAssign, decide_true] at hu
    exact (decide_eq_true_eq.mp hu.symm).symm
  · intro v
    have hv := congrFun h (.leaf v (t₁.leafAt v))
    simp only [structAssign, decide_true] at hv
    exact (decide_eq_true_eq.mp hv.symm).symm

theorem canonicalAssign_injective {d n : ℕ} {Y : Type*} [DecidableEq Y] {q : ℕ}
    (xs : Fin q → Fin n → Bool) :
    Function.Injective (fun t : FullDecisionTree d (Fin n) Y => canonicalAssign t xs) := by
  intro t₁ t₂ h
  dsimp only at h
  apply structAssign_injective
  rw [← projectStruct_canonicalAssign t₁ xs, ← projectStruct_canonicalAssign t₂ xs, h]

/-! ### Exact-one helper and component characterizations -/

private theorem countP_eq_one_iff_existsUnique {α : Type*} {l : List α} (hl : l.Nodup)
    (p : α → Bool) :
    l.countP p = 1 ↔ ∃! a, a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons]
    cases hx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih hl.2]
      constructor
      · rintro ⟨a, ⟨ha, hpa⟩, huniq⟩
        refine ⟨a, ⟨List.mem_cons_of_mem x ha, hpa⟩, ?_⟩
        rintro b ⟨hb, hpb⟩
        rcases List.mem_cons.mp hb with rfl | hbx
        · exact absurd hpb (by simp [hx])
        · exact huniq b ⟨hbx, hpb⟩
      · rintro ⟨a, ⟨ha, hpa⟩, huniq⟩
        rcases List.mem_cons.mp ha with rfl | hax
        · exact absurd hpa (by simp [hx])
        · exact ⟨a, ⟨hax, hpa⟩, fun b hb => huniq b ⟨List.mem_cons_of_mem x hb.1, hb.2⟩⟩
    · simp only [↓reduceIte, Nat.add_eq_right, List.countP_eq_zero]
      constructor
      · intro hrest
        refine ⟨x, ⟨List.mem_cons_self, hx⟩, ?_⟩
        rintro b ⟨hb, hpb⟩
        rcases List.mem_cons.mp hb with rfl | hbx
        · rfl
        · exact absurd hpb (hrest b hbx)
      · rintro ⟨a, ⟨ha, hpa⟩, huniq⟩ b hbx hpb
        have hax : x = a := huniq x ⟨List.mem_cons_self, hx⟩
        have hba : b = a := huniq b ⟨List.mem_cons_of_mem x hbx, hpb⟩
        exact hl.1 (by rwa [hax, ← hba])

private theorem eval_oneEncoding_posMap_iff {V α : Type*} {l : List α} (hl : l.Nodup)
    (hmem : ∀ a : α, a ∈ l) (f : α → V) (σ : V → Bool) :
    (Clause.oneEncoding (l.map fun a => (f a, true))).eval σ = true ↔
      ∃! a : α, σ (f a) = true := by
  rw [Clause.eval_oneEncoding, Clause.evalOne_eq_true_iff, List.countP_map]
  have hfn : ((Literal.eval σ) ∘ fun a => (f a, true)) = fun a => σ (f a) := by
    funext a
    simp [Literal.eval]
  rw [hfn, countP_eq_one_iff_existsUnique hl]
  constructor
  · rintro ⟨a, ⟨_, ha⟩, huniq⟩
    exact ⟨a, ha, fun b hb => huniq b ⟨hmem b, hb⟩⟩
  · rintro ⟨a, ha, huniq⟩
    exact ⟨a, ⟨hmem a, ha⟩, fun b hb => huniq b hb.2⟩

theorem eval_phiSel_eq_true_iff {d n : ℕ} {Y : Type*} {q : ℕ} (σ : DTVar d n Y q → Bool) :
    (phiSel d n Y q).eval σ = true ↔
      ∀ u : InternalNode d, ∃! i : Fin n, σ (.sel u i) = true := by
  rw [phiSel, CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h u
    exact (eval_oneEncoding_posMap_iff (List.nodup_finRange n) List.mem_finRange
      (fun i => DTVar.sel u i) σ).mp (h u (List.mem_finRange u))
  · intro h u _
    exact (eval_oneEncoding_posMap_iff (List.nodup_finRange n) List.mem_finRange
      (fun i => DTVar.sel u i) σ).mpr (h u)

theorem eval_phiLeaf_eq_true_iff {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] {q : ℕ}
    (σ : DTVar d n Y q → Bool) :
    (phiLeaf d n Y q).eval σ = true ↔
      ∀ v : Leaf d, ∃! c : Y, σ (.leaf v c) = true := by
  rw [phiLeaf, CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h v
    exact (eval_oneEncoding_posMap_iff (sortedLabels_nodup Y) mem_sortedLabels
      (fun c => DTVar.leaf v c) σ).mp (h v (List.mem_finRange v))
  · intro h v _
    exact (eval_oneEncoding_posMap_iff (sortedLabels_nodup Y) mem_sortedLabels
      (fun c => DTVar.leaf v c) σ).mpr (h v)

theorem eval_phiRoot_eq_true_iff {d n : ℕ} {Y : Type*} {q : ℕ} (σ : DTVar d n Y q → Bool) :
    (phiRoot d n Y q).eval σ = true ↔
      ∀ r : Fin q, σ (.reach r (rootNode d)) = true := by
  rw [phiRoot, CNF.eval_map_eq_true_iff]
  simp only [List.mem_finRange, true_implies, Clause.eval_eq_true_iff, List.mem_singleton,
    exists_eq_left]

theorem eval_phiProp_eq_true_iff {d n : ℕ} {Y : Type*} {q : ℕ}
    (xs : Fin q → Fin n → Bool) (σ : DTVar d n Y q → Bool) :
    (phiProp xs).eval σ = true ↔
      ∀ (r : Fin q) (u : InternalNode d) (i : Fin n),
        σ (.sel u i) = true → σ (.reach r (internalToNode u)) = true →
        ((xs r i = true → σ (.reach r (leftChild u)) = true) ∧
         (xs r i = false → σ (.reach r (rightChild u)) = true)) := by
  simp only [phiProp, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies,
    CNF.eval_append, Bool.and_eq_true]
  constructor
  · intro h r u i hsel hru
    have hru' := h r u i
    constructor
    · intro hxi
      have h1 := hru'.1
      simp only [phiPropLeftClause, hxi, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
        Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with ⟨l, rfl | rfl | rfl, hl⟩
      · exact absurd hsel (by simp [hl])
      · exact absurd hru (by simp [hl])
      · exact hl
    · intro hxi
      have h2 := hru'.2
      simp only [phiPropRightClause, hxi, Bool.not_false, ↓reduceIte, CNF.eval_cons, CNF.eval_nil,
        Bool.and_true, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with ⟨l, rfl | rfl | rfl, hl⟩
      · exact absurd hsel (by simp [hl])
      · exact absurd hru (by simp [hl])
      · exact hl
  · intro h r u i
    constructor
    · cases hxi : xs r i
      · simp [phiPropLeftClause, hxi]
      · simp only [phiPropLeftClause, hxi, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
          Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
        by_cases hsel : σ (.sel u i) = true
        · by_cases hru : σ (.reach r (internalToNode u)) = true
          · exact ⟨(DTVar.reach r (leftChild u), true), Or.inr (Or.inr rfl),
              (h r u i hsel hru).1 hxi⟩
          · exact ⟨(DTVar.reach r (internalToNode u), false), Or.inr (Or.inl rfl),
              Bool.eq_false_iff.mpr hru⟩
        · exact ⟨(DTVar.sel u i, false), Or.inl rfl, Bool.eq_false_iff.mpr hsel⟩
    · cases hxi : xs r i
      · simp only [phiPropRightClause, hxi, Bool.not_false, ↓reduceIte, CNF.eval_cons,
          CNF.eval_nil, Bool.and_true, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil,
          or_false]
        by_cases hsel : σ (.sel u i) = true
        · by_cases hru : σ (.reach r (internalToNode u)) = true
          · exact ⟨(DTVar.reach r (rightChild u), true), Or.inr (Or.inr rfl),
              (h r u i hsel hru).2 hxi⟩
          · exact ⟨(DTVar.reach r (internalToNode u), false), Or.inr (Or.inl rfl),
              Bool.eq_false_iff.mpr hru⟩
        · exact ⟨(DTVar.sel u i, false), Or.inl rfl, Bool.eq_false_iff.mpr hsel⟩
      · simp [phiPropRightClause, hxi]

theorem eval_phiPropBack_eq_true_iff {d n : ℕ} {Y : Type*} {q : ℕ}
    (xs : Fin q → Fin n → Bool) (σ : DTVar d n Y q → Bool) :
    (phiPropBack xs).eval σ = true ↔
      ∀ (r : Fin q) (u : InternalNode d) (i : Fin n),
        σ (.sel u i) = true →
        ((σ (.reach r (leftChild u)) = true →
            σ (.reach r (internalToNode u)) = true ∧ xs r i = true) ∧
         (σ (.reach r (rightChild u)) = true →
            σ (.reach r (internalToNode u)) = true ∧ xs r i = false)) := by
  simp only [phiPropBack, CNF.eval_flatMap_eq_true_iff, List.mem_finRange, true_implies]
  constructor
  · intro h r u i hsel
    have hcl := h r u i
    simp only [phiPropBackClause, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
      Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with ⟨hL, hR, hB⟩
    constructor
    · intro hrl
      refine ⟨?_, ?_⟩
      · rcases hL with ⟨l, rfl | rfl | rfl, hl⟩
        · exact absurd hsel (by simp [hl])
        · exact absurd hrl (by simp [hl])
        · exact hl
      · cases hxi : xs r i
        · simp only [hxi, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hB
          rcases hB with ⟨l, rfl | rfl, hl⟩
          · exact absurd hsel (by simp [hl])
          · exact absurd hrl (by simp [hl])
        · rfl
    · intro hrr
      refine ⟨?_, ?_⟩
      · rcases hR with ⟨l, rfl | rfl | rfl, hl⟩
        · exact absurd hsel (by simp [hl])
        · exact absurd hrr (by simp [hl])
        · exact hl
      · cases hxi : xs r i
        · rfl
        · simp only [hxi, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hB
          rcases hB with ⟨l, rfl | rfl, hl⟩
          · exact absurd hsel (by simp [hl])
          · exact absurd hrr (by simp [hl])
  · intro h r u i
    simp only [phiPropBackClause, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Bool.and_eq_true,
      Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hsel : σ (.sel u i) = true
    · have hu := h r u i hsel
      refine ⟨?_, ?_, ?_⟩
      · by_cases hrl : σ (.reach r (leftChild u)) = true
        · exact ⟨(_, true), Or.inr (Or.inr rfl), (hu.1 hrl).1⟩
        · exact ⟨(_, false), Or.inr (Or.inl rfl), Bool.eq_false_iff.mpr hrl⟩
      · by_cases hrr : σ (.reach r (rightChild u)) = true
        · exact ⟨(_, true), Or.inr (Or.inr rfl), (hu.2 hrr).1⟩
        · exact ⟨(_, false), Or.inr (Or.inl rfl), Bool.eq_false_iff.mpr hrr⟩
      · cases hxi : xs r i
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          have hrl : σ (.reach r (leftChild u)) = false := by
            by_contra hne
            have h1 := (hu.1 (Bool.eq_true_of_not_eq_false hne)).2
            simp [hxi] at h1
          exact ⟨(_, false), Or.inr rfl, hrl⟩
        · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          have hrr : σ (.reach r (rightChild u)) = false := by
            by_contra hne
            have h1 := (hu.2 (Bool.eq_true_of_not_eq_false hne)).2
            simp [hxi] at h1
          exact ⟨(_, false), Or.inr rfl, hrr⟩
    · have hsf : σ (.sel u i) = false := Bool.eq_false_iff.mpr hsel
      refine ⟨⟨(_, false), Or.inl rfl, hsf⟩, ⟨(_, false), Or.inl rfl, hsf⟩, ?_⟩
      cases xs r i
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨(_, false), Or.inl rfl, hsf⟩
      · simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨(_, false), Or.inl rfl, hsf⟩

theorem eval_phiOracle_eq_true_iff {d n : ℕ} {Y : Type*} {q : ℕ}
    (qs : Fin q → (Fin n → Bool) × Y) (σ : DTVar d n Y q → Bool) :
    (phiOracle qs).eval σ = true ↔
      ∀ (r : Fin q) (v : Leaf d),
        σ (.reach r (leafToNode v)) = true → σ (.leaf v (qs r).2) = true := by
  simp only [phiOracle, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
    List.mem_finRange, true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · intro h r v hrv
    rcases h r v with ⟨l, rfl | rfl, hl⟩
    · exact absurd hrv (by simp [hl])
    · exact hl
  · intro h r v
    by_cases hrv : σ (.reach r (leafToNode v)) = true
    · exact ⟨(_, true), Or.inr rfl, h r v hrv⟩
    · exact ⟨(_, false), Or.inl rfl, Bool.eq_false_iff.mpr hrv⟩

/-! ### Decoding, soundness, completeness, and model counting -/

private theorem exists_tree_of_sel_leaf {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] {q : ℕ}
    {σ : DTVar d n Y q → Bool}
    (hsel : (phiSel d n Y q).eval σ = true)
    (hleaf : (phiLeaf d n Y q).eval σ = true) :
    ∃! t : FullDecisionTree d (Fin n) Y, projectStruct σ = structAssign t := by
  classical
  have hs := (eval_phiSel_eq_true_iff σ).mp hsel
  have hl := (eval_phiLeaf_eq_true_iff σ).mp hleaf
  let f : InternalNode d → Fin n := fun u => (hs u).choose
  let l : Leaf d → Y := fun v => (hl v).choose
  let t := FullDecisionTree.ofAssignments f l
  have ht : projectStruct σ = structAssign t := by
    funext var
    cases var with
    | sel u i =>
      have hfu : t.featureAt u = f u := FullDecisionTree.featureAt_ofAssignments f l u
      rw [projectStruct, structAssign, hfu, Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · intro hσ
        exact ((hs u).choose_spec.2 i hσ).symm
      · intro heq
        subst heq
        exact (hs u).choose_spec.1
    | leaf v c =>
      have hlv : t.leafAt v = l v := FullDecisionTree.leafAt_ofAssignments f l v
      rw [projectStruct, structAssign, hlv, Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · intro hσ
        exact ((hl v).choose_spec.2 c hσ).symm
      · intro heq
        subst heq
        exact (hl v).choose_spec.1
  exact ⟨t, ht, fun t' ht' => structAssign_injective (ht'.symm.trans ht)⟩

private theorem reach_of_reaches {d n : ℕ} {Y : Type*} [DecidableEq Y] {q : ℕ}
    {xs : Fin q → Fin n → Bool} {σ : DTVar d n Y q → Bool}
    {t : FullDecisionTree d (Fin n) Y}
    (hproj : projectStruct σ = structAssign t)
    (hroot : (phiRoot d n Y q).eval σ = true)
    (hprop : (phiProp xs).eval σ = true)
    (r : Fin q) (w : TreeNode d) :
    t.reaches (xs r) w = true → σ (.reach r w) = true := by
  have hroot' := (eval_phiRoot_eq_true_iff σ).mp hroot
  have hprop' := (eval_phiProp_eq_true_iff xs σ).mp hprop
  induction hval : w.val using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    by_cases hw : w = rootNode d
    · subst hw
      intro _
      exact hroot' r
    · obtain ⟨u, hult, hleft | hright⟩ := eq_leftChild_or_rightChild_of_ne_root hw
      · subst hleft
        rw [FullDecisionTree.reaches_leftChild, Bool.and_eq_true]
        rintro ⟨hru, hxi⟩
        have hσu : σ (.reach r (internalToNode u)) = true :=
          ih u.val (by omega) (internalToNode u) rfl hru
        have hsel : σ (.sel u (t.featureAt u)) = true := by
          have := congrFun hproj (.sel u (t.featureAt u))
          simpa [projectStruct, structAssign] using this
        exact (hprop' r u (t.featureAt u) hsel hσu).1 hxi
      · subst hright
        rw [FullDecisionTree.reaches_rightChild, Bool.and_eq_true, Bool.not_eq_true']
        rintro ⟨hru, hxi⟩
        have hσu : σ (.reach r (internalToNode u)) = true :=
          ih u.val (by omega) (internalToNode u) rfl hru
        have hsel : σ (.sel u (t.featureAt u)) = true := by
          have := congrFun hproj (.sel u (t.featureAt u))
          simpa [projectStruct, structAssign] using this
        exact (hprop' r u (t.featureAt u) hsel hσu).2 hxi

private theorem reach_eq_reaches_of_exact {d n : ℕ} {Y : Type*} [DecidableEq Y] {q : ℕ}
    {xs : Fin q → Fin n → Bool} {σ : DTVar d n Y q → Bool}
    {t : FullDecisionTree d (Fin n) Y}
    (hproj : projectStruct σ = structAssign t)
    (hroot : (phiRoot d n Y q).eval σ = true)
    (hprop : (phiProp xs).eval σ = true)
    (hback : (phiPropBack xs).eval σ = true)
    (r : Fin q) (w : TreeNode d) :
    σ (.reach r w) = t.reaches (xs r) w := by
  have hback' := (eval_phiPropBack_eq_true_iff xs σ).mp hback
  induction hval : w.val using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    rw [Bool.eq_iff_iff]
    refine ⟨?_, reach_of_reaches hproj hroot hprop r w⟩
    intro hσw
    by_cases hw : w = rootNode d
    · subst hw
      exact FullDecisionTree.reaches_root t (xs r)
    · obtain ⟨u, hult, hleft | hright⟩ := eq_leftChild_or_rightChild_of_ne_root hw
      · subst hleft
        have hsel : σ (.sel u (t.featureAt u)) = true := by
          have := congrFun hproj (.sel u (t.featureAt u))
          simpa [projectStruct, structAssign] using this
        obtain ⟨hσu, hxi⟩ := (hback' r u (t.featureAt u) hsel).1 hσw
        have hru : t.reaches (xs r) (internalToNode u) = true := by
          rw [← ih u.val (by omega) (internalToNode u) rfl]
          exact hσu
        rw [FullDecisionTree.reaches_leftChild, hru, hxi]
        rfl
      · subst hright
        have hsel : σ (.sel u (t.featureAt u)) = true := by
          have := congrFun hproj (.sel u (t.featureAt u))
          simpa [projectStruct, structAssign] using this
        obtain ⟨hσu, hxi⟩ := (hback' r u (t.featureAt u) hsel).2 hσw
        have hru : t.reaches (xs r) (internalToNode u) = true := by
          rw [← ih u.val (by omega) (internalToNode u) rfl]
          exact hσu
        rw [FullDecisionTree.reaches_rightChild, hru, hxi]
        rfl

/-- **Soundness of `\phi_{\mathrm{all}}` (Section 4.5)**: every satisfying assignment `σ` of
`phiAll d n Y qs` uniquely decodes on its structural variables `{S_{u,i}, L_{v,c}}` to a full
binary decision tree `t ∈ versionSpaceFinset d n Y qs` consistent with all queries `qs`. -/
theorem phiAll_sound {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] {q : ℕ}
    {qs : Fin q → (Fin n → Bool) × Y} {σ : DTVar d n Y q → Bool}
    (hsat : (phiAll d n Y qs).eval σ = true) :
    ∃! t : FullDecisionTree d (Fin n) Y,
      t ∈ versionSpaceFinset d n Y qs ∧ projectStruct σ = structAssign t := by
  simp only [phiAll, CNF.eval_append, Bool.and_eq_true] at hsat
  rcases hsat with ⟨⟨⟨⟨hsel, hleaf⟩, hroot⟩, hprop⟩, horacle⟩
  obtain ⟨t, hproj, huniq⟩ := exists_tree_of_sel_leaf hsel hleaf
  have horacle' := (eval_phiOracle_eq_true_iff qs σ).mp horacle
  have hmem : t ∈ versionSpaceFinset d n Y qs := by
    rw [mem_versionSpaceFinset_iff]
    intro r
    let v := t.evalLeaf (qs r).1
    have hreach : t.reaches (qs r).1 (leafToNode v) = true :=
      (t.reaches_leafToNode_iff (qs r).1 v).mpr rfl
    have hσv : σ (.reach r (leafToNode v)) = true :=
      reach_of_reaches hproj hroot hprop r (leafToNode v) hreach
    have hσl : σ (.leaf v (qs r).2) = true := horacle' r v hσv
    have heq := congrFun hproj (.leaf v (qs r).2)
    simp only [projectStruct, hσl, structAssign] at heq
    rw [t.eval_eq_leafAt_evalLeaf (qs r).1]
    exact decide_eq_true_eq.mp heq.symm
  exact ⟨t, ⟨hmem, hproj⟩, fun t' ht' => huniq t' ht'.2⟩

/-- **Completeness of `\phi_{\mathrm{all}}^{\leftrightarrow}` and `\phi_{\mathrm{all}}`**:
every consistent full decision tree `t ∈ versionSpaceFinset d n Y qs` satisfies both `phiAllExact`
and `phiAll` via its canonical assignment `canonicalAssign t (fun r => (qs r).1)`. -/
theorem phiAllExact_complete {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] {q : ℕ}
    {qs : Fin q → (Fin n → Bool) × Y} {t : FullDecisionTree d (Fin n) Y}
    (ht : t ∈ versionSpaceFinset d n Y qs) :
    (phiAllExact d n Y qs).eval (canonicalAssign t (fun r => (qs r).1)) = true := by
  rw [mem_versionSpaceFinset_iff] at ht
  simp only [phiAllExact, phiAll, CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [eval_phiSel_eq_true_iff]
    intro u
    exact ⟨t.featureAt u, by simp [canonicalAssign], fun i hi => by
      simp only [canonicalAssign, decide_eq_true_eq] at hi; exact hi.symm⟩
  · rw [eval_phiLeaf_eq_true_iff]
    intro v
    exact ⟨t.leafAt v, by simp [canonicalAssign], fun c hc => by
      simp only [canonicalAssign, decide_eq_true_eq] at hc; exact hc.symm⟩
  · rw [eval_phiRoot_eq_true_iff]
    intro r
    exact t.reaches_root (qs r).1
  · rw [eval_phiProp_eq_true_iff]
    intro r u i hsel hru
    simp only [canonicalAssign, decide_eq_true_eq] at hsel hru
    subst hsel
    exact ⟨fun hxi => by simp [canonicalAssign, hru, hxi],
      fun hxi => by simp [canonicalAssign, hru, hxi]⟩
  · rw [eval_phiOracle_eq_true_iff]
    intro r v hrv
    have hv : v = t.evalLeaf (qs r).1 := (t.reaches_leafToNode_iff (qs r).1 v).mp hrv
    subst hv
    simp only [canonicalAssign, decide_eq_true_eq]
    rw [← t.eval_eq_leafAt_evalLeaf (qs r).1]
    exact ht r
  · rw [eval_phiPropBack_eq_true_iff]
    intro r u i hsel
    simp only [canonicalAssign, decide_eq_true_eq] at hsel
    subst hsel
    exact ⟨fun hrl => by
        simp only [canonicalAssign, FullDecisionTree.reaches_leftChild, Bool.and_eq_true] at hrl
        exact hrl,
      fun hrr => by
        simp only [canonicalAssign, FullDecisionTree.reaches_rightChild, Bool.and_eq_true,
          Bool.not_eq_true'] at hrr
        exact hrr⟩

/-- Completeness of the paper's `phiAll` (Section 4.5). -/
theorem phiAll_complete {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] {q : ℕ}
    {qs : Fin q → (Fin n → Bool) × Y} {t : FullDecisionTree d (Fin n) Y}
    (ht : t ∈ versionSpaceFinset d n Y qs) :
    (phiAll d n Y qs).eval (canonicalAssign t (fun r => (qs r).1)) = true := by
  have h := phiAllExact_complete ht
  simp only [phiAllExact, CNF.eval_append, Bool.and_eq_true] at h
  exact h.1

/-- Exact characterization of all satisfying assignments of the biconditional encoding
`phiAllExact`: they are in 1-to-1 correspondence with consistent trees in `versionSpaceFinset`. -/
theorem phiAllExact_eval_eq_true_iff {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] {q : ℕ}
    {qs : Fin q → (Fin n → Bool) × Y} {σ : DTVar d n Y q → Bool} :
    (phiAllExact d n Y qs).eval σ = true ↔
      ∃ t ∈ versionSpaceFinset d n Y qs, σ = canonicalAssign t (fun r => (qs r).1) := by
  constructor
  · intro hsat
    simp only [phiAllExact, CNF.eval_append, Bool.and_eq_true] at hsat
    obtain ⟨t, ⟨hmem, hproj⟩, _⟩ := phiAll_sound hsat.1
    refine ⟨t, hmem, ?_⟩
    simp only [phiAll, CNF.eval_append, Bool.and_eq_true] at hsat
    funext var
    cases var with
    | sel u i => exact congrFun hproj (.sel u i)
    | leaf v c => exact congrFun hproj (.leaf v c)
    | reach r w =>
      exact reach_eq_reaches_of_exact hproj hsat.1.1.1.2 hsat.1.1.2 hsat.2 r w
  · rintro ⟨t, hmem, rfl⟩
    exact phiAllExact_complete hmem

/-- Projected satisfying assignments of `φ` onto the structural variables `{S_{u,i}, L_{v,c}}`
(matching `ApproxMC` projected model counting over the tree independent support). -/
def projectedModels {d n : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y] {q : ℕ}
    (φ : CNF (DTVar d n Y q)) : Finset (TreeStructVar d n Y → Bool) :=
  (Finset.univ.filter fun σ : DTVar d n Y q → Bool => φ.eval σ = true).image projectStruct

/-- **Exact Projected Model Count for `\phi_{\mathrm{all}}` (Section 4.5)**:
the number of satisfying assignments of `phiAll` projected onto `{S_{u,i}, L_{v,c}}` equals the
exact version-space cardinality `|V|`. -/
theorem projectedModels_phiAll_card_eq_versionSpace {d n : ℕ} {Y : Type*} [Fintype Y]
    [LinearOrder Y] {q : ℕ} (qs : Fin q → (Fin n → Bool) × Y) :
    (projectedModels (phiAll d n Y qs)).card = (versionSpaceFinset d n Y qs).card := by
  have heq : projectedModels (phiAll d n Y qs) =
      (versionSpaceFinset d n Y qs).image structAssign := by
    ext τ
    simp only [projectedModels, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, hsat, rfl⟩
      obtain ⟨t, ⟨hmem, hproj⟩, _⟩ := phiAll_sound hsat
      exact ⟨t, hmem, hproj.symm⟩
    · rintro ⟨t, hmem, rfl⟩
      exact ⟨canonicalAssign t (fun r => (qs r).1), phiAll_complete hmem,
        projectStruct_canonicalAssign t _⟩
  rw [heq, Finset.card_image_of_injective _ structAssign_injective]

private theorem modelCountOn_univ_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (φ : CNF V) :
    φ.modelCountOn Finset.univ =
      (Finset.univ.filter fun σ : V → Bool => φ.eval σ = true).card := by
  unfold CNF.modelCountOn
  refine Finset.card_bij (fun σ _ v => σ ⟨v, Finset.mem_univ v⟩) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simpa only [Finset.mem_univ, ↓reduceDIte] using hσ
  · intro σ₁ _ σ₂ _ h
    funext v
    exact congrFun h v.1
  · intro σ hσ
    refine ⟨fun v => σ v.1, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simpa only [Finset.mem_univ, ↓reduceDIte] using hσ

/-- **Exact Unprojected Model Count for `\phi_{\mathrm{all}}^{\leftrightarrow}`**:
using `Cslib.Logic.PL.CNF.modelCountOn`, the unprojected model count of `phiAllExact` over all
declared variables `Finset.univ : Finset (DTVar d n Y q)` equals `|V|` exactly. -/
theorem modelCountOn_phiAllExact_eq_card_versionSpace {d n : ℕ} {Y : Type*} [Fintype Y]
    [LinearOrder Y] {q : ℕ} (qs : Fin q → (Fin n → Bool) × Y) :
    (phiAllExact d n Y qs).modelCountOn Finset.univ = (versionSpaceFinset d n Y qs).card := by
  rw [modelCountOn_univ_eq_card_filter]
  have hset :
      (Finset.univ.filter fun σ : DTVar d n Y q → Bool =>
        (phiAllExact d n Y qs).eval σ = true) =
      (versionSpaceFinset d n Y qs).image (fun t => canonicalAssign t (fun r => (qs r).1)) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      phiAllExact_eval_eq_true_iff]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, h.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ (canonicalAssign_injective _)]

/-- **Initial Model Count (`q = 0`, Lemma 1 + Section 4.5)**:
with zero queries, `phiAll` and `phiAllExact` coincide and the exact model count equals
`|ℋ_{d,n}| = n ^ (2 ^ d - 1) * 2 ^ (2 ^ d)`. -/
theorem modelCountOn_phiAll_zero_queries (d n : ℕ) :
    (phiAll d n Bool (q := 0) Fin.elim0).modelCountOn Finset.univ =
      n ^ (2 ^ d - 1) * 2 ^ (2 ^ d) := by
  have heq : phiAllExact d n Bool (q := 0) Fin.elim0 = phiAll d n Bool (q := 0) Fin.elim0 := by
    simp [phiAllExact, phiPropBack]
  rw [← heq, modelCountOn_phiAllExact_eq_card_versionSpace]
  have hvs : versionSpaceFinset d n Bool (q := 0) Fin.elim0 = Finset.univ := by
    ext t
    simp [versionSpaceFinset]
  rw [hvs, Finset.card_univ, card_fullDecisionTree]

/-! ### Formalization Note Counterexample (Section 4.3 one-directional propagation) -/

/-- Single observation `(x = (1), y = 1)` for depth `d = 1`, `n = 1` Boolean feature. -/
def counterexampleSample : Fin 1 → (Fin 1 → Bool) × Bool :=
  fun _ => (fun _ => true, true)

private def ceTree0 : FullDecisionTree 1 (Fin 1) Bool :=
  FullDecisionTree.ofAssignments (fun _ => 0) (fun v => decide (v.val = 0))

private def ceTree1 : FullDecisionTree 1 (Fin 1) Bool :=
  FullDecisionTree.ofAssignments (fun _ => 0) (fun _ => true)

/-- Non-canonical assignment for `ceTree1` where the unreached right leaf (node `2`) is also
assigned `R_{right} = true`, still satisfying one-directional `phiAll`. -/
private def ceExtraAssign : DTVar 1 1 Bool 1 → Bool
  | .sel _ _ => true
  | .leaf _ c => c
  | .reach _ _ => true

/-- **Formalization Note Counterexample (Section 4.3)**:
For `d = 1, n = 1, Y = Bool` and the single query `(x = (1), y = 1)`, the version space contains
exactly `2` consistent decision trees, whereas the unprojected model count of the one-directional
formula `phiAll` is `3` (strictly greater than `2`), because `phiProp` omits the converse
implications of `R_{left} ↔ R_u ∧ x_i` and `R_{right} ↔ R_u ∧ ¬x_i` and leaves `R_{right}(x)`
unconstrained on the all-`1` tree. -/
theorem modelCountOn_phiAll_ne_versionSpace_counterexample :
    (versionSpaceFinset 1 1 Bool counterexampleSample).card = 2 ∧
    (phiAll 1 1 Bool counterexampleSample).modelCountOn Finset.univ = 3 ∧
    (phiAll 1 1 Bool counterexampleSample).modelCountOn Finset.univ ≠
      (versionSpaceFinset 1 1 Bool counterexampleSample).card := by
  have hleaf_true : ∀ (t : FullDecisionTree 1 (Fin 1) Bool),
      t.evalLeaf (fun _ => true) = ⟨0, by decide⟩ := by
    intro t
    have hr := t.reaches_leftChild (fun _ => true) ⟨0, by decide⟩
    have hlc : leftChild (⟨0, by decide⟩ : InternalNode 1) = leafToNode ⟨0, by decide⟩ := rfl
    rw [hlc] at hr
    have hr1 : t.reaches (fun _ => true) (leafToNode ⟨0, by decide⟩) = true := by
      rw [hr]
      have hroot : internalToNode (⟨0, by decide⟩ : InternalNode 1) = rootNode 1 := rfl
      rw [hroot, t.reaches_root]
      rfl
    exact ((t.reaches_leafToNode_iff (fun _ => true) ⟨0, by decide⟩).mp hr1).symm
  have hce0_mem : ceTree0 ∈ versionSpaceFinset 1 1 Bool counterexampleSample := by
    rw [mem_versionSpaceFinset_iff]
    intro r
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    dsimp only [counterexampleSample]
    rw [ceTree0.eval_eq_leafAt_evalLeaf, hleaf_true]
    simp [ceTree0]
  have hce1_mem : ceTree1 ∈ versionSpaceFinset 1 1 Bool counterexampleSample := by
    rw [mem_versionSpaceFinset_iff]
    intro r
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    dsimp only [counterexampleSample]
    rw [ceTree1.eval_eq_leafAt_evalLeaf, hleaf_true]
    simp [ceTree1]
  have hne_tree : ceTree0 ≠ ceTree1 := by
    intro h
    have he := congrArg (fun t => t.leafAt ⟨1, by decide⟩) h
    simp [ceTree0, ceTree1] at he
  have hvs_eq : versionSpaceFinset 1 1 Bool counterexampleSample = {ceTree0, ceTree1} := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      rw [mem_versionSpaceFinset_iff] at ht
      have h0 : t.leafAt ⟨0, by decide⟩ = true := by
        have h := ht 0
        dsimp only [counterexampleSample] at h
        rw [t.eval_eq_leafAt_evalLeaf, hleaf_true] at h
        exact h
      cases h1 : t.leafAt ⟨1, by decide⟩
      · left
        apply FullDecisionTree.ext_assignments
        · intro u
          exact Subsingleton.elim _ _
        · intro v
          fin_cases v
          · simpa [ceTree0] using h0
          · simpa [ceTree0] using h1
      · right
        apply FullDecisionTree.ext_assignments
        · intro u
          exact Subsingleton.elim _ _
        · intro v
          fin_cases v
          · simpa [ceTree1] using h0
          · simpa [ceTree1] using h1
    · rintro (rfl | rfl)
      · exact hce0_mem
      · exact hce1_mem
  have hcard_vs : (versionSpaceFinset 1 1 Bool counterexampleSample).card = 2 := by
    rw [hvs_eq, Finset.card_pair hne_tree]
  let σ₀ := canonicalAssign ceTree0 (fun r => (counterexampleSample r).1)
  let σ₁ := canonicalAssign ceTree1 (fun r => (counterexampleSample r).1)
  have hσ₀_sat : (phiAll 1 1 Bool counterexampleSample).eval σ₀ = true :=
    phiAll_complete hce0_mem
  have hσ₁_sat : (phiAll 1 1 Bool counterexampleSample).eval σ₁ = true :=
    phiAll_complete hce1_mem
  have hceExtra_sat : (phiAll 1 1 Bool counterexampleSample).eval ceExtraAssign = true := by
    simp only [phiAll, CNF.eval_append, Bool.and_eq_true]
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [eval_phiSel_eq_true_iff]
      intro u
      exact ⟨0, rfl, fun i _ => Subsingleton.elim i 0⟩
    · rw [eval_phiLeaf_eq_true_iff]
      intro v
      exact ⟨true, rfl, fun c hc => hc⟩
    · rw [eval_phiRoot_eq_true_iff]
      intro _; rfl
    · rw [eval_phiProp_eq_true_iff]
      intro _ _ _ _ _
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    · rw [eval_phiOracle_eq_true_iff]
      intro _ _ _
      rfl
  have hne01 : σ₀ ≠ σ₁ := fun h => hne_tree (canonicalAssign_injective _ h)
  have hne0e : σ₀ ≠ ceExtraAssign := by
    intro h
    have := congrFun h (.leaf ⟨1, by decide⟩ true)
    have hfalse : σ₀ (.leaf ⟨1, by decide⟩ true) = false := by
      simp [σ₀, canonicalAssign, ceTree0]
    rw [hfalse] at this
    exact Bool.false_ne_true this
  have hne1e : σ₁ ≠ ceExtraAssign := by
    intro h
    have := congrFun h (.reach 0 (rightChild ⟨0, by decide⟩))
    have hfalse : σ₁ (.reach 0 (rightChild ⟨0, by decide⟩)) = false := by
      simp [σ₁, canonicalAssign, counterexampleSample]
    rw [hfalse] at this
    exact Bool.false_ne_true this
  have hall_sat :
      (Finset.univ.filter fun σ : DTVar 1 1 Bool 1 → Bool =>
        (phiAll 1 1 Bool counterexampleSample).eval σ = true) =
      {σ₀, σ₁, ceExtraAssign} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hsat
      obtain ⟨t, ⟨hmem, hproj⟩, _⟩ := phiAll_sound hsat
      rw [hvs_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [phiAll, CNF.eval_append, Bool.and_eq_true] at hsat
      rcases hsat with ⟨⟨⟨⟨_, _⟩, hroot⟩, hprop⟩, horacle⟩
      have hroot' := (eval_phiRoot_eq_true_iff σ).mp hroot
      have hprop' := (eval_phiProp_eq_true_iff _ σ).mp hprop
      have horacle' := (eval_phiOracle_eq_true_iff _ σ).mp horacle
      have hreach0 : σ (.reach 0 ⟨0, by decide⟩) = true := hroot' 0
      have hsel0 : σ (.sel ⟨0, by decide⟩ 0) = true := by
        have hp := congrFun hproj (.sel ⟨0, by decide⟩ 0)
        have hfeat : t.featureAt ⟨0, by decide⟩ = 0 := Subsingleton.elim _ _
        rw [projectStruct, structAssign, hfeat] at hp
        exact hp
      have hreach1 : σ (.reach 0 ⟨1, by decide⟩) = true :=
        (hprop' 0 ⟨0, by decide⟩ 0 hsel0 hreach0).1 rfl
      have htreach0 : ∀ (tr : FullDecisionTree 1 (Fin 1) Bool),
          tr.reaches (fun _ => true) ⟨0, by decide⟩ = true := fun tr => tr.reaches_root _
      have htreach1 : ∀ (tr : FullDecisionTree 1 (Fin 1) Bool),
          tr.reaches (fun _ => true) ⟨1, by decide⟩ = true := fun tr => by
        have hlc : (⟨1, by decide⟩ : TreeNode 1) = leftChild ⟨0, by decide⟩ := rfl
        rw [hlc, FullDecisionTree.reaches_leftChild]
        have hroot1 : internalToNode (⟨0, by decide⟩ : InternalNode 1) = rootNode 1 := rfl
        rw [hroot1, tr.reaches_root]
        rfl
      rcases hmem with rfl | rfl
      · left
        funext var
        cases var with
        | sel u i => exact congrFun hproj (.sel u i)
        | leaf v c => exact congrFun hproj (.leaf v c)
        | reach r w =>
          have hr : r = 0 := Subsingleton.elim r 0
          subst hr
          fin_cases w
          · exact hreach0.trans (htreach0 ceTree0).symm
          · exact hreach1.trans (htreach1 ceTree0).symm
          · change σ (.reach 0 (leafToNode ⟨1, by decide⟩)) =
              ceTree0.reaches (fun _ => true) (leafToNode ⟨1, by decide⟩)
            have hfalse : ceTree0.reaches (fun _ => true) (leafToNode ⟨1, by decide⟩) = false := by
              have hrc : (leafToNode ⟨1, by decide⟩ : TreeNode 1) = rightChild ⟨0, by decide⟩ :=
                rfl
              rw [hrc, FullDecisionTree.reaches_rightChild]
              simp
            rw [hfalse]
            by_contra hne
            have htrue : σ (.reach 0 (leafToNode ⟨1, by decide⟩)) = true :=
              Bool.eq_true_of_not_eq_false hne
            have hl : σ (.leaf ⟨1, by decide⟩ true) = true := horacle' 0 ⟨1, by decide⟩ htrue
            have hp := congrFun hproj (.leaf ⟨1, by decide⟩ true)
            simp only [projectStruct, structAssign, ceTree0,
              FullDecisionTree.leafAt_ofAssignments] at hp
            exact Bool.false_ne_true (hp.symm.trans hl)
      · cases hr2 : σ (.reach 0 ⟨2, by decide⟩)
        · right; left
          funext var
          cases var with
          | sel u i => exact congrFun hproj (.sel u i)
          | leaf v c => exact congrFun hproj (.leaf v c)
          | reach r w =>
            have hr : r = 0 := Subsingleton.elim r 0
            subst hr
            fin_cases w
            · exact hreach0.trans (htreach0 ceTree1).symm
            · exact hreach1.trans (htreach1 ceTree1).symm
            · rw [hr2]
              have hrc : (⟨2, by decide⟩ : TreeNode 1) = rightChild ⟨0, by decide⟩ := rfl
              change false = ceTree1.reaches (fun _ => true) ⟨2, by decide⟩
              rw [hrc, FullDecisionTree.reaches_rightChild]
              simp
        · right; right
          funext var
          cases var with
          | sel u i =>
            have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; omega)
            have hi : i = 0 := Subsingleton.elim i 0
            subst hu; subst hi
            exact hsel0
          | leaf v c =>
            have hp := congrFun hproj (.leaf v c)
            have hlv : ceTree1.leafAt v = true := by simp [ceTree1]
            rw [projectStruct, structAssign, hlv] at hp
            cases c <;> simpa [ceExtraAssign] using hp
          | reach r w =>
            have hr : r = 0 := Subsingleton.elim r 0
            subst hr
            fin_cases w
            · exact hreach0
            · exact hreach1
            · exact hr2
    · rintro (rfl | rfl | rfl)
      · exact hσ₀_sat
      · exact hσ₁_sat
      · exact hceExtra_sat
  have hcard_mc : (phiAll 1 1 Bool counterexampleSample).modelCountOn Finset.univ = 3 := by
    rw [modelCountOn_univ_eq_card_filter, hall_sat, Finset.card_insert_of_notMem,
      Finset.card_pair hne1e]
    simp [hne01, hne0e]
  exact ⟨hcard_vs, hcard_mc, by omega⟩

/-! ### Two-Copy SAT Functional Equivalence Check (Algorithm 2, lines 231–235) -/

/-- Variable space for the two-copy SAT functional equivalence check `G` (Algorithm 2):
two disjoint copies of `DTVar d n Y (q + 1)` where index `Fin.last q` tracks the candidate
distinguishing input `x`. -/
abbrev EquivCheckVar (d n : ℕ) (Y : Type*) (q : ℕ) : Type _ :=
  DTVar d n Y (q + 1) ⊕ DTVar d n Y (q + 1)

/-- Append a candidate test input `x` to the query input vector `qs`. -/
def appendQueryInput {n q : ℕ} {Y : Type*} (qs : Fin q → (Fin n → Bool) × Y)
    (x : Fin n → Bool) : Fin (q + 1) → Fin n → Bool :=
  Fin.snoc (fun r => (qs r).1) x

/-- Oracle consistency clauses on the `q` observed queries embedded into `DTVar d n Y (q + 1)`. -/
def phiOraclePrefix {d n : ℕ} {Y : Type*} {q : ℕ}
    (qs : Fin q → (Fin n → Bool) × Y) : CNF (DTVar d n Y (q + 1)) :=
  (List.finRange q).flatMap fun r =>
    (List.finRange (2 ^ d)).map fun v =>
      [(DTVar.reach r.castSucc (leafToNode v), false), (DTVar.leaf v (qs r).2, true)]

/-- Single-copy consistency + evaluation CNF for input `x` at index `Fin.last q`. -/
def phiCopyForInput (d n : ℕ) (Y : Type*) [Fintype Y] [LinearOrder Y] {q : ℕ}
    (qs : Fin q → (Fin n → Bool) × Y) (x : Fin n → Bool) : CNF (DTVar d n Y (q + 1)) :=
  phiSel d n Y (q + 1) ++ phiLeaf d n Y (q + 1) ++ phiRoot d n Y (q + 1) ++
    phiProp (appendQueryInput qs x) ++ phiOraclePrefix qs

/-- Disagreement clauses `f_1(x) ≠ f_2(x)` for Algorithm 2: for every pair of leaves `(v₁, v₂)`
and label `c`, it is forbidden for both copies to reach `v₁, v₂` on `x` and assign label `c`. -/
def phiDisagree (d n : ℕ) (Y : Type*) [Fintype Y] [LinearOrder Y] (q : ℕ) :
    CNF (EquivCheckVar d n Y q) :=
  (List.finRange (2 ^ d)).flatMap fun v₁ =>
    (List.finRange (2 ^ d)).flatMap fun v₂ =>
      (sortedLabels Y).map fun c =>
        [(Sum.inl (DTVar.reach (Fin.last q) (leafToNode v₁)), false),
         (Sum.inr (DTVar.reach (Fin.last q) (leafToNode v₂)), false),
         (Sum.inl (DTVar.leaf v₁ c), false),
         (Sum.inr (DTVar.leaf v₂ c), false)]

/-- Two-copy SAT formula `G(x) = V^{(1)} ∧ V^{(2)} ∧ (f_1(x) ≠ f_2(x))` from Algorithm 2
(lines 231–235), checking whether two trees in the current version space disagree on input `x`. -/
def phiEquivCheck (d n : ℕ) (Y : Type*) [Fintype Y] [LinearOrder Y] {q : ℕ}
    (qs : Fin q → (Fin n → Bool) × Y) (x : Fin n → Bool) : CNF (EquivCheckVar d n Y q) :=
  (phiCopyForInput d n Y qs x).relabel Sum.inl ++
    (phiCopyForInput d n Y qs x).relabel Sum.inr ++
    phiDisagree d n Y q

private theorem eval_phiCopyForInput_sound {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y]
    {q : ℕ} {qs : Fin q → (Fin n → Bool) × Y} {x : Fin n → Bool}
    {σ : DTVar d n Y (q + 1) → Bool}
    (hsat : (phiCopyForInput d n Y qs x).eval σ = true) :
    ∃ t ∈ versionSpaceFinset d n Y qs,
      projectStruct σ = structAssign t ∧
      σ (.reach (Fin.last q) (leafToNode (t.evalLeaf x))) = true := by
  simp only [phiCopyForInput, CNF.eval_append, Bool.and_eq_true] at hsat
  rcases hsat with ⟨⟨⟨⟨hsel, hleaf⟩, hroot⟩, hprop⟩, horacle⟩
  obtain ⟨t, hproj, _⟩ := exists_tree_of_sel_leaf hsel hleaf
  have hmem : t ∈ versionSpaceFinset d n Y qs := by
    rw [mem_versionSpaceFinset_iff]
    intro r
    let v := t.evalLeaf (qs r).1
    have hx_r : appendQueryInput qs x r.castSucc = (qs r).1 := Fin.snoc_castSucc _ _ r
    have hreach : t.reaches (appendQueryInput qs x r.castSucc) (leafToNode v) = true := by
      rw [hx_r]
      exact (t.reaches_leafToNode_iff (qs r).1 v).mpr rfl
    have hσv : σ (.reach r.castSucc (leafToNode v)) = true :=
      reach_of_reaches hproj hroot hprop r.castSucc (leafToNode v) hreach
    simp only [phiOraclePrefix, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
      List.mem_finRange, true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil,
      or_false] at horacle
    have hσl : σ (.leaf v (qs r).2) = true := by
      rcases horacle r v with ⟨l, rfl | rfl, hl⟩
      · exact absurd hσv (by simp [hl])
      · exact hl
    have heq := congrFun hproj (.leaf v (qs r).2)
    simp only [projectStruct, hσl, structAssign] at heq
    rw [t.eval_eq_leafAt_evalLeaf (qs r).1]
    exact decide_eq_true_eq.mp heq.symm
  have hx_last : appendQueryInput qs x (Fin.last q) = x := Fin.snoc_last _ _
  have hreach_x : t.reaches (appendQueryInput qs x (Fin.last q)) (leafToNode (t.evalLeaf x)) =
      true := by
    rw [hx_last]
    exact (t.reaches_leafToNode_iff x _).mpr rfl
  exact ⟨t, hmem, hproj, reach_of_reaches hproj hroot hprop (Fin.last q) _ hreach_x⟩

private theorem eval_phiCopyForInput_complete {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y]
    {q : ℕ} {qs : Fin q → (Fin n → Bool) × Y} {x : Fin n → Bool}
    {t : FullDecisionTree d (Fin n) Y}
    (ht : t ∈ versionSpaceFinset d n Y qs) :
    (phiCopyForInput d n Y qs x).eval (canonicalAssign t (appendQueryInput qs x)) = true := by
  rw [mem_versionSpaceFinset_iff] at ht
  simp only [phiCopyForInput, CNF.eval_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [eval_phiSel_eq_true_iff]
    intro u
    exact ⟨t.featureAt u, by simp [canonicalAssign], fun i hi => by
      simp only [canonicalAssign, decide_eq_true_eq] at hi; exact hi.symm⟩
  · rw [eval_phiLeaf_eq_true_iff]
    intro v
    exact ⟨t.leafAt v, by simp [canonicalAssign], fun c hc => by
      simp only [canonicalAssign, decide_eq_true_eq] at hc; exact hc.symm⟩
  · rw [eval_phiRoot_eq_true_iff]
    intro r
    exact t.reaches_root _
  · rw [eval_phiProp_eq_true_iff]
    intro r u i hsel hru
    simp only [canonicalAssign, decide_eq_true_eq] at hsel hru
    subst hsel
    exact ⟨fun hxi => by simp [canonicalAssign, hru, hxi],
      fun hxi => by simp [canonicalAssign, hru, hxi]⟩
  · simp only [phiOraclePrefix, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
      List.mem_finRange, true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil,
      or_false]
    intro r v
    by_cases hrv : t.reaches (appendQueryInput qs x r.castSucc) (leafToNode v) = true
    · have hx_r : appendQueryInput qs x r.castSucc = (qs r).1 := Fin.snoc_castSucc _ _ r
      rw [hx_r] at hrv
      have hv : v = t.evalLeaf (qs r).1 := (t.reaches_leafToNode_iff (qs r).1 v).mp hrv
      subst hv
      refine ⟨(_, true), Or.inr rfl, ?_⟩
      simp only [canonicalAssign, decide_eq_true_eq]
      rw [← t.eval_eq_leafAt_evalLeaf (qs r).1]
      exact ht r
    · exact ⟨(_, false), Or.inl rfl, Bool.eq_false_iff.mpr hrv⟩

/-- **Soundness and Completeness of the Two-Copy SAT Check (Algorithm 2)**:
`phiEquivCheck d n Y qs x` is satisfiable if and only if two trees in the version space disagree
on input `x`. -/
theorem phiEquivCheck_satisfiable_iff {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y] {q : ℕ}
    (qs : Fin q → (Fin n → Bool) × Y) (x : Fin n → Bool) :
    (phiEquivCheck d n Y qs x).Satisfiable ↔
      ∃ t₁ ∈ versionSpaceFinset d n Y qs, ∃ t₂ ∈ versionSpaceFinset d n Y qs,
        t₁.eval x ≠ t₂.eval x := by
  constructor
  · rintro ⟨σ, hsat⟩
    simp only [phiEquivCheck, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true] at hsat
    obtain ⟨t₁, ht₁, hproj₁, hreach₁⟩ := eval_phiCopyForInput_sound hsat.1.1
    obtain ⟨t₂, ht₂, hproj₂, hreach₂⟩ := eval_phiCopyForInput_sound hsat.1.2
    refine ⟨t₁, ht₁, t₂, ht₂, ?_⟩
    intro heq
    have hdis := hsat.2
    simp only [phiDisagree, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
      List.mem_finRange, true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil,
      or_false] at hdis
    let v₁ := t₁.evalLeaf x
    let v₂ := t₂.evalLeaf x
    let c := t₁.eval x
    have hc₁ : t₁.leafAt v₁ = c := (t₁.eval_eq_leafAt_evalLeaf x).symm
    have hc₂ : t₂.leafAt v₂ = c := by rw [← t₂.eval_eq_leafAt_evalLeaf x, ← heq]
    have hl₁ : σ (Sum.inl (.leaf v₁ c)) = true := by
      have hp := congrFun hproj₁ (.leaf v₁ c)
      simpa [projectStruct, structAssign, hc₁] using hp
    have hl₂ : σ (Sum.inr (.leaf v₂ c)) = true := by
      have hp := congrFun hproj₂ (.leaf v₂ c)
      simpa [projectStruct, structAssign, hc₂] using hp
    rcases hdis v₁ v₂ c (mem_sortedLabels c) with ⟨l, rfl | rfl | rfl | rfl, hl⟩
    · exact absurd hreach₁ (by change σ (Sum.inl _) ≠ true; rw [hl]; exact Bool.false_ne_true)
    · exact absurd hreach₂ (by change σ (Sum.inr _) ≠ true; rw [hl]; exact Bool.false_ne_true)
    · exact absurd hl₁ (by simp [hl])
    · exact absurd hl₂ (by simp [hl])
  · rintro ⟨t₁, ht₁, t₂, ht₂, hne⟩
    let σ : EquivCheckVar d n Y q → Bool :=
      Sum.elim (canonicalAssign t₁ (appendQueryInput qs x))
        (canonicalAssign t₂ (appendQueryInput qs x))
    refine ⟨σ, ?_⟩
    simp only [phiEquivCheck, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact eval_phiCopyForInput_complete ht₁
    · exact eval_phiCopyForInput_complete ht₂
    · simp only [phiDisagree, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff,
        List.mem_finRange, true_implies, Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil,
        or_false]
      intro v₁ v₂ c _
      by_cases hr₁ : t₁.reaches x (leafToNode v₁) = true
      · by_cases hr₂ : t₂.reaches x (leafToNode v₂) = true
        · have hv₁ : v₁ = t₁.evalLeaf x := (t₁.reaches_leafToNode_iff x v₁).mp hr₁
          have hv₂ : v₂ = t₂.evalLeaf x := (t₂.reaches_leafToNode_iff x v₂).mp hr₂
          subst hv₁; subst hv₂
          by_cases hc₁ : t₁.leafAt (t₁.evalLeaf x) = c
          · have hc₂ : t₂.leafAt (t₂.evalLeaf x) ≠ c := by
              rw [← t₂.eval_eq_leafAt_evalLeaf x, ← hc₁, ← t₁.eval_eq_leafAt_evalLeaf x]
              exact Ne.symm hne
            exact ⟨(_, false), Or.inr (Or.inr (Or.inr rfl)), by
              simp [σ, canonicalAssign, hc₂]⟩
          · exact ⟨(_, false), Or.inr (Or.inr (Or.inl rfl)), by
              simp [σ, canonicalAssign, hc₁]⟩
        · exact ⟨(_, false), Or.inr (Or.inl rfl), by
            simp [σ, canonicalAssign, appendQueryInput, Fin.snoc_last, hr₂]⟩
      · exact ⟨(_, false), Or.inl rfl, by
          simp [σ, canonicalAssign, appendQueryInput, Fin.snoc_last, hr₁]⟩

/-- **Unsatisfiability of the Two-Copy Check Equals Functional Equivalence (Algorithm 2)**:
the check `phiEquivCheck d n Y qs x` is unsatisfiable for every input `x` if and only if all
remaining trees in `versionSpaceFinset d n Y qs` compute the exact same function. -/
theorem phiEquivCheck_unsat_iff_functionalEquiv {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y]
    {q : ℕ} (qs : Fin q → (Fin n → Bool) × Y) :
    (∀ x : Fin n → Bool, ¬ (phiEquivCheck d n Y qs x).Satisfiable) ↔
      ∀ t₁ ∈ versionSpaceFinset d n Y qs, ∀ t₂ ∈ versionSpaceFinset d n Y qs,
        ∀ x : Fin n → Bool, t₁.eval x = t₂.eval x := by
  simp only [phiEquivCheck_satisfiable_iff]
  push Not
  exact ⟨fun h t₁ ht₁ t₂ ht₂ x => h x t₁ ht₁ t₂ ht₂, fun h x t₁ ht₁ t₂ ht₂ => h t₁ ht₁ t₂ ht₂ x⟩

/-- **Functional Identification Corollary (Algorithm 2, line 234)**:
if the true hidden tree `hStar` is consistent with all queries `qs` and the two-copy SAT check is
unsatisfiable for every input `x`, then *any* remaining model `t ∈ versionSpaceFinset d n Y qs`
computes the exact target function `hStar.eval`. -/
theorem computes_oracle_of_phiEquivCheck_unsat {d n : ℕ} {Y : Type*} [Fintype Y] [LinearOrder Y]
    {q : ℕ} {qs : Fin q → (Fin n → Bool) × Y} {hStar t : FullDecisionTree d (Fin n) Y}
    (hhStar : hStar ∈ versionSpaceFinset d n Y qs)
    (ht : t ∈ versionSpaceFinset d n Y qs)
    (hunsat : ∀ x : Fin n → Bool, ¬ (phiEquivCheck d n Y qs x).Satisfiable) :
    t.Computes hStar.eval := by
  intro x
  exact (phiEquivCheck_unsat_iff_functionalEquiv qs).mp hunsat t ht hStar hhStar x

end Papers.arxiv_2512_03971
