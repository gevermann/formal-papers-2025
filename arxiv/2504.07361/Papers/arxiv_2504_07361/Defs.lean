module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjie Shi and Chengjie Yu,
   "Extension and rigidity of Perrin's lower bound estimate for Steklov eigenvalues on graphs",
   arXiv:2504.07361 (v1), https://arxiv.org/abs/2504.07361v1.
   Original paper copyright (c) 2025 Yongjie Shi and Chengjie Yu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Weighted Boundary Graphs, Differential Forms, and Boundary Spaces

This module defines the foundational carriers for Steklov eigenvalue problems on weighted graphs
with boundary $(G, B, m, w)$, together with their discrete exterior differential $d$. Given a simple
graph $G = (V, E)$, a boundary subset $B \subseteq V$ with interior $\Omega = V \setminus B$, a
strictly positive vertex measure $m : V \to \mathbb{R}^+$, and a strictly positive edge weight
$w : E \to \mathbb{R}^+$, we define:

1. `WeightedBoundaryGraph`: the quadruple $(G, B, m, w)$ with `interior`, `IsUnitWeight`,
   `unitBoundaryGraph`, and the symmetric pair weight `weight`.
2. `ZeroForms`, `OneForms`, and `BoundarySpace`: the function spaces $A^0(G)$, $A^1(G)$, and
   $\mathbb{R}^B$, together with their vector-space structures and linear embeddings into
   `EuclideanSpace`.
3. `constBoundary`, `restrictBoundary`, and `differential`: boundary restriction, constant boundary
   functions, and the discrete exterior differential $d : A^0(G) \toₗ[\mathbb{R}] A^1(G)$.

## Main declarations

- `WeightedBoundaryGraph`, `WeightedBoundaryGraph.interior`, `WeightedBoundaryGraph.IsUnitWeight`,
  `unitBoundaryGraph`, `WeightedBoundaryGraph.weight`.
- `WeightedBoundaryGraph.ZeroForms`, `WeightedBoundaryGraph.OneForms`,
  `WeightedBoundaryGraph.BoundarySpace`.
- `WeightedBoundaryGraph.constBoundary`, `WeightedBoundaryGraph.restrictBoundary`,
  `WeightedBoundaryGraph.differential`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.07361v1`, Section 2,
lines 180–208): Definition 2.1 (`WeightedBoundaryGraph`), unit-weight specialization
(`IsUnitWeight`, `unitBoundaryGraph`), extended pair weights (`weight`), function spaces $A^0(G)$,
$A^1(G)$, $\mathbb{R}^B$ (`ZeroForms`, `OneForms`, `BoundarySpace`), and differential
(`differential`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
attribute [local instance] Classical.propDecidable

namespace Papers.arxiv_2504_07361

open SimpleGraph

/-! ### Weighted Graphs with Boundary and Symmetric Pair Weights -/

/-- A weighted graph with boundary $(G, B, m, w)$ consists of a simple graph $G = (V, E)$, a
boundary vertex subset $B \subseteq V$, a strictly positive vertex measure
$m : V \to \mathbb{R}^+$, and a strictly positive edge weight $w : E \to \mathbb{R}^+$. -/
@[ext]
structure WeightedBoundaryGraph (V : Type*) where
  /-- Underlying simple graph $G = (V, E)$. -/
  graph : SimpleGraph V
  /-- Boundary vertex subset $B \subseteq V$. -/
  boundary : Set V
  /-- Vertex measure $m : V \to \mathbb{R}^+$. -/
  vertexMeasure : V → ℝ
  /-- Strict positivity of the vertex measure $m_x > 0$. -/
  vertexMeasure_pos : ∀ x : V, 0 < vertexMeasure x
  /-- Edge weight $w : E \to \mathbb{R}^+$. -/
  edgeWeight : graph.edgeSet → ℝ
  /-- Strict positivity of the edge weight $w_e > 0$. -/
  edgeWeight_pos : ∀ e : graph.edgeSet, 0 < edgeWeight e

section Basic

variable {V : Type*}

namespace WeightedBoundaryGraph

/-- The interior vertex set $\Omega := V \setminus B$ of a weighted graph with boundary. -/
def interior (W : WeightedBoundaryGraph V) : Set V := Set.univ \ W.boundary

lemma interior_def (W : WeightedBoundaryGraph V) : W.interior = Set.univ \ W.boundary := rfl

@[simp, grind =]
theorem mem_interior_iff {W : WeightedBoundaryGraph V} {x : V} :
    x ∈ W.interior ↔ x ∉ W.boundary := by simp [interior_def]

/-- A weighted graph with boundary has unit weight if $m_x = 1$ for every vertex $x \in V$ and
$w_e = 1$ for every edge $e \in E(G)$. -/
def IsUnitWeight (W : WeightedBoundaryGraph V) : Prop :=
  (∀ x : V, W.vertexMeasure x = 1) ∧ (∀ e : W.graph.edgeSet, W.edgeWeight e = 1)

lemma isUnitWeight_def (W : WeightedBoundaryGraph V) :
    W.IsUnitWeight ↔
      (∀ x : V, W.vertexMeasure x = 1) ∧ (∀ e : W.graph.edgeSet, W.edgeWeight e = 1) := Iff.rfl

@[simp, grind =]
theorem isUnitWeight_iff {W : WeightedBoundaryGraph V} :
    W.IsUnitWeight ↔
      (∀ x : V, W.vertexMeasure x = 1) ∧ (∀ e : W.graph.edgeSet, W.edgeWeight e = 1) := Iff.rfl

end WeightedBoundaryGraph

/-- Equip a simple graph $G$ and boundary subset $B \subseteq V$ with the canonical unit vertex
measure $m \equiv 1$ and unit edge weight $w \equiv 1$. -/
def unitBoundaryGraph (G : SimpleGraph V) (B : Set V) : WeightedBoundaryGraph V where
  graph := G
  boundary := B
  vertexMeasure _ := 1
  vertexMeasure_pos _ := zero_lt_one
  edgeWeight _ := 1
  edgeWeight_pos _ := zero_lt_one

lemma unitBoundaryGraph_def (G : SimpleGraph V) (B : Set V) :
    unitBoundaryGraph G B =
      { graph := G, boundary := B, vertexMeasure := fun _ ↦ 1,
        vertexMeasure_pos := fun _ ↦ zero_lt_one, edgeWeight := fun _ ↦ 1,
        edgeWeight_pos := fun _ ↦ zero_lt_one } := rfl

@[simp, grind =] lemma unitBoundaryGraph_graph (G : SimpleGraph V) (B : Set V) :
    (unitBoundaryGraph G B).graph = G := rfl

@[simp, grind =] lemma unitBoundaryGraph_boundary (G : SimpleGraph V) (B : Set V) :
    (unitBoundaryGraph G B).boundary = B := rfl

@[simp, grind =] lemma unitBoundaryGraph_vertexMeasure (G : SimpleGraph V) (B : Set V) (x : V) :
    (unitBoundaryGraph G B).vertexMeasure x = 1 := rfl

@[simp, grind =] lemma unitBoundaryGraph_edgeWeight (G : SimpleGraph V) (B : Set V)
    (e : (unitBoundaryGraph G B).graph.edgeSet) :
    (unitBoundaryGraph G B).edgeWeight e = 1 := rfl

@[simp, grind =] lemma unitBoundaryGraph_interior (G : SimpleGraph V) (B : Set V) :
    (unitBoundaryGraph G B).interior = Set.univ \ B := rfl

/-- The canonical unit-weight boundary graph `unitBoundaryGraph G B` satisfies `IsUnitWeight`. -/
theorem isUnitWeight_unitBoundaryGraph (G : SimpleGraph V) (B : Set V) :
    (unitBoundaryGraph G B).IsUnitWeight := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

namespace WeightedBoundaryGraph

/-- Symmetric extension $w_{xy}$ of the edge weight to $V \times V$, equal to $w(\{x, y\})$ when
$\{x, y\} \in E(G)$ and $0$ otherwise. -/
noncomputable def weight (W : WeightedBoundaryGraph V) (x y : V) : ℝ :=
  if h : s(x, y) ∈ W.graph.edgeSet then W.edgeWeight ⟨s(x, y), h⟩ else 0

lemma weight_def (W : WeightedBoundaryGraph V) (x y : V) :
    W.weight x y = if h : s(x, y) ∈ W.graph.edgeSet then W.edgeWeight ⟨s(x, y), h⟩ else 0 := rfl

/-- On adjacent vertices $x \sim y$, `W.weight x y` equals the edge weight $w(\{x, y\})$. -/
theorem weight_of_adj (W : WeightedBoundaryGraph V) {x y : V} (h : W.graph.Adj x y) :
    W.weight x y = W.edgeWeight ⟨s(x, y), W.graph.mem_edgeSet.mpr h⟩ := by
  have he : s(x, y) ∈ W.graph.edgeSet := W.graph.mem_edgeSet.mpr h
  simp only [weight_def, he, ↓reduceDIte]

/-- On non-adjacent vertices $x \not\sim y$, `W.weight x y` vanishes. -/
theorem weight_of_not_adj (W : WeightedBoundaryGraph V) {x y : V} (h : ¬ W.graph.Adj x y) :
    W.weight x y = 0 := by
  have he : s(x, y) ∉ W.graph.edgeSet := W.graph.mem_edgeSet.not.mpr h
  simp only [weight_def, he, ↓reduceDIte]

/-- Symmetry $w_{xy} = w_{yx}$ of the extended edge weight on $V \times V$. -/
theorem weight_symm (W : WeightedBoundaryGraph V) (x y : V) : W.weight x y = W.weight y x := by
  by_cases h : W.graph.Adj x y
  · rw [W.weight_of_adj h, W.weight_of_adj h.symm]
    exact congrArg W.edgeWeight (Subtype.ext Sym2.eq_swap)
  · rw [W.weight_of_not_adj h, W.weight_of_not_adj (fun h' ↦ h h'.symm)]

@[simp, grind =]
theorem weight_self (W : WeightedBoundaryGraph V) (x : V) : W.weight x x = 0 :=
  W.weight_of_not_adj (W.graph.loopless.irrefl x)

/-- Nonnegativity $w_{xy} \ge 0$ of the extended edge weight for all $x, y \in V$. -/
theorem weight_nonneg (W : WeightedBoundaryGraph V) (x y : V) : 0 ≤ W.weight x y := by
  by_cases h : W.graph.Adj x y
  · rw [W.weight_of_adj h]; exact (W.edgeWeight_pos _).le
  · rw [W.weight_of_not_adj h]

@[simp, grind =]
theorem weight_pos_iff (W : WeightedBoundaryGraph V) {x y : V} :
    0 < W.weight x y ↔ W.graph.Adj x y := by
  refine ⟨fun hpos ↦ by_contra fun hnot ↦ ?_, fun hadj ↦ ?_⟩
  · rw [W.weight_of_not_adj hnot] at hpos; exact lt_irrefl 0 hpos
  · rw [W.weight_of_adj hadj]; exact W.edgeWeight_pos _

/-- Under `IsUnitWeight`, the pair weight $w_{xy}$ is the $0$-$1$ adjacency indicator. -/
theorem weight_of_isUnitWeight {W : WeightedBoundaryGraph V} (hW : W.IsUnitWeight) (x y : V) :
    W.weight x y = if W.graph.Adj x y then 1 else 0 := by
  by_cases h : W.graph.Adj x y
  · simp only [W.weight_of_adj h, hW.2, h, ↓reduceIte]
  · simp only [W.weight_of_not_adj h, h, ↓reduceIte]

@[simp, grind =]
theorem weight_unitBoundaryGraph (G : SimpleGraph V) (B : Set V) (x y : V) :
    (unitBoundaryGraph G B).weight x y = if G.Adj x y then 1 else 0 :=
  (unitBoundaryGraph G B).weight_of_isUnitWeight (isUnitWeight_unitBoundaryGraph G B) x y

end WeightedBoundaryGraph

end Basic

/-! ### Spaces $A^0(G)$, $A^1(G)$, $\mathbb{R}^B$, and Exterior Differential -/

section CarrierAndAlgebra

variable {V : Type*}

namespace WeightedBoundaryGraph

/-- The space $A^0(G)$ of real-valued $0$-forms (vertex functions $u : V \to \mathbb{R}$) on a
weighted graph with boundary, equipped on finite graphs with the inner product
$\langle u, v \rangle = \sum_{x \in V} u(x) v(x) m_x$. -/
@[ext]
structure ZeroForms (W : WeightedBoundaryGraph V) where
  /-- Underlying vertex function $u : V \to \mathbb{R}$. -/
  toFun : V → ℝ

/-- Function coercion of $0$-forms $A^0(G)$ to $V \to \mathbb{R}$. -/
instance ZeroForms.instFunLike {W : WeightedBoundaryGraph V} : FunLike W.ZeroForms V ℝ where
  coe := ZeroForms.toFun
  coe_injective u v h := by cases u; cases v; congr

@[ext]
theorem ZeroForms.ext_apply {W : WeightedBoundaryGraph V} {u v : W.ZeroForms}
    (h : ∀ x : V, u x = v x) : u = v := DFunLike.ext u v h

/-- Pointwise `AddCommGroup` structure on $A^0(G)$. -/
instance ZeroForms.instAddCommGroup {W : WeightedBoundaryGraph V} : AddCommGroup W.ZeroForms where
  zero := ⟨0⟩; add u v := ⟨u.toFun + v.toFun⟩; neg u := ⟨-u.toFun⟩; sub u v := ⟨u.toFun - v.toFun⟩
  nsmul n u := ⟨n • u.toFun⟩; zsmul n u := ⟨n • u.toFun⟩
  add_assoc u v w := ZeroForms.ext (add_assoc u.toFun v.toFun w.toFun)
  zero_add u := ZeroForms.ext (zero_add u.toFun)
  add_zero u := ZeroForms.ext (add_zero u.toFun)
  nsmul_zero u := ZeroForms.ext (zero_nsmul u.toFun)
  nsmul_succ n u := ZeroForms.ext (succ_nsmul u.toFun n)
  zsmul_zero' u := ZeroForms.ext (zero_zsmul u.toFun)
  zsmul_succ' n u := ZeroForms.ext (SubNegMonoid.zsmul_succ' n u.toFun)
  zsmul_neg' n u := ZeroForms.ext (SubNegMonoid.zsmul_neg' n u.toFun)
  add_comm u v := ZeroForms.ext (add_comm u.toFun v.toFun)
  sub_eq_add_neg u v := ZeroForms.ext (sub_eq_add_neg u.toFun v.toFun)
  neg_add_cancel u := ZeroForms.ext (neg_add_cancel u.toFun)

/-- Pointwise $\mathbb{R}$-module structure on $A^0(G)$. -/
instance ZeroForms.instModule {W : WeightedBoundaryGraph V} : Module ℝ W.ZeroForms where
  smul c u := ⟨c • u.toFun⟩
  one_smul u := ZeroForms.ext (one_smul ℝ u.toFun)
  mul_smul a b u := ZeroForms.ext (mul_smul a b u.toFun)
  smul_zero a := ZeroForms.ext (smul_zero a)
  smul_add a u v := ZeroForms.ext (smul_add a u.toFun v.toFun)
  add_smul a b u := ZeroForms.ext (add_smul a b u.toFun)
  zero_smul u := ZeroForms.ext (zero_smul ℝ u.toFun)

namespace ZeroForms

@[simp, grind =] lemma zero_apply {W : WeightedBoundaryGraph V} (x : V) :
    (0 : W.ZeroForms) x = 0 := rfl
@[simp, grind =] lemma add_apply {W : WeightedBoundaryGraph V} (u v : W.ZeroForms) (x : V) :
    (u + v) x = u x + v x := rfl
@[simp, grind =] lemma neg_apply {W : WeightedBoundaryGraph V} (u : W.ZeroForms) (x : V) :
    (-u) x = -u x := rfl
@[simp, grind =] lemma sub_apply {W : WeightedBoundaryGraph V} (u v : W.ZeroForms) (x : V) :
    (u - v) x = u x - v x := rfl
@[simp, grind =] lemma smul_apply {W : WeightedBoundaryGraph V} (c : ℝ) (u : W.ZeroForms) (x : V) :
    (c • u) x = c * u x := rfl
@[simp, grind =] lemma mk_apply {W : WeightedBoundaryGraph V} (f : V → ℝ) (x : V) :
    (⟨f⟩ : W.ZeroForms) x = f x := rfl

/-- Linear equivalence $u \mapsto (\sqrt{m_x} u_x)_{x \in V}$ from $A^0(G)$ onto
`EuclideanSpace ℝ V`. -/
noncomputable def equivEuclideanLinear (W : WeightedBoundaryGraph V) :
    W.ZeroForms ≃ₗ[ℝ] EuclideanSpace ℝ V where
  toFun u := WithLp.toLp 2 fun x ↦ √(W.vertexMeasure x) * u x
  invFun w := ⟨fun x ↦ (√(W.vertexMeasure x))⁻¹ * WithLp.ofLp w x⟩
  left_inv u := by
    ext x; exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (W.vertexMeasure_pos x)).ne' (u x)
  right_inv w := by
    ext x
    exact mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (W.vertexMeasure_pos x)).ne' (WithLp.ofLp w x)
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c u := by ext x; simp [mul_left_comm]

end ZeroForms

/-- The space $A^1(G)$ of real-valued $1$-forms on $G$: skew-symmetric functions
$\alpha : V \to V \to \mathbb{R}$ vanishing on non-adjacent vertex pairs. -/
@[ext]
structure OneForms (W : WeightedBoundaryGraph V) where
  /-- Underlying function $\alpha : V \to V \to \mathbb{R}$. -/
  toFun : V → V → ℝ
  /-- Skew-symmetry $\alpha(x, y) = -\alpha(y, x)$ for all $x, y \in V$. -/
  skew : ∀ x y : V, toFun x y = -toFun y x
  /-- Support condition $\alpha(x, y) = 0$ whenever $x \not\sim y$. -/
  zero_of_not_adj : ∀ x y : V, ¬ W.graph.Adj x y → toFun x y = 0

/-- Function coercion of $1$-forms $A^1(G)$ to $V \to V \to \mathbb{R}$. -/
instance OneForms.instFunLike {W : WeightedBoundaryGraph V} : FunLike W.OneForms V (V → ℝ) where
  coe := OneForms.toFun
  coe_injective α β h := by cases α; cases β; congr

/-- Pointwise `AddCommGroup` structure on $A^1(G)$. -/
instance OneForms.instAddCommGroup {W : WeightedBoundaryGraph V} : AddCommGroup W.OneForms where
  zero := ⟨0, fun _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
  add α β := ⟨α.toFun + β.toFun, fun x y ↦ by simp [α.skew x y, β.skew x y, add_comm],
    fun x y h ↦ by simp [α.zero_of_not_adj x y h, β.zero_of_not_adj x y h]⟩
  neg α := ⟨-α.toFun, fun x y ↦ by simp [α.skew x y],
    fun x y h ↦ by simp [α.zero_of_not_adj x y h]⟩
  sub α β := ⟨α.toFun - β.toFun, fun x y ↦ by simp [α.skew x y, β.skew x y]; ring,
    fun x y h ↦ by simp [α.zero_of_not_adj x y h, β.zero_of_not_adj x y h]⟩
  nsmul n α := ⟨n • α.toFun, fun x y ↦ by simp [α.skew x y],
    fun x y h ↦ by simp [α.zero_of_not_adj x y h]⟩
  zsmul n α := ⟨n • α.toFun, fun x y ↦ by simp [α.skew x y],
    fun x y h ↦ by simp [α.zero_of_not_adj x y h]⟩
  add_assoc α β γ := OneForms.ext (add_assoc _ _ _)
  zero_add α := OneForms.ext (zero_add _); add_zero α := OneForms.ext (add_zero _)
  nsmul_zero α := OneForms.ext (zero_nsmul _); nsmul_succ n α := OneForms.ext (succ_nsmul _ _)
  zsmul_zero' α := OneForms.ext (zero_zsmul _)
  zsmul_succ' n α := OneForms.ext (SubNegMonoid.zsmul_succ' n α.toFun)
  zsmul_neg' n α := OneForms.ext (SubNegMonoid.zsmul_neg' n α.toFun)
  add_comm α β := OneForms.ext (add_comm _ _)
  sub_eq_add_neg α β := OneForms.ext (sub_eq_add_neg _ _)
  neg_add_cancel α := OneForms.ext (neg_add_cancel _)

/-- Pointwise $\mathbb{R}$-module structure on $A^1(G)$. -/
instance OneForms.instModule {W : WeightedBoundaryGraph V} : Module ℝ W.OneForms where
  smul c α := ⟨c • α.toFun, fun x y ↦ by simp [α.skew x y],
    fun x y h ↦ by simp [α.zero_of_not_adj x y h]⟩
  one_smul α := OneForms.ext (one_smul ℝ _); mul_smul a b α := OneForms.ext (mul_smul a b _)
  smul_zero a := OneForms.ext (smul_zero a); smul_add a α β := OneForms.ext (smul_add a _ _)
  add_smul a b α := OneForms.ext (add_smul a b _); zero_smul α := OneForms.ext (zero_smul ℝ _)

namespace OneForms

@[simp, grind =] lemma zero_apply {W : WeightedBoundaryGraph V} (x y : V) :
    (0 : W.OneForms) x y = 0 := rfl

@[simp, grind =] lemma add_apply {W : WeightedBoundaryGraph V} (α β : W.OneForms) (x y : V) :
    (α + β) x y = α x y + β x y := rfl

@[simp, grind =] lemma neg_apply {W : WeightedBoundaryGraph V} (α : W.OneForms) (x y : V) :
    (-α) x y = -α x y := rfl

@[simp, grind =] lemma sub_apply {W : WeightedBoundaryGraph V} (α β : W.OneForms) (x y : V) :
    (α - β) x y = α x y - β x y := rfl

@[simp, grind =] lemma smul_apply {W : WeightedBoundaryGraph V}
    (c : ℝ) (α : W.OneForms) (x y : V) : (c • α) x y = c * α x y := rfl

/-- Skew-symmetry $\alpha(x, y) = -\alpha(y, x)$ on coerced $1$-forms. -/
theorem skew_apply {W : WeightedBoundaryGraph V} (α : W.OneForms) (x y : V) :
    α x y = -α y x := α.skew x y

/-- Vanishing $\alpha(x, y) = 0$ on non-adjacent vertices for coerced $1$-forms. -/
theorem apply_eq_zero_of_not_adj {W : WeightedBoundaryGraph V} (α : W.OneForms) {x y : V}
    (h : ¬ W.graph.Adj x y) : α x y = 0 := α.zero_of_not_adj x y h

@[simp, grind =] lemma apply_self {W : WeightedBoundaryGraph V} (α : W.OneForms) (x : V) :
    α x x = 0 := α.zero_of_not_adj x x (W.graph.loopless.irrefl x)

/-- Linear embedding $\alpha \mapsto (\sqrt{w_{xy} / 2}\,\alpha(x, y))_{(x, y) \in V \times V}$
from $A^1(G)$ into `EuclideanSpace ℝ (V × V)`. -/
noncomputable def toEuclideanLinear (W : WeightedBoundaryGraph V) :
    W.OneForms →ₗ[ℝ] EuclideanSpace ℝ (V × V) where
  toFun α := WithLp.toLp 2 fun p ↦ √(W.weight p.1 p.2 / 2) * α p.1 p.2
  map_add' α β := by ext p; simp [mul_add]
  map_smul' c α := by ext p; simp [mul_left_comm]

/-- Injectivity of `OneForms.toEuclideanLinear`. -/
theorem toEuclideanLinear_injective (W : WeightedBoundaryGraph V) :
    Function.Injective (OneForms.toEuclideanLinear W) := by
  intro α β h
  refine OneForms.ext (funext fun x ↦ funext fun y ↦ ?_)
  change α x y = β x y
  by_cases hadj : W.graph.Adj x y
  · have hxy := congrFun (congrArg WithLp.ofLp h) (x, y)
    have hpos : 0 < W.weight x y / 2 := half_pos (W.weight_pos_iff.mpr hadj)
    exact mul_left_cancel₀ (Real.sqrt_pos.mpr hpos).ne' hxy
  · rw [α.apply_eq_zero_of_not_adj hadj, β.apply_eq_zero_of_not_adj hadj]

end OneForms

/-- The boundary function space $\mathbb{R}^B$ of real-valued functions on $B$, equipped on finite
graphs with the boundary vertex-measure inner product
$\langle f, g \rangle_B = \sum_{x \in B} f(x) g(x) m_x$. -/
@[ext]
structure BoundarySpace (W : WeightedBoundaryGraph V) where
  /-- Underlying function $f : B \to \mathbb{R}$. -/
  toFun : W.boundary → ℝ

/-- Function coercion of boundary functions $\mathbb{R}^B$ to $B \to \mathbb{R}$. -/
instance BoundarySpace.instFunLike {W : WeightedBoundaryGraph V} :
    FunLike W.BoundarySpace W.boundary ℝ where
  coe := BoundarySpace.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem BoundarySpace.ext_apply {W : WeightedBoundaryGraph V} {f g : W.BoundarySpace}
    (h : ∀ x : W.boundary, f x = g x) : f = g := DFunLike.ext f g h

/-- Pointwise `AddCommGroup` structure on $\mathbb{R}^B$. -/
instance BoundarySpace.instAddCommGroup {W : WeightedBoundaryGraph V} :
    AddCommGroup W.BoundarySpace where
  zero := ⟨0⟩; add f g := ⟨f.toFun + g.toFun⟩; neg f := ⟨-f.toFun⟩; sub f g := ⟨f.toFun - g.toFun⟩
  nsmul n f := ⟨n • f.toFun⟩; zsmul n f := ⟨n • f.toFun⟩
  add_assoc f g h := BoundarySpace.ext (add_assoc f.toFun g.toFun h.toFun)
  zero_add f := BoundarySpace.ext (zero_add f.toFun)
  add_zero f := BoundarySpace.ext (add_zero f.toFun)
  nsmul_zero f := BoundarySpace.ext (zero_nsmul f.toFun)
  nsmul_succ n f := BoundarySpace.ext (succ_nsmul f.toFun n)
  zsmul_zero' f := BoundarySpace.ext (zero_zsmul f.toFun)
  zsmul_succ' n f := BoundarySpace.ext (SubNegMonoid.zsmul_succ' n f.toFun)
  zsmul_neg' n f := BoundarySpace.ext (SubNegMonoid.zsmul_neg' n f.toFun)
  add_comm f g := BoundarySpace.ext (add_comm f.toFun g.toFun)
  sub_eq_add_neg f g := BoundarySpace.ext (sub_eq_add_neg f.toFun g.toFun)
  neg_add_cancel f := BoundarySpace.ext (neg_add_cancel f.toFun)

/-- Pointwise $\mathbb{R}$-module structure on $\mathbb{R}^B$. -/
instance BoundarySpace.instModule {W : WeightedBoundaryGraph V} : Module ℝ W.BoundarySpace where
  smul c f := ⟨c • f.toFun⟩
  one_smul f := BoundarySpace.ext (one_smul ℝ f.toFun)
  mul_smul a b f := BoundarySpace.ext (mul_smul a b f.toFun)
  smul_zero a := BoundarySpace.ext (smul_zero a)
  smul_add a f g := BoundarySpace.ext (smul_add a f.toFun g.toFun)
  add_smul a b f := BoundarySpace.ext (add_smul a b f.toFun)
  zero_smul f := BoundarySpace.ext (zero_smul ℝ f.toFun)

namespace BoundarySpace

@[simp, grind =] lemma zero_apply {W : WeightedBoundaryGraph V} (x : W.boundary) :
    (0 : W.BoundarySpace) x = 0 := rfl
@[simp, grind =] lemma add_apply {W : WeightedBoundaryGraph V}
    (f g : W.BoundarySpace) (x : W.boundary) : (f + g) x = f x + g x := rfl
@[simp, grind =] lemma neg_apply {W : WeightedBoundaryGraph V}
    (f : W.BoundarySpace) (x : W.boundary) : (-f) x = -f x := rfl
@[simp, grind =] lemma sub_apply {W : WeightedBoundaryGraph V}
    (f g : W.BoundarySpace) (x : W.boundary) : (f - g) x = f x - g x := rfl
@[simp, grind =] lemma smul_apply {W : WeightedBoundaryGraph V}
    (c : ℝ) (f : W.BoundarySpace) (x : W.boundary) : (c • f) x = c * f x := rfl
@[simp, grind =] lemma mk_apply {W : WeightedBoundaryGraph V}
    (f : W.boundary → ℝ) (x : W.boundary) : (⟨f⟩ : W.BoundarySpace) x = f x := rfl

/-- Zero-extension of a boundary function $f \in \mathbb{R}^B$ to all of $V$. -/
noncomputable def extendByZero {W : WeightedBoundaryGraph V} (f : W.BoundarySpace) (x : V) : ℝ :=
  if hx : x ∈ W.boundary then f ⟨x, hx⟩ else 0

lemma extendByZero_def {W : WeightedBoundaryGraph V} (f : W.BoundarySpace) (x : V) :
    f.extendByZero x = if hx : x ∈ W.boundary then f ⟨x, hx⟩ else 0 := rfl

@[simp, grind =] lemma extendByZero_of_mem {W : WeightedBoundaryGraph V} (f : W.BoundarySpace)
    {x : V} (hx : x ∈ W.boundary) : f.extendByZero x = f ⟨x, hx⟩ := by
  simp only [extendByZero_def, hx, ↓reduceDIte]

@[grind =] lemma extendByZero_coe {W : WeightedBoundaryGraph V} (f : W.BoundarySpace)
    (x : W.boundary) : f.extendByZero x.1 = f x := f.extendByZero_of_mem x.2

lemma extendByZero_of_notMem {W : WeightedBoundaryGraph V} (f : W.BoundarySpace) {x : V}
    (hx : x ∉ W.boundary) : f.extendByZero x = 0 := by
  simp only [extendByZero_def, hx, ↓reduceDIte]

/-- Linear equivalence $f \mapsto (\sqrt{m_x} f_x)_{x \in B}$ from $\mathbb{R}^B$ onto
`EuclideanSpace ℝ W.boundary`. -/
noncomputable def equivEuclideanLinear (W : WeightedBoundaryGraph V) :
    W.BoundarySpace ≃ₗ[ℝ] EuclideanSpace ℝ W.boundary where
  toFun f := WithLp.toLp 2 fun x ↦ √(W.vertexMeasure x.1) * f x
  invFun w := ⟨fun x ↦ (√(W.vertexMeasure x.1))⁻¹ * WithLp.ofLp w x⟩
  left_inv f := by
    ext x
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (W.vertexMeasure_pos x.1)).ne' (f x)
  right_inv w := by
    ext x
    exact mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (W.vertexMeasure_pos x.1)).ne' (WithLp.ofLp w x)
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

end BoundarySpace

/-- Constant boundary function $x \mapsto c$ in $\mathbb{R}^B$. -/
def constBoundary (W : WeightedBoundaryGraph V) (c : ℝ) : W.BoundarySpace := ⟨fun _ ↦ c⟩

lemma constBoundary_def (W : WeightedBoundaryGraph V) (c : ℝ) :
    W.constBoundary c = ⟨fun _ ↦ c⟩ := rfl

@[simp, grind =] lemma constBoundary_apply (W : WeightedBoundaryGraph V) (c : ℝ) (x : W.boundary) :
    W.constBoundary c x = c := rfl

@[simp] lemma constBoundary_zero (W : WeightedBoundaryGraph V) : W.constBoundary 0 = 0 := by
  ext; rfl

/-- Restriction of a vertex function $u : V \to \mathbb{R}$ to $\mathbb{R}^B$. -/
def restrictBoundary (W : WeightedBoundaryGraph V) (u : V → ℝ) : W.BoundarySpace :=
  ⟨fun x ↦ u x.1⟩

lemma restrictBoundary_def (W : WeightedBoundaryGraph V) (u : V → ℝ) :
    W.restrictBoundary u = ⟨fun x ↦ u x.1⟩ := rfl

@[simp, grind =] lemma restrictBoundary_apply (W : WeightedBoundaryGraph V)
    (u : V → ℝ) (x : W.boundary) : W.restrictBoundary u x = u x.1 := rfl

/-- The discrete exterior differential $d : A^0(G) \toₗ[\mathbb{R}] A^1(G)$ defined by
$(du)(x, y) = u(y) - u(x)$ if $x \sim y$ and $0$ otherwise. -/
noncomputable def differential (W : WeightedBoundaryGraph V) :
    W.ZeroForms →ₗ[ℝ] W.OneForms where
  toFun u :=
    { toFun := fun x y ↦ if W.graph.Adj x y then u y - u x else 0
      skew := fun x y ↦ by rw [W.graph.adj_comm x y]; split_ifs <;> ring
      zero_of_not_adj := fun x y h ↦ by simp only [h, ↓reduceIte] }
  map_add' u v := DFunLike.ext _ _ fun x ↦ funext fun y ↦ by
    change (if W.graph.Adj x y then (u + v) y - (u + v) x else 0) =
      (if W.graph.Adj x y then u y - u x else 0) + (if W.graph.Adj x y then v y - v x else 0)
    simp only [ZeroForms.add_apply]; split_ifs <;> ring
  map_smul' c u := DFunLike.ext _ _ fun x ↦ funext fun y ↦ by
    change (if W.graph.Adj x y then (c • u) y - (c • u) x else 0) =
      c * (if W.graph.Adj x y then u y - u x else 0)
    simp only [ZeroForms.smul_apply]; split_ifs <;> ring

lemma differential_apply (W : WeightedBoundaryGraph V) (u : W.ZeroForms) (x y : V) :
    W.differential u x y = if W.graph.Adj x y then u y - u x else 0 := rfl

/-- On adjacent vertices $x \sim y$, $(du)(x, y) = u(y) - u(x)$. -/
theorem differential_apply_of_adj (W : WeightedBoundaryGraph V) (u : W.ZeroForms) {x y : V}
    (h : W.graph.Adj x y) : W.differential u x y = u y - u x := by
  simp only [differential_apply, h, ↓reduceIte]

/-- On non-adjacent vertices $x \not\sim y$, $(du)(x, y) = 0$. -/
theorem differential_apply_of_not_adj (W : WeightedBoundaryGraph V) (u : W.ZeroForms) {x y : V}
    (h : ¬ W.graph.Adj x y) : W.differential u x y = 0 := by
  simp only [differential_apply, h, ↓reduceIte]

/-- On a connected graph, $du = 0$ if and only if $u$ is constant on $V$. -/
theorem differential_eq_zero_iff_const_of_connected (W : WeightedBoundaryGraph V)
    (hconn : W.graph.Connected) (u : W.ZeroForms) :
    W.differential u = 0 ↔ ∃ c : ℝ, ∀ x : V, u x = c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨x₀⟩ := hconn.nonempty
    refine ⟨u x₀, fun x ↦ ?_⟩
    obtain ⟨p⟩ := hconn x x₀
    induction p with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have hab : W.differential u a b = 0 := by rw [h0, OneForms.zero_apply]
      rw [W.differential_apply_of_adj u hadj, sub_eq_zero] at hab
      exact hab.symm.trans ih
  · refine OneForms.ext (funext fun x ↦ funext fun y ↦ ?_)
    change W.differential u x y = 0
    rw [W.differential_apply, hc x, hc y, sub_self, ite_self]

end WeightedBoundaryGraph

end CarrierAndAlgebra

end Papers.arxiv_2504_07361
