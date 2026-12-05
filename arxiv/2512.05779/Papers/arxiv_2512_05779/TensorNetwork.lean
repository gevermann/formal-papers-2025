module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.TreeLayout
public import Papers.arxiv_2512_05779.TensorAlgebra

/-!
# Closed Tensor Networks and Tree-Layout Contraction (`thm:contraction`)

This module formalizes Appendix D (`app-tensor.tex`, lines 17–41) and Theorem 19
(`\label{thm:contraction}`, `tensor.tex` lines 213–216) of Kristóf Huszár and Clément Maria,
*On Sparse Representations of 3-Manifolds* (`arXiv:2512.05779v2`), under standard Lean axioms:

1. **Closed tensor networks (`TensorNetwork`) and basis-independent evaluation (`eval`)**:
   coupons, wired port bijections, underlying simple graph `networkGraph`, tree vertex
   congestion `wireCongestion`, wire multiplicity `wireMultiplicity`, and equivalence between
   the coordinate-free contraction evaluation and the Einstein sum over any finite basis
   (`eval_eq_sum_basis`).
2. **Bottom-up contraction along a pruned subcubic tree layout (`thm:contraction`)**:
   using `SimpleGraph.exists_isTreeLayout_treeVertexCongestion_card_le_two_mul`, constructs a
   rooted subcubic contraction tree on at most `max 1 (2 * |Coupon|)` nodes computing `N.eval`
   via `mergeStepTensor`, with active edge-cut size `≤ N.wireCongestion` and intermediate
   tensor rank `≤ N.wireMultiplicity * N.wireCongestion` at every node.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_05779

universe u v w₁ w₂

/-- A closed tensor network over `(𝔽, V)` (`app-tensor.tex`, lines 17–41): finite coupon set
`Coupon`, per-coupon finite ports `Port c` with directions `dir c`, tensors `tensor c`, and a
wiring bijection `wire` matching every `.out` port with a unique `.inn` port. -/
structure TensorNetwork (𝔽 : Type u) (V : Type v) [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] :
    Type (max u v (w₁ + 1) (w₂ + 1)) where
  /-- Finite type of tensor coupons (nodes). -/
  Coupon : Type w₁
  /-- Finiteness of `Coupon`. -/
  [instFintypeCoupon : Fintype Coupon]
  /-- Decidable equality on `Coupon`. -/
  [instDecidableEqCoupon : DecidableEq Coupon]
  /-- Finite type of ports at each coupon. -/
  Port : Coupon → Type w₂
  /-- Finiteness of `Port c` at each coupon `c`. -/
  [instFintypePort : ∀ c, Fintype (Port c)]
  /-- Decidable equality on `Port c` at each coupon `c`. -/
  [instDecidableEqPort : ∀ c, DecidableEq (Port c)]
  /-- Orientation (`.out` or `.inn`) of each port. -/
  dir : (c : Coupon) → Port c → PortDir
  /-- Multilinear tensor assigned to each coupon. -/
  tensor : (c : Coupon) → Tensor 𝔽 V (dir c)
  /-- Wiring bijection matching each `.out` port with a unique `.inn` port. -/
  wire : {p : Σ c, Port c // dir p.1 p.2 = .out} ≃
    {p : Σ c, Port c // dir p.1 p.2 = .inn}

instance TensorNetwork.instFintypeCoupon' {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] (N : TensorNetwork.{u, v, w₁, w₂} 𝔽 V) : Fintype N.Coupon := N.instFintypeCoupon
instance TensorNetwork.instDecidableEqCoupon' {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] (N : TensorNetwork.{u, v, w₁, w₂} 𝔽 V) : DecidableEq N.Coupon :=
  N.instDecidableEqCoupon
instance TensorNetwork.instFintypePort' {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] (N : TensorNetwork.{u, v, w₁, w₂} 𝔽 V) (c : N.Coupon) : Fintype (N.Port c) :=
  N.instFintypePort c
instance TensorNetwork.instDecidableEqPort' {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] (N : TensorNetwork.{u, v, w₁, w₂} 𝔽 V) (c : N.Coupon) : DecidableEq (N.Port c) :=
  N.instDecidableEqPort c

namespace TensorNetwork

section Basic

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
  (N : TensorNetwork.{u, v, w₁, w₂} 𝔽 V)

/-- Total port type `Σ c, N.Port c` of a tensor network. -/
abbrev FullPort : Type (max w₁ w₂) := Σ c : N.Coupon, N.Port c

/-- Outgoing port / wire index type `{p // N.dir p.1 p.2 = .out}` of `N`. -/
abbrev OutPort : Type (max w₁ w₂) := {p : N.FullPort // N.dir p.1 p.2 = .out}

/-- Incoming port type `{p // N.dir p.1 p.2 = .inn}` of `N`. -/
abbrev InPort : Type (max w₁ w₂) := {p : N.FullPort // N.dir p.1 p.2 = .inn}

/-- Source coupon of a wire `e : N.OutPort`. -/
abbrev wireSrc (e : N.OutPort) : N.Coupon := e.1.1

/-- Target coupon of a wire `e : N.OutPort`. -/
abbrev wireDst (e : N.OutPort) : N.Coupon := (N.wire e).1.1

lemma wireSrc_def (e : N.OutPort) : N.wireSrc e = e.1.1 := rfl
lemma wireDst_def (e : N.OutPort) : N.wireDst e = (N.wire e).1.1 := rfl

@[simp]
lemma wireDst_wire_symm {c : N.Coupon} {p : N.Port c} (h : N.dir c p = .inn) :
    N.wireDst (N.wire.symm ⟨⟨c, p⟩, h⟩) = c := by
  simp [wireDst]

/-- Underlying simple graph `N.networkGraph` on `N.Coupon` whose edges connect distinct
coupons joined by at least one wire. -/
def networkGraph : SimpleGraph N.Coupon where
  Adj u v := u ≠ v ∧ ∃ e : N.OutPort,
    (N.wireSrc e = u ∧ N.wireDst e = v) ∨ (N.wireSrc e = v ∧ N.wireDst e = u)
  symm := ⟨fun _ _ ⟨hne, e, h⟩ ↦ ⟨hne.symm, e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =]
theorem networkGraph_adj_iff {u v : N.Coupon} :
    N.networkGraph.Adj u v ↔ u ≠ v ∧ ∃ e : N.OutPort,
      (N.wireSrc e = u ∧ N.wireDst e = v) ∨ (N.wireSrc e = v ∧ N.wireDst e = u) :=
  Iff.rfl

instance instDecidableRelNetworkGraphAdj : DecidableRel N.networkGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ N.networkGraph_adj_iff.symm

/-- Tree vertex congestion `N.networkGraph.treeVertexCongestion` of `N` (`tensor.tex`,
line 215). -/
noncomputable def wireCongestion : ℕ := N.networkGraph.treeVertexCongestion

lemma wireCongestion_def : N.wireCongestion = N.networkGraph.treeVertexCongestion := by
  unfold wireCongestion; rfl

/-- Number of wires joining coupons `u` and `v`. -/
def pairWireCount (u v : N.Coupon) : ℕ :=
  (Finset.univ.filter (fun e : N.OutPort ↦ s(N.wireSrc e, N.wireDst e) = s(u, v))).card

lemma pairWireCount_def (u v : N.Coupon) :
    N.pairWireCount u v =
      (Finset.univ.filter
        (fun e : N.OutPort ↦ s(N.wireSrc e, N.wireDst e) = s(u, v))).card := by
  unfold pairWireCount; rfl

/-- Maximum multiplicity of parallel wires between any two distinct coupons of `N`. -/
def wireMultiplicity : ℕ :=
  Finset.univ.sup fun u ↦ Finset.univ.sup fun v ↦
    if u = v then 0 else N.pairWireCount u v

lemma wireMultiplicity_def :
    N.wireMultiplicity =
      Finset.univ.sup fun u ↦ Finset.univ.sup fun v ↦
        if u = v then 0 else N.pairWireCount u v := by
  unfold wireMultiplicity; rfl

lemma pairWireCount_le_wireMultiplicity {u v : N.Coupon} (hne : u ≠ v) :
    N.pairWireCount u v ≤ N.wireMultiplicity := by
  have h1 : N.pairWireCount u v ≤
      Finset.univ.sup (fun v' ↦ if u = v' then 0 else N.pairWireCount u v') := by
    simpa [hne] using
      (Finset.le_sup (f := fun v' ↦ if u = v' then 0 else N.pairWireCount u v')
        (Finset.mem_univ v))
  exact h1.trans (Finset.le_sup
    (f := fun u' ↦ Finset.univ.sup fun v' ↦ if u' = v' then 0 else N.pairWireCount u' v')
    (Finset.mem_univ u))

lemma wireMultiplicity_le {k : ℕ}
    (h : ∀ u v : N.Coupon, u ≠ v → N.pairWireCount u v ≤ k) :
    N.wireMultiplicity ≤ k := by
  refine Finset.sup_le fun u _ ↦ Finset.sup_le fun v _ ↦ ?_
  split_ifs with huv
  · exact Nat.zero_le k
  · exact h u v huv

private def wirePortEquiv : Empty ⊕ (N.OutPort ⊕ N.OutPort) ≃ N.FullPort where
  toFun | .inl e => e.elim | .inr (.inl w) => w.1 | .inr (.inr w) => (N.wire w).1
  invFun p :=
    if h : N.dir p.1 p.2 = .out then .inr (.inl ⟨p, h⟩)
    else
      .inr (.inr (N.wire.symm ⟨p, by cases hd : N.dir p.1 p.2 <;> simp_all⟩))
  left_inv x := by
    rcases x with e | (w | w)
    · exact e.elim
    · simp [w.2]
    · simp [(N.wire w).2]
  right_inv p := by dsimp; split_ifs <;> simp

private lemma wirePortEquiv_dir (x : Empty ⊕ (N.OutPort ⊕ N.OutPort)) :
    wireDir N.OutPort Empty.elim x =
      N.dir (N.wirePortEquiv x).1 (N.wirePortEquiv x).2 := by
  rcases x with e | (w | w)
  · exact e.elim
  · exact w.2.symm
  · exact (N.wire w).2.symm

/-- Evaluation $\mathscr{Z}(N) \in \mathbb{F}$ of a closed tensor network `N` (`app-tensor.tex`,
line 17), defined coordinate-free by contracting all `N.wire` pairs of `tensorPi N.tensor` via
`contractWires`. -/
noncomputable def eval [FiniteDimensional 𝔽 V] : 𝔽 :=
  contractWires ((tensorPi N.tensor).reindex N.wirePortEquiv N.wirePortEquiv_dir)
    isEmptyElim

/-- Wire-assignment port vector on `(c, p)` for basis evaluation of `N`. -/
def wirePortArg (φ : N.OutPort → Module.Dual 𝔽 V) (ψ : N.OutPort → V)
    (c : N.Coupon) (p : N.Port c) : PortArg 𝔽 V (N.dir c p) :=
  if h : N.dir c p = .out then PortArg.castLinear h.symm (φ ⟨⟨c, p⟩, h⟩)
  else
    have hin : N.dir c p = .inn := by cases hd : N.dir c p <;> simp_all
    PortArg.castLinear hin.symm (ULift.up.{u} (ψ (N.wire.symm ⟨⟨c, p⟩, hin⟩)))

@[simp]
lemma wirePortArg_out (φ : N.OutPort → Module.Dual 𝔽 V) (ψ : N.OutPort → V)
    {c : N.Coupon} {p : N.Port c} (h : N.dir c p = .out) :
    N.wirePortArg φ ψ c p = PortArg.castLinear h.symm (φ ⟨⟨c, p⟩, h⟩) := by
  simp [wirePortArg, h]

@[simp]
lemma wirePortArg_inn (φ : N.OutPort → Module.Dual 𝔽 V) (ψ : N.OutPort → V)
    {c : N.Coupon} {p : N.Port c} (h : N.dir c p = .inn) :
    N.wirePortArg φ ψ c p =
      PortArg.castLinear h.symm (ULift.up.{u} (ψ (N.wire.symm ⟨⟨c, p⟩, h⟩))) := by
  simp [wirePortArg, h]

/-- **Basis-sum formula for closed tensor network evaluation**: for any finite basis `b`,
`N.eval = ∑ f : N.OutPort → ι, ∏ c : N.Coupon, N.tensor c (N.wirePortArg ...)`. -/
theorem eval_eq_sum_basis [FiniteDimensional 𝔽 V] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι 𝔽 V) :
    N.eval =
      ∑ f : N.OutPort → ι, ∏ c : N.Coupon,
        N.tensor c (N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) c) := by
  unfold eval
  rw [contractWires_eq_sum_basis b]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Tensor.reindex_apply_of_heq N.wirePortEquiv _ (tensorPi N.tensor) _
      (fun cp ↦ N.wirePortArg (b.dualBasis ∘ f) (b ∘ f) cp.1 cp.2) (fun x ↦ ?_),
    tensorPi_apply]
  rcases x with e | (w | w)
  · exact e.elim
  · dsimp [wirePortEquiv]
    rw [N.wirePortArg_out _ _ w.2, spliceWires_out]
    exact (PortArg.castLinear_heq (𝔽 := 𝔽) (V := V) (d₁ := .out) _ _).symm
  · dsimp [wirePortEquiv]
    rw [N.wirePortArg_inn _ _ (N.wire w).2, Equiv.symm_apply_apply, spliceWires_inn]
    exact (PortArg.castLinear_heq (𝔽 := 𝔽) (V := V) (d₁ := .inn) _ _).symm

end Basic

/-! ### 2. Bottom-Up Contraction along a Pruned Subcubic Tree Layout (`thm:contraction`) -/

section TreeContraction

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
  (N : TensorNetwork.{u, v, w₁, w₂} 𝔽 V)
  {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (η : N.Coupon → I) (o : I)

/-- Coupons mapped directly to tree node `t`. -/
def localCoupons [DecidableEq I] (t : I) : Finset N.Coupon :=
  Finset.univ.filter (fun c ↦ η c = t)

lemma mem_localCoupons_iff [DecidableEq I] {t : I} {c : N.Coupon} :
    c ∈ N.localCoupons η t ↔ η c = t := by simp [localCoupons]

lemma card_localCoupons_le_one [DecidableEq I] (hη : Function.Injective η) (t : I) :
    (N.localCoupons η t).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ ha _ hb ↦
    hη (((N.mem_localCoupons_iff η).mp ha).trans ((N.mem_localCoupons_iff η).mp hb).symm)

/-- Finite set of children of `t` in the rooted tree `(T, o)`. -/
noncomputable def nodeChildren [Fintype I] (t : I) : Finset I := by
  classical exact Finset.univ.filter (fun v ↦ hT.IsChild o t v)

lemma mem_nodeChildren_iff [Fintype I] {t v : I} :
    v ∈ nodeChildren hT o t ↔ hT.IsChild o t v := by
  classical simp [nodeChildren]

lemma card_nodeChildren_le_three [Fintype I] (hsub : T.IsSubcubicTree) (t : I) :
    (nodeChildren hT o t).card ≤ 3 := by
  classical
  have hsub_set : (nodeChildren hT o t : Set I) ⊆ T.neighborSet t := fun v hv ↦ by
    rw [Finset.mem_coe, mem_nodeChildren_iff] at hv; exact hv.adj
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub_set (Set.toFinite _)).trans
    (hsub.ncard_neighborSet_le_three t)

/-- Coupons mapped into the rooted subtree below tree node `t`. -/
noncomputable def subtreeCoupons (t : I) : Finset N.Coupon := by
  classical exact Finset.univ.filter (fun c ↦ η c ∈ hT.sector o t)

lemma mem_subtreeCoupons_iff {t : I} {c : N.Coupon} :
    c ∈ N.subtreeCoupons hT η o t ↔ η c ∈ hT.sector o t := by
  classical simp [subtreeCoupons]

@[simp]
lemma subtreeCoupons_root : N.subtreeCoupons hT η o o = Finset.univ := by
  ext c; simp [mem_subtreeCoupons_iff]

lemma localCoupons_subset_subtreeCoupons [DecidableEq I] (t : I) :
    N.localCoupons η t ⊆ N.subtreeCoupons hT η o t := fun _ hc ↦
  (N.mem_subtreeCoupons_iff hT η o).mpr
    (((N.mem_localCoupons_iff η).mp hc).symm ▸ hT.self_mem_sector o t)

lemma subtreeCoupons_child_subset [Fintype I] {t v : I} (hv : v ∈ nodeChildren hT o t) :
    N.subtreeCoupons hT η o v ⊆ N.subtreeCoupons hT η o t := fun _ hc ↦
  (N.mem_subtreeCoupons_iff hT η o).mpr
    (hT.isAncestor_trans ((mem_nodeChildren_iff hT o).mp hv).isAncestor
      ((N.mem_subtreeCoupons_iff hT η o).mp hc))

/-- Wires with both endpoints inside `subtreeCoupons t`. -/
noncomputable def internalWires (t : I) : Finset N.OutPort :=
  Finset.univ.filter (fun e ↦
    N.wireSrc e ∈ N.subtreeCoupons hT η o t ∧ N.wireDst e ∈ N.subtreeCoupons hT η o t)

/-- Boundary `.out` wires leaving `subtreeCoupons t`. -/
noncomputable def outBoundary (t : I) : Finset N.OutPort :=
  Finset.univ.filter (fun e ↦
    N.wireSrc e ∈ N.subtreeCoupons hT η o t ∧ N.wireDst e ∉ N.subtreeCoupons hT η o t)

/-- Boundary `.inn` wires entering `subtreeCoupons t`. -/
noncomputable def innBoundary (t : I) : Finset N.OutPort :=
  Finset.univ.filter (fun e ↦
    N.wireSrc e ∉ N.subtreeCoupons hT η o t ∧ N.wireDst e ∈ N.subtreeCoupons hT η o t)

lemma mem_internalWires_iff {t : I} {e : N.OutPort} :
    e ∈ N.internalWires hT η o t ↔
      N.wireSrc e ∈ N.subtreeCoupons hT η o t ∧
        N.wireDst e ∈ N.subtreeCoupons hT η o t := by
  simp [internalWires]

lemma mem_outBoundary_iff {t : I} {e : N.OutPort} :
    e ∈ N.outBoundary hT η o t ↔
      N.wireSrc e ∈ N.subtreeCoupons hT η o t ∧
        N.wireDst e ∉ N.subtreeCoupons hT η o t := by
  simp [outBoundary]

lemma mem_innBoundary_iff {t : I} {e : N.OutPort} :
    e ∈ N.innBoundary hT η o t ↔
      N.wireSrc e ∉ N.subtreeCoupons hT η o t ∧
        N.wireDst e ∈ N.subtreeCoupons hT η o t := by
  simp [innBoundary]

@[simp] lemma outBoundary_root : N.outBoundary hT η o o = ∅ := by
  ext e; simp [mem_outBoundary_iff]
@[simp] lemma innBoundary_root : N.innBoundary hT η o o = ∅ := by
  ext e; simp [mem_innBoundary_iff]
@[simp] lemma internalWires_root : N.internalWires hT η o o = Finset.univ := by
  ext e; simp [mem_internalWires_iff]

/-- Open boundary ports at tree node `t`. -/
abbrev BoundaryPort (t : I) : Type (max w₁ w₂) :=
  {e : N.OutPort // e ∈ N.outBoundary hT η o t} ⊕
    {e : N.OutPort // e ∈ N.innBoundary hT η o t}

/-- Port direction signature on `BoundaryPort t`. -/
abbrev boundaryDir (t : I) : N.BoundaryPort hT η o t → PortDir
  | .inl _ => .out
  | .inr _ => .inn

instance instIsEmptyBoundaryPortRoot : IsEmpty (N.BoundaryPort hT η o o) :=
  ⟨fun x ↦ by rcases x with ⟨e, he⟩ | ⟨e, he⟩ <;> simp at he⟩

/-- Simple graph edges crossing the subtree cut at `t`. -/
noncomputable def cutSimpleEdges (t : I) : Finset (Sym2 N.Coupon) :=
  (N.outBoundary hT η o t ∪ N.innBoundary hT η o t).image
    (fun e ↦ s(N.wireSrc e, N.wireDst e))

theorem cutSimpleEdges_subset_routedEdgesAt (t : I) :
    (N.cutSimpleEdges hT η o t : Set (Sym2 N.Coupon)) ⊆
      N.networkGraph.routedEdgesAt hT η t := by
  intro ed hed
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hed) with ⟨e, he, rfl⟩
  have hcross : (N.wireSrc e ∈ N.subtreeCoupons hT η o t ∧
      N.wireDst e ∉ N.subtreeCoupons hT η o t) ∨
      (N.wireSrc e ∉ N.subtreeCoupons hT η o t ∧
      N.wireDst e ∈ N.subtreeCoupons hT η o t) := by
    simpa [mem_outBoundary_iff, mem_innBoundary_iff] using Finset.mem_union.mp he
  have hne : N.wireSrc e ≠ N.wireDst e := fun h ↦ by
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (h ▸ h1)
    · exact h1 (h ▸ h2)
  have hadj : N.networkGraph.Adj (N.wireSrc e) (N.wireDst e) := ⟨hne, e, Or.inl ⟨rfl, rfl⟩⟩
  have hsup : t ∈ treePathSupport hT (η (N.wireSrc e)) (η (N.wireDst e)) := by
    rcases hcross with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [mem_subtreeCoupons_iff, hT.mem_sector_iff, hT.isAncestor_def] at hs hd
      rcases mem_treePathSupport_triangle hT (η (N.wireDst e))
          (mem_treePathSupport_iff.mpr hs) with h | h
      · exact False.elim (hd (mem_treePathSupport_iff.mp h))
      · exact (mem_treePathSupport_comm hT).mp h
    · rw [mem_subtreeCoupons_iff, hT.mem_sector_iff, hT.isAncestor_def] at hs hd
      rcases mem_treePathSupport_triangle hT (η (N.wireSrc e))
          (mem_treePathSupport_iff.mpr hd) with h | h
      · exact False.elim (hs (mem_treePathSupport_iff.mp h))
      · exact h
  exact mk_mem_routedEdgesAt_iff.mpr ⟨hadj, hsup⟩

theorem card_cutSimpleEdges_le {c : ℕ}
    (hL : N.networkGraph.IsTreeLayoutOfCongestionLe T η c) (t : I) :
    (N.cutSimpleEdges hT η o t).card ≤ c := by
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard (N.cutSimpleEdges_subset_routedEdgesAt hT η o t)
    (hL.finite_routedEdgesAt t)).trans (hL.ncard_routedEdgesAt_le t)

theorem card_boundaryPort_le {c : ℕ}
    (hL : N.networkGraph.IsTreeLayoutOfCongestionLe T η c) (t : I) :
    Fintype.card (N.BoundaryPort hT η o t) ≤ N.wireMultiplicity * c := by
  have hdisj : Disjoint (N.outBoundary hT η o t) (N.innBoundary hT η o t) :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦
      ((N.mem_innBoundary_iff hT η o).mp he2).1 ((N.mem_outBoundary_iff hT η o).mp he1).1
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
    ← Finset.card_union_of_disjoint hdisj]
  let B := N.outBoundary hT η o t ∪ N.innBoundary hT η o t
  rw [Finset.card_eq_sum_card_fiberwise (s := B) (t := N.cutSimpleEdges hT η o t)
    (f := fun e ↦ s(N.wireSrc e, N.wireDst e))
    (fun e he ↦ Finset.mem_image.mpr ⟨e, he, rfl⟩)]
  have hle_sum : ∑ ed ∈ N.cutSimpleEdges hT η o t,
      (B.filter (fun e ↦ s(N.wireSrc e, N.wireDst e) = ed)).card ≤
      ∑ _ed ∈ N.cutSimpleEdges hT η o t, N.wireMultiplicity := by
    refine Finset.sum_le_sum fun ed hed ↦ ?_
    rcases Finset.mem_image.mp hed with ⟨e₀, he₀, rfl⟩
    have hne : N.wireSrc e₀ ≠ N.wireDst e₀ := fun h ↦ by
      rcases Finset.mem_union.mp he₀ with h1 | h2
      · exact ((N.mem_outBoundary_iff hT η o).mp h1).2
          (h ▸ ((N.mem_outBoundary_iff hT η o).mp h1).1)
      · exact ((N.mem_innBoundary_iff hT η o).mp h2).1
          (h ▸ ((N.mem_innBoundary_iff hT η o).mp h2).2)
    have hsub :
        B.filter (fun e ↦ s(N.wireSrc e, N.wireDst e) = s(N.wireSrc e₀, N.wireDst e₀)) ⊆
          Finset.univ.filter
            (fun e ↦ s(N.wireSrc e, N.wireDst e) = s(N.wireSrc e₀, N.wireDst e₀)) :=
      fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    exact (Finset.card_le_card hsub).trans (N.pairWireCount_le_wireMultiplicity hne)
  calc _ ≤ ∑ _ed ∈ N.cutSimpleEdges hT η o t, N.wireMultiplicity := hle_sum
    _ = (N.cutSimpleEdges hT η o t).card * N.wireMultiplicity := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ c * N.wireMultiplicity :=
        Nat.mul_le_mul_right _ (N.card_cutSimpleEdges_le hT η o hL t)
    _ = N.wireMultiplicity * c := Nat.mul_comm _ _

private lemma wire_symm_eq (e : N.OutPort)
    (hin : N.dir (N.wireDst e) (N.wire e).1.2 = .inn) :
    N.wire.symm ⟨⟨N.wireDst e, (N.wire e).1.2⟩, hin⟩ = e :=
  N.wire.symm_apply_apply e

private lemma subtype_outPort_eq {P : N.OutPort → Prop} {e₁ e₂ : N.OutPort}
    {h₁ : P e₁} {h₂ : P e₂} (he : e₁ = e₂) : (⟨e₁, h₁⟩ : Subtype P) = ⟨e₂, h₂⟩ := by
  subst he; rfl

private lemma sigma_subtype_ext {P : N.Coupon → Prop} {c₁ c₂ : N.Coupon}
    {hc₁ : P c₁} {hc₂ : P c₂} {p₁ : N.Port c₁} {p₂ : N.Port c₂}
    (h : (⟨c₁, p₁⟩ : N.FullPort) = ⟨c₂, p₂⟩) :
    (⟨⟨c₁, hc₁⟩, p₁⟩ : Σ c : Subtype P, N.Port c.1) = ⟨⟨c₂, hc₂⟩, p₂⟩ := by
  obtain rfl : c₁ = c₂ := congrArg Sigma.fst h
  obtain rfl : p₁ = p₂ := eq_of_heq (Sigma.ext_iff.mp h).2
  rfl

private noncomputable def subtreePortEquiv (t : I) :
    N.BoundaryPort hT η o t ⊕ (N.internalWires hT η o t ⊕ N.internalWires hT η o t) ≃
      Σ c : N.subtreeCoupons hT η o t, N.Port c.1 where
  toFun
    | .inl (.inl ⟨e, he⟩) =>
        ⟨⟨N.wireSrc e, ((N.mem_outBoundary_iff hT η o).mp he).1⟩, e.1.2⟩
    | .inl (.inr ⟨e, he⟩) =>
        ⟨⟨N.wireDst e, ((N.mem_innBoundary_iff hT η o).mp he).2⟩, (N.wire e).1.2⟩
    | .inr (.inl ⟨e, he⟩) =>
        ⟨⟨N.wireSrc e, ((N.mem_internalWires_iff hT η o).mp he).1⟩, e.1.2⟩
    | .inr (.inr ⟨e, he⟩) =>
        ⟨⟨N.wireDst e, ((N.mem_internalWires_iff hT η o).mp he).2⟩, (N.wire e).1.2⟩
  invFun cp :=
    if h : N.dir cp.1.1 cp.2 = .out then
      let e : N.OutPort := ⟨⟨cp.1.1, cp.2⟩, h⟩
      if hd : N.wireDst e ∈ N.subtreeCoupons hT η o t then
        .inr (.inl ⟨e, (N.mem_internalWires_iff hT η o).mpr ⟨cp.1.2, hd⟩⟩)
      else .inl (.inl ⟨e, (N.mem_outBoundary_iff hT η o).mpr ⟨cp.1.2, hd⟩⟩)
    else
      have hin : N.dir cp.1.1 cp.2 = .inn := by cases hd : N.dir cp.1.1 cp.2 <;> simp_all
      let e : N.OutPort := N.wire.symm ⟨⟨cp.1.1, cp.2⟩, hin⟩
      have hdst : N.wireDst e ∈ N.subtreeCoupons hT η o t :=
        (N.wireDst_wire_symm hin).symm ▸ cp.1.2
      if hs : N.wireSrc e ∈ N.subtreeCoupons hT η o t then
        .inr (.inr ⟨e, (N.mem_internalWires_iff hT η o).mpr ⟨hs, hdst⟩⟩)
      else .inl (.inr ⟨e, (N.mem_innBoundary_iff hT η o).mpr ⟨hs, hdst⟩⟩)
  left_inv x := by
    rcases x with (⟨e, he⟩ | ⟨e, he⟩) | (⟨e, he⟩ | ⟨e, he⟩)
    · simp [e.2, ((N.mem_outBoundary_iff hT η o).mp he).2]
    · have hnot : N.dir (N.wireDst e) (N.wire e).1.2 ≠ .out := by
        simp [(N.wire e).2]
      dsimp; simp only [hnot, ↓reduceDIte]
      have hw := N.wire_symm_eq e (by simp [(N.wire e).2])
      split_ifs with hs
      · exact absurd (hw ▸ hs) ((N.mem_innBoundary_iff hT η o).mp he).1
      · exact congrArg (Sum.inl ∘ Sum.inr) (N.subtype_outPort_eq hw)
    · simp [e.2, ((N.mem_internalWires_iff hT η o).mp he).2]
    · have hnot : N.dir (N.wireDst e) (N.wire e).1.2 ≠ .out := by
        simp [(N.wire e).2]
      dsimp; simp only [hnot, ↓reduceDIte]
      have hw := N.wire_symm_eq e (by simp [(N.wire e).2])
      split_ifs with hs
      · exact congrArg (Sum.inr ∘ Sum.inr) (N.subtype_outPort_eq hw)
      · exact absurd ((N.mem_internalWires_iff hT η o).mp he).1 (hw ▸ hs)
  right_inv cp := by
    rcases cp with ⟨⟨c, hc⟩, p⟩
    dsimp; split_ifs with h
    · rfl
    · rfl
    · exact N.sigma_subtype_ext
        (congrArg Subtype.val (N.wire.apply_symm_apply _))
    · exact N.sigma_subtype_ext
        (congrArg Subtype.val (N.wire.apply_symm_apply _))

private lemma subtreePortEquiv_dir (t : I)
    (x : N.BoundaryPort hT η o t ⊕
      (N.internalWires hT η o t ⊕ N.internalWires hT η o t)) :
    wireDir (N.internalWires hT η o t) (N.boundaryDir hT η o t) x =
      N.dir (N.subtreePortEquiv hT η o t x).1.1 (N.subtreePortEquiv hT η o t x).2 := by
  rcases x with (⟨e, _⟩ | ⟨e, _⟩) | (⟨e, _⟩ | ⟨e, _⟩)
  · exact e.2.symm
  · exact (N.wire e).2.symm
  · exact e.2.symm
  · exact (N.wire e).2.symm

/-- Subtree tensor obtained by contracting all internal wires of `subtreeCoupons t`. -/
noncomputable def subtreeTensor [FiniteDimensional 𝔽 V] (t : I) :
    Tensor 𝔽 V (N.boundaryDir hT η o t) :=
  contractWires
    ((tensorPi (fun c : N.subtreeCoupons hT η o t ↦ N.tensor c.1)).reindex
      (N.subtreePortEquiv hT η o t) (N.subtreePortEquiv_dir hT η o t))

/-- Port-argument assignment on coupons inside `subtreeCoupons t` for `subtreeTensor`. -/
noncomputable def subtreePortArg (t : I)
    (m : ∀ p : N.BoundaryPort hT η o t, PortArg 𝔽 V (N.boundaryDir hT η o t p))
    (φ : N.internalWires hT η o t → Module.Dual 𝔽 V)
    (ψ : N.internalWires hT η o t → V)
    (c : N.subtreeCoupons hT η o t) (p : N.Port c.1) : PortArg 𝔽 V (N.dir c.1 p) :=
  if h : N.dir c.1 p = .out then
    let e : N.OutPort := ⟨⟨c.1, p⟩, h⟩
    if hd : N.wireDst e ∈ N.subtreeCoupons hT η o t then
      PortArg.castLinear h.symm
        (φ ⟨e, (N.mem_internalWires_iff hT η o).mpr ⟨c.2, hd⟩⟩)
    else
      PortArg.castLinear h.symm
        (m (.inl ⟨e, (N.mem_outBoundary_iff hT η o).mpr ⟨c.2, hd⟩⟩))
  else
    have hin : N.dir c.1 p = .inn := by cases hd : N.dir c.1 p <;> simp_all
    let e : N.OutPort := N.wire.symm ⟨⟨c.1, p⟩, hin⟩
    have hdst : N.wireDst e ∈ N.subtreeCoupons hT η o t :=
      (N.wireDst_wire_symm hin).symm ▸ c.2
    if hs : N.wireSrc e ∈ N.subtreeCoupons hT η o t then
      PortArg.castLinear hin.symm
        (ULift.up.{u} (ψ ⟨e, (N.mem_internalWires_iff hT η o).mpr ⟨hs, hdst⟩⟩))
    else
      PortArg.castLinear hin.symm
        (m (.inr ⟨e, (N.mem_innBoundary_iff hT η o).mpr ⟨hs, hdst⟩⟩))

theorem subtreeTensor_eq_sum_basis [FiniteDimensional 𝔽 V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι 𝔽 V) (t : I)
    (m : ∀ p : N.BoundaryPort hT η o t, PortArg 𝔽 V (N.boundaryDir hT η o t p)) :
    N.subtreeTensor hT η o t m =
      ∑ f : N.internalWires hT η o t → ι,
        ∏ c : N.subtreeCoupons hT η o t,
          N.tensor c.1 (N.subtreePortArg hT η o t m (b.dualBasis ∘ f) (b ∘ f) c) := by
  unfold subtreeTensor
  rw [contractWires_eq_sum_basis b]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Tensor.reindex_apply_of_heq (N.subtreePortEquiv hT η o t) _
      (tensorPi (fun c : N.subtreeCoupons hT η o t ↦ N.tensor c.1)) _
      (fun cp ↦ N.subtreePortArg hT η o t m (b.dualBasis ∘ f) (b ∘ f) cp.1 cp.2)
      (fun x ↦ ?_),
    tensorPi_apply]
  rcases x with (⟨e, he⟩ | ⟨e, he⟩) | (⟨e, he⟩ | ⟨e, he⟩) <;>
    dsimp [subtreePortEquiv, subtreePortArg]
  · have hno : N.wireDst e ∉ N.subtreeCoupons hT η o t :=
      ((N.mem_outBoundary_iff hT η o).mp he).2
    simp only [e.2, ↓reduceDIte, hno, spliceWires_inl]
    exact (PortArg.castLinear_heq _ _).symm
  · have hno : N.wireSrc e ∉ N.subtreeCoupons hT η o t :=
      ((N.mem_innBoundary_iff hT η o).mp he).1
    have hnot : ¬ N.dir (N.wire e).1.1 (N.wire e).1.2 = .out := by
      simp [(N.wire e).2]
    simp only [hnot, ↓reduceDIte]
    have hw := N.wire_symm_eq e (by simp [(N.wire e).2])
    split_ifs with hs
    · exact absurd (hw ▸ hs) hno
    · rw [N.subtype_outPort_eq hw, spliceWires_inl]
      exact (PortArg.castLinear_heq _ _).symm
  · have hyes : N.wireDst e ∈ N.subtreeCoupons hT η o t :=
      ((N.mem_internalWires_iff hT η o).mp he).2
    simp only [e.2, ↓reduceDIte, hyes, spliceWires_out]
    exact (PortArg.castLinear_heq (𝔽 := 𝔽) (V := V) (d₁ := .out) _ _).symm
  · have hyes : N.wireSrc e ∈ N.subtreeCoupons hT η o t :=
      ((N.mem_internalWires_iff hT η o).mp he).1
    have hnot : ¬ N.dir (N.wire e).1.1 (N.wire e).1.2 = .out := by
      simp [(N.wire e).2]
    simp only [hnot, ↓reduceDIte]
    have hw := N.wire_symm_eq e (by simp [(N.wire e).2])
    split_ifs with hs
    · rw [N.subtype_outPort_eq (h₂ := he) hw, spliceWires_inn]
      exact (PortArg.castLinear_heq (𝔽 := 𝔽) (V := V) (d₁ := .inn) _ _).symm
    · exact absurd hyes (hw ▸ hs)

theorem subtreeTensor_root_eq_eval [FiniteDimensional 𝔽 V] :
    N.subtreeTensor hT η o o isEmptyElim = TensorNetwork.eval N := by
  classical
  let ι := Module.Free.ChooseBasisIndex 𝔽 V
  let b : Module.Basis ι 𝔽 V := Module.Free.chooseBasis 𝔽 V
  rw [N.subtreeTensor_eq_sum_basis hT η o b o, N.eval_eq_sum_basis b]
  let eW : N.OutPort ≃ N.internalWires hT η o o :=
    ⟨fun e ↦ ⟨e, by simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eC : N.Coupon ≃ N.subtreeCoupons hT η o o :=
    ⟨fun c ↦ ⟨c, by simp⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (Fintype.sum_equiv (Equiv.arrowCongr eW (Equiv.refl ι)).symm _ _
    fun f ↦ ?_).trans rfl
  refine (Fintype.prod_equiv eC _ _ fun c ↦ ?_).symm
  congr 1; ext p
  dsimp [subtreePortArg, wirePortArg, eC]
  by_cases h : N.dir c p = .out
  · simp only [h, ↓reduceDIte, subtreeCoupons_root, Finset.mem_univ]
    have hf : (eW.symm.arrowCongr (Equiv.refl ι)) f ⟨⟨c, p⟩, h⟩ =
        f ⟨⟨⟨c, p⟩, h⟩, by simp⟩ := rfl
    rw [hf]
  · have hin : N.dir c p = .inn := by cases hd : N.dir c p <;> simp_all
    simp only [h, ↓reduceDIte, subtreeCoupons_root, Finset.mem_univ]
    have hf : (eW.symm.arrowCongr (Equiv.refl ι)) f (N.wire.symm ⟨⟨c, p⟩, hin⟩) =
        f ⟨N.wire.symm ⟨⟨c, p⟩, hin⟩, by simp⟩ := rfl
    rw [hf]

section Merge

variable [Fintype I] [DecidableEq I]

/-- Wires that become internal at tree node `t` (crossing between `localCoupons t` and/or
distinct child subtrees). -/
noncomputable def mergeInternalWires (t : I) : Finset N.OutPort :=
  (N.internalWires hT η o t).filter (fun e ↦ ∀ v ∈ nodeChildren hT o t,
    e ∉ N.internalWires hT η o v)

lemma mem_mergeInternalWires_iff {t : I} {e : N.OutPort} :
    e ∈ N.mergeInternalWires hT η o t ↔
      e ∈ N.internalWires hT η o t ∧
        ∀ v ∈ nodeChildren hT o t, e ∉ N.internalWires hT η o v := by
  simp [mergeInternalWires]

private lemma coupon_child_dichotomy {t : I} {c : N.Coupon}
    (hc : c ∈ N.subtreeCoupons hT η o t) :
    c ∈ N.localCoupons η t ∨
      ∃! v, v ∈ nodeChildren hT o t ∧ c ∈ N.subtreeCoupons hT η o v := by
  rw [mem_subtreeCoupons_iff] at hc
  by_cases hct : η c = t
  · exact Or.inl ((N.mem_localCoupons_iff η).mpr hct)
  · right
    obtain ⟨v, ⟨hcv, hvc⟩, huniq⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := o) (u := t) (v := η c)).mp ⟨hc, hct⟩
    exact ⟨v, ⟨(mem_nodeChildren_iff hT o).mpr hcv,
        (N.mem_subtreeCoupons_iff hT η o).mpr hvc⟩,
      fun v' ⟨hv', hc'⟩ ↦ huniq v'
        ⟨(mem_nodeChildren_iff hT o).mp hv', (N.mem_subtreeCoupons_iff hT η o).mp hc'⟩⟩

private noncomputable def childOfSubtreeCoupon {t : I} {c : N.Coupon}
    (hc : c ∈ N.subtreeCoupons hT η o t) (hnot : c ∉ N.localCoupons η t) :
    nodeChildren hT o t := by
  classical
  have hex : ∃ v, v ∈ nodeChildren hT o t ∧ c ∈ N.subtreeCoupons hT η o v :=
    (N.coupon_child_dichotomy hT η o hc).elim (fun h ↦ (hnot h).elim)
      fun ⟨v, hv, _⟩ ↦ ⟨v, hv⟩
  exact ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

private lemma mem_subtreeCoupons_childOfSubtreeCoupon {t : I} {c : N.Coupon}
    (hc : c ∈ N.subtreeCoupons hT η o t) (hnot : c ∉ N.localCoupons η t) :
    c ∈ N.subtreeCoupons hT η o (N.childOfSubtreeCoupon hT η o hc hnot).1 := by
  classical
  have hex : ∃ v, v ∈ nodeChildren hT o t ∧ c ∈ N.subtreeCoupons hT η o v :=
    (N.coupon_child_dichotomy hT η o hc).elim (fun h ↦ (hnot h).elim)
      fun ⟨v, hv, _⟩ ↦ ⟨v, hv⟩
  exact (Classical.choose_spec hex).2

private lemma childOfSubtreeCoupon_eq {t v : I} {c : N.Coupon}
    (hc : c ∈ N.subtreeCoupons hT η o t) (hnot : c ∉ N.localCoupons η t)
    (hv : v ∈ nodeChildren hT o t) (hcv : c ∈ N.subtreeCoupons hT η o v) :
    (N.childOfSubtreeCoupon hT η o hc hnot).1 = v := by
  rcases N.coupon_child_dichotomy hT η o hc with hloc | ⟨w, _, huniq⟩
  · exact (hnot hloc).elim
  · exact (huniq _ ⟨(N.childOfSubtreeCoupon hT η o hc hnot).2,
      N.mem_subtreeCoupons_childOfSubtreeCoupon hT η o hc hnot⟩).trans
      (huniq v ⟨hv, hcv⟩).symm

omit [DecidableEq I] in
private lemma child_coupon_eq {t v₁ v₂ : I} {c₁ c₂ : N.Coupon}
    (hv₁ : v₁ ∈ nodeChildren hT o t) (hv₂ : v₂ ∈ nodeChildren hT o t)
    (hc₁ : c₁ ∈ N.subtreeCoupons hT η o v₁) (hc₂ : c₂ ∈ N.subtreeCoupons hT η o v₂)
    (hce : c₁ = c₂) : v₁ = v₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne
    ((mem_nodeChildren_iff hT o).mp hv₁)
    ((mem_nodeChildren_iff hT o).mp hv₂) hne)
    ((N.mem_subtreeCoupons_iff hT η o).mp hc₁)
    (hce ▸ (N.mem_subtreeCoupons_iff hT η o).mp hc₂)

private lemma local_ne_child_coupon {t v : I} {c₁ c₂ : N.Coupon}
    (hc₁ : c₁ ∈ N.localCoupons η t) (hv : v ∈ nodeChildren hT o t)
    (hc₂ : c₂ ∈ N.subtreeCoupons hT η o v) : c₁ ≠ c₂ := fun hce ↦
  hT.notMem_sector_of_isChild ((mem_nodeChildren_iff hT o).mp hv)
    ((N.mem_localCoupons_iff η).mp hc₁ ▸ hce ▸
      (N.mem_subtreeCoupons_iff hT η o).mp hc₂)

omit [DecidableEq I] in
private lemma child_out_ext {t : I} {v₁ v₂ : nodeChildren hT o t}
    {e₁ : N.outBoundary hT η o v₁.1} {e₂ : N.outBoundary hT η o v₂.1}
    (hv : v₁.1 = v₂.1) (he : e₁.1 = e₂.1) :
    (⟨v₁, .inl e₁⟩ : Σ v : nodeChildren hT o t, N.BoundaryPort hT η o v.1) =
      ⟨v₂, .inl e₂⟩ := by
  obtain rfl := Subtype.ext hv; obtain rfl := Subtype.ext he; rfl

omit [DecidableEq I] in
private lemma child_inn_ext {t : I} {v₁ v₂ : nodeChildren hT o t}
    {e₁ : N.innBoundary hT η o v₁.1} {e₂ : N.innBoundary hT η o v₂.1}
    (hv : v₁.1 = v₂.1) (he : e₁.1 = e₂.1) :
    (⟨v₁, .inr e₁⟩ : Σ v : nodeChildren hT o t, N.BoundaryPort hT η o v.1) =
      ⟨v₂, .inr e₂⟩ := by
  obtain rfl := Subtype.ext hv; obtain rfl := Subtype.ext he; rfl

private noncomputable def splitOut (t : I) (e : N.OutPort)
    (hsrc : N.wireSrc e ∈ N.subtreeCoupons hT η o t)
    (hnot : ∀ v ∈ nodeChildren hT o t,
      N.wireSrc e ∈ N.subtreeCoupons hT η o v →
        N.wireDst e ∉ N.subtreeCoupons hT η o v) :
    (Σ c : N.localCoupons η t, N.Port c.1) ⊕
      (Σ v : nodeChildren hT o t, N.BoundaryPort hT η o v.1) :=
  if hloc : N.wireSrc e ∈ N.localCoupons η t then .inl ⟨⟨N.wireSrc e, hloc⟩, e.1.2⟩
  else
    let v := N.childOfSubtreeCoupon hT η o hsrc hloc
    let hv := N.mem_subtreeCoupons_childOfSubtreeCoupon hT η o hsrc hloc
    .inr ⟨v, .inl ⟨e, (N.mem_outBoundary_iff hT η o).mpr ⟨hv, hnot v.1 v.2 hv⟩⟩⟩

private noncomputable def splitInn (t : I) (e : N.OutPort)
    (hdst : N.wireDst e ∈ N.subtreeCoupons hT η o t)
    (hnot : ∀ v ∈ nodeChildren hT o t,
      N.wireDst e ∈ N.subtreeCoupons hT η o v →
        N.wireSrc e ∉ N.subtreeCoupons hT η o v) :
    (Σ c : N.localCoupons η t, N.Port c.1) ⊕
      (Σ v : nodeChildren hT o t, N.BoundaryPort hT η o v.1) :=
  if hloc : N.wireDst e ∈ N.localCoupons η t then
    .inl ⟨⟨N.wireDst e, hloc⟩, (N.wire e).1.2⟩
  else
    let v := N.childOfSubtreeCoupon hT η o hdst hloc
    let hv := N.mem_subtreeCoupons_childOfSubtreeCoupon hT η o hdst hloc
    .inr ⟨v, .inr ⟨e, (N.mem_innBoundary_iff hT η o).mpr ⟨hnot v.1 v.2 hv, hv⟩⟩⟩

private noncomputable def mergePortEquiv (t : I) :
    N.BoundaryPort hT η o t ⊕
      (N.mergeInternalWires hT η o t ⊕ N.mergeInternalWires hT η o t) ≃
      (Σ c : N.localCoupons η t, N.Port c.1) ⊕
        (Σ v : nodeChildren hT o t, N.BoundaryPort hT η o v.1) where
  toFun
    | .inl (.inl ⟨e, he⟩) =>
        N.splitOut hT η o t e ((N.mem_outBoundary_iff hT η o).mp he).1
          (fun v hv _ hd ↦ ((N.mem_outBoundary_iff hT η o).mp he).2
            (N.subtreeCoupons_child_subset hT η o hv hd))
    | .inl (.inr ⟨e, he⟩) =>
        N.splitInn hT η o t e ((N.mem_innBoundary_iff hT η o).mp he).2
          (fun v hv _ hs ↦ ((N.mem_innBoundary_iff hT η o).mp he).1
            (N.subtreeCoupons_child_subset hT η o hv hs))
    | .inr (.inl ⟨e, he⟩) =>
        have hmi := (N.mem_mergeInternalWires_iff hT η o).mp he
        N.splitOut hT η o t e ((N.mem_internalWires_iff hT η o).mp hmi.1).1
          (fun v hv hs hd ↦ hmi.2 v hv ((N.mem_internalWires_iff hT η o).mpr ⟨hs, hd⟩))
    | .inr (.inr ⟨e, he⟩) =>
        have hmi := (N.mem_mergeInternalWires_iff hT η o).mp he
        N.splitInn hT η o t e ((N.mem_internalWires_iff hT η o).mp hmi.1).2
          (fun v hv hd hs ↦ hmi.2 v hv ((N.mem_internalWires_iff hT η o).mpr ⟨hs, hd⟩))
  invFun
    | .inl ⟨⟨c, hc⟩, p⟩ =>
        have hct := N.localCoupons_subset_subtreeCoupons hT η o t hc
        if h : N.dir c p = .out then
          let e : N.OutPort := ⟨⟨c, p⟩, h⟩
          if hd : N.wireDst e ∈ N.subtreeCoupons hT η o t then
            .inr (.inl ⟨e, (N.mem_mergeInternalWires_iff hT η o).mpr
              ⟨(N.mem_internalWires_iff hT η o).mpr ⟨hct, hd⟩, fun _ hv hiw ↦
                N.local_ne_child_coupon hT η o hc hv
                  ((N.mem_internalWires_iff hT η o).mp hiw).1 rfl⟩⟩)
          else .inl (.inl ⟨e, (N.mem_outBoundary_iff hT η o).mpr ⟨hct, hd⟩⟩)
        else
          have hin : N.dir c p = .inn := by cases hd : N.dir c p <;> simp_all
          let e : N.OutPort := N.wire.symm ⟨⟨c, p⟩, hin⟩
          have hdst : N.wireDst e ∈ N.subtreeCoupons hT η o t :=
            (N.wireDst_wire_symm hin).symm ▸ hct
          if hs : N.wireSrc e ∈ N.subtreeCoupons hT η o t then
            .inr (.inr ⟨e, (N.mem_mergeInternalWires_iff hT η o).mpr
              ⟨(N.mem_internalWires_iff hT η o).mpr ⟨hs, hdst⟩, fun _ hv hiw ↦
                N.local_ne_child_coupon hT η o hc hv
                  ((N.mem_internalWires_iff hT η o).mp hiw).2
                  (N.wireDst_wire_symm hin).symm⟩⟩)
          else .inl (.inr ⟨e, (N.mem_innBoundary_iff hT η o).mpr ⟨hs, hdst⟩⟩)
    | .inr ⟨v, .inl ⟨e, he⟩⟩ =>
        have hsrc := N.subtreeCoupons_child_subset hT η o v.2
          ((N.mem_outBoundary_iff hT η o).mp he).1
        if hd : N.wireDst e ∈ N.subtreeCoupons hT η o t then
          .inr (.inl ⟨e, (N.mem_mergeInternalWires_iff hT η o).mpr
            ⟨(N.mem_internalWires_iff hT η o).mpr ⟨hsrc, hd⟩, fun v' hv' hiw ↦ by
              by_cases hvv : v' = v.1
              · subst hvv
                exact ((N.mem_outBoundary_iff hT η o).mp he).2
                  ((N.mem_internalWires_iff hT η o).mp hiw).2
              · exact hvv (N.child_coupon_eq hT η o hv' v.2
                  ((N.mem_internalWires_iff hT η o).mp hiw).1
                  ((N.mem_outBoundary_iff hT η o).mp he).1 rfl)⟩⟩)
        else .inl (.inl ⟨e, (N.mem_outBoundary_iff hT η o).mpr ⟨hsrc, hd⟩⟩)
    | .inr ⟨v, .inr ⟨e, he⟩⟩ =>
        have hdst := N.subtreeCoupons_child_subset hT η o v.2
          ((N.mem_innBoundary_iff hT η o).mp he).2
        if hs : N.wireSrc e ∈ N.subtreeCoupons hT η o t then
          .inr (.inr ⟨e, (N.mem_mergeInternalWires_iff hT η o).mpr
            ⟨(N.mem_internalWires_iff hT η o).mpr ⟨hs, hdst⟩, fun v' hv' hiw ↦ by
              by_cases hvv : v' = v.1
              · subst hvv
                exact ((N.mem_innBoundary_iff hT η o).mp he).1
                  ((N.mem_internalWires_iff hT η o).mp hiw).1
              · exact hvv (N.child_coupon_eq hT η o hv' v.2
                  ((N.mem_internalWires_iff hT η o).mp hiw).2
                  ((N.mem_innBoundary_iff hT η o).mp he).2 rfl)⟩⟩)
        else .inl (.inr ⟨e, (N.mem_innBoundary_iff hT η o).mpr ⟨hs, hdst⟩⟩)
  left_inv x := by
    rcases x with (⟨e, he⟩ | ⟨e, he⟩) | (⟨e, he⟩ | ⟨e, he⟩) <;>
      dsimp [splitOut, splitInn] <;> split_ifs with hloc
    · simp [e.2, ((N.mem_outBoundary_iff hT η o).mp he).2]
    · simp [((N.mem_outBoundary_iff hT η o).mp he).2]
    · have hnot : N.dir (N.wireDst e) (N.wire e).1.2 ≠ .out := by
        simp [(N.wire e).2]
      dsimp; simp only [hnot, ↓reduceDIte]
      have hw := N.wire_symm_eq e (by simp [(N.wire e).2])
      split_ifs with hs
      · exact absurd (hw ▸ hs) ((N.mem_innBoundary_iff hT η o).mp he).1
      · exact congrArg (Sum.inl ∘ Sum.inr) (N.subtype_outPort_eq hw)
    · simp [((N.mem_innBoundary_iff hT η o).mp he).1]
    · have hd := ((N.mem_internalWires_iff hT η o).mp
        ((N.mem_mergeInternalWires_iff hT η o).mp he).1).2
      simp [e.2, hd]
    · have hd := ((N.mem_internalWires_iff hT η o).mp
        ((N.mem_mergeInternalWires_iff hT η o).mp he).1).2
      simp [hd]
    · have hs := ((N.mem_internalWires_iff hT η o).mp
        ((N.mem_mergeInternalWires_iff hT η o).mp he).1).1
      have hnot : N.dir (N.wireDst e) (N.wire e).1.2 ≠ .out := by
        simp [(N.wire e).2]
      dsimp; simp only [hnot, ↓reduceDIte]
      have hw := N.wire_symm_eq e (by simp [(N.wire e).2])
      split_ifs with hs'
      · exact congrArg (Sum.inr ∘ Sum.inr) (N.subtype_outPort_eq hw)
      · exact absurd hs (hw ▸ hs')
    · have hs := ((N.mem_internalWires_iff hT η o).mp
        ((N.mem_mergeInternalWires_iff hT η o).mp he).1).1
      simp [hs]
  right_inv y := by
    rcases y with ⟨⟨c, hc⟩, p⟩ | ⟨v, ⟨e, he⟩ | ⟨e, he⟩⟩
    · dsimp; split_ifs with h hmem <;>
        simp only [splitOut, splitInn, N.wireDst_wire_symm, hc, ↓reduceDIte]
      · exact congrArg Sum.inl
          (N.sigma_subtype_ext (congrArg Subtype.val (N.wire.apply_symm_apply _)))
      · exact congrArg Sum.inl
          (N.sigma_subtype_ext (congrArg Subtype.val (N.wire.apply_symm_apply _)))
    · have hnot : N.wireSrc e ∉ N.localCoupons η t := fun hloc ↦
        N.local_ne_child_coupon hT η o hloc v.2
          ((N.mem_outBoundary_iff hT η o).mp he).1 rfl
      dsimp; split_ifs with hd <;> simp only [splitOut, hnot, ↓reduceDIte] <;>
        exact congrArg Sum.inr (N.child_out_ext hT η o
          (N.childOfSubtreeCoupon_eq hT η o _ hnot v.2
            ((N.mem_outBoundary_iff hT η o).mp he).1) rfl)
    · have hnot : N.wireDst e ∉ N.localCoupons η t := fun hloc ↦
        N.local_ne_child_coupon hT η o hloc v.2
          ((N.mem_innBoundary_iff hT η o).mp he).2 rfl
      dsimp; split_ifs with hs <;> simp only [splitInn, hnot, ↓reduceDIte] <;>
        exact congrArg Sum.inr (N.child_inn_ext hT η o
          (N.childOfSubtreeCoupon_eq hT η o _ hnot v.2
            ((N.mem_innBoundary_iff hT η o).mp he).2) rfl)

private lemma mergePortEquiv_dir (t : I)
    (x : N.BoundaryPort hT η o t ⊕
      (N.mergeInternalWires hT η o t ⊕ N.mergeInternalWires hT η o t)) :
    wireDir (N.mergeInternalWires hT η o t) (N.boundaryDir hT η o t) x =
      sumDir (fun y : (Σ c : N.localCoupons η t, N.Port c.1) ↦ N.dir y.1.1 y.2)
        (fun y : (Σ v : nodeChildren hT o t, N.BoundaryPort hT η o v.1) ↦
          N.boundaryDir hT η o y.1.1 y.2)
        (N.mergePortEquiv hT η o t x) := by
  rcases x with (⟨e, _⟩ | ⟨e, _⟩) | (⟨e, _⟩ | ⟨e, _⟩) <;>
    simp only [mergePortEquiv, Equiv.coe_fn_mk, splitOut, splitInn] <;>
    split_ifs <;> first | rfl | exact e.2.symm | exact (N.wire e).2.symm

/-- Single bottom-up contraction step at tree node `t`, multiplying local coupons at `t` with
all child subtree tensors and contracting newly closed internal wires via `contractWires`. -/
noncomputable def mergeStepTensor [FiniteDimensional 𝔽 V] (t : I)
    (childrenT : ∀ v : nodeChildren hT o t, Tensor 𝔽 V (N.boundaryDir hT η o v.1)) :
    Tensor 𝔽 V (N.boundaryDir hT η o t) :=
  let Tloc := tensorPi (fun c : N.localCoupons η t ↦ N.tensor c.1)
  let Tch := tensorPi childrenT
  contractWires ((tensorProd Tloc Tch).reindex (N.mergePortEquiv hT η o t)
    (N.mergePortEquiv_dir hT η o t))

omit [DecidableEq I] in
private lemma sigma_child_coupon_ext {t : I} {v₁ v₂ : nodeChildren hT o t}
    {c₁ : N.subtreeCoupons hT η o v₁.1} {c₂ : N.subtreeCoupons hT η o v₂.1}
    (hv : v₁.1 = v₂.1) (hc : c₁.1 = c₂.1) :
    (⟨v₁, c₁⟩ : Σ v : nodeChildren hT o t, N.subtreeCoupons hT η o v.1) =
      ⟨v₂, c₂⟩ := by
  obtain rfl := Subtype.ext hv; obtain rfl := Subtype.ext hc; rfl

omit [DecidableEq I] in
private lemma sigma_child_wire_ext {t : I} {v₁ v₂ : nodeChildren hT o t}
    {e₁ : N.internalWires hT η o v₁.1} {e₂ : N.internalWires hT η o v₂.1}
    (hv : v₁.1 = v₂.1) (he : e₁.1 = e₂.1) :
    (⟨v₁, e₁⟩ : Σ v : nodeChildren hT o t, N.internalWires hT η o v.1) =
      ⟨v₂, e₂⟩ := by
  obtain rfl := Subtype.ext hv; obtain rfl := Subtype.ext he; rfl

private noncomputable def subtreeCouponEquiv (t : I) :
    N.localCoupons η t ⊕ (Σ v : nodeChildren hT o t, N.subtreeCoupons hT η o v.1) ≃
      N.subtreeCoupons hT η o t where
  toFun
    | .inl c => ⟨c.1, N.localCoupons_subset_subtreeCoupons hT η o t c.2⟩
    | .inr ⟨v, c⟩ => ⟨c.1, N.subtreeCoupons_child_subset hT η o v.2 c.2⟩
  invFun c :=
    if hloc : c.1 ∈ N.localCoupons η t then .inl ⟨c.1, hloc⟩
    else .inr ⟨N.childOfSubtreeCoupon hT η o c.2 hloc,
      ⟨c.1, N.mem_subtreeCoupons_childOfSubtreeCoupon hT η o c.2 hloc⟩⟩
  left_inv x := by
    rcases x with ⟨c, hc⟩ | ⟨⟨v, hv⟩, ⟨c, hc⟩⟩
    · simp [hc]
    · have hnot : c ∉ N.localCoupons η t := fun hloc ↦
        N.local_ne_child_coupon hT η o hloc hv hc rfl
      dsimp; simp only [hnot, ↓reduceDIte]
      have hsub := N.subtreeCoupons_child_subset hT η o hv hc
      exact congrArg Sum.inr (N.sigma_child_coupon_ext hT η o
        (N.childOfSubtreeCoupon_eq hT η o hsub hnot hv hc) rfl)
  right_inv c := by dsimp; split_ifs <;> rfl

private noncomputable def internalWiresSplitEquiv (t : I) :
    N.mergeInternalWires hT η o t ⊕
      (Σ v : nodeChildren hT o t, N.internalWires hT η o v.1) ≃
      N.internalWires hT η o t where
  toFun
    | .inl e => ⟨e.1, ((N.mem_mergeInternalWires_iff hT η o).mp e.2).1⟩
    | .inr ⟨v, e⟩ =>
        have he := (N.mem_internalWires_iff hT η o).mp e.2
        ⟨e.1, (N.mem_internalWires_iff hT η o).mpr
          ⟨N.subtreeCoupons_child_subset hT η o v.2 he.1,
           N.subtreeCoupons_child_subset hT η o v.2 he.2⟩⟩
  invFun e :=
    if h : ∀ v ∈ nodeChildren hT o t, e.1 ∉ N.internalWires hT η o v then
      .inl ⟨e.1, (N.mem_mergeInternalWires_iff hT η o).mpr ⟨e.2, h⟩⟩
    else
      have hex : ∃ v, v ∈ nodeChildren hT o t ∧ e.1 ∈ N.internalWires hT η o v := by
        classical
        push Not at h
        exact h
      .inr ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1⟩,
        ⟨e.1, (Classical.choose_spec hex).2⟩⟩
  left_inv x := by
    rcases x with ⟨e, he⟩ | ⟨⟨v, hv⟩, ⟨e, he⟩⟩
    · have h' : ∀ v ∈ nodeChildren hT o t, e ∉ N.internalWires hT η o v :=
        ((N.mem_mergeInternalWires_iff hT η o).mp he).2
      dsimp
      simp only [eq_true h', ↓reduceDIte]
    · have hnot : ¬ (∀ v' ∈ nodeChildren hT o t, e ∉ N.internalWires hT η o v') :=
        fun h ↦ h v hv he
      dsimp
      simp only [hnot, ↓reduceDIte]
      have hex : ∃ v', v' ∈ nodeChildren hT o t ∧ e ∈ N.internalWires hT η o v' :=
        ⟨v, hv, he⟩
      exact congrArg Sum.inr (N.sigma_child_wire_ext hT η o
        (N.child_coupon_eq hT η o (Classical.choose_spec hex).1 hv
          ((N.mem_internalWires_iff hT η o).mp (Classical.choose_spec hex).2).1
          ((N.mem_internalWires_iff hT η o).mp he).1 rfl) rfl)
  right_inv e := by dsimp; split_ifs <;> rfl

private lemma internalWiresSplitEquiv_inl (t : I) (e : N.mergeInternalWires hT η o t) :
    N.internalWiresSplitEquiv hT η o t (.inl e) =
      ⟨e.1, ((N.mem_mergeInternalWires_iff hT η o).mp e.2).1⟩ :=
  rfl

private lemma internalWiresSplitEquiv_inr (t : I) (v : nodeChildren hT o t)
    (e : N.internalWires hT η o v.1) :
    N.internalWiresSplitEquiv hT η o t (.inr ⟨v, e⟩) =
      ⟨e.1, (N.mem_internalWires_iff hT η o).mpr
        ⟨N.subtreeCoupons_child_subset hT η o v.2
          ((N.mem_internalWires_iff hT η o).mp e.2).1,
         N.subtreeCoupons_child_subset hT η o v.2
          ((N.mem_internalWires_iff hT η o).mp e.2).2⟩⟩ :=
  rfl

private lemma mergePortEquiv_inl_inl (t : I) (e : N.OutPort)
    (he : e ∈ N.outBoundary hT η o t) :
    N.mergePortEquiv hT η o t (.inl (.inl ⟨e, he⟩)) =
      N.splitOut hT η o t e ((N.mem_outBoundary_iff hT η o).mp he).1
        (fun _ hv _ hd ↦ ((N.mem_outBoundary_iff hT η o).mp he).2
          (N.subtreeCoupons_child_subset hT η o hv hd)) :=
  rfl

private lemma mergePortEquiv_inl_inr (t : I) (e : N.OutPort)
    (he : e ∈ N.innBoundary hT η o t) :
    N.mergePortEquiv hT η o t (.inl (.inr ⟨e, he⟩)) =
      N.splitInn hT η o t e ((N.mem_innBoundary_iff hT η o).mp he).2
        (fun _ hv _ hs ↦ ((N.mem_innBoundary_iff hT η o).mp he).1
          (N.subtreeCoupons_child_subset hT η o hv hs)) :=
  rfl

private lemma mergePortEquiv_inr_inl (t : I) (e : N.OutPort)
    (he : e ∈ N.mergeInternalWires hT η o t) :
    N.mergePortEquiv hT η o t (.inr (.inl ⟨e, he⟩)) =
      N.splitOut hT η o t e
        ((N.mem_internalWires_iff hT η o).mp
          ((N.mem_mergeInternalWires_iff hT η o).mp he).1).1
        (fun v hv hs hd ↦ ((N.mem_mergeInternalWires_iff hT η o).mp he).2 v hv
          ((N.mem_internalWires_iff hT η o).mpr ⟨hs, hd⟩)) :=
  rfl

private lemma mergePortEquiv_inr_inr (t : I) (e : N.OutPort)
    (he : e ∈ N.mergeInternalWires hT η o t) :
    N.mergePortEquiv hT η o t (.inr (.inr ⟨e, he⟩)) =
      N.splitInn hT η o t e
        ((N.mem_internalWires_iff hT η o).mp
          ((N.mem_mergeInternalWires_iff hT η o).mp he).1).2
        (fun v hv hd hs ↦ ((N.mem_mergeInternalWires_iff hT η o).mp he).2 v hv
          ((N.mem_internalWires_iff hT η o).mpr ⟨hs, hd⟩)) :=
  rfl

private lemma mergePortEquiv_symm_inl_out_mem (t : I) (c : N.localCoupons η t)
    (p : N.Port c.1) (hp : N.dir c.1 p = .out)
    (hd : N.wireDst ⟨⟨c.1, p⟩, hp⟩ ∈ N.subtreeCoupons hT η o t) :
    (N.mergePortEquiv hT η o t).symm (.inl ⟨c, p⟩) =
      .inr (.inl ⟨⟨⟨c.1, p⟩, hp⟩, (N.mem_mergeInternalWires_iff hT η o).mpr
        ⟨(N.mem_internalWires_iff hT η o).mpr
          ⟨N.localCoupons_subset_subtreeCoupons hT η o t c.2, hd⟩,
          fun _ hv hiw ↦ N.local_ne_child_coupon hT η o c.2 hv
            ((N.mem_internalWires_iff hT η o).mp hiw).1 rfl⟩⟩) := by
  refine (N.mergePortEquiv hT η o t).symm_apply_eq.mpr ?_
  rw [mergePortEquiv_inr_inl, splitOut]
  simp only [wireSrc_def, c.2, ↓reduceDIte]

private lemma mergePortEquiv_symm_inl_out_notMem (t : I) (c : N.localCoupons η t)
    (p : N.Port c.1) (hp : N.dir c.1 p = .out)
    (hd : N.wireDst ⟨⟨c.1, p⟩, hp⟩ ∉ N.subtreeCoupons hT η o t) :
    (N.mergePortEquiv hT η o t).symm (.inl ⟨c, p⟩) =
      .inl (.inl ⟨⟨⟨c.1, p⟩, hp⟩, (N.mem_outBoundary_iff hT η o).mpr
        ⟨N.localCoupons_subset_subtreeCoupons hT η o t c.2, hd⟩⟩) := by
  refine (N.mergePortEquiv hT η o t).symm_apply_eq.mpr ?_
  rw [mergePortEquiv_inl_inl, splitOut]
  simp only [wireSrc_def, c.2, ↓reduceDIte]

private lemma mergePortEquiv_symm_inl_inn_mem (t : I) (c : N.localCoupons η t)
    (p : N.Port c.1) (hin : N.dir c.1 p = .inn)
    (hs : N.wireSrc (N.wire.symm ⟨⟨c.1, p⟩, hin⟩) ∈ N.subtreeCoupons hT η o t) :
    (N.mergePortEquiv hT η o t).symm (.inl ⟨c, p⟩) =
      .inr (.inr ⟨N.wire.symm ⟨⟨c.1, p⟩, hin⟩, (N.mem_mergeInternalWires_iff hT η o).mpr
        ⟨(N.mem_internalWires_iff hT η o).mpr
          ⟨hs, (N.wireDst_wire_symm hin).symm ▸
            N.localCoupons_subset_subtreeCoupons hT η o t c.2⟩,
          fun _ hv hiw ↦ N.local_ne_child_coupon hT η o c.2 hv
            ((N.mem_internalWires_iff hT η o).mp hiw).2
            (N.wireDst_wire_symm hin).symm⟩⟩) := by
  refine (N.mergePortEquiv hT η o t).symm_apply_eq.mpr ?_
  rw [mergePortEquiv_inr_inr, splitInn]
  simp only [wireDst_def, wireDst_wire_symm, c.2, ↓reduceDIte]
  exact congrArg Sum.inl
    (N.sigma_subtype_ext (congrArg Subtype.val (N.wire.apply_symm_apply ⟨⟨c.1, p⟩, hin⟩)).symm)

private lemma mergePortEquiv_symm_inl_inn_notMem (t : I) (c : N.localCoupons η t)
    (p : N.Port c.1) (hin : N.dir c.1 p = .inn)
    (hs : N.wireSrc (N.wire.symm ⟨⟨c.1, p⟩, hin⟩) ∉ N.subtreeCoupons hT η o t) :
    (N.mergePortEquiv hT η o t).symm (.inl ⟨c, p⟩) =
      .inl (.inr ⟨N.wire.symm ⟨⟨c.1, p⟩, hin⟩, (N.mem_innBoundary_iff hT η o).mpr
        ⟨hs, (N.wireDst_wire_symm hin).symm ▸
          N.localCoupons_subset_subtreeCoupons hT η o t c.2⟩⟩) := by
  refine (N.mergePortEquiv hT η o t).symm_apply_eq.mpr ?_
  rw [mergePortEquiv_inl_inr, splitInn]
  simp only [wireDst_def, wireDst_wire_symm, c.2, ↓reduceDIte]
  exact congrArg Sum.inl
    (N.sigma_subtype_ext (congrArg Subtype.val (N.wire.apply_symm_apply ⟨⟨c.1, p⟩, hin⟩)).symm)

private lemma mergePortEquiv_symm_inr_inl_mem (t : I) (v : nodeChildren hT o t)
    (e : N.outBoundary hT η o v.1)
    (hd : N.wireDst e.1 ∈ N.subtreeCoupons hT η o t) :
    (N.mergePortEquiv hT η o t).symm (.inr ⟨v, .inl e⟩) =
      .inr (.inl ⟨e.1, (N.mem_mergeInternalWires_iff hT η o).mpr
        ⟨(N.mem_internalWires_iff hT η o).mpr
          ⟨N.subtreeCoupons_child_subset hT η o v.2
            ((N.mem_outBoundary_iff hT η o).mp e.2).1, hd⟩,
          fun v' hv' hiw ↦ by
            by_cases hvv : v' = v.1
            · subst hvv
              exact ((N.mem_outBoundary_iff hT η o).mp e.2).2
                ((N.mem_internalWires_iff hT η o).mp hiw).2
            · exact hvv (N.child_coupon_eq hT η o hv' v.2
                ((N.mem_internalWires_iff hT η o).mp hiw).1
                ((N.mem_outBoundary_iff hT η o).mp e.2).1 rfl)⟩⟩) := by
  refine (N.mergePortEquiv hT η o t).symm_apply_eq.mpr ?_
  have hnot : N.wireSrc e.1 ∉ N.localCoupons η t := fun hloc ↦
    N.local_ne_child_coupon hT η o hloc v.2
      ((N.mem_outBoundary_iff hT η o).mp e.2).1 rfl
  rcases e with ⟨e, he⟩
  rw [mergePortEquiv_inr_inl, splitOut]
  simp only [hnot, ↓reduceDIte]
  exact congrArg Sum.inr (N.child_out_ext hT η o
    (N.childOfSubtreeCoupon_eq hT η o _ hnot v.2
      ((N.mem_outBoundary_iff hT η o).mp he).1).symm rfl)

private lemma mergePortEquiv_symm_inr_inl_notMem (t : I) (v : nodeChildren hT o t)
    (e : N.outBoundary hT η o v.1)
    (hd : N.wireDst e.1 ∉ N.subtreeCoupons hT η o t) :
    (N.mergePortEquiv hT η o t).symm (.inr ⟨v, .inl e⟩) =
      .inl (.inl ⟨e.1, (N.mem_outBoundary_iff hT η o).mpr
        ⟨N.subtreeCoupons_child_subset hT η o v.2
          ((N.mem_outBoundary_iff hT η o).mp e.2).1, hd⟩⟩) := by
  refine (N.mergePortEquiv hT η o t).symm_apply_eq.mpr ?_
  have hnot : N.wireSrc e.1 ∉ N.localCoupons η t := fun hloc ↦
    N.local_ne_child_coupon hT η o hloc v.2
      ((N.mem_outBoundary_iff hT η o).mp e.2).1 rfl
  rcases e with ⟨e, he⟩
  rw [mergePortEquiv_inl_inl, splitOut]
  simp only [hnot, ↓reduceDIte]
  exact congrArg Sum.inr (N.child_out_ext hT η o
    (N.childOfSubtreeCoupon_eq hT η o _ hnot v.2
      ((N.mem_outBoundary_iff hT η o).mp he).1).symm rfl)

private lemma mergePortEquiv_symm_inr_inr_mem (t : I) (v : nodeChildren hT o t)
    (e : N.innBoundary hT η o v.1)
    (hs : N.wireSrc e.1 ∈ N.subtreeCoupons hT η o t) :
    (N.mergePortEquiv hT η o t).symm (.inr ⟨v, .inr e⟩) =
      .inr (.inr ⟨e.1, (N.mem_mergeInternalWires_iff hT η o).mpr
        ⟨(N.mem_internalWires_iff hT η o).mpr
          ⟨hs, N.subtreeCoupons_child_subset hT η o v.2
            ((N.mem_innBoundary_iff hT η o).mp e.2).2⟩,
          fun v' hv' hiw ↦ by
            by_cases hvv : v' = v.1
            · subst hvv
              exact ((N.mem_innBoundary_iff hT η o).mp e.2).1
                ((N.mem_internalWires_iff hT η o).mp hiw).1
            · exact hvv (N.child_coupon_eq hT η o hv' v.2
                ((N.mem_internalWires_iff hT η o).mp hiw).2
                ((N.mem_innBoundary_iff hT η o).mp e.2).2 rfl)⟩⟩) := by
  refine (N.mergePortEquiv hT η o t).symm_apply_eq.mpr ?_
  have hnot : N.wireDst e.1 ∉ N.localCoupons η t := fun hloc ↦
    N.local_ne_child_coupon hT η o hloc v.2
      ((N.mem_innBoundary_iff hT η o).mp e.2).2 rfl
  rcases e with ⟨e, he⟩
  rw [mergePortEquiv_inr_inr, splitInn]
  simp only [hnot, ↓reduceDIte]
  exact congrArg Sum.inr (N.child_inn_ext hT η o
    (N.childOfSubtreeCoupon_eq hT η o _ hnot v.2
      ((N.mem_innBoundary_iff hT η o).mp he).2).symm rfl)

private lemma mergePortEquiv_symm_inr_inr_notMem (t : I) (v : nodeChildren hT o t)
    (e : N.innBoundary hT η o v.1)
    (hs : N.wireSrc e.1 ∉ N.subtreeCoupons hT η o t) :
    (N.mergePortEquiv hT η o t).symm (.inr ⟨v, .inr e⟩) =
      .inl (.inr ⟨e.1, (N.mem_innBoundary_iff hT η o).mpr
        ⟨hs, N.subtreeCoupons_child_subset hT η o v.2
          ((N.mem_innBoundary_iff hT η o).mp e.2).2⟩⟩) := by
  refine (N.mergePortEquiv hT η o t).symm_apply_eq.mpr ?_
  have hnot : N.wireDst e.1 ∉ N.localCoupons η t := fun hloc ↦
    N.local_ne_child_coupon hT η o hloc v.2
      ((N.mem_innBoundary_iff hT η o).mp e.2).2 rfl
  rcases e with ⟨e, he⟩
  rw [mergePortEquiv_inl_inr, splitInn]
  simp only [hnot, ↓reduceDIte]
  exact congrArg Sum.inr (N.child_inn_ext hT η o
    (N.childOfSubtreeCoupon_eq hT η o _ hnot v.2
      ((N.mem_innBoundary_iff hT η o).mp he).2).symm rfl)

private lemma merge_arg_local {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι 𝔽 V) (t : I)
    (m : ∀ p : N.BoundaryPort hT η o t, PortArg 𝔽 V (N.boundaryDir hT η o t p))
    (fm : N.mergeInternalWires hT η o t → ι)
    (f : N.internalWires hT η o t → ι)
    (hf : ∀ w : N.mergeInternalWires hT η o t,
      fm w = f ((N.internalWiresSplitEquiv hT η o t) (.inl w)))
    (c : N.localCoupons η t) (p : N.Port c.1)
    (hcast : wireDir (N.mergeInternalWires hT η o t) (N.boundaryDir hT η o t)
      ((N.mergePortEquiv hT η o t).symm (.inl ⟨c, p⟩)) = N.dir c.1 p) :
    PortArg.castLinear hcast
        (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm)
          ((N.mergePortEquiv hT η o t).symm (.inl ⟨c, p⟩))) =
      N.subtreePortArg hT η o t m (b.dualBasis ∘ f) (b ∘ f)
        ⟨c.1, N.localCoupons_subset_subtreeCoupons hT η o t c.2⟩ p := by
  refine eq_of_heq ((PortArg.castLinear_heq hcast _).trans ?_)
  dsimp [subtreePortArg]
  by_cases hp : N.dir c.1 p = .out
  · simp only [hp, ↓reduceDIte]
    by_cases hd : N.wireDst ⟨⟨c.1, p⟩, hp⟩ ∈ N.subtreeCoupons hT η o t
    · simp only [hd, ↓reduceDIte]
      have hsp := congr_arg_heq (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm))
        (N.mergePortEquiv_symm_inl_out_mem hT η o t c p hp hd)
      rw [spliceWires_out, Function.comp_apply, hf, internalWiresSplitEquiv_inl] at hsp
      dsimp only at hsp
      exact hsp.trans (PortArg.castLinear_heq (𝔽 := 𝔽) (V := V) (d₁ := .out) _ _).symm
    · simp only [hd, ↓reduceDIte]
      have hsp := congr_arg_heq (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm))
        (N.mergePortEquiv_symm_inl_out_notMem hT η o t c p hp hd)
      rw [spliceWires_inl] at hsp
      exact hsp.trans (PortArg.castLinear_heq _ _).symm
  · have hin : N.dir c.1 p = .inn := by cases hd : N.dir c.1 p <;> simp_all
    simp only [hp, ↓reduceDIte]
    by_cases hs : N.wireSrc (N.wire.symm ⟨⟨c.1, p⟩, hin⟩) ∈ N.subtreeCoupons hT η o t
    · simp only [hs, ↓reduceDIte]
      have hsp := congr_arg_heq (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm))
        (N.mergePortEquiv_symm_inl_inn_mem hT η o t c p hin hs)
      rw [spliceWires_inn, Function.comp_apply, hf, internalWiresSplitEquiv_inl] at hsp
      dsimp only at hsp
      exact hsp.trans (PortArg.castLinear_heq (𝔽 := 𝔽) (V := V) (d₁ := .inn) _ _).symm
    · simp only [hs, ↓reduceDIte]
      have hsp := congr_arg_heq (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm))
        (N.mergePortEquiv_symm_inl_inn_notMem hT η o t c p hin hs)
      rw [spliceWires_inl] at hsp
      exact hsp.trans (PortArg.castLinear_heq _ _).symm

private lemma merge_arg_child {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι 𝔽 V) (t : I)
    (m : ∀ p : N.BoundaryPort hT η o t, PortArg 𝔽 V (N.boundaryDir hT η o t p))
    (fm : N.mergeInternalWires hT η o t → ι)
    (fv : ∀ v : nodeChildren hT o t, N.internalWires hT η o v.1 → ι)
    (f : N.internalWires hT η o t → ι)
    (hfm : ∀ w, fm w = f ((N.internalWiresSplitEquiv hT η o t) (.inl w)))
    (hfv : ∀ v w, fv v w = f ((N.internalWiresSplitEquiv hT η o t) (.inr ⟨v, w⟩)))
    (v : nodeChildren hT o t) (c : N.subtreeCoupons hT η o v.1) (p : N.Port c.1)
    (hcast : ∀ bp, wireDir (N.mergeInternalWires hT η o t) (N.boundaryDir hT η o t)
      ((N.mergePortEquiv hT η o t).symm (.inr ⟨v, bp⟩)) =
        N.boundaryDir hT η o v.1 bp) :
    N.subtreePortArg hT η o v.1
        (fun bp ↦ PortArg.castLinear (hcast bp)
          (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm)
            ((N.mergePortEquiv hT η o t).symm (.inr ⟨v, bp⟩))))
        (b.dualBasis ∘ fv v) (b ∘ fv v) c p =
      N.subtreePortArg hT η o t m (b.dualBasis ∘ f) (b ∘ f)
        ⟨c.1, N.subtreeCoupons_child_subset hT η o v.2 c.2⟩ p := by
  dsimp [subtreePortArg]
  by_cases hp : N.dir c.1 p = .out
  · simp only [hp, ↓reduceDIte]
    by_cases hdv : N.wireDst ⟨⟨c.1, p⟩, hp⟩ ∈ N.subtreeCoupons hT η o v.1
    · have hdt := N.subtreeCoupons_child_subset hT η o v.2 hdv
      simp only [hdv, hdt, ↓reduceDIte]
      rw [hfv, internalWiresSplitEquiv_inr]
    · by_cases hdt : N.wireDst ⟨⟨c.1, p⟩, hp⟩ ∈ N.subtreeCoupons hT η o t
      · simp only [hdv, hdt, ↓reduceDIte]
        refine eq_of_heq ((PortArg.castLinear_heq _ _).trans
          ((PortArg.castLinear_heq (hcast _) _).trans ?_))
        have hsp := congr_arg_heq (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm))
          (N.mergePortEquiv_symm_inr_inl_mem hT η o t v
            ⟨⟨⟨c.1, p⟩, hp⟩, (N.mem_outBoundary_iff hT η o).mpr ⟨c.2, hdv⟩⟩ hdt)
        rw [spliceWires_out, Function.comp_apply, hfm, internalWiresSplitEquiv_inl] at hsp
        dsimp only at hsp
        exact hsp.trans (PortArg.castLinear_heq (𝔽 := 𝔽) (V := V) (d₁ := .out) _ _).symm
      · simp only [hdv, hdt, ↓reduceDIte]
        refine eq_of_heq ((PortArg.castLinear_heq _ _).trans
          ((PortArg.castLinear_heq (hcast _) _).trans ?_))
        have hsp := congr_arg_heq (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm))
          (N.mergePortEquiv_symm_inr_inl_notMem hT η o t v
            ⟨⟨⟨c.1, p⟩, hp⟩, (N.mem_outBoundary_iff hT η o).mpr ⟨c.2, hdv⟩⟩ hdt)
        rw [spliceWires_inl] at hsp
        exact hsp.trans (PortArg.castLinear_heq _ _).symm
  · have hin : N.dir c.1 p = .inn := by cases hd : N.dir c.1 p <;> simp_all
    simp only [hp, ↓reduceDIte]
    by_cases hsv :
        N.wireSrc (N.wire.symm ⟨⟨c.1, p⟩, hin⟩) ∈ N.subtreeCoupons hT η o v.1
    · have hst := N.subtreeCoupons_child_subset hT η o v.2 hsv
      simp only [hsv, hst, ↓reduceDIte]
      rw [hfv, internalWiresSplitEquiv_inr]
    · by_cases hst :
          N.wireSrc (N.wire.symm ⟨⟨c.1, p⟩, hin⟩) ∈ N.subtreeCoupons hT η o t
      · simp only [hsv, hst, ↓reduceDIte]
        refine eq_of_heq ((PortArg.castLinear_heq _ _).trans
          ((PortArg.castLinear_heq (hcast _) _).trans ?_))
        have hsp := congr_arg_heq (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm))
          (N.mergePortEquiv_symm_inr_inr_mem hT η o t v
            ⟨N.wire.symm ⟨⟨c.1, p⟩, hin⟩,
              (N.mem_innBoundary_iff hT η o).mpr ⟨hsv, (N.wireDst_wire_symm hin).symm ▸ c.2⟩⟩
            hst)
        rw [spliceWires_inn, Function.comp_apply, hfm, internalWiresSplitEquiv_inl] at hsp
        dsimp only at hsp
        exact hsp.trans (PortArg.castLinear_heq (𝔽 := 𝔽) (V := V) (d₁ := .inn) _ _).symm
      · simp only [hsv, hst, ↓reduceDIte]
        refine eq_of_heq ((PortArg.castLinear_heq _ _).trans
          ((PortArg.castLinear_heq (hcast _) _).trans ?_))
        have hsp := congr_arg_heq (spliceWires m (b.dualBasis ∘ fm) (b ∘ fm))
          (N.mergePortEquiv_symm_inr_inr_notMem hT η o t v
            ⟨N.wire.symm ⟨⟨c.1, p⟩, hin⟩,
              (N.mem_innBoundary_iff hT η o).mpr ⟨hsv, (N.wireDst_wire_symm hin).symm ▸ c.2⟩⟩
            hst)
        rw [spliceWires_inl] at hsp
        exact hsp.trans (PortArg.castLinear_heq _ _).symm

private lemma prod_sigma_dep {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    {M : Type*} [CommMonoid M] (g : ∀ a, β a → M) :
    (∏ a, ∏ b, g a b) = ∏ p : Σ a, β a, g p.1 p.2 :=
  (Fintype.prod_sigma (fun p : Σ a, β a ↦ g p.1 p.2)).symm

private lemma prod_sum_dep {α β M : Type*} [Fintype α] [Fintype β] [CommMonoid M]
    (g₁ : α → M) (g₂ : β → M) :
    (∏ a, g₁ a) * (∏ b, g₂ b) = ∏ x : α ⊕ β, Sum.elim g₁ g₂ x :=
  (Fintype.prod_sum_type (Sum.elim g₁ g₂)).symm

theorem mergeStepTensor_subtreeTensor [FiniteDimensional 𝔽 V] (t : I) :
    N.mergeStepTensor hT η o t (fun v ↦ N.subtreeTensor hT η o v.1) =
      N.subtreeTensor hT η o t := by
  classical
  let ι := Module.Free.ChooseBasisIndex 𝔽 V
  let b : Module.Basis ι 𝔽 V := Module.Free.chooseBasis 𝔽 V
  ext m
  unfold mergeStepTensor
  rw [contractWires_eq_sum_basis b, N.subtreeTensor_eq_sum_basis hT η o b t m]
  simp_rw [Tensor.reindex_apply, tensorProd_apply, tensorPi_apply,
    N.subtreeTensor_eq_sum_basis hT η o b, Fintype.prod_sum, Finset.mul_sum]
  let eIW := N.internalWiresSplitEquiv hT η o t
  let eSum : ((N.mergeInternalWires hT η o t → ι) ×
      (∀ v : nodeChildren hT o t, N.internalWires hT η o v.1 → ι)) ≃
      (N.internalWires hT η o t → ι) :=
    ⟨fun p w ↦ match eIW.symm w with
        | .inl w₁ => p.1 w₁
        | .inr ⟨v, w₂⟩ => p.2 v w₂,
      fun f ↦ (fun w₁ ↦ f (eIW (.inl w₁)), fun v w₂ ↦ f (eIW (.inr ⟨v, w₂⟩))),
      fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp [eIW])
        (funext fun _ ↦ funext fun _ ↦ by simp [eIW]),
      fun f ↦ funext fun w ↦ by
        rcases h : eIW.symm w with w₁ | ⟨v, w₂⟩
        · have : w = eIW (.inl w₁) := eIW.symm_apply_eq.mp h; subst this; simp
        · have : w = eIW (.inr ⟨v, w₂⟩) := eIW.symm_apply_eq.mp h
          subst this; simp⟩
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eSum _ _ fun ⟨fm, fv⟩ ↦ ?_
  dsimp only
  rw [prod_sigma_dep, prod_sum_dep]
  refine Fintype.prod_equiv (N.subtreeCouponEquiv hT η o t) _ _ fun x ↦ ?_
  have hfm : ∀ w, fm w = (eSum (fm, fv)) (eIW (.inl w)) := fun w ↦ by simp [eSum]
  have hfv : ∀ v w, fv v w = (eSum (fm, fv)) (eIW (.inr ⟨v, w⟩)) :=
    fun v w ↦ by simp [eSum]
  rcases x with c | ⟨v, c⟩
  · dsimp [subtreeCouponEquiv]
    congr 1; ext p
    exact N.merge_arg_local hT η o b t m fm (eSum (fm, fv)) hfm c p _
  · dsimp [subtreeCouponEquiv]
    congr 1; ext p
    exact N.merge_arg_child hT η o b t m fm fv (eSum (fm, fv)) hfm hfv v c p _

omit [DecidableEq I] in
private lemma child_depth_lt {t v : I} (hv : v ∈ nodeChildren hT o t) :
    Fintype.card I - T.vertexLength o v < Fintype.card I - T.vertexLength o t := by
  classical
  have hlen : T.vertexLength o v = T.vertexLength o t + 1 :=
    ((mem_nodeChildren_iff hT o).mp hv).vertexLength_eq
  have h1 := hT.card_ancestorFinset o v
  have h2 := Finset.card_le_univ (hT.ancestorFinset o v)
  omega

omit [DecidableEq I] in
private lemma not_child_of_depth_zero {t : I} (hk : Fintype.card I - T.vertexLength o t ≤ 0)
    (v : nodeChildren hT o t) : False := by
  have := child_depth_lt hT o v.2; omega

/-- Fuel-indexed bottom-up contraction tensor computed from leaves to `t` via
`mergeStepTensor`. -/
noncomputable def bottomUpTensorAux [FiniteDimensional 𝔽 V] :
    ∀ (k : ℕ) (t : I), Fintype.card I - T.vertexLength o t ≤ k →
      Tensor 𝔽 V (N.boundaryDir hT η o t)
  | 0, t, hk => N.mergeStepTensor hT η o t fun v ↦
      (not_child_of_depth_zero hT o hk v).elim
  | k + 1, t, hk => N.mergeStepTensor hT η o t fun v ↦
      bottomUpTensorAux k v.1 (by have := child_depth_lt hT o v.2; omega)

/-- Bottom-up contraction tensor computed recursively from the leaves to `t` along `(T, o)`
using `mergeStepTensor`. -/
noncomputable def bottomUpTensor [FiniteDimensional 𝔽 V] (t : I) :
    Tensor 𝔽 V (N.boundaryDir hT η o t) :=
  N.bottomUpTensorAux hT η o (Fintype.card I - T.vertexLength o t) t le_rfl

private theorem bottomUpTensorAux_eq_subtreeTensor [FiniteDimensional 𝔽 V] :
    ∀ (k : ℕ) (t : I) (hk : Fintype.card I - T.vertexLength o t ≤ k),
      N.bottomUpTensorAux hT η o k t hk = N.subtreeTensor hT η o t
  | 0, t, hk => by
    rw [bottomUpTensorAux]
    exact (congrArg (N.mergeStepTensor hT η o t)
      (funext fun v ↦ (not_child_of_depth_zero hT o hk v).elim)).trans
      (N.mergeStepTensor_subtreeTensor hT η o t)
  | k + 1, t, hk => by
    rw [bottomUpTensorAux]
    exact (congrArg (N.mergeStepTensor hT η o t)
      (funext fun v ↦
        bottomUpTensorAux_eq_subtreeTensor k v.1 _)).trans
      (N.mergeStepTensor_subtreeTensor hT η o t)

theorem bottomUpTensor_eq_subtreeTensor [FiniteDimensional 𝔽 V] (t : I) :
    N.bottomUpTensor hT η o t = N.subtreeTensor hT η o t :=
  N.bottomUpTensorAux_eq_subtreeTensor hT η o _ t le_rfl

theorem bottomUpTensor_root_eq_eval [FiniteDimensional 𝔽 V] :
    N.bottomUpTensor hT η o o isEmptyElim = TensorNetwork.eval N := by
  rw [N.bottomUpTensor_eq_subtreeTensor hT η o o, N.subtreeTensor_root_eq_eval hT η o]

end Merge

end TreeContraction

section ContractionTheorem

/-- **Theorem 19 (`\label{thm:contraction}`, `tensor.tex` lines 213–216)**: any finite closed
tensor network `N` admits a pruned subcubic contraction tree `(T, η)` on `m ≤ max 1 (2 |Coupon|)`
nodes rooted at `o` such that:
1. at every tree node `t`, the simple edge-cut has size at most `N.wireCongestion` and the open
   boundary port rank is at most `N.wireMultiplicity * N.wireCongestion`;
2. every node merges at most `1` local coupon and at most `3` child tensors; and
3. the bottom-up tree contraction along `(T, η)` evaluates `N.eval` exactly. -/
theorem contraction_tree_eval {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V]
    [Module 𝔽 V] [FiniteDimensional 𝔽 V] (N : TensorNetwork.{u, v, w₁, w₂} 𝔽 V) :
    ∃ (m : ℕ), m ≤ max 1 (2 * Fintype.card N.Coupon) ∧
      ∃ (T : SimpleGraph (Fin m)) (η : N.Coupon → Fin m)
        (hL : N.networkGraph.IsTreeLayoutOfCongestionLe T η N.wireCongestion)
        (o : Fin m),
        (∀ t : Fin m, (N.cutSimpleEdges hL.isTree η o t).card ≤ N.wireCongestion) ∧
        (∀ t : Fin m,
          Fintype.card (N.BoundaryPort hL.isTree η o t) ≤
            N.wireMultiplicity * N.wireCongestion) ∧
        (∀ t : Fin m, (N.localCoupons η t).card ≤ 1) ∧
        (∀ t : Fin m, (nodeChildren hL.isTree o t).card ≤ 3) ∧
        N.bottomUpTensor hL.isTree η o o isEmptyElim = N.eval := by
  obtain ⟨m, hm, T, η, hL⟩ :=
    SimpleGraph.exists_isTreeLayout_treeVertexCongestion_card_le_two_mul N.networkGraph
  obtain ⟨o⟩ := hL.isTree.connected.nonempty
  exact ⟨m, hm, T, η, hL, o,
    fun t ↦ N.card_cutSimpleEdges_le hL.isTree η o hL t,
    fun t ↦ N.card_boundaryPort_le hL.isTree η o hL t,
    fun t ↦ N.card_localCoupons_le_one η hL.injective t,
    fun t ↦ card_nodeChildren_le_three hL.isTree o hL.isSubcubicTree t,
    N.bottomUpTensor_root_eq_eval hL.isTree η o⟩

end ContractionTheorem

end TensorNetwork

end Papers.arxiv_2512_05779
