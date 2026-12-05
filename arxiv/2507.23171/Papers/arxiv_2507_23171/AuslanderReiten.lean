module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Quiver.AuxiliaryQuiver
public import PaperLib.RepresentationTheory.Quiver.McKayQuiver
public import PaperLib.RepresentationTheory.SU2.McKayCorrespondence
public import Papers.arxiv_2507_23171.DihedralCharacters
public import Papers.arxiv_2507_23171.McKayProduct
public import Papers.arxiv_2507_23171.McKayProductExamples
public import Papers.arxiv_2507_23171.McKaySmallQuivers
public import Papers.arxiv_2507_23171.SmallSubgroups
public import Papers.arxiv_2507_23171.SmallSubgroupsFamilies
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Basic

/-!
# Auslander–Reiten Quivers and Direct-Product Comparisons (`\S 7.1–\S 7.2`)

Formalizes the first half of Section 7 (`sec:AR`) of José Luis Cisneros-Molina and Meral Tosun,
*"McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under
standard Lean axioms (see `AuslanderReitenFamilies.lean` for Remark 7.6 and
`AuslanderReitenTetrahedral.lean` for Lemma 7.8 and Proposition 7.9):

* **Auslander–Reiten quivers `(T, s)` and `[T, s]`**: `ARDoubleVertex`, `ARTwistedVertex`,
  bipartite coloring independence (`arTwistedEquivOfColorings` on connected graphs), Remark 7.1
  (`rem:copy.i` basic subquivers $T^i$), and Lemma 7.2 (`lem:T.s.prop` (a)–(c): `(T, 2m)` as
  disjoint union of two copies of `[T, m]`, weak connectivity of `[T, m]` for `G.Connected` with
  `m = 1 ∨ Nontrivial V`, and `(T, m) ≃ [T, m]` for odd `m`).
* **Remarks 7.3–7.5**: Cyclic renaming `\eqref{eq:rename}` (`CyclicARVertex`, connecting
  `cyclicNatRep` and `u2NatRep (cyclicSubgroupU2 n q)`), direct-product comparison
  `ShiftVertex (DoubledQuiver G) m ≃ (G, m)` (`rem:T.m`), and `U(2)` subgroup realizations
  for `BD_{2q} × C_m`, `BT × C_m`, `BO × C_m`, and `BI × C_m`.

## Formalization notes
* In §7 (`MQ-QuotSing.tex` line 2309), the definition of `[T, s]` prints `(v, 1) → (w, i)` instead
  of `(v, i) → (w, i)` (confirmed by Remark 7.1 line 2312); `arTwistedLiteral_A2_counterexample`
  constructs explicit counterexamples showing the literal `(v, 1) → (w, i)` rule breaks
  Lemma 7.2(a),(c) on `A_2`.
* In Lemma 7.2(b) (`MQ-QuotSing.tex` line 2320), a connected `1`-vertex graph (`|V| = 1`) has
  disconnected `[T, m]` when `m ≥ 2` (`arTwisted_singleton_disconnected`);
  `arTwisted_weaklyConnected` proves weak connectivity under the sharp non-degeneracy guard
  `m = 1 ∨ Nontrivial V`.
-/

public section

namespace Papers.arxiv_2507_23171

open Multiplicative (ofAdd toAdd)
open TauCeti (AffineDynkinType DoubledQuiver irreducibleCharacters)

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev U2 := Matrix.unitaryGroup (Fin 2) ℂ

private def qEquivTrans {A B C : Type*} [Quiver A] [Quiver B] [Quiver C]
    (e₁ : Quiver.Equiv A B) (e₂ : Quiver.Equiv B C) : Quiver.Equiv A C where
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  homEquiv {a b} := e₁.homEquiv.trans (e₂.homEquiv (a := e₁.objEquiv a) (b := e₁.objEquiv b))

private def pliftEquivOfIff {P Q : Prop} (h : P ↔ Q) : PLift P ≃ PLift Q where
  toFun p := ⟨h.mp p.down⟩
  invFun q := ⟨h.mpr q.down⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def prodPLiftEquivPLift {P Q R : Prop} (h : P ∧ Q ↔ R) :
    (PLift P × PLift Q) ≃ PLift R where
  toFun x := ⟨h.mp ⟨x.1.down, x.2.down⟩⟩
  invFun r := let hpq := h.mpr r.down; (⟨hpq.1⟩, ⟨hpq.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Section 7.1: Auslander–Reiten Quivers `(T, s)`, `[T, s]`, Remark 7.1, and Lemma 7.2 -/

section ARQuivers

/-- Vertex type `(v, i)` (`v ∈ V`, `i ∈ ZMod s`) for the Auslander–Reiten quiver `(T, s)`. -/
@[ext] structure ARDoubleVertex {V : Type*} (_G : SimpleGraph V) (s : ℕ) where
  /-- Graph vertex component `v ∈ V`. -/
  node : V
  /-- Layer index component `i ∈ ZMod s`. -/
  idx : ZMod s
  deriving DecidableEq

/-- Directed arrows in `(T, s)`: `(v, i + 1) → (w, i)` and `(w, i + 1) → (v, i)` for every edge
`v ~ w` in `G`. -/
instance instQuiverARDoubleVertex {V : Type*} (G : SimpleGraph V) (s : ℕ) :
    Quiver.{0} (ARDoubleVertex G s) where
  Hom u v := PLift (G.Adj u.node v.node ∧ u.idx = v.idx + 1)

/-- Vertex type `(v, i)` (`v ∈ V`, `i ∈ ZMod s`) for the twisted Auslander–Reiten quiver
`[T, s]` equipped with a bipartite sign assignment `c : G.Coloring Bool` (`false` = `-`,
`true` = `+`). -/
@[ext] structure ARTwistedVertex {V : Type*} {G : SimpleGraph V} (_c : G.Coloring Bool)
    (s : ℕ) where
  /-- Graph vertex component `v ∈ V`. -/
  node : V
  /-- Layer index component `i ∈ ZMod s`. -/
  idx : ZMod s
  deriving DecidableEq

/-- Directed arrows in `[T, s]`: for every edge `v ~ w` with `c v = false` (`-`) and
`c w = true` (`+`), `(v, i) → (w, i)` and `(w, i + 1) → (v, i)`. -/
instance instQuiverARTwistedVertex {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (s : ℕ) : Quiver.{0} (ARTwistedVertex c s) where
  Hom u v := PLift (G.Adj u.node v.node ∧ u.idx = v.idx + (if c u.node then 1 else 0))

/-- Convert a `Fin 2`-valued bipartite coloring of a simple graph into a `Bool`-valued sign
assignment (`0 ↦ false` (`-`), `1 ↦ true` (`+`)). -/
def coloringBoolOfFinTwo {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    G.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v ↦ c v == 1) fun {u v} huv ↦ by
    have hne := c.valid huv
    have hu : c u = 0 ∨ c u = 1 := by omega
    have hv : c v = 0 ∨ c v = 1 := by omega
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1 <;> simp_all

/-- Opposite sign assignment `!c v` on a `Bool`-colored graph. -/
def coloringBoolNeg {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) : G.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun v ↦ !c v) fun {u v} huv ↦ by
    have hne := c.valid huv
    cases hcu : c u <;> cases hcv : c v <;> simp_all

/-- Flipping all vertex signs induces an isomorphism `[T, s]_c ≃ [T, s]_{!c}` via
`(v, i) ↦ (v, if c v then i else i + 1)`. -/
def arTwistedEquivNeg {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) (s : ℕ) :
    Quiver.Equiv (ARTwistedVertex c s) (ARTwistedVertex (coloringBoolNeg c) s) where
  objEquiv :=
    { toFun := fun u ↦ ⟨u.node, if c u.node then u.idx else u.idx + 1⟩
      invFun := fun u ↦ ⟨u.node, if c u.node then u.idx else u.idx - 1⟩
      left_inv := fun ⟨v, i⟩ ↦ by cases hc : c v <;> simp [hc]
      right_inv := fun ⟨v, i⟩ ↦ by cases hc : c v <;> simp [hc] }
  homEquiv {u v} := pliftEquivOfIff <| and_congr_right fun hadj ↦ by
    have hne := c.valid hadj
    change u.idx = v.idx + (if c u.node then 1 else 0) ↔
      (if c u.node then u.idx else u.idx + 1) =
        (if c v.node then v.idx else v.idx + 1) + (if !c u.node then 1 else 0)
    cases hcu : c u.node <;> cases hcv : c v.node
    · exact absurd (hcu.trans hcv.symm) hne
    · simp
    · simp
    · exact absurd (hcu.trans hcv.symm) hne

/-- On any connected graph `G`, any two `Bool`-colorings agree globally or differ by a global sign
flip. -/
theorem coloringBool_eq_or_neg {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (c₁ c₂ : G.Coloring Bool) :
    (∀ v : V, c₁ v = c₂ v) ∨ (∀ v : V, c₁ v = !c₂ v) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hwalk_same {a b : V} (p : G.Walk a b) (ha : c₁ a = c₂ a) : c₁ b = c₂ b := by
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih =>
      apply ih
      have h1 := c₁.valid hxy
      have h2 := c₂.valid hxy
      cases hx1 : c₁ x <;> cases hy1 : c₁ y <;> cases hx2 : c₂ x <;> cases hy2 : c₂ y <;>
        simp_all
  have hwalk_neg {a b : V} (p : G.Walk a b) (ha : c₁ a = !c₂ a) : c₁ b = !c₂ b := by
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih =>
      apply ih
      have h1 := c₁.valid hxy
      have h2 := c₂.valid hxy
      cases hx1 : c₁ x <;> cases hy1 : c₁ y <;> cases hx2 : c₂ x <;> cases hy2 : c₂ y <;>
        simp_all
  by_cases h0 : c₁ v₀ = c₂ v₀
  · left; intro v; exact hwalk_same (hconn.preconnected v₀ v).some h0
  · right; intro v
    have h0' : c₁ v₀ = !c₂ v₀ := by cases hc1 : c₁ v₀ <;> cases hc2 : c₂ v₀ <;> simp_all
    exact hwalk_neg (hconn.preconnected v₀ v).some h0'

/-- Any two bipartite `Bool`-colorings of a connected graph `G` yield isomorphic `[T, s]` quivers.
-/
noncomputable def arTwistedEquivOfColorings {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (c₁ c₂ : G.Coloring Bool) (s : ℕ) :
    Quiver.Equiv (ARTwistedVertex c₁ s) (ARTwistedVertex c₂ s) := by
  classical
  exact if h : ∀ v : V, c₁ v = c₂ v then
    { objEquiv :=
        { toFun := fun u ↦ ⟨u.node, u.idx⟩
          invFun := fun u ↦ ⟨u.node, u.idx⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      homEquiv := fun {u v} ↦ pliftEquivOfIff <| and_congr_right fun _ ↦ by
        change u.idx = v.idx + (if c₁ u.node then 1 else 0) ↔
          u.idx = v.idx + (if c₂ u.node then 1 else 0)
        rw [h u.node] }
  else
    have hneg : ∀ v : V, c₁ v = !c₂ v := (coloringBool_eq_or_neg hconn c₁ c₂).resolve_left h
    have hneg2 : ∀ v : V, (!(c₁ v)) = c₂ v := fun v ↦ by
      rw [hneg v]; cases c₂ v <;> rfl
    let eNeg := arTwistedEquivNeg c₁ s
    let eCast : Quiver.Equiv (ARTwistedVertex (coloringBoolNeg c₁) s) (ARTwistedVertex c₂ s) :=
      { objEquiv :=
          { toFun := fun u ↦ ⟨u.node, u.idx⟩
            invFun := fun u ↦ ⟨u.node, u.idx⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        homEquiv := fun {u v} ↦ pliftEquivOfIff <| and_congr_right fun _ ↦ by
          have hc : (coloringBoolNeg c₁) u.node = c₂ u.node := hneg2 u.node
          change u.idx = v.idx + (if (coloringBoolNeg c₁) u.node then 1 else 0) ↔
            u.idx = v.idx + (if c₂ u.node then 1 else 0)
          rw [hc] }
    qEquivTrans eNeg eCast

/-- Literal print variant of `[T, s]` (`MQ-QuotSing.tex` line 2309: `(v, 1) → (w, i)` instead of
`(v, i) → (w, i)`) for witnessing the source discrepancy on `A_2`. -/
@[ext] structure ARTwistedLiteralVertex {V : Type*} {G : SimpleGraph V} (_c : G.Coloring Bool)
    (s : ℕ) where
  /-- Graph vertex component `v ∈ V`. -/
  node : V
  /-- Layer index component `i ∈ ZMod s`. -/
  idx : ZMod s
  deriving DecidableEq

/-- Directed arrows under the literal `(v, 1) → (w, i)` rule of `MQ-QuotSing.tex` line 2309. -/
instance instQuiverARTwistedLiteralVertex {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (s : ℕ) : Quiver.{0} (ARTwistedLiteralVertex c s) where
  Hom u v := PLift (G.Adj u.node v.node ∧ if c u.node then u.idx = v.idx + 1 else u.idx = 1)

/-- **§7 Discrepancy (`MQ-QuotSing.tex` line 2309)**: on the connected bipartite tree `A_2 = ⊤` on
`Fin 2`, the literal `(v, 1) → (w, i)` rule gives vertex `(0, 0)` out-degree `0` and vertex `(0, 1)`
out-degree `2` (for `s = 2`) or `3` (for `s = 3`), violating Lemma 7.2(c) (`ARDoubleVertex G 3`
has unique out-arrow from every vertex). -/
theorem arTwistedLiteral_A2_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let c : G.Coloring Bool := SimpleGraph.Coloring.mk (fun v ↦ v == 1) (by decide)
    G.Connected ∧
    (IsEmpty ((⟨0, 0⟩ : ARTwistedLiteralVertex c 2) ⟶ ⟨1, 0⟩) ∧
      Nonempty ((⟨0, 1⟩ : ARTwistedLiteralVertex c 2) ⟶ ⟨1, 0⟩) ∧
      Nonempty ((⟨0, 1⟩ : ARTwistedLiteralVertex c 2) ⟶ ⟨1, 1⟩)) ∧
    ¬ Nonempty (Quiver.Equiv (ARDoubleVertex G 3) (ARTwistedLiteralVertex c 3)) := by
  intro G c
  refine ⟨⟨fun u v ↦ by
      fin_cases u <;> fin_cases v <;>
        first | rfl | exact (by decide : (⊤ : SimpleGraph (Fin 2)).Adj _ _).reachable⟩,
    ⟨⟨fun h ↦ by have h2 := h.down.2; revert h2; decide⟩,
      ⟨⟨⟨by decide, rfl⟩⟩⟩, ⟨⟨⟨by decide, rfl⟩⟩⟩⟩, ?_⟩
  rintro ⟨e⟩
  let u := e.objEquiv.symm ⟨0, 0⟩
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have f : u ⟶ ⟨1 - u.node, u.idx - 1⟩ :=
    ⟨by rcases hfin2 u.node with hu | hu <;> simp [hu, G], by ring⟩
  have g : (⟨0, 0⟩ : ARTwistedLiteralVertex c 3) ⟶ e.objEquiv ⟨1 - u.node, u.idx - 1⟩ :=
    (e.objEquiv.apply_symm_apply ⟨0, 0⟩) ▸ e.homEquiv f
  have h2 := g.down.2
  have hc0 : c 0 = false := rfl
  change (if c 0 = true then _ else (0 : ZMod 3) = 1) at h2
  rw [hc0] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  exact absurd h2 (by decide)

/-- Underlying tree vertex type for the $i$-th basic subquiver `T^i` of Remark 7.1 (`rem:copy.i`),
carrying the orientation `v → w` when `c v = false` (`-`) and `c w = true` (`+`). -/
@[ext] structure BasicTreeQuiver {V : Type*} {G : SimpleGraph V} (_c : G.Coloring Bool) where
  /-- Graph vertex component `v ∈ V`. -/
  node : V
  deriving DecidableEq

/-- Directed tree orientation from `-` vertices to adjacent `+` vertices. -/
instance instQuiverBasicTreeQuiver {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) :
    Quiver.{0} (BasicTreeQuiver c) where
  Hom u v := PLift (G.Adj u.node v.node ∧ c u.node = false ∧ c v.node = true)

/-- The underlying simple graph of `BasicTreeQuiver c` agrees with `G`. -/
theorem basicTree_underlyingGraph_adj {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (u v : BasicTreeQuiver c) :
    (TauCeti.Quiver.underlyingGraph (BasicTreeQuiver c)).Adj u v ↔ G.Adj u.node v.node := by
  rw [TauCeti.Quiver.underlyingGraph_adj]
  constructor
  · rintro ⟨_, ⟨⟨h, _⟩⟩ | ⟨⟨h, _⟩⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨fun heq ↦ G.ne_of_adj h (congrArg BasicTreeQuiver.node heq), ?_⟩
    have hne := c.valid h
    cases hcu : c u.node <;> cases hcv : c v.node
    · exact absurd (hcu.trans hcv.symm) hne
    · exact .inl ⟨⟨h, hcu, hcv⟩⟩
    · exact .inr ⟨⟨h.symm, hcv, hcu⟩⟩
    · exact absurd (hcu.trans hcv.symm) hne

/-- **Remark 7.1 (`rem:copy.i`) embedding**: for each `i : ZMod s`, the $i$-th basic subquiver
`T^i` embeds into `[T, s]` via `v ↦ (v, i)`. -/
def basicSubquiverHom {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) (s : ℕ)
    (i : ZMod s) : BasicTreeQuiver c ⥤q ARTwistedVertex c s where
  obj u := ⟨u.node, i⟩
  map {u v} e := ⟨e.down.1, by simp [e.down.2.1]⟩

/-- For `2 ≤ s`, the arrows between vertices of layer `i` in `[T, s]` are canonically isomorphic
to the arrows of `BasicTreeQuiver c` (while `(w, i + 1) → (v, i)` connects `T^{i+1}` to `T^i`). -/
def basicSubquiverHom_homEquiv {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool) (s : ℕ)
    (hs : 2 ≤ s) (i : ZMod s) (u v : BasicTreeQuiver c) :
    (u ⟶ v) ≃ ((basicSubquiverHom c s i).obj u ⟶ (basicSubquiverHom c s i).obj v) :=
  pliftEquivOfIff <| by
    have : NeZero s := ⟨by omega⟩
    have h10 : (1 : ZMod s) ≠ 0 := fun h ↦ by
      have hv := congrArg ZMod.val h
      have h1 : (1 : ZMod s).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
      rw [ZMod.val_zero, h1] at hv
      omega
    refine ⟨fun ⟨hadj, hcu, _⟩ ↦ ⟨hadj, by
      change i = i + (if c u.node then 1 else 0); simp [hcu]⟩, fun ⟨hadj, hidx⟩ ↦ ?_⟩
    have hne := c.valid hadj
    change i = i + (if c u.node then 1 else 0) at hidx
    revert hidx
    cases hcu : c u.node <;> cases hcv : c v.node <;> intro hidx
    · exact absurd (hcu.trans hcv.symm) hne
    · exact ⟨hadj, rfl, rfl⟩
    · simp only [↓reduceIte, left_eq_add] at hidx
      exact absurd hidx h10
    · exact absurd (hcu.trans hcv.symm) hne

/-- Connecting arrows `(w, i + 1) → (v, i)` join the `(i + 1)`-th basic subquiver `T^{i+1}` to
the `i`-th basic subquiver `T^i` in `[T, s]`. -/
theorem basicSubquiver_connecting_arrow {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (s : ℕ) (i : ZMod s) {v w : V} (hadj : G.Adj v w) (hcv : c v = false) :
    Nonempty ((basicSubquiverHom c s (i + 1) |>.obj ⟨w⟩) ⟶
      (basicSubquiverHom c s i |>.obj ⟨v⟩)) := by
  have hcw : c w = true := by
    have hne := c.valid hadj
    cases hc : c w <;> simp_all
  exact ⟨⟨hadj.symm, by simp [basicSubquiverHom, hcw]⟩⟩

/-- Disjoint union quiver wrapper `A ⊔ B` for Lemma 7.2(a) (avoiding orphan `Quiver (A ⊕ B)`). -/
inductive QuiverDisjointUnion (A B : Type*) where
  /-- Left component injection. -/
  | inl (a : A)
  /-- Right component injection. -/
  | inr (b : B)
  deriving DecidableEq

/-- Directed arrows in the disjoint union quiver `A ⊔ B`: intra-component arrows with empty
cross-component hom types. -/
instance instQuiverQuiverDisjointUnion {A B : Type*} [Quiver.{0} A] [Quiver.{0} B] :
    Quiver.{0} (QuiverDisjointUnion A B) where
  Hom
    | .inl a₁, .inl a₂ => a₁ ⟶ a₂
    | .inr b₁, .inr b₂ => b₁ ⟶ b₂
    | .inl _, .inr _ => Empty
    | .inr _, .inl _ => Empty

private lemma arDouble_twoMul_val_lt {m : ℕ} (hm : 0 < m) (x : ZMod (2 * m)) :
    x.val / 2 < m := by
  have h : x.val < 2 * m := by
    have : NeZero (2 * m) := ⟨by omega⟩
    exact ZMod.val_lt x
  omega

private lemma arDouble_twoMul_val_add_two {m : ℕ} (hm : 0 < m) (x : ZMod (2 * m)) :
    (x + 2).val % 2 = x.val % 2 ∧
    (((x + 2).val / 2 : ℕ) : ZMod m) = ((x.val / 2 : ℕ) : ZMod m) + 1 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hx : x.val < 2 * m := ZMod.val_lt x
  have h2 : (x + 2).val = (x.val + 2) % (2 * m) := by
    have hx_cast : x + 2 = ((x.val + 2 : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_add, Nat.cast_two, ZMod.natCast_zmod_val]
    rw [hx_cast, ZMod.val_natCast]
  rw [h2]
  rcases Nat.lt_or_ge (x.val + 2) (2 * m) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    refine ⟨by omega, ?_⟩
    rw [show (x.val + 2) / 2 = x.val / 2 + 1 by omega]
    push_cast; rfl
  · have hmod : (x.val + 2) % (2 * m) = x.val + 2 - 2 * m := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    refine ⟨by omega, ?_⟩
    have hdiv : (x.val + 2 - 2 * m) / 2 = 0 := by omega
    have hq : x.val / 2 + 1 = m := by omega
    rw [hdiv, Nat.cast_zero, ← Nat.cast_one, ← Nat.cast_add, hq, ZMod.natCast_self]

/-- **Lemma 7.2(a) (`lem:T.s.prop`)**: for every positive `m` and bipartite `Bool`-coloring `c`
of `G`, `(G, 2m)` is isomorphic to the disjoint union of two copies of `[G, m]_c`. -/
def arDouble_twoMul_equiv_sum {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (m : ℕ) (hm : 0 < m) :
    Quiver.Equiv (ARDoubleVertex G (2 * m))
      (QuiverDisjointUnion (ARTwistedVertex c m) (ARTwistedVertex c m)) :=
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero (2 * m) := ⟨by omega⟩
  let shift (u : ARDoubleVertex G (2 * m)) : ZMod (2 * m) :=
    u.idx + (if c u.node then 1 else 0)
  let eVert : ARDoubleVertex G (2 * m) ≃
      QuiverDisjointUnion (ARTwistedVertex c m) (ARTwistedVertex c m) :=
    { toFun := fun u ↦
        if (shift u).val % 2 = 0 then .inl ⟨u.node, (((shift u).val / 2 : ℕ) : ZMod m)⟩
        else .inr ⟨u.node, (((shift u).val / 2 : ℕ) : ZMod m)⟩
      invFun := fun
        | .inl ⟨v, j⟩ => ⟨v, ((2 * j.val : ℕ) : ZMod (2 * m)) - (if c v then 1 else 0)⟩
        | .inr ⟨v, j⟩ => ⟨v, ((2 * j.val + 1 : ℕ) : ZMod (2 * m)) - (if c v then 1 else 0)⟩
      left_inv := fun ⟨v, i⟩ ↦ by
        set t : ZMod (2 * m) := shift ⟨v, i⟩
        have htv : ((2 * (t.val / 2) + t.val % 2 : ℕ) : ZMod (2 * m)) = t := by
          rw [show 2 * (t.val / 2) + t.val % 2 = t.val by omega, ZMod.natCast_zmod_val]
        have hdiv : (((t.val / 2 : ℕ) : ZMod m).val) = t.val / 2 :=
          ZMod.val_natCast_of_lt (arDouble_twoMul_val_lt hm t)
        by_cases hp : t.val % 2 = 0
        · have hmatch : (if (shift ⟨v, i⟩).val % 2 = 0 then
              QuiverDisjointUnion.inl
                (⟨v, (((shift ⟨v, i⟩).val / 2 : ℕ) : ZMod m)⟩ : ARTwistedVertex c m)
            else QuiverDisjointUnion.inr
                (⟨v, (((shift ⟨v, i⟩).val / 2 : ℕ) : ZMod m)⟩ : ARTwistedVertex c m)) =
              QuiverDisjointUnion.inl
                (⟨v, ((t.val / 2 : ℕ) : ZMod m)⟩ : ARTwistedVertex c m) := by
            change (if t.val % 2 = 0 then _ else _) = _; simp only [hp, ↓reduceIte]; rfl
          dsimp only; rw [hmatch]; dsimp only
          simp only [hp, add_zero] at htv
          ext
          · rfl
          · dsimp; rw [hdiv, htv]; dsimp [t, shift]; ring
        · have hp1 : t.val % 2 = 1 := by omega
          have hmatch : (if (shift ⟨v, i⟩).val % 2 = 0 then
              QuiverDisjointUnion.inl
                (⟨v, (((shift ⟨v, i⟩).val / 2 : ℕ) : ZMod m)⟩ : ARTwistedVertex c m)
            else QuiverDisjointUnion.inr
                (⟨v, (((shift ⟨v, i⟩).val / 2 : ℕ) : ZMod m)⟩ : ARTwistedVertex c m)) =
              QuiverDisjointUnion.inr
                (⟨v, ((t.val / 2 : ℕ) : ZMod m)⟩ : ARTwistedVertex c m) := by
            change (if t.val % 2 = 0 then _ else _) = _; simp only [hp, ↓reduceIte]; rfl
          dsimp only; rw [hmatch]; dsimp only
          simp only [hp1] at htv
          ext
          · rfl
          · dsimp; rw [hdiv, htv]; dsimp [t, shift]; ring
      right_inv := fun w ↦ by
        rcases w with ⟨v, j⟩ | ⟨v, j⟩
        · dsimp only [shift]
          have hj : 2 * j.val < 2 * m := by have := ZMod.val_lt j; omega
          have hv : ((2 * j.val : ℕ) : ZMod (2 * m)).val = 2 * j.val :=
            ZMod.val_natCast_of_lt hj
          simp only [sub_add_cancel, hv, Nat.mul_mod_right, ↓reduceIte,
            Nat.mul_div_right _ (by decide : 0 < 2), ZMod.natCast_zmod_val]
        · dsimp only [shift]
          have hj : 2 * j.val + 1 < 2 * m := by have := ZMod.val_lt j; omega
          have hv : ((2 * j.val + 1 : ℕ) : ZMod (2 * m)).val = 2 * j.val + 1 :=
            ZMod.val_natCast_of_lt hj
          have hp : (2 * j.val + 1) % 2 = 1 := by omega
          have hd : (2 * j.val + 1) / 2 = j.val := by omega
          simp only [sub_add_cancel, hv, hp, one_ne_zero, ↓reduceIte, hd, ZMod.natCast_zmod_val] }
  { objEquiv := eVert
    homEquiv := fun {u v} ↦ by
      have hsub (w₁ w₂ : ARDoubleVertex G (2 * m)) (hadj : G.Adj w₁.node w₂.node) :
          (w₁.idx = w₂.idx + 1) ↔
            ((shift w₁).val % 2 = (shift w₂).val % 2 ∧
              (((shift w₁).val / 2 : ℕ) : ZMod m) =
                (((shift w₂).val / 2 : ℕ) : ZMod m) + (if c w₁.node then 1 else 0)) := by
        have hne := c.valid hadj
        constructor
        · intro hi
          cases hcu : c w₁.node <;> cases hcv : c w₂.node
          · exact absurd (hcu.trans hcv.symm) hne
          · have hsh : shift w₁ = shift w₂ := by simp [shift, hcu, hcv, hi]
            rw [hsh]
            simp
          · have hsh : shift w₁ = shift w₂ + 2 := by
              simp only [shift, hcu, hcv, ↓reduceIte, Bool.false_eq_true, add_zero]
              rw [hi]; ring
            rw [hsh]
            simpa using arDouble_twoMul_val_add_two hm (shift w₂)
          · exact absurd (hcu.trans hcv.symm) hne
        · rintro ⟨hp, hq⟩
          have hdecomp (x : ZMod (2 * m)) :
              x = ((2 * (((x.val / 2 : ℕ) : ZMod m).val) + x.val % 2 : ℕ) : ZMod (2 * m)) := by
            rw [ZMod.val_natCast_of_lt (arDouble_twoMul_val_lt hm x),
              show 2 * (x.val / 2) + x.val % 2 = x.val by omega, ZMod.natCast_zmod_val]
          have hsh : shift w₁ = shift w₂ + (if c w₁.node then 2 else 0) := by
            cases hcu : c w₁.node
            · simp only [hcu, Bool.false_eq_true, ↓reduceIte, add_zero] at hq
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              rw [hdecomp (shift w₁), hdecomp (shift w₂), hq, hp]
            · simp only [hcu, ↓reduceIte] at hq
              simp only [↓reduceIte]
              obtain ⟨hp2, hq2⟩ := arDouble_twoMul_val_add_two hm (shift w₂)
              have hq' : (((shift w₁).val / 2 : ℕ) : ZMod m) =
                  ((((shift w₂ + 2).val) / 2 : ℕ) : ZMod m) := hq.trans hq2.symm
              have hp' : (shift w₁).val % 2 = (shift w₂ + 2).val % 2 := hp.trans hp2.symm
              rw [hdecomp (shift w₁), hdecomp (shift w₂ + 2), hq', hp']
          cases hcu : c w₁.node <;> cases hcv : c w₂.node <;>
            simp only [shift, hcu, hcv, Bool.false_eq_true, ↓reduceIte, add_zero] at hsh
          · exact absurd (hcu.trans hcv.symm) hne
          · exact hsh
          · linear_combination hsh
          · exact absurd (hcu.trans hcv.symm) hne
      dsimp only [eVert]
      by_cases hpu : (shift u).val % 2 = 0 <;> by_cases hpv : (shift v).val % 2 = 0
      · simp only [Equiv.coe_fn_mk, hpu, hpv, ↓reduceIte]
        exact pliftEquivOfIff <| ⟨fun ⟨hadj, hi⟩ ↦ ⟨hadj, ((hsub u v hadj).mp hi).2⟩,
          fun ⟨hadj, hj⟩ ↦ ⟨hadj, (hsub u v hadj).mpr ⟨hpu.trans hpv.symm, hj⟩⟩⟩
      · simp only [Equiv.coe_fn_mk, hpu, hpv, ↓reduceIte]
        have : IsEmpty (u ⟶ v) := ⟨fun ⟨hadj, hi⟩ ↦ by
          have hp := ((hsub u v hadj).mp hi).1; omega⟩
        change (u ⟶ v) ≃ Empty
        exact Equiv.equivOfIsEmpty (u ⟶ v) Empty
      · simp only [Equiv.coe_fn_mk, hpu, hpv, ↓reduceIte]
        have : IsEmpty (u ⟶ v) := ⟨fun ⟨hadj, hi⟩ ↦ by
          have hp := ((hsub u v hadj).mp hi).1; omega⟩
        change (u ⟶ v) ≃ Empty
        exact Equiv.equivOfIsEmpty (u ⟶ v) Empty
      · have hpu1 : (shift u).val % 2 = 1 := by omega
        have hpv1 : (shift v).val % 2 = 1 := by omega
        simp only [Equiv.coe_fn_mk, hpu, hpv, ↓reduceIte]
        exact pliftEquivOfIff <| ⟨fun ⟨hadj, hi⟩ ↦ ⟨hadj, ((hsub u v hadj).mp hi).2⟩,
          fun ⟨hadj, hj⟩ ↦ ⟨hadj, (hsub u v hadj).mpr ⟨hpu1.trans hpv1.symm, hj⟩⟩⟩ }

/-- **Lemma 7.2(b) (`lem:T.s.prop`)**: if `G` is connected and either `m = 1` or `V` is nontrivial
(every tree on `≥ 2` vertices), then the underlying graph of `[G, m]_c` is connected. -/
theorem arTwisted_weaklyConnected {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (m : ℕ) [NeZero m] (hconn : G.Connected) (hnt : m = 1 ∨ Nontrivial V) :
    (TauCeti.Quiver.underlyingGraph (ARTwistedVertex c m)).Connected := by
  let H := TauCeti.Quiver.underlyingGraph (ARTwistedVertex c m)
  have : Nonempty V := hconn.nonempty
  have : Nonempty (ARTwistedVertex c m) := ⟨⟨Classical.arbitrary V, 0⟩⟩
  have hadj_layer (j : ZMod m) {a b : V} (hab : G.Adj a b) :
      H.Reachable ⟨a, j⟩ ⟨b, j⟩ := by
    have hne := c.valid hab
    cases hca : c a <;> cases hcb : c b
    · exact absurd (hca.trans hcb.symm) hne
    · exact (TauCeti.Quiver.underlyingGraph_adj_of_hom
        (⟨⟨hab, by simp [hca]⟩⟩ : (⟨a, j⟩ : ARTwistedVertex c m) ⟶ ⟨b, j⟩)
        fun heq ↦ G.ne_of_adj hab (congrArg ARTwistedVertex.node heq)).reachable
    · exact (TauCeti.Quiver.underlyingGraph_adj_of_hom
        (⟨⟨hab.symm, by simp [hcb]⟩⟩ : (⟨b, j⟩ : ARTwistedVertex c m) ⟶ ⟨a, j⟩)
        fun heq ↦ G.ne_of_adj hab.symm (congrArg ARTwistedVertex.node heq)).symm.reachable
    · exact absurd (hca.trans hcb.symm) hne
  have hsame_layer (j : ZMod m) (a b : V) : H.Reachable ⟨a, j⟩ ⟨b, j⟩ := by
    obtain ⟨p⟩ := hconn.preconnected a b
    induction p with
    | nil => rfl
    | @cons x y z hxy _ ih => exact (hadj_layer j hxy).trans ih
  refine ⟨fun u v ↦ ?_⟩
  rcases hnt with rfl | hntV
  · have hij : u.idx = v.idx := Subsingleton.elim _ _
    cases u; cases v; dsimp at hij; subst hij; exact hsame_layer _ _ _
  · obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨w₀, hw₀⟩ := hconn.preconnected.exists_adj_of_nontrivial v₀
    have hne0 := c.valid hw₀
    obtain ⟨p, q, hpq, hcp, hcq⟩ : ∃ p q : V, G.Adj p q ∧ c p = false ∧ c q = true := by
      cases hcv0 : c v₀ <;> cases hcw0 : c w₀
      · exact absurd (hcv0.trans hcw0.symm) hne0
      · exact ⟨v₀, w₀, hw₀, hcv0, hcw0⟩
      · exact ⟨w₀, v₀, hw₀.symm, hcw0, hcv0⟩
      · exact absurd (hcv0.trans hcw0.symm) hne0
    have hstep (j : ZMod m) : H.Reachable ⟨q, j⟩ ⟨q, j + 1⟩ := by
      have h1 : H.Reachable ⟨q, j⟩ ⟨p, j⟩ := hadj_layer j hpq.symm
      have h2 : H.Adj ⟨q, j + 1⟩ ⟨p, j⟩ :=
        TauCeti.Quiver.underlyingGraph_adj_of_hom
          (⟨⟨hpq.symm, by simp [hcq]⟩⟩ : (⟨q, j + 1⟩ : ARTwistedVertex c m) ⟶ ⟨p, j⟩)
          fun heq ↦ G.ne_of_adj hpq.symm (congrArg ARTwistedVertex.node heq)
      exact h1.trans h2.symm.reachable
    have hreach_nat (n : ℕ) : H.Reachable ⟨q, 0⟩ ⟨q, (n : ZMod m)⟩ := by
      induction n with
      | zero => simp
      | succ n ih => simpa [Nat.cast_succ] using ih.trans (hstep (n : ZMod m))
    have hreach_all (j : ZMod m) : H.Reachable ⟨q, 0⟩ ⟨q, j⟩ := by
      simpa [ZMod.natCast_zmod_val] using hreach_nat j.val
    exact ((hsame_layer u.idx u.node q).trans (hreach_all u.idx).symm).trans
      ((hreach_all v.idx).trans (hsame_layer v.idx q v.node))

/-- Sharpness check for Lemma 7.2(b): the connected 1-vertex graph `⊥ : SimpleGraph (Fin 1)` has
disconnected `[T, 2]` when `m = 2`. -/
theorem arTwisted_singleton_disconnected :
    let G : SimpleGraph (Fin 1) := ⊥
    let c : G.Coloring Bool := SimpleGraph.Coloring.mk (fun _ ↦ false) (fun h ↦ False.elim h)
    G.Connected ∧ ¬ (TauCeti.Quiver.underlyingGraph (ARTwistedVertex c 2)).Connected := by
  intro G c
  refine ⟨⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩, fun hc ↦ ?_⟩
  obtain ⟨w⟩ := hc.preconnected ⟨0, 0⟩ ⟨0, 1⟩
  cases w with
  | cons h _ =>
    exact (TauCeti.Quiver.underlyingGraph_adj.mp h).2.elim (fun ⟨e, _⟩ ↦ e) (fun ⟨e, _⟩ ↦ e)

/-- **Lemma 7.2(c) (`lem:T.s.prop`)**: if `m` is odd and `c` is a bipartite `Bool`-coloring of
`G`, then `(G, m)` and `[G, m]_c` are isomorphic quivers. -/
def arDouble_equiv_arTwisted_of_odd {V : Type*} {G : SimpleGraph V} (c : G.Coloring Bool)
    (m : ℕ) [NeZero m] (hodd : Odd m) :
    Quiver.Equiv (ARDoubleVertex G m) (ARTwistedVertex c m) :=
  let k : ZMod m := (((m + 1) / 2 : ℕ) : ZMod m)
  have hk2 : 2 * k = 1 := by
    have hm1 : 2 * ((m + 1) / 2) = m + 1 := by
      obtain ⟨r, rfl⟩ := hodd; omega
    calc (2 : ZMod m) * k = ((2 * ((m + 1) / 2) : ℕ) : ZMod m) := by push_cast; rfl
      _ = ((m + 1 : ℕ) : ZMod m) := by rw [hm1]
      _ = 1 := by push_cast; simp
  { objEquiv :=
      { toFun := fun u ↦ ⟨u.node, k * (u.idx + if c u.node then 1 else 0)⟩
        invFun := fun u ↦ ⟨u.node, 2 * u.idx - if c u.node then 1 else 0⟩
        left_inv := fun ⟨v, i⟩ ↦ by
          ext <;> dsimp
          rw [← mul_assoc, hk2, one_mul, add_sub_cancel_right]
        right_inv := fun ⟨v, j⟩ ↦ by
          ext <;> dsimp
          rw [sub_add_cancel, ← mul_assoc, mul_comm k 2, hk2, one_mul] }
    homEquiv := fun {u v} ↦ pliftEquivOfIff <| and_congr_right fun hadj ↦ by
      have hne := c.valid hadj
      change u.idx = v.idx + 1 ↔
        k * (u.idx + if c u.node then 1 else 0) =
          k * (v.idx + if c v.node then 1 else 0) + (if c u.node then 1 else 0)
      cases hcu : c u.node <;> cases hcv : c v.node
      · exact absurd (hcu.trans hcv.symm) hne
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        constructor
        · intro h; rw [h]
        · intro h
          have h' := congrArg (2 * ·) h
          rw [← mul_assoc, ← mul_assoc, hk2, one_mul, one_mul] at h'
          exact h'
      · simp only [↓reduceIte, Bool.false_eq_true, add_zero]
        constructor
        · intro h
          calc k * (u.idx + 1) = k * (v.idx + 2) := by rw [h]; ring
            _ = k * v.idx + 2 * k := by ring
            _ = k * v.idx + 1 := by rw [hk2]
        · intro h
          have h' := congrArg (2 * ·) h
          linear_combination h' - (u.idx + 1 - v.idx) * hk2
      · exact absurd (hcu.trans hcv.symm) hne }

end ARQuivers

/-! ### Section 7.2: Remarks 7.3–7.5 (`\eqref{eq:rename}`, `rem:T.m`, Direct-Product Subgroups) -/

section Remarks73To75

/-- Auslander–Reiten cyclic quiver vertex $v_l$ (`\eqref{eq:rename}`: $v_l = \beta_{n-l}$) for
$\mathbb{C}_{n,q}$, reusing `TauCeti.CyclicMcKayQuiver`. -/
abbrev CyclicARVertex (n q : ℕ) [NeZero n] : Type :=
  TauCeti.CyclicMcKayQuiver n (fun b : Bool ↦ if b then (-1 : ZMod n) else -(q : ZMod n))

/-- **Remark 7.3 (`\eqref{eq:rename}`)**: renaming $\beta_i \mapsto v_{-i}$ gives an isomorphism
`CyclicSmallVertex n q ≃q CyclicARVertex n q`. -/
def cyclicSmall_equiv_cyclicAR (n q : ℕ) [NeZero n] :
    Quiver.Equiv (CyclicSmallVertex n q) (CyclicARVertex n q) where
  objEquiv :=
    { toFun := fun u ↦ ⟨-u.val⟩
      invFun := fun v ↦ ⟨-v.val⟩
      left_inv := fun ⟨i⟩ ↦ by ext; simp
      right_inv := fun ⟨l⟩ ↦ by ext; simp }
  homEquiv {u v} :=
    { toFun := fun ⟨b, hb⟩ ↦ ⟨b, by
        cases b <;> dsimp at hb ⊢ <;> linear_combination -hb⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨b, by
        cases b <;> dsimp at hb ⊢ <;> linear_combination -hb⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- **Remark 7.3 (`\eqref{eq:rename}`)**: `McKayQuiver (cyclicNatRep n q)` is isomorphic to
`CyclicARVertex n q`. -/
noncomputable def cyclicNatRep_equiv_cyclicAR (n q : ℕ) [NeZero n] :
    Quiver.Equiv (Representation.McKayQuiver (cyclicNatRep n q)) (CyclicARVertex n q) :=
  qEquivTrans (cyclicNatRepMcKayQuiverEquiv n q) (cyclicSmall_equiv_cyclicAR n q)

private lemma coe_cyclicGenU2_pow (n q a : ℕ) :
    ((cyclicGenU2 n q ^ a : U2) : Mat2) = Matrix.diagonal ![zeta n ^ a, zeta n ^ (a * q)] := by
  induction a with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ a ih =>
    rw [pow_succ, Submonoid.coe_mul, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coe_cyclicGenU2, cyclicGenMatrix_def, pow_succ, add_mul, pow_add]

/-- **Remark 7.3 (`\eqref{eq:rename}`) on the genuine `U(2)` subgroup**: `McKayQuiver (u2NatRep
(cyclicSubgroupU2 n q))` is isomorphic to `CyclicARVertex n q`. -/
noncomputable def cyclicSubgroupU2_equiv_cyclicAR (n q : ℕ) [NeZero n] :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (cyclicSubgroupU2 n q)))
      (CyclicARVertex n q) := by
  have hn := NeZero.pos n
  have hpow : cyclicGenU2 n q ^ n = 1 := by
    have hzq : (zeta n ^ q) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow_self, one_pow]
    apply Subtype.ext; rw [coe_cyclicGenU2_pow, Submonoid.coe_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hzq, mul_comm n q, pow_mul]
  let φ0 : Multiplicative (ZMod n) →* cyclicSubgroupU2 n q :=
    AddMonoidHom.toMultiplicative (ZMod.lift n
      ⟨zmultiplesHom (Additive (cyclicSubgroupU2 n q))
        (Additive.ofMul ⟨cyclicGenU2 n q, by
          rw [cyclicSubgroupU2_def]; exact Subgroup.mem_zpowers _⟩),
        by
          change Additive.ofMul ((⟨cyclicGenU2 n q, _⟩ : cyclicSubgroupU2 n q) ^ (n : ℤ)) = 0
          rw [zpow_natCast, show (⟨cyclicGenU2 n q, _⟩ : cyclicSubgroupU2 n q) ^ n = 1 from
            Subtype.ext hpow]; rfl⟩)
  have hφ_nat (a : ℕ) : (φ0 (ofAdd (a : ZMod n)) : U2) = cyclicGenU2 n q ^ a := by
    have hz : φ0 (ofAdd ((a : ℤ) : ZMod n)) =
        ⟨cyclicGenU2 n q, by rw [cyclicSubgroupU2_def]; exact Subgroup.mem_zpowers _⟩ ^ (a : ℤ) :=
      by change Additive.toMul (ZMod.lift n _ ((a : ℤ) : ZMod n)) = _; rw [ZMod.lift_coe]; rfl
    simpa [zpow_natCast] using congrArg Subtype.val hz
  have hinj : Function.Injective φ0 := (injective_iff_map_eq_one φ0).mpr fun x hx ↦ by
    have hx' := congrArg (fun u : cyclicSubgroupU2 n q ↦ ((u : U2) : Mat2) 0 0) hx
    have hx_eq : x = ofAdd (x.toAdd.val : ZMod n) :=
      (congrArg ofAdd (ZMod.natCast_zmod_val x.toAdd)).symm
    rw [hx_eq] at hx' ⊢
    rw [hφ_nat, coe_cyclicGenU2_pow, Matrix.diagonal_apply_eq] at hx'
    simp only [Matrix.cons_val_zero, OneMemClass.coe_one, Matrix.one_apply_eq] at hx'
    have hdvd : n ∣ x.toAdd.val := (isPrimitiveRoot_zeta hn).dvd_of_pow_eq_one _ hx'
    have h0 : x.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd x.toAdd.val_lt
    rw [h0, Nat.cast_zero]; rfl
  let _ := Fintype.ofFinite (Multiplicative (ZMod n))
  have _ : Finite (cyclicSubgroupU2 n q) :=
    Finite.of_equiv _ (cyclicSubgroupU2Equiv n q hn).symm.toEquiv
  let _ := Fintype.ofFinite (cyclicSubgroupU2 n q)
  have hcard : Fintype.card (Multiplicative (ZMod n)) = Fintype.card (cyclicSubgroupU2 n q) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_congr (cyclicSubgroupU2Equiv n q hn).toEquiv]
  let φ : Multiplicative (ZMod n) ≃* cyclicSubgroupU2 n q :=
    MulEquiv.ofBijective φ0 ((Fintype.bijective_iff_injective_and_card φ0).mpr ⟨hinj, hcard⟩)
  have heq : Nonempty (Representation.Equiv
      ((u2NatRep (cyclicSubgroupU2 n q)).comp φ.toMonoidHom) (cyclicNatRep n q)) := by
    refine (character_eq_character_iff_equiv _ _).mpr ?_
    ext x
    have hx_eq : x = ofAdd (x.toAdd.val : ZMod n) :=
      (congrArg ofAdd (ZMod.natCast_zmod_val x.toAdd)).symm
    have hlin : (u2NatRep (cyclicSubgroupU2 n q)) (φ x) =
        Matrix.toLin' (((φ x : cyclicSubgroupU2 n q) : U2) : Mat2) :=
      LinearMap.ext (u2NatRep_apply (cyclicSubgroupU2 n q) (φ x))
    have hmat : (((φ x : cyclicSubgroupU2 n q) : U2) : Mat2) =
        Matrix.diagonal ![zeta n ^ x.toAdd.val, zeta n ^ (x.toAdd.val * q)] := by
      conv_lhs => rw [hx_eq]
      exact (congrArg (fun u : U2 ↦ (u : Mat2)) (hφ_nat x.toAdd.val)).trans
        (coe_cyclicGenU2_pow n q x.toAdd.val)
    have htr : Matrix.trace
        (Matrix.diagonal ![zeta n ^ x.toAdd.val, zeta n ^ (x.toAdd.val * q)]) =
        zeta n ^ x.toAdd.val + zeta n ^ (x.toAdd.val * q) := by
      simp [Fin.sum_univ_two]
    change LinearMap.trace ℂ (Fin 2 → ℂ) (u2NatRep (cyclicSubgroupU2 n q) (φ x)) =
      (cyclicNatRep n q).character x
    rw [hlin, hmat, Matrix.trace_toLin'_eq, htr]
    have hchar_c := cyclicNatRep_character_mul_cyclicIrrep n q 0 x
    have hx_eq' : x = ofAdd x.toAdd := rfl
    have h0 : (cyclicIrrep n 0).character x = 1 := by
      rw [hx_eq', character_cyclicIrrep]; simp
    rw [h0, mul_one, zero_add, zero_add] at hchar_c
    rw [hchar_c, hx_eq', character_cyclicIrrep, character_cyclicIrrep, toAdd_ofAdd]
    have h1 : zeta n ^ (x.toAdd.val * (1 : ZMod n).val) = zeta n ^ x.toAdd.val := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
      · have hx0 : x.toAdd.val = 0 := by have := x.toAdd.val_lt; omega
        rw [hx0, zero_mul]
      · have hv : (1 : ZMod n).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast_of_lt hn2]
        rw [hv, mul_one]
    have hq : zeta n ^ (x.toAdd.val * (q : ZMod n).val) = zeta n ^ (x.toAdd.val * q) := by
      rw [ZMod.val_natCast, mul_comm x.toAdd.val (q % n), mul_comm x.toAdd.val q]
      have hpow1 : zeta n ^ (n * (q / n * x.toAdd.val)) = 1 := by
        rw [pow_mul, zeta_pow_self, one_pow]
      conv_rhs =>
        rw [← Nat.mod_add_div q n, add_mul, pow_add, mul_assoc n (q / n) x.toAdd.val, hpow1,
          mul_one]
    rw [h1, hq]
  exact qEquivTrans
    (Representation.McKayQuiver.quiverEquivCompMulEquiv (u2NatRep (cyclicSubgroupU2 n q)) φ).symm
    (qEquivTrans (Representation.McKayQuiver.quiverEquivOfRepEquiv heq.some)
      (cyclicNatRep_equiv_cyclicAR n q))

/-- **Remark 7.4 (`rem:T.m`)**: `ShiftVertex (DoubledQuiver G) m` is canonically isomorphic to
`ARDoubleVertex G m` via `(v, j) ↦ (v, -j)`. -/
def shiftDoubledQuiver_equiv_arDouble {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    Quiver.Equiv (ShiftVertex (DoubledQuiver G) m) (ARDoubleVertex G m) :=
  let eVert : ShiftVertex (DoubledQuiver G) m ≃ ARDoubleVertex G m :=
    { toFun := fun u ↦ ⟨(DoubledQuiver.vertexEquiv G).symm u.fst, -u.snd⟩
      invFun := fun v ↦ ⟨DoubledQuiver.vertex G v.node, -v.idx⟩
      left_inv := fun ⟨u, j⟩ ↦ by ext <;> simp
      right_inv := fun ⟨v, i⟩ ↦ by ext <;> simp }
  { objEquiv := eVert
    homEquiv := fun {u v} ↦ prodPLiftEquivPLift <| and_congr_right fun _ ↦ by
      change v.snd = u.snd + 1 ↔ -u.snd = -v.snd + 1
      exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩ }

private noncomputable def u2EqProdSubgroup_arDouble {G : Subgroup U2} [Finite G]
    (m : ℕ) (hm : 0 < m) (hodd : Odd m) (R : Subgroup TauCeti.SU2) [Finite R]
    (hneg : Matrix.su2NegOne ∈ R) (hG : G = u2ProdSubgroup m R)
    {V : Type*} {T : SimpleGraph V}
    (eQ : Quiver.Equiv (Representation.McKayQuiver (su2NatRep R)) (DoubledQuiver T)) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep G)) (ARDoubleVertex T m) :=
  have : NeZero m := ⟨hm.ne'⟩
  let φ : R × Multiplicative (ZMod m) ≃* G :=
    (u2ProdSubgroup_mulEquiv m hm hodd R hneg).trans (MulEquiv.subgroupCongr hG.symm)
  have hchar : Representation.character ((u2NatRep G).comp φ.toMonoidHom) =
      ((su2NatRep R).externalTensor (cyclicIrrep m 1)).character := by
    ext ⟨r, k⟩
    have hmat : ((φ (r, k) : U2) : Mat2) = (circleGen m ^ k.toAdd.val : ℂ) • (r.1 : Mat2) := by
      change ((u2ProdSubgroup_mulEquiv m hm hodd R hneg (r, k) : U2) : Mat2) = _
      rw [coe_u2ProdSubgroup_mulEquiv_apply, coe_u2CoverHom, Circle.coe_pow]
    have hlin : u2NatRep G (φ (r, k)) = Matrix.toLin' ((φ (r, k) : U2) : Mat2) :=
      LinearMap.ext (u2NatRep_apply G (φ (r, k)))
    have hce : (circleGen m ^ k.toAdd.val : ℂ) = (cyclicIrrep m 1).character k := by
      have hk : k = ofAdd k.toAdd := rfl
      rw [hk, character_cyclicIrrep, coe_circleGen_eq_zeta]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
      · simp [Subsingleton.elim k.toAdd 0]
      · have hv1 : (1 : ZMod m).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast_of_lt hm2]
        rw [hv1, mul_one, toAdd_ofAdd]
    change LinearMap.trace ℂ (Fin 2 → ℂ) (((u2NatRep G).comp φ.toMonoidHom) (r, k)) = _
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hlin, hmat, Matrix.trace_toLin'_eq,
      Matrix.trace_smul, smul_eq_mul, externalTensor_character_apply, character_su2NatRep, hce,
      mul_comm]
  qEquivTrans
    (mcKayQuiver_u2NatRep_externalTensor_equiv (su2NatRep R) m eQ φ hchar)
    (shiftDoubledQuiver_equiv_arDouble T m)

/-- **Remarks 7.4–7.5 (`rem:T.m`, Dihedral)**: `McKayQuiver (u2NatRep (smallDihedralProdU2 q m))`
for `2 ≤ q`, `0 < m`, `Coprime m (2 * q)` is isomorphic to `(D̃_{q+2}, m)`. -/
noncomputable def smallDihedralProdU2_equiv_arDouble (q m : ℕ) [NeZero q] (hq2 : 2 ≤ q)
    (hcop : Nat.Coprime m (2 * q)) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallDihedralProdU2 q m)))
      (ARDoubleVertex (AffineDynkinType.D (q + 2)).graph m) :=
  have hodd : Odd m := odd_of_coprime_even hcop ⟨q, rfl⟩
  have : Finite (smallDihedralProdU2 q m) := Nat.finite_of_card_ne_zero (by
    rw [(smallDihedralProdU2_card_and_equiv q m hcop).1]
    have := NeZero.pos q; have := hodd.pos; positivity)
  u2EqProdSubgroup_arDouble m hodd.pos hodd (TauCeti.SU2.binaryDihedralSubgroup q)
    (su2NegOne_mem_binaryDihedral q) (smallDihedralProdU2_def q m)
    (binaryDihedralMcKayQuiverEquiv q hq2)

/-- **Remark 7.5 (Dihedral)**: `McKayQuiver (u2NatRep (smallDihedralProdU2 q m))` is isomorphic to
`[D̃_{q+2}, m]_c` for every bipartite `Bool`-coloring `c` of `D̃_{q+2}`. -/
noncomputable def smallDihedralProdU2_equiv_arTwisted (q m : ℕ) [NeZero q] (hq2 : 2 ≤ q)
    (hcop : Nat.Coprime m (2 * q))
    (c : (AffineDynkinType.D (q + 2)).graph.Coloring Bool) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallDihedralProdU2 q m)))
      (ARTwistedVertex c m) :=
  have hodd : Odd m := odd_of_coprime_even hcop ⟨q, rfl⟩
  have : NeZero m := ⟨hodd.pos.ne'⟩
  qEquivTrans (smallDihedralProdU2_equiv_arDouble q m hq2 hcop)
    (arDouble_equiv_arTwisted_of_odd c m hodd)

/-- **Remarks 7.4–7.5 (Tetrahedral)**: `McKayQuiver (u2NatRep (smallTetrahedralProdU2 m))` for
`Coprime m 6` is isomorphic to `(Ẽ_6, m)`. -/
noncomputable def smallTetrahedralProdU2_equiv_arDouble (m : ℕ) (hcop : Nat.Coprime m 6) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallTetrahedralProdU2 m)))
      (ARDoubleVertex AffineDynkinType.E6.graph m) :=
  have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
  have : Finite (smallTetrahedralProdU2 m) := Nat.finite_of_card_ne_zero (by
    rw [(smallTetrahedralProdU2_card_and_equiv m hcop).1]; have := hodd.pos; positivity)
  u2EqProdSubgroup_arDouble m hodd.pos hodd binaryTetrahedralSU2
    (binaryTetrahedralSU2_def ▸
      su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryTetrahedralSubgroup)
    ((smallTetrahedralProdU2_def m).trans (by rw [binaryTetrahedralSU2_def]))
    binaryTetrahedralMcKayQuiverEquiv

/-- **Remark 7.5 (Tetrahedral)**: `McKayQuiver (u2NatRep (smallTetrahedralProdU2 m))` is
isomorphic to `[Ẽ_6, m]_c` for every bipartite coloring `c` of `Ẽ_6`. -/
noncomputable def smallTetrahedralProdU2_equiv_arTwisted (m : ℕ) (hcop : Nat.Coprime m 6)
    (c : AffineDynkinType.E6.graph.Coloring Bool) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallTetrahedralProdU2 m)))
      (ARTwistedVertex c m) :=
  have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
  have : NeZero m := ⟨hodd.pos.ne'⟩
  qEquivTrans (smallTetrahedralProdU2_equiv_arDouble m hcop)
    (arDouble_equiv_arTwisted_of_odd c m hodd)

/-- **Remarks 7.4–7.5 (Octahedral)**: `McKayQuiver (u2NatRep (smallOctahedralU2 m))` for
`Coprime m 6` is isomorphic to `(Ẽ_7, m)`. -/
noncomputable def smallOctahedralU2_equiv_arDouble (m : ℕ) (hcop : Nat.Coprime m 6) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallOctahedralU2 m)))
      (ARDoubleVertex AffineDynkinType.E7.graph m) :=
  have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
  have : Finite (smallOctahedralU2 m) := Nat.finite_of_card_ne_zero (by
    rw [(smallOctahedralU2_card_and_equiv m hcop).1]; have := hodd.pos; positivity)
  u2EqProdSubgroup_arDouble m hodd.pos hodd binaryOctahedralSU2
    (binaryOctahedralSU2_def ▸
      su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryOctahedralSubgroup)
    ((smallOctahedralU2_def m).trans (by rw [binaryOctahedralSU2_def]))
    binaryOctahedralMcKayQuiverEquiv

/-- **Remark 7.5 (Octahedral)**: `McKayQuiver (u2NatRep (smallOctahedralU2 m))` is isomorphic to
`[Ẽ_7, m]_c` for every bipartite coloring `c` of `Ẽ_7`. -/
noncomputable def smallOctahedralU2_equiv_arTwisted (m : ℕ) (hcop : Nat.Coprime m 6)
    (c : AffineDynkinType.E7.graph.Coloring Bool) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallOctahedralU2 m)))
      (ARTwistedVertex c m) :=
  have hodd : Odd m := odd_of_coprime_even hcop ⟨3, rfl⟩
  have : NeZero m := ⟨hodd.pos.ne'⟩
  qEquivTrans (smallOctahedralU2_equiv_arDouble m hcop)
    (arDouble_equiv_arTwisted_of_odd c m hodd)

/-- **Remarks 7.4–7.5 (Icosahedral)**: `McKayQuiver (u2NatRep (smallIcosahedralU2 m))` for
`Coprime m 30` is isomorphic to `(Ẽ_8, m)`. -/
noncomputable def smallIcosahedralU2_equiv_arDouble (m : ℕ) (hcop : Nat.Coprime m 30) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallIcosahedralU2 m)))
      (ARDoubleVertex AffineDynkinType.E8.graph m) :=
  have hodd : Odd m := odd_of_coprime_even hcop ⟨15, rfl⟩
  have : Finite (smallIcosahedralU2 m) := Nat.finite_of_card_ne_zero (by
    rw [(smallIcosahedralU2_card_and_equiv m hcop).1]; have := hodd.pos; positivity)
  u2EqProdSubgroup_arDouble m hodd.pos hodd binaryIcosahedralSU2
    (binaryIcosahedralSU2_def ▸
      su2NegOne_mem_quat_map Quaternion.neg_one_mem_binaryIcosahedralSubgroup)
    ((smallIcosahedralU2_def m).trans (by rw [binaryIcosahedralSU2_def]))
    binaryIcosahedralMcKayQuiverEquiv

/-- **Remark 7.5 (Icosahedral)**: `McKayQuiver (u2NatRep (smallIcosahedralU2 m))` is isomorphic to
`[Ẽ_8, m]_c` for every bipartite coloring `c` of `Ẽ_8`. -/
noncomputable def smallIcosahedralU2_equiv_arTwisted (m : ℕ) (hcop : Nat.Coprime m 30)
    (c : AffineDynkinType.E8.graph.Coloring Bool) :
    Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallIcosahedralU2 m)))
      (ARTwistedVertex c m) :=
  have hodd : Odd m := odd_of_coprime_even hcop ⟨15, rfl⟩
  have : NeZero m := ⟨hodd.pos.ne'⟩
  qEquivTrans (smallIcosahedralU2_equiv_arDouble m hcop)
    (arDouble_equiv_arTwisted_of_odd c m hodd)

/-- Existence of bipartite colorings for Remark 7.5 across all direct-product small `U(2)`
subgroups (`D_{n,q}` with `m` odd, `T_m`, `O_m`, `I_m`). -/
theorem remark75_directProd_exists_arTwisted (q m : ℕ) [NeZero q] (hq2 : 2 ≤ q) :
    (Nat.Coprime m (2 * q) → ∃ c : (AffineDynkinType.D (q + 2)).graph.Coloring Bool,
      Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallDihedralProdU2 q m)))
        (ARTwistedVertex c m))) ∧
    (Nat.Coprime m 6 → ∃ c : AffineDynkinType.E6.graph.Coloring Bool,
      Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallTetrahedralProdU2 m)))
        (ARTwistedVertex c m))) ∧
    (Nat.Coprime m 6 → ∃ c : AffineDynkinType.E7.graph.Coloring Bool,
      Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallOctahedralU2 m)))
        (ARTwistedVertex c m))) ∧
    (Nat.Coprime m 30 → ∃ c : AffineDynkinType.E8.graph.Coloring Bool,
      Nonempty (Quiver.Equiv (Representation.McKayQuiver (u2NatRep (smallIcosahedralU2 m)))
        (ARTwistedVertex c m))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c⟩ := AffineDynkinType.isBipartite_graph_D (n := q + 2) (by omega)
    exact ⟨coloringBoolOfFinTwo c,
      ⟨smallDihedralProdU2_equiv_arTwisted q m hq2 h (coloringBoolOfFinTwo c)⟩⟩
  · obtain ⟨c⟩ := AffineDynkinType.isBipartite_graph_E6
    exact ⟨coloringBoolOfFinTwo c,
      ⟨smallTetrahedralProdU2_equiv_arTwisted m h (coloringBoolOfFinTwo c)⟩⟩
  · obtain ⟨c⟩ := AffineDynkinType.isBipartite_graph_E7
    exact ⟨coloringBoolOfFinTwo c,
      ⟨smallOctahedralU2_equiv_arTwisted m h (coloringBoolOfFinTwo c)⟩⟩
  · obtain ⟨c⟩ := AffineDynkinType.isBipartite_graph_E8
    exact ⟨coloringBoolOfFinTwo c,
      ⟨smallIcosahedralU2_equiv_arTwisted m h (coloringBoolOfFinTwo c)⟩⟩

end Remarks73To75

end Papers.arxiv_2507_23171
