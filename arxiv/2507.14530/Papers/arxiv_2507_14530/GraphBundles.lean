module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanga Bavuma, Francesco G. Russo, Stefano
   Spessato, "On the subdirect product of graph bundles", arXiv:2507.14530,
   https://arxiv.org/abs/2507.14530, DOI: https://doi.org/10.1007/s10986-026-09716-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14530.Coverings

/-!
# Graph Bundles, Equivalences, and Trivial Bundles

Formalization of the core definitions and structural properties of $F$-graph bundles from Section
2.3 (*Graph bundles*, lines 401–452) of Yanga Bavuma, Francesco G. Russo, and Stefano Spessato,
*On the subdirect product of graph bundles* (`arXiv:2507.14530`), inside
`namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Horizontal lift**: `baseLiftGraph`, `baseLiftGraph_def`, `baseLiftGraph_adj`,
  `WeakHom.toBaseLift`, `WeakHom.preservesEdges_toBaseLift`.
- **$F$-graph bundles**: `IsGraphBundle`, `isGraphBundle_def`, `isGraphBundle_iff`,
  `IsGraphBundle.surjective`, `IsGraphBundle.nonempty_fiberIso`, `IsGraphBundle.isCovering`,
  `IsGraphBundle.isKFoldCovering_of_finite`, `IsGraphBundle.fiberAdjIso`,
  `IsGraphBundle.congr_fiber`.
- **Bundled bundles, equivalences, and trivial bundles**: `GraphBundle`, `BundleIso`,
  `BundleEquiv`, `IsBundleIsomorphic`, `isGraphBundle_of_isBundleIsomorphic`,
  `IsGraphBundle.of_bundleEquiv`, `trivProj`, `isGraphBundle_trivProj`, `trivProjSnd`,
  `isGraphBundle_trivProjSnd`, `GraphBundle.triv`, `IsTrivialBundle`, `isTrivialBundle_iff`,
  `IsTrivialBundle.triv`, `IsTrivialBundle.of_bundleEquiv`, `isGraphBundle_bot_of_isKFoldCovering`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section 2.3:
- Lines 405–410: `baseLiftGraph`, `WeakHom.toBaseLift`.
-  (413–421): `IsGraphBundle`, `IsGraphBundle.isKFoldCovering_of_finite`,
  `IsGraphBundle.fiberAdjIso`.
-  (425–429): `isGraphBundle_trivProj` (requiring `[Nonempty V_F]`),
  `isGraphBundle_trivProjSnd` (requiring `[Nonempty V_Γ]`),
  `isGraphBundle_bot_of_isKFoldCovering`.
-  (439–452): `GraphBundle`, `BundleIso`, `BundleEquiv`, `IsTrivialBundle`,
  `IsBundleIsomorphic`.

## Formalization notes

None in this core module; see `BundleTriviality.lean` for Remark 2.15.
-/

@[expose] public section

namespace Papers.arxiv_2507_14530

open SimpleGraph

universe u v w

/-! ### 1. Horizontal Lift Graph and Base-Lift Projection -/

section BaseLift

variable {V_X V_Γ : Type*} {Γ : SimpleGraph V_Γ}

/-- The **horizontal subgraph** `baseLiftGraph X p` of `X` with respect to `p : WeakHom X Γ`,
retaining precisely those edges of `X` whose endpoints have distinct projections in `Γ`. -/
def baseLiftGraph (X : SimpleGraph V_X) (p : WeakHom X Γ) : SimpleGraph V_X where
  Adj x y := X.Adj x y ∧ p x ≠ p y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := X.loopless.irrefl _ h.1

/-- Definitional expansion of `baseLiftGraph`. -/
theorem baseLiftGraph_def (X : SimpleGraph V_X) (p : WeakHom X Γ) :
    (baseLiftGraph X p).Adj = fun x y ↦ X.Adj x y ∧ p x ≠ p y :=
  rfl

@[simp, grind =]
theorem baseLiftGraph_adj (X : SimpleGraph V_X) (p : WeakHom X Γ) (x y : V_X) :
    (baseLiftGraph X p).Adj x y ↔ X.Adj x y ∧ p x ≠ p y :=
  Iff.rfl

instance instDecidableRelBaseLiftGraphAdj [DecidableEq V_Γ] (X : SimpleGraph V_X)
    [DecidableRel X.Adj] (p : WeakHom X Γ) : DecidableRel (baseLiftGraph X p).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (X.Adj x y ∧ p x ≠ p y))

namespace WeakHom

/-- The induced horizontal weak morphism `p.toBaseLift : WeakHom (baseLiftGraph X p) Γ`. -/
def toBaseLift {X : SimpleGraph V_X} (p : WeakHom X Γ) : WeakHom (baseLiftGraph X p) Γ where
  toFun := p
  map_adj_or_eq' huv := Or.inr ((p.map_adj_or_eq huv.1).resolve_left huv.2)

/-- Definitional expansion of `WeakHom.toBaseLift`. -/
theorem toBaseLift_def {X : SimpleGraph V_X} (p : WeakHom X Γ) (x : V_X) :
    p.toBaseLift x = p x :=
  rfl

@[simp, grind =]
theorem toBaseLift_apply {X : SimpleGraph V_X} (p : WeakHom X Γ) (x : V_X) :
    p.toBaseLift x = p x :=
  rfl

/-- The horizontal weak morphism `p.toBaseLift` preserves edges. -/
theorem preservesEdges_toBaseLift {X : SimpleGraph V_X} (p : WeakHom X Γ) :
    p.toBaseLift.PreservesEdges :=
  fun _ _ huv ↦ (p.map_adj_or_eq huv.1).resolve_left huv.2

end WeakHom

end BaseLift

/-! ### 2. $F$-Graph Bundles -/

section GraphBundleDef

variable {V_F V_X V_Γ : Type*} {F : SimpleGraph V_F} {X : SimpleGraph V_X} {Γ : SimpleGraph V_Γ}

/-- An **$F$-graph bundle** `(X, p, Γ)` is a surjective weak morphism `p : WeakHom X Γ` whose
fibers are isomorphic to `F`, whose horizontal projection `p.toBaseLift` is a covering projection,
and whose induced fiber bijections along edges of `Γ` are graph isomorphisms. -/
def IsGraphBundle (F : SimpleGraph V_F) (X : SimpleGraph V_X) (Γ : SimpleGraph V_Γ)
    (p : WeakHom X Γ) : Prop :=
  Function.Surjective p ∧ (∀ v : V_Γ, Nonempty (p.fiberGraph v ≃g F)) ∧
    ∃ hcov : IsCovering (baseLiftGraph X p) Γ p.toBaseLift,
      ∀ {v w : V_Γ} (hvw : Γ.Adj v w) (x y : p.toBaseLift ⁻¹' {v}),
        X.Adj x.1 y.1 ↔
          X.Adj (hcov.fiberEquivOfAdj hvw x).1 (hcov.fiberEquivOfAdj hvw y).1

/-- Definitional expansion of `IsGraphBundle`. -/
theorem isGraphBundle_def (F : SimpleGraph V_F) (X : SimpleGraph V_X) (Γ : SimpleGraph V_Γ)
    (p : WeakHom X Γ) : IsGraphBundle F X Γ p =
      (Function.Surjective p ∧ (∀ v : V_Γ, Nonempty (p.fiberGraph v ≃g F)) ∧
        ∃ hcov : IsCovering (baseLiftGraph X p) Γ p.toBaseLift,
          ∀ {v w : V_Γ} (hvw : Γ.Adj v w) (x y : p.toBaseLift ⁻¹' {v}),
            X.Adj x.1 y.1 ↔
              X.Adj (hcov.fiberEquivOfAdj hvw x).1 (hcov.fiberEquivOfAdj hvw y).1) :=
  rfl

@[simp, grind =]
theorem isGraphBundle_iff (F : SimpleGraph V_F) (X : SimpleGraph V_X)
    (Γ : SimpleGraph V_Γ) (p : WeakHom X Γ) : IsGraphBundle F X Γ p ↔
      Function.Surjective p ∧ (∀ v : V_Γ, Nonempty (p.fiberGraph v ≃g F)) ∧
        ∃ hcov : IsCovering (baseLiftGraph X p) Γ p.toBaseLift,
          ∀ {v w : V_Γ} (hvw : Γ.Adj v w) (x y : p.toBaseLift ⁻¹' {v}),
            X.Adj x.1 y.1 ↔
              X.Adj (hcov.fiberEquivOfAdj hvw x).1 (hcov.fiberEquivOfAdj hvw y).1 :=
  Iff.rfl

namespace IsGraphBundle

theorem surjective {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p) : Function.Surjective p :=
  hB.1

theorem nonempty_fiberIso {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p) (v : V_Γ) :
    Nonempty (p.fiberGraph v ≃g F) :=
  hB.2.1 v

theorem isCovering {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p) :
    IsCovering (baseLiftGraph X p) Γ p.toBaseLift :=
  hB.2.2.1

/-- When `V_F` is finite, `p.toBaseLift` is a `(Nat.card V_F)`-fold covering projection. -/
theorem isKFoldCovering_of_finite [Finite V_F] {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p) :
    IsKFoldCovering (baseLiftGraph X p) Γ p.toBaseLift (Nat.card V_F) :=
  ⟨hB.isCovering,
    fun v ↦ let ⟨e⟩ := hB.nonempty_fiberIso v; ⟨e.toEquiv.trans (Finite.equivFin V_F)⟩⟩

/-- Canonical graph isomorphism `p.fiberGraph v ≃g p.fiberGraph w` along `hvw : Γ.Adj v w`. -/
noncomputable def fiberAdjIso {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p)
    {v w : V_Γ} (hvw : Γ.Adj v w) : p.fiberGraph v ≃g p.fiberGraph w where
  toEquiv := hB.isCovering.fiberEquivOfAdj hvw
  map_rel_iff' {x y} := (hB.2.2.2 hvw x y).symm

theorem fiberAdjIso_apply {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p)
    {v w : V_Γ} (hvw : Γ.Adj v w) (x : p ⁻¹' {v}) :
    hB.fiberAdjIso hvw x = hB.isCovering.fiberEquivOfAdj hvw x :=
  rfl

@[simp]
theorem fiberAdjIso_symm {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p)
    {v w : V_Γ} (hvw : Γ.Adj v w) : (hB.fiberAdjIso hvw).symm = hB.fiberAdjIso hvw.symm :=
  rfl

theorem adj_fiberAdjIso {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p)
    {v w : V_Γ} (hvw : Γ.Adj v w) (x : p ⁻¹' {v}) : X.Adj x.1 (hB.fiberAdjIso hvw x).1 :=
  (hB.isCovering.adj_fiberEquivOfAdj hvw x).1

theorem fiberAdjIso_eq_iff {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p)
    {v w : V_Γ} (hvw : Γ.Adj v w) {x : p ⁻¹' {v}} {y : p ⁻¹' {w}} :
    hB.fiberAdjIso hvw x = y ↔ X.Adj x.1 y.1 := by
  let x' : p.toBaseLift ⁻¹' {v} := ⟨x.1, x.2⟩
  let y' : p.toBaseLift ⁻¹' {w} := ⟨y.1, y.2⟩
  change hB.isCovering.fiberEquivOfAdj hvw x' = y' ↔ X.Adj x'.1 y'.1
  rw [hB.isCovering.fiberEquivOfAdj_eq_iff hvw, baseLiftGraph_adj]
  have hx : p x'.1 = v := x'.2
  have hy : p y'.1 = w := y'.2
  exact ⟨And.left, fun h ↦ ⟨h, by rw [hx, hy]; exact Γ.ne_of_adj hvw⟩⟩

/-- Transfer `IsGraphBundle` across a graph isomorphism of fibers `e : F ≃g F'`. -/
theorem congr_fiber {V_F' : Type*} {F' : SimpleGraph V_F'} {p : WeakHom X Γ}
    (hB : IsGraphBundle F X Γ p) (e : F ≃g F') : IsGraphBundle F' X Γ p :=
  ⟨hB.surjective, fun v ↦ let ⟨fv⟩ := hB.nonempty_fiberIso v; ⟨fv.trans e⟩, hB.2.2⟩

end IsGraphBundle

end GraphBundleDef

/-! ### 3. Bundled Graph Bundles, Equivalences, and Trivial Bundles -/

section BundledAndEquiv

/-- A bundled **$F$-graph bundle** over a base graph `Γ`. -/
structure GraphBundle {V_Γ : Type u} (Γ : SimpleGraph V_Γ)
    {V_F : Type v} (F : SimpleGraph V_F) where
  /-- Vertex type of the total space. -/
  {Vertex : Type w}
  /-- Total space graph of the bundle. -/
  total : SimpleGraph Vertex
  /-- Bundle projection onto `Γ`. -/
  proj : WeakHom total Γ
  /-- Proof that `(total, proj, Γ)` is an `F`-graph bundle. -/
  isGraphBundle : IsGraphBundle F total Γ proj

section BundleIsoAndEquiv

variable {V_X V_Y V_Z V_Γ : Type*} {Γ : SimpleGraph V_Γ}

/-- An explicit **equivalence of graph bundles** over `Γ`, consisting of `toIso : X ≃g Y`
satisfying `q (toIso x) = p x`. -/
@[ext]
structure BundleIso (X : SimpleGraph V_X) (p : WeakHom X Γ)
    (Y : SimpleGraph V_Y) (q : WeakHom Y Γ) where
  /-- Underlying graph isomorphism between total spaces. -/
  toIso : X ≃g Y
  /-- Commutativity of `toIso` with the bundle projections `p` and `q`. -/
  proj_comp : ∀ x : V_X, q (toIso x) = p x

namespace BundleIso

instance {X : SimpleGraph V_X} {p : WeakHom X Γ} {Y : SimpleGraph V_Y} {q : WeakHom Y Γ} :
    EquivLike (BundleIso X p Y q) V_X V_Y where
  coe f := f.toIso
  inv f := f.toIso.symm
  left_inv f := f.toIso.left_inv
  right_inv f := f.toIso.right_inv
  coe_injective' f g h _ := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Identity bundle isomorphism on `(X, p)`. -/
def refl (X : SimpleGraph V_X) (p : WeakHom X Γ) : BundleIso X p X p :=
  ⟨SimpleGraph.Iso.refl, fun _ ↦ rfl⟩

/-- Inverse of a bundle isomorphism `BundleIso X p Y q`. -/
def symm {X : SimpleGraph V_X} {p : WeakHom X Γ} {Y : SimpleGraph V_Y} {q : WeakHom Y Γ}
    (f : BundleIso X p Y q) : BundleIso Y q X p :=
  ⟨f.toIso.symm, fun y ↦ by simpa using (f.proj_comp (f.toIso.symm y)).symm⟩

/-- Composition of two bundle isomorphisms over `Γ`. -/
def trans {X : SimpleGraph V_X} {p : WeakHom X Γ} {Y : SimpleGraph V_Y} {q : WeakHom Y Γ}
    {Z : SimpleGraph V_Z} {r : WeakHom Z Γ}
    (f : BundleIso X p Y q) (g : BundleIso Y q Z r) : BundleIso X p Z r :=
  ⟨f.toIso.trans g.toIso, fun x ↦ (g.proj_comp (f.toIso x)).trans (f.proj_comp x)⟩

@[simp]
theorem refl_apply (X : SimpleGraph V_X) (p : WeakHom X Γ) (x : V_X) :
    BundleIso.refl X p x = x :=
  rfl

@[simp]
theorem trans_apply {X : SimpleGraph V_X} {p : WeakHom X Γ} {Y : SimpleGraph V_Y}
    {q : WeakHom Y Γ} {Z : SimpleGraph V_Z} {r : WeakHom Z Γ}
    (f : BundleIso X p Y q) (g : BundleIso Y q Z r) (x : V_X) : f.trans g x = g (f x) :=
  rfl

theorem toIso_apply {X : SimpleGraph V_X} {p : WeakHom X Γ} {Y : SimpleGraph V_Y}
    {q : WeakHom Y Γ} (f : BundleIso X p Y q) (x : V_X) : f.toIso x = f x :=
  rfl

theorem map_proj {X : SimpleGraph V_X} {p : WeakHom X Γ} {Y : SimpleGraph V_Y}
    {q : WeakHom Y Γ} (f : BundleIso X p Y q) (x : V_X) : q (f x) = p x :=
  f.proj_comp x

theorem map_adj_iff {X : SimpleGraph V_X} {p : WeakHom X Γ} {Y : SimpleGraph V_Y}
    {q : WeakHom Y Γ} (f : BundleIso X p Y q) {u v : V_X} : Y.Adj (f u) (f v) ↔ X.Adj u v :=
  f.toIso.map_adj_iff

end BundleIso

/-- Two bundles `(X, p, Γ)` and `(Y, q, Γ)` are **equivalent** if
`∃ Φ : X ≃g Y, ∀ x, q (Φ x) = p x`. -/
def BundleEquiv (X : SimpleGraph V_X) (p : WeakHom X Γ)
    (Y : SimpleGraph V_Y) (q : WeakHom Y Γ) : Prop :=
  ∃ Φ : X ≃g Y, ∀ x : V_X, q (Φ x) = p x

/-- Definitional expansion of `BundleEquiv`. -/
theorem bundleEquiv_def (X : SimpleGraph V_X) (p : WeakHom X Γ)
    (Y : SimpleGraph V_Y) (q : WeakHom Y Γ) :
    BundleEquiv X p Y q = ∃ Φ : X ≃g Y, ∀ x : V_X, q (Φ x) = p x :=
  rfl

@[simp, grind =]
theorem bundleEquiv_iff (X : SimpleGraph V_X) (p : WeakHom X Γ)
    (Y : SimpleGraph V_Y) (q : WeakHom Y Γ) :
    BundleEquiv X p Y q ↔ ∃ Φ : X ≃g Y, ∀ x : V_X, q (Φ x) = p x :=
  Iff.rfl

theorem bundleEquiv_iff_nonempty_bundleIso {X : SimpleGraph V_X} {p : WeakHom X Γ}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ} :
    BundleEquiv X p Y q ↔ Nonempty (BundleIso X p Y q) :=
  ⟨fun ⟨Φ, h⟩ ↦ ⟨⟨Φ, h⟩⟩, fun ⟨f⟩ ↦ ⟨f.toIso, f.proj_comp⟩⟩

theorem BundleIso.toBundleEquiv {X : SimpleGraph V_X} {p : WeakHom X Γ}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ} (f : BundleIso X p Y q) : BundleEquiv X p Y q :=
  ⟨f.toIso, f.proj_comp⟩

theorem BundleEquiv.refl (X : SimpleGraph V_X) (p : WeakHom X Γ) : BundleEquiv X p X p :=
  (BundleIso.refl X p).toBundleEquiv

theorem BundleEquiv.symm {X : SimpleGraph V_X} {p : WeakHom X Γ}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ} (h : BundleEquiv X p Y q) : BundleEquiv Y q X p :=
  let ⟨Φ, hΦ⟩ := h; (BundleIso.symm ⟨Φ, hΦ⟩).toBundleEquiv

theorem BundleEquiv.trans {X : SimpleGraph V_X} {p : WeakHom X Γ}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ} {Z : SimpleGraph V_Z} {r : WeakHom Z Γ}
    (h₁ : BundleEquiv X p Y q) (h₂ : BundleEquiv Y q Z r) : BundleEquiv X p Z r :=
  let ⟨Φ₁, h₁'⟩ := h₁; let ⟨Φ₂, h₂'⟩ := h₂; (BundleIso.trans ⟨Φ₁, h₁'⟩ ⟨Φ₂, h₂'⟩).toBundleEquiv

/-- Two bundles `(X, p, Γ)` and `(Y, q, Γ)` are **isomorphic** modulo a base automorphism
`ψ : Γ ≃g Γ` when `∃ Φ : X ≃g Y, ∃ ψ : Γ ≃g Γ, ∀ x, q (Φ x) = ψ (p x)`. -/
def IsBundleIsomorphic (X : SimpleGraph V_X) (p : WeakHom X Γ)
    (Y : SimpleGraph V_Y) (q : WeakHom Y Γ) : Prop :=
  ∃ (Φ : X ≃g Y) (ψ : Γ ≃g Γ), ∀ x : V_X, q (Φ x) = ψ (p x)

theorem BundleEquiv.isBundleIsomorphic {X : SimpleGraph V_X} {p : WeakHom X Γ}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ} (h : BundleEquiv X p Y q) :
    IsBundleIsomorphic X p Y q :=
  let ⟨Φ, hΦ⟩ := h; ⟨Φ, SimpleGraph.Iso.refl, hΦ⟩

end BundleIsoAndEquiv

section TransferAndTrivial

variable {V_F V_X V_Y V_Γ : Type*} {F : SimpleGraph V_F} {Γ : SimpleGraph V_Γ}

/-- Bundle isomorphism modulo a base isomorphism `ψ : Γ ≃g Γ'` preserves `IsGraphBundle`. -/
theorem isGraphBundle_of_isBundleIsomorphic {V_Γ' : Type*} {Γ' : SimpleGraph V_Γ'}
    {X : SimpleGraph V_X} {p : WeakHom X Γ} {Y : SimpleGraph V_Y} {q : WeakHom Y Γ'}
    (Φ : X ≃g Y) (ψ : Γ ≃g Γ') (hcomm : ∀ x : V_X, q (Φ x) = ψ (p x))
    (hY : IsGraphBundle F Y Γ' q) : IsGraphBundle F X Γ p := by
  have hbase : ∀ a b : V_X, (baseLiftGraph Y q).Adj (Φ a) (Φ b) ↔ (baseLiftGraph X p).Adj a b :=
    fun a b ↦ by simp only [baseLiftGraph_adj, Φ.map_adj_iff, hcomm, ψ.injective.ne_iff]
  have hsurj : Function.Surjective p := fun v ↦
    let ⟨y, hy⟩ := hY.surjective (ψ v)
    ⟨Φ.symm y, ψ.injective (by rw [← hcomm, Φ.apply_symm_apply, hy])⟩
  have hfib : ∀ v : V_Γ, Nonempty (p.fiberGraph v ≃g F) := fun v ↦
    let ⟨e⟩ := hY.nonempty_fiberIso (ψ v)
    ⟨RelIso.trans {
      toFun := fun x ↦ ⟨Φ x.1, by rw [Set.mem_preimage, Set.mem_singleton_iff, hcomm, x.2]⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, ψ.injective (by rw [← hcomm, Φ.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (Φ.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (Φ.right_inv y.1)
      map_rel_iff' := fun {_ _} ↦ Φ.map_adj_iff } e⟩
  have hcovX : IsCovering (baseLiftGraph X p) Γ p.toBaseLift := by
    rw [isCovering_iff]; refine ⟨hsurj, p.preservesEdges_toBaseLift, fun x u hxu ↦ ?_⟩
    obtain ⟨y, ⟨hfy, hqy⟩, hyuniq⟩ := hY.isCovering.existsUnique_adj_lift (Φ x) (ψ u)
      (by rw [WeakHom.toBaseLift_apply, hcomm, ψ.map_adj_iff]; exact hxu)
    refine ⟨Φ.symm y, ⟨(hbase _ _).mp (by simpa [Φ.apply_symm_apply] using hfy),
      ψ.injective (by rw [WeakHom.toBaseLift_apply, ← hcomm, Φ.apply_symm_apply]; exact hqy)⟩,
      fun z ⟨hxz, hpz⟩ ↦ Φ.injective (by
        rw [Φ.apply_symm_apply]; exact hyuniq (Φ z) ⟨(hbase _ _).mpr hxz,
          by rw [WeakHom.toBaseLift_apply, hcomm, show p z = u from hpz]⟩)⟩
  refine ⟨hsurj, hfib, hcovX, fun {v w} hvw x y ↦ ?_⟩
  let mkQ : ∀ {z : V_X} {u : V_Γ}, p z = u → q.toBaseLift ⁻¹' {ψ u} := fun {z u} hz ↦
    ⟨Φ z, by rw [Set.mem_preimage, Set.mem_singleton_iff, WeakHom.toBaseLift_apply, hcomm, hz]⟩
  have hψvw : Γ'.Adj (ψ v) (ψ w) := ψ.map_adj_iff.mpr hvw
  have hmap : ∀ z : p.toBaseLift ⁻¹' {v},
      Φ (hcovX.fiberEquivOfAdj hvw z).1 = (hY.isCovering.fiberEquivOfAdj hψvw (mkQ z.2)).1 :=
    fun z ↦ congrArg Subtype.val ((hY.isCovering.fiberEquivOfAdj_eq_iff hψvw
      (x := mkQ z.2) (y := mkQ (hcovX.fiberEquivOfAdj hvw z).2)).mpr
      ((hbase _ _).mpr (hcovX.adj_fiberEquivOfAdj hvw z))).symm
  rw [← Φ.map_adj_iff (v := x.1) (w := y.1), ← Φ.map_adj_iff, hmap x, hmap y]
  exact hY.2.2.2 hψvw (mkQ x.2) (mkQ y.2)

/-- Bundle equivalence preserves `IsGraphBundle`. -/
theorem IsGraphBundle.of_bundleEquiv {X : SimpleGraph V_X} {p : WeakHom X Γ}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ}
    (hXY : BundleEquiv X p Y q) (hY : IsGraphBundle F Y Γ q) : IsGraphBundle F X Γ p :=
  let ⟨Φ, hΦ⟩ := hXY; isGraphBundle_of_isBundleIsomorphic Φ SimpleGraph.Iso.refl hΦ hY

/-- Canonical projection `trivProj Γ F : WeakHom (Γ □ F) Γ` onto the first factor. -/
def trivProj (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) : WeakHom (Γ □ F) Γ where
  toFun := Prod.fst
  map_adj_or_eq' h := h.elim (fun h1 ↦ Or.inr h1.1) (fun h2 ↦ Or.inl h2.2)

/-- Definitional expansion of `trivProj`. -/
theorem trivProj_def (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (x : V_Γ × V_F) :
    trivProj Γ F x = x.1 :=
  rfl

@[simp, grind =]
theorem trivProj_apply (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (x : V_Γ × V_F) :
    trivProj Γ F x = x.1 :=
  rfl

/-- Canonical projection `trivProjSnd Γ F : WeakHom (Γ □ F) F` onto the second factor. -/
def trivProjSnd (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) : WeakHom (Γ □ F) F where
  toFun := Prod.snd
  map_adj_or_eq' h := h.elim (fun h1 ↦ Or.inl h1.2) (fun h2 ↦ Or.inr h2.1)

/-- Definitional expansion of `trivProjSnd`. -/
theorem trivProjSnd_def (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (x : V_Γ × V_F) :
    trivProjSnd Γ F x = x.2 :=
  rfl

@[simp, grind =]
theorem trivProjSnd_apply (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (x : V_Γ × V_F) :
    trivProjSnd Γ F x = x.2 :=
  rfl

/-- When `V_F` is nonempty, `(Γ □ F, trivProj Γ F, Γ)` is an $F$-graph bundle. -/
theorem isGraphBundle_trivProj [Nonempty V_F] (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    IsGraphBundle F (Γ □ F) Γ (trivProj Γ F) := by
  obtain ⟨f₀⟩ := ‹Nonempty V_F›
  have hsurj : Function.Surjective (trivProj Γ F) := fun v ↦ ⟨(v, f₀), rfl⟩
  have hfib : ∀ v : V_Γ, Nonempty ((trivProj Γ F).fiberGraph v ≃g F) := fun v ↦
    ⟨{ toFun := fun x ↦ x.1.2, invFun := fun f ↦ ⟨(v, f), rfl⟩
       left_inv := fun x ↦ Subtype.ext (Prod.ext x.2.symm rfl), right_inv := fun _ ↦ rfl
       map_rel_iff' := fun {x y} ↦ by
         have hx : x.1.1 = v := x.2; have hy : y.1.1 = v := y.2
         simp [WeakHom.fiberGraph_adj, boxProd_adj, hx, hy] }⟩
  have hcov : IsCovering (baseLiftGraph (Γ □ F) (trivProj Γ F)) Γ (trivProj Γ F).toBaseLift := by
    rw [isCovering_iff]; refine ⟨hsurj, (trivProj Γ F).preservesEdges_toBaseLift, fun x u hxu ↦ ?_⟩
    refine ⟨(u, x.2), ⟨⟨Or.inl ⟨hxu, rfl⟩, Γ.ne_of_adj hxu⟩, rfl⟩, fun y ⟨hy, hyu⟩ ↦ ?_⟩
    rw [baseLiftGraph_adj, boxProd_adj, trivProj_apply, trivProj_apply] at hy
    exact hy.1.elim (fun h ↦ Prod.ext hyu h.2.symm) (fun h ↦ absurd h.2 hy.2)
  refine ⟨hsurj, hfib, hcov, fun {v w} hvw x y ↦ ?_⟩
  have hsnd : ∀ z : (trivProj Γ F).toBaseLift ⁻¹' {v},
      (hcov.fiberEquivOfAdj hvw z).1.2 = z.1.2 := fun z ↦ by
    have hadj := hcov.adj_fiberEquivOfAdj hvw z
    rw [baseLiftGraph_adj, boxProd_adj, trivProj_apply, trivProj_apply] at hadj
    exact hadj.1.elim (fun h ↦ h.2.symm) (fun h ↦ absurd h.2 hadj.2)
  have hx : x.1.1 = v := x.2; have hy : y.1.1 = v := y.2
  have hxw : (hcov.fiberEquivOfAdj hvw x).1.1 = w := (hcov.fiberEquivOfAdj hvw x).2
  have hyw : (hcov.fiberEquivOfAdj hvw y).1.1 = w := (hcov.fiberEquivOfAdj hvw y).2
  simp [boxProd_adj, hx, hy, hxw, hyw, hsnd x, hsnd y]

/-- When `V_Γ` is nonempty, `(Γ □ F, trivProjSnd Γ F, F)` is a `Γ`-graph bundle. -/
theorem isGraphBundle_trivProjSnd [Nonempty V_Γ] (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    IsGraphBundle Γ (Γ □ F) F (trivProjSnd Γ F) :=
  (isGraphBundle_trivProj F Γ).of_bundleEquiv ⟨boxProdComm Γ F, fun _ ↦ rfl⟩

/-- Trivial $F$-graph bundle `(Γ □ F, trivProj Γ F)` over `Γ`. -/
def GraphBundle.triv [Nonempty V_F] (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    GraphBundle Γ F :=
  ⟨Γ □ F, trivProj Γ F, isGraphBundle_trivProj Γ F⟩

/-- An $F$-graph bundle `(X, p, Γ)` is **trivial** if it is equivalent to `(Γ □ F, trivProj)`. -/
def IsTrivialBundle (F : SimpleGraph V_F) (X : SimpleGraph V_X) (Γ : SimpleGraph V_Γ)
    (p : WeakHom X Γ) : Prop :=
  BundleEquiv X p (Γ □ F) (trivProj Γ F)

/-- Definitional expansion of `IsTrivialBundle`. -/
theorem isTrivialBundle_def (F : SimpleGraph V_F) (X : SimpleGraph V_X) (Γ : SimpleGraph V_Γ)
    (p : WeakHom X Γ) : IsTrivialBundle F X Γ p = BundleEquiv X p (Γ □ F) (trivProj Γ F) :=
  rfl

@[simp, grind =]
theorem isTrivialBundle_iff (F : SimpleGraph V_F) (X : SimpleGraph V_X)
    (Γ : SimpleGraph V_Γ) (p : WeakHom X Γ) :
    IsTrivialBundle F X Γ p ↔ ∃ Φ : X ≃g (Γ □ F), ∀ x : V_X, (Φ x).1 = p x :=
  Iff.rfl

theorem IsTrivialBundle.triv (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    IsTrivialBundle F (Γ □ F) Γ (trivProj Γ F) :=
  BundleEquiv.refl (Γ □ F) (trivProj Γ F)

theorem IsTrivialBundle.of_bundleEquiv {X : SimpleGraph V_X} {p : WeakHom X Γ}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ}
    (hY : IsTrivialBundle F Y Γ q) (hXY : BundleEquiv X p Y q) : IsTrivialBundle F X Γ p :=
  hXY.trans hY

/-- Every $k$-fold covering `(X, p, Γ)` is an `(⊥ : SimpleGraph (Fin k))`-graph bundle. -/
theorem isGraphBundle_bot_of_isKFoldCovering {X : SimpleGraph V_X} {Γ : SimpleGraph V_Γ}
    {p : WeakHom X Γ} {k : ℕ} (hk : IsKFoldCovering X Γ p k) :
    IsGraphBundle (⊥ : SimpleGraph (Fin k)) X Γ p := by
  have hcov := hk.isCovering
  have hnot : ∀ {u : V_Γ} (a b : p ⁻¹' {u}), ¬ X.Adj a.1 b.1 := fun {u} a b hab ↦
    Γ.loopless.irrefl u (by
      simpa only [show p a.1 = u from a.2, show p b.1 = u from b.2] using hcov.preservesEdges hab)
  have hfib : ∀ v : V_Γ, Nonempty (p.fiberGraph v ≃g (⊥ : SimpleGraph (Fin k))) := fun v ↦
    let ⟨e⟩ := hk.nonempty_fiberEquiv v
    ⟨{ toEquiv := e, map_rel_iff' := fun {_ _} ↦ ⟨False.elim, fun h ↦ absurd h (hnot _ _)⟩ }⟩
  have hcovLift : IsCovering (baseLiftGraph X p) Γ p.toBaseLift := by
    rw [isCovering_iff]; refine ⟨hcov.surjective, p.preservesEdges_toBaseLift, fun x u hxu ↦ ?_⟩
    obtain ⟨y, ⟨hxy, hpy⟩, hyuniq⟩ := hcov.existsUnique_adj_lift x u hxu
    exact ⟨y, ⟨⟨hxy, by rw [hpy]; exact Γ.ne_of_adj hxu⟩, hpy⟩,
      fun z ⟨hz, hpz⟩ ↦ hyuniq z ⟨hz.1, hpz⟩⟩
  exact ⟨hcov.surjective, hfib, hcovLift, fun {_ _} _ x y ↦
    ⟨fun h ↦ absurd h (hnot ⟨x.1, x.2⟩ ⟨y.1, y.2⟩), fun h ↦ absurd h (hnot _ _)⟩⟩

end TransferAndTrivial

end BundledAndEquiv

end Papers.arxiv_2507_14530
