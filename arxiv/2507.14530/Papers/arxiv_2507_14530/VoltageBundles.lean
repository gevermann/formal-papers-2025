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

public import Papers.arxiv_2507_14530.BundleTriviality
public import Mathlib.Algebra.Order.Group.End

/-!
# Voltage Functions, Voltage Graph Bundles, and Adjacency Matrices

Formalization of Remark 2.20 (lines 535–547) and Lemma 2.21 (lines 553–560)
of Yanga Bavuma, Francesco G. Russo, and Stefano Spessato, *On the subdirect product of graph
bundles* (`arXiv:2507.14530`), inside `namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Voltage functions**: `VoltageFn`, `VoltageFn.symm`, `VoltageFn.toFun_symm_apply_eq_iff`,
  `VoltageFn.triv`, `VoltageFn.triv_def`, `VoltageFn.triv_toFun`.
- **Voltage product graph and bundle structure**: `voltageProd`, `voltageProd_def`,
  `voltageProd_adj`, `voltageProd_adj_of_fst_eq`, `voltageProd_adj_of_fst_ne`,
  `instDecidableRelVoltageProdAdj`, `voltageProj`, `voltageProj_def`, `voltageProj_apply`,
  `voltageProd_triv`, `bundleEquiv_voltageProd_triv`, `isGraphBundle_voltageProd`,
  `GraphBundle.ofVoltage`, `GraphBundle.ofVoltage_total`, `GraphBundle.ofVoltage_proj`.
- **Voltage realization of graph bundles**: `voltageFnOfBundle`, `voltageFnOfBundle_def`,
  `voltageFnOfBundle_toFun`, `bundleIsoVoltageProd`, `bundleIsoVoltageProd_apply`,
  `bundleIsoVoltageProd_symm_apply`, `exists_voltageFn_bundleEquiv`.
- **Voltage adjacency matrices and Kronecker decomposition**: `voltageBundleAdjMatrix`,
  `voltageBundleAdjMatrix_def`, `voltageBundleAdjMatrix_apply`,
  `voltageBundleAdjMatrix_apply_of_adj`, `voltageBundleAdjMatrix_apply_of_not_adj`,
  `instFiniteIso`, `instDecidableEqIso`, `instFintypeIso` (all `scoped instance`s),
  `adjMatrix_voltageProd`.
- **Concrete Möbius ladder witness**: `fin2SwapIso`, `fin2SwapIso_inv`, `moebiusLadder3Voltage`,
  `moebiusLadder3_eq_voltageProd`, `bundleEquiv_moebiusLadder3_voltageProd`,
  `adjMatrix_moebiusLadder3Voltage_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section 2.3:
- Remark 2.20 and Equations (2.28)–(2.29) (lines
  535–547): `VoltageFn`, `VoltageFn.triv`, `VoltageFn.symm`, `voltageProd`, `voltageProj`,
  `voltageProd_triv`, `isGraphBundle_voltageProd` (making explicit the standing fiber
  nonemptiness hypothesis `[Nonempty V_F]`), `GraphBundle.ofVoltage`, `voltageFnOfBundle`,
  `bundleIsoVoltageProd`, `exists_voltageFn_bundleEquiv`.
- Lemma 2.21 and Equation (2.30) (lines 553–560):
  `voltageBundleAdjMatrix` (supported on oriented edges `Γ.Adj v w` with `φ.toFun h = ψ`),
  `instFiniteIso`, `adjMatrix_voltageProd` (under finiteness `[Fintype (F ≃g F)]`), and the
  concrete Möbius ladder `M₃` witness over `ℤ`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_14530

open SimpleGraph

/-! ### 1. $F$-Voltage Functions on $\Gamma$ -/

section VoltageFn

variable {V_Γ V_F : Type*} {Γ : SimpleGraph V_Γ} {F : SimpleGraph V_F}

/-- An **$F$-voltage function** on a simple graph `Γ` assigns a graph automorphism
`toFun h : F ≃g F` to each oriented edge `h : Γ.Adj v w` such that reversing orientation inverts
the automorphism. -/
@[ext]
structure VoltageFn {V_Γ V_F : Type*} (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) where
  /-- Fiber automorphism associated with each oriented edge `h : Γ.Adj v w`. -/
  toFun : ∀ {v w : V_Γ}, Γ.Adj v w → (F ≃g F)
  /-- Orientation-reversal law: `toFun h.symm = (toFun h)⁻¹`. -/
  symm' : ∀ {v w : V_Γ} (h : Γ.Adj v w), toFun h.symm = (toFun h)⁻¹

namespace VoltageFn

/-- Reversing the orientation of an edge inverts the voltage automorphism. -/
theorem symm (φ : VoltageFn Γ F) {v w : V_Γ} (h : Γ.Adj v w) :
    φ.toFun h.symm = (φ.toFun h)⁻¹ :=
  φ.symm' h

/-- Applying the reversed-edge voltage automorphism to `f₂` yields `f₁` if and only if applying
the forward-edge voltage automorphism to `f₁` yields `f₂`. -/
theorem toFun_symm_apply_eq_iff (φ : VoltageFn Γ F) {v w : V_Γ} (h : Γ.Adj v w) (f₁ f₂ : V_F) :
    φ.toFun h.symm f₂ = f₁ ↔ f₂ = φ.toFun h f₁ := by
  rw [φ.symm h]
  exact (φ.toFun h).symm_apply_eq

/-- The trivial $F$-voltage function on `Γ`, assigning the identity automorphism to every edge. -/
def triv (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) : VoltageFn Γ F where
  toFun _ := 1
  symm' _ := inv_one.symm

/-- Definitional expansion of `VoltageFn.triv`. -/
theorem triv_def (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) {v w : V_Γ} (h : Γ.Adj v w) :
    (triv Γ F).toFun h = 1 :=
  rfl

@[simp, grind =]
theorem triv_toFun (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) {v w : V_Γ} (h : Γ.Adj v w) :
    (triv Γ F).toFun h = 1 :=
  rfl

end VoltageFn

end VoltageFn

/-! ### 2. Voltage Product Graph and Bundle Structure -/

section VoltageProd

variable {V_Γ V_F : Type*} {Γ : SimpleGraph V_Γ} {F : SimpleGraph V_F}

/-- The **voltage product graph** `voltageProd Γ F φ` on `V_Γ × V_F`: `(v₁, f₁)` is adjacent to
`(v₂, f₂)` iff either `∃ h : Γ.Adj v₁ v₂, f₂ = φ.toFun h f₁` or `v₁ = v₂ ∧ F.Adj f₁ f₂`. -/
def voltageProd (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (φ : VoltageFn Γ F) :
    SimpleGraph (V_Γ × V_F) where
  Adj x y := (∃ h : Γ.Adj x.1 y.1, y.2 = φ.toFun h x.2) ∨ (x.1 = y.1 ∧ F.Adj x.2 y.2)
  symm.symm _ _ := by
    rintro (⟨h, hf⟩ | ⟨hv, hf⟩)
    · exact Or.inl ⟨h.symm, ((φ.toFun_symm_apply_eq_iff h _ _).mpr hf).symm⟩
    · exact Or.inr ⟨hv.symm, hf.symm⟩
  loopless.irrefl _ := by
    rintro (⟨h, _⟩ | ⟨_, hf⟩)
    · exact Γ.loopless.irrefl _ h
    · exact F.loopless.irrefl _ hf

/-- Definitional expansion of adjacency in `voltageProd`. -/
theorem voltageProd_def (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (φ : VoltageFn Γ F) :
    (voltageProd Γ F φ).Adj = fun x y ↦
      (∃ h : Γ.Adj x.1 y.1, y.2 = φ.toFun h x.2) ∨ (x.1 = y.1 ∧ F.Adj x.2 y.2) :=
  rfl

@[simp, grind =]
theorem voltageProd_adj (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (φ : VoltageFn Γ F)
    (x y : V_Γ × V_F) :
    (voltageProd Γ F φ).Adj x y ↔
      (∃ h : Γ.Adj x.1 y.1, y.2 = φ.toFun h x.2) ∨ (x.1 = y.1 ∧ F.Adj x.2 y.2) :=
  Iff.rfl

/-- Adjacency in `voltageProd Γ F φ` is decidable when vertex equality and adjacencies in `Γ` and
`F` are decidable. -/
instance instDecidableRelVoltageProdAdj [DecidableEq V_Γ] [DecidableEq V_F]
    (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (φ : VoltageFn Γ F)
    [DecidableRel Γ.Adj] [DecidableRel F.Adj] :
    DecidableRel (voltageProd Γ F φ).Adj := fun x y ↦
  let h₁ : Decidable (∃ h : Γ.Adj x.1 y.1, y.2 = φ.toFun h x.2) :=
    if h : Γ.Adj x.1 y.1 then
      decidable_of_iff (y.2 = φ.toFun h x.2) ⟨fun hf ↦ ⟨h, hf⟩, fun ⟨_, hf⟩ ↦ hf⟩
    else isFalse fun ⟨h', _⟩ ↦ h h'
  @instDecidableOr _ _ h₁ (inferInstanceAs (Decidable (x.1 = y.1 ∧ F.Adj x.2 y.2)))

/-- Canonical weak-morphism projection `voltageProj Γ F φ : WeakHom (voltageProd Γ F φ) Γ` onto
the first coordinate. -/
def voltageProj (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (φ : VoltageFn Γ F) :
    WeakHom (voltageProd Γ F φ) Γ where
  toFun := Prod.fst
  map_adj_or_eq' h := h.elim (fun ⟨hadj, _⟩ ↦ Or.inr hadj) (fun ⟨heq, _⟩ ↦ Or.inl heq)

/-- Definitional expansion of `voltageProj`. -/
theorem voltageProj_def (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (φ : VoltageFn Γ F)
    (x : V_Γ × V_F) : voltageProj Γ F φ x = x.1 :=
  rfl

@[simp, grind =]
theorem voltageProj_apply (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (φ : VoltageFn Γ F)
    (x : V_Γ × V_F) : voltageProj Γ F φ x = x.1 :=
  rfl

/-- When two vertices in `voltageProd Γ F φ` share the same base coordinate, adjacency reduces to
adjacency in the fiber `F`. -/
theorem voltageProd_adj_of_fst_eq {φ : VoltageFn Γ F} {x y : V_Γ × V_F} (h : x.1 = y.1) :
    (voltageProd Γ F φ).Adj x y ↔ F.Adj x.2 y.2 := by
  rw [voltageProd_adj]
  constructor
  · rintro (⟨hadj, _⟩ | ⟨_, hf⟩)
    · exact absurd (h ▸ hadj) (Γ.loopless.irrefl y.1)
    · exact hf
  · exact fun hf ↦ Or.inr ⟨h, hf⟩

/-- When two vertices in `voltageProd Γ F φ` have distinct base coordinates, adjacency reduces to
lifting an edge of `Γ` via `φ`. -/
theorem voltageProd_adj_of_fst_ne {φ : VoltageFn Γ F} {x y : V_Γ × V_F} (h : x.1 ≠ y.1) :
    (voltageProd Γ F φ).Adj x y ↔ ∃ hadj : Γ.Adj x.1 y.1, y.2 = φ.toFun hadj x.2 := by
  rw [voltageProd_adj]
  exact or_iff_left fun ⟨heq, _⟩ ↦ h heq

/-- The voltage product for the trivial voltage function `VoltageFn.triv Γ F` equals the Cartesian
product `Γ □ F`. -/
theorem voltageProd_triv (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    voltageProd Γ F (VoltageFn.triv Γ F) = Γ □ F := by
  ext x y
  rw [voltageProd_adj, boxProd_adj]
  simp only [VoltageFn.triv_toFun, RelIso.coe_one, id_eq]
  tauto

/-- The voltage bundle for `VoltageFn.triv Γ F` is bundle-equivalent to the trivial Cartesian
product bundle `(Γ □ F, trivProj Γ F)`. -/
theorem bundleEquiv_voltageProd_triv (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    BundleEquiv (voltageProd Γ F (VoltageFn.triv Γ F))
      (voltageProj Γ F (VoltageFn.triv Γ F)) (Γ □ F) (trivProj Γ F) :=
  ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ by rw [voltageProd_triv]; rfl },
    fun _ ↦ rfl⟩

/-- When `V_F` is nonempty, `(voltageProd Γ F φ, voltageProj Γ F φ, Γ)` is an $F$-graph bundle. -/
theorem isGraphBundle_voltageProd [Nonempty V_F] (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F)
    (φ : VoltageFn Γ F) : IsGraphBundle F (voltageProd Γ F φ) Γ (voltageProj Γ F φ) := by
  obtain ⟨f₀⟩ := ‹Nonempty V_F›
  have hsurj : Function.Surjective (voltageProj Γ F φ) := fun v ↦ ⟨(v, f₀), rfl⟩
  have hfib : ∀ v : V_Γ, Nonempty ((voltageProj Γ F φ).fiberGraph v ≃g F) := fun v ↦
    ⟨{ toFun := fun x ↦ x.1.2
       invFun := fun f ↦ ⟨(v, f), rfl⟩
       left_inv := fun x ↦ Subtype.ext (Prod.ext x.2.symm rfl)
       right_inv := fun _ ↦ rfl
       map_rel_iff' := fun {x y} ↦ by
         have hxy : x.1.1 = y.1.1 := x.2.trans y.2.symm
         change F.Adj x.1.2 y.1.2 ↔ ((voltageProj Γ F φ).fiberGraph v).Adj x y
         rw [WeakHom.fiberGraph_adj, voltageProd_adj_of_fst_eq hxy] }⟩
  have hcov : IsCovering (baseLiftGraph (voltageProd Γ F φ) (voltageProj Γ F φ)) Γ
      (voltageProj Γ F φ).toBaseLift := by
    rw [isCovering_iff]
    refine ⟨hsurj, (voltageProj Γ F φ).preservesEdges_toBaseLift, fun x u hxu ↦ ?_⟩
    rw [WeakHom.toBaseLift_apply, voltageProj_apply] at hxu
    refine ⟨(u, φ.toFun hxu x.2), ⟨⟨Or.inl ⟨hxu, rfl⟩, Γ.ne_of_adj hxu⟩, rfl⟩, ?_⟩
    intro y ⟨hy, hyu⟩
    rw [baseLiftGraph_adj, voltageProj_apply, voltageProj_apply] at hy
    rw [WeakHom.toBaseLift_apply, voltageProj_apply] at hyu
    obtain ⟨_, hf⟩ := (voltageProd_adj_of_fst_ne hy.2).mp hy.1
    subst hyu
    exact Prod.ext rfl hf
  refine ⟨hsurj, hfib, hcov, fun {v w} hvw x y ↦ ?_⟩
  have hsnd : ∀ z : (voltageProj Γ F φ).toBaseLift ⁻¹' {v},
      (hcov.fiberEquivOfAdj hvw z).1.2 = φ.toFun hvw z.1.2 := fun z ↦ by
    have hadj := hcov.adj_fiberEquivOfAdj hvw z
    rw [baseLiftGraph_adj, voltageProj_apply, voltageProj_apply] at hadj
    obtain ⟨h, hf⟩ := (voltageProd_adj_of_fst_ne hadj.2).mp hadj.1
    have hzv : z.1.1 = v := z.2
    have hzw : (hcov.fiberEquivOfAdj hvw z).1.1 = w := (hcov.fiberEquivOfAdj hvw z).2
    have hcongr_adj : ∀ {a b : V_Γ}, a = v → b = w → ∀ (hab : Γ.Adj a b),
        φ.toFun hab = φ.toFun hvw := by
      rintro _ _ rfl rfl hab
      rfl
    rw [hf, hcongr_adj hzv hzw h]
  have hxy : x.1.1 = y.1.1 := x.2.trans y.2.symm
  have hxwyw : (hcov.fiberEquivOfAdj hvw x).1.1 = (hcov.fiberEquivOfAdj hvw y).1.1 :=
    (hcov.fiberEquivOfAdj hvw x).2.trans (hcov.fiberEquivOfAdj hvw y).2.symm
  rw [voltageProd_adj_of_fst_eq hxy, voltageProd_adj_of_fst_eq hxwyw, hsnd x, hsnd y]
  exact (φ.toFun hvw).map_rel_iff.symm

/-- Bundled $F$-graph bundle `(voltageProd Γ F φ, voltageProj Γ F φ)` over `Γ`. -/
def GraphBundle.ofVoltage [Nonempty V_F] {Γ : SimpleGraph V_Γ} {F : SimpleGraph V_F}
    (φ : VoltageFn Γ F) : GraphBundle Γ F :=
  ⟨voltageProd Γ F φ, voltageProj Γ F φ, isGraphBundle_voltageProd Γ F φ⟩

@[simp]
theorem GraphBundle.ofVoltage_total [Nonempty V_F] {Γ : SimpleGraph V_Γ} {F : SimpleGraph V_F}
    (φ : VoltageFn Γ F) : (GraphBundle.ofVoltage φ).total = voltageProd Γ F φ :=
  rfl

@[simp]
theorem GraphBundle.ofVoltage_proj [Nonempty V_F] {Γ : SimpleGraph V_Γ} {F : SimpleGraph V_F}
    (φ : VoltageFn Γ F) : (GraphBundle.ofVoltage φ).proj = voltageProj Γ F φ :=
  rfl

end VoltageProd

/-! ### 3. Voltage Realization of Arbitrary Graph Bundles -/

section BundleRealization

variable {V_F V_X V_Γ : Type*} {F : SimpleGraph V_F} {X : SimpleGraph V_X} {Γ : SimpleGraph V_Γ}
  {p : WeakHom X Γ}

/-- The $F$-voltage function on `Γ` induced by an $F$-graph bundle `(X, p, Γ)` and a family of
fiber isomorphisms `σ : ∀ v : V_Γ, p.fiberGraph v ≃g F`, defined by
`σ w ∘ hB.fiberAdjIso hvw ∘ (σ v)⁻¹`. -/
noncomputable def voltageFnOfBundle (hB : IsGraphBundle F X Γ p)
    (σ : ∀ v : V_Γ, p.fiberGraph v ≃g F) : VoltageFn Γ F where
  toFun {v w} hvw := ((σ v).symm.trans (hB.fiberAdjIso hvw)).trans (σ w)
  symm' {v w} hvw := by
    ext f
    change (σ v) (hB.fiberAdjIso hvw.symm ((σ w).symm f)) =
      (((σ v).symm.trans (hB.fiberAdjIso hvw)).trans (σ w)).symm f
    rw [← IsGraphBundle.fiberAdjIso_symm hB hvw]
    rfl

/-- Definitional expansion of `voltageFnOfBundle`. -/
theorem voltageFnOfBundle_def (hB : IsGraphBundle F X Γ p)
    (σ : ∀ v : V_Γ, p.fiberGraph v ≃g F) {v w : V_Γ} (hvw : Γ.Adj v w) :
    (voltageFnOfBundle hB σ).toFun hvw = ((σ v).symm.trans (hB.fiberAdjIso hvw)).trans (σ w) :=
  rfl

@[simp, grind =]
theorem voltageFnOfBundle_toFun (hB : IsGraphBundle F X Γ p)
    (σ : ∀ v : V_Γ, p.fiberGraph v ≃g F) {v w : V_Γ} (hvw : Γ.Adj v w) :
    (voltageFnOfBundle hB σ).toFun hvw = ((σ v).symm.trans (hB.fiberAdjIso hvw)).trans (σ w) :=
  rfl

/-- Explicit bundle isomorphism from `(X, p)` to the voltage product bundle
`(voltageProd Γ F (voltageFnOfBundle hB σ), voltageProj Γ F _)` induced by fiber trivializations
`σ : ∀ v : V_Γ, p.fiberGraph v ≃g F`. -/
def bundleIsoVoltageProd (hB : IsGraphBundle F X Γ p)
    (σ : ∀ v : V_Γ, p.fiberGraph v ≃g F) :
    BundleIso X p (voltageProd Γ F (voltageFnOfBundle hB σ))
      (voltageProj Γ F (voltageFnOfBundle hB σ)) :=
  have hcongr : ∀ {u v : V_Γ}, u = v → ∀ (a : p ⁻¹' {u}) (b : p ⁻¹' {v}),
      a.1 = b.1 → σ u a = σ v b := by
    rintro u _ rfl a b hab
    exact congrArg (σ u) (Subtype.ext hab)
  let toF : V_X → V_Γ × V_F := fun x ↦ (p x, σ (p x) ⟨x, rfl⟩)
  let invF : V_Γ × V_F → V_X := fun (v, f) ↦ ((σ v).symm f).1
  have hleft : Function.LeftInverse invF toF := fun x ↦
    congrArg Subtype.val ((σ (p x)).symm_apply_apply ⟨x, rfl⟩)
  have hright : Function.RightInverse invF toF := fun (v, f) ↦ by
    dsimp only [toF, invF]
    let y := (σ v).symm f
    refine Prod.ext y.2 ?_
    rw [hcongr y.2 ⟨y.1, rfl⟩ y rfl]
    exact (σ v).apply_symm_apply f
  have hrel : ∀ x y : V_X,
      (voltageProd Γ F (voltageFnOfBundle hB σ)).Adj (toF x) (toF y) ↔ X.Adj x y := by
    intro x y
    by_cases hp : p x = p y
    · rw [voltageProd_adj_of_fst_eq hp]
      dsimp only [toF]
      rw [hcongr hp ⟨x, rfl⟩ ⟨x, hp⟩ rfl, (σ (p y)).map_rel_iff, WeakHom.fiberGraph_adj]
    · rw [voltageProd_adj_of_fst_ne hp]
      dsimp only [toF]
      constructor
      · rintro ⟨h, heq⟩
        rw [voltageFnOfBundle_toFun, RelIso.trans_apply, RelIso.trans_apply,
          RelIso.symm_apply_apply, (σ (p y)).injective.eq_iff, eq_comm] at heq
        exact (hB.fiberAdjIso_eq_iff h).mp heq
      · intro hxy
        have h : Γ.Adj (p x) (p y) := (p.map_adj_or_eq hxy).resolve_left hp
        refine ⟨h, ?_⟩
        rw [voltageFnOfBundle_toFun, RelIso.trans_apply, RelIso.trans_apply,
          RelIso.symm_apply_apply]
        exact congrArg (σ (p y)) ((hB.fiberAdjIso_eq_iff h).mpr hxy).symm
  { toIso := ⟨⟨toF, invF, hleft, hright⟩, hrel _ _⟩
    proj_comp := fun _ ↦ rfl }

@[simp, grind =]
theorem bundleIsoVoltageProd_apply (hB : IsGraphBundle F X Γ p)
    (σ : ∀ v : V_Γ, p.fiberGraph v ≃g F) (x : V_X) :
    bundleIsoVoltageProd hB σ x = (p x, σ (p x) ⟨x, rfl⟩) :=
  rfl

@[simp, grind =]
theorem bundleIsoVoltageProd_symm_apply (hB : IsGraphBundle F X Γ p)
    (σ : ∀ v : V_Γ, p.fiberGraph v ≃g F) (v : V_Γ) (f : V_F) :
    (bundleIsoVoltageProd hB σ).toIso.symm (v, f) = ((σ v).symm f).1 :=
  rfl

/-- Every $F$-graph bundle `(X, p, Γ)` is bundle-equivalent to
`(voltageProd Γ F φ, voltageProj Γ F φ)` for some $F$-voltage function `φ : VoltageFn Γ F`. -/
theorem exists_voltageFn_bundleEquiv (hB : IsGraphBundle F X Γ p) :
    ∃ φ : VoltageFn Γ F, BundleEquiv X p (voltageProd Γ F φ) (voltageProj Γ F φ) := by
  let σ : ∀ v : V_Γ, p.fiberGraph v ≃g F := fun v ↦ Classical.choice (hB.nonempty_fiberIso v)
  exact ⟨voltageFnOfBundle hB σ, (bundleIsoVoltageProd hB σ).toBundleEquiv⟩

end BundleRealization

/-! ### 4. Voltage Bundle Adjacency Matrices and Kronecker Decomposition -/

section AdjacencyMatrix

variable {V_Γ V_F : Type*}

/-- The **voltage bundle adjacency matrix** `voltageBundleAdjMatrix Γ φ ψ R` associated to
`φ : VoltageFn Γ F` and `ψ : F ≃g F`: entry `(v, w)` is `1` if `∃ h : Γ.Adj v w, φ.toFun h = ψ`
and `0` otherwise. -/
noncomputable def voltageBundleAdjMatrix {F : SimpleGraph V_F} (Γ : SimpleGraph V_Γ)
    (φ : VoltageFn Γ F) (ψ : F ≃g F) (R : Type*) [Zero R] [One R] : Matrix V_Γ V_Γ R :=
  Matrix.of fun v w ↦ by classical exact if ∃ h : Γ.Adj v w, φ.toFun h = ψ then 1 else 0

/-- Definitional expansion of `voltageBundleAdjMatrix`. -/
theorem voltageBundleAdjMatrix_def {F : SimpleGraph V_F} (Γ : SimpleGraph V_Γ)
    (φ : VoltageFn Γ F) (ψ : F ≃g F) (R : Type*) [Zero R] [One R] :
    voltageBundleAdjMatrix Γ φ ψ R = Matrix.of fun v w ↦ by
      classical exact if ∃ h : Γ.Adj v w, φ.toFun h = ψ then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `voltageBundleAdjMatrix Γ φ ψ R` with decidable adjacency and
automorphism equality. -/
theorem voltageBundleAdjMatrix_apply {F : SimpleGraph V_F} (Γ : SimpleGraph V_Γ)
    [DecidableRel Γ.Adj] [DecidableEq (F ≃g F)] (φ : VoltageFn Γ F) (ψ : F ≃g F)
    (R : Type*) [Zero R] [One R] (v w : V_Γ) :
    voltageBundleAdjMatrix Γ φ ψ R v w =
      if h : Γ.Adj v w then (if φ.toFun h = ψ then 1 else 0) else 0 := by
  classical
  rw [voltageBundleAdjMatrix_def, Matrix.of_apply]
  by_cases hvw : Γ.Adj v w <;> simp [hvw]

/-- Entrywise evaluation of `voltageBundleAdjMatrix Γ φ ψ R` on an adjacent pair `hvw : Γ.Adj v w`.
-/
theorem voltageBundleAdjMatrix_apply_of_adj {F : SimpleGraph V_F} {Γ : SimpleGraph V_Γ}
    [DecidableEq (F ≃g F)] (φ : VoltageFn Γ F) (ψ : F ≃g F) (R : Type*) [Zero R] [One R]
    {v w : V_Γ} (hvw : Γ.Adj v w) :
    voltageBundleAdjMatrix Γ φ ψ R v w = if φ.toFun hvw = ψ then 1 else 0 := by
  classical
  rw [voltageBundleAdjMatrix_def, Matrix.of_apply]
  by_cases heq : φ.toFun hvw = ψ <;> simp [hvw, heq]

/-- Entrywise evaluation of `voltageBundleAdjMatrix Γ φ ψ R` on a non-adjacent pair gives `0`. -/
theorem voltageBundleAdjMatrix_apply_of_not_adj {F : SimpleGraph V_F} {Γ : SimpleGraph V_Γ}
    (φ : VoltageFn Γ F) (ψ : F ≃g F) (R : Type*) [Zero R] [One R]
    {v w : V_Γ} (hn : ¬ Γ.Adj v w) :
    voltageBundleAdjMatrix Γ φ ψ R v w = 0 := by
  classical
  rw [voltageBundleAdjMatrix_def, Matrix.of_apply]
  simp [hn]

/-- A simple graph on a finite vertex type has finitely many graph automorphisms. -/
scoped instance instFiniteIso [Finite V_F] (F : SimpleGraph V_F) : Finite (F ≃g F) :=
  DFunLike.finite _

/-- Computable decidable equality on graph automorphisms `F ≃g F` over a finite decidable vertex
type. -/
scoped instance instDecidableEqIso [Fintype V_F] [DecidableEq V_F] (F : SimpleGraph V_F) :
    DecidableEq (F ≃g F) := fun ψ₁ ψ₂ ↦
  decidable_of_iff (∀ f : V_F, ψ₁ f = ψ₂ f) DFunLike.ext_iff.symm

/-- Computable `Fintype` instance on graph automorphisms `F ≃g F` when `V_F` is `Fintype` with
decidable equality and adjacency. -/
scoped instance instFintypeIso [Fintype V_F] [DecidableEq V_F] (F : SimpleGraph V_F)
    [DecidableRel F.Adj] : Fintype (F ≃g F) :=
  Fintype.ofEquiv {e : Equiv.Perm V_F // ∀ u v : V_F, F.Adj (e u) (e v) ↔ F.Adj u v}
    { toFun := fun e ↦ ⟨e.1, e.2 _ _⟩
      invFun := fun ψ ↦ ⟨ψ.toEquiv, fun _ _ ↦ ψ.map_rel_iff⟩
      left_inv := fun _ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun _ ↦ RelIso.ext fun _ ↦ rfl }

/-- **Adjacency matrix of a voltage graph bundle** over any semiring `R`:
`A_{Γ ×_φ F} = ∑ ψ : F ≃g F, A_Γ(ψ) ⊗ₖ perm(ψ) + I ⊗ₖ A_F`. -/
theorem adjMatrix_voltageProd [DecidableEq V_Γ] [DecidableEq V_F]
    (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) [Fintype (F ≃g F)] (φ : VoltageFn Γ F)
    (R : Type*) [Semiring R] [DecidableRel Γ.Adj] [DecidableRel F.Adj] :
    (voltageProd Γ F φ).adjMatrix R =
      (∑ ψ : F ≃g F, voltageBundleAdjMatrix Γ φ ψ R ⊗ₖ
        Equiv.Perm.permMatrix R ψ.toEquiv) +
        (1 : Matrix V_Γ V_Γ R) ⊗ₖ F.adjMatrix R := by
  classical
  ext ⟨v, f₁⟩ ⟨w, f₂⟩
  simp only [adjMatrix_apply, voltageProd_adj, Matrix.add_apply, Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.one_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases hvw : Γ.Adj v w
  · have hne : v ≠ w := Γ.ne_of_adj hvw
    have hsum : (∑ ψ : F ≃g F,
        voltageBundleAdjMatrix Γ φ ψ R v w * if ψ.toEquiv f₁ = f₂ then (1 : R) else 0) =
        if φ.toFun hvw f₁ = f₂ then 1 else 0 := by
      rw [Finset.sum_eq_single (φ.toFun hvw)]
      · simp [voltageBundleAdjMatrix_apply_of_adj _ _ _ hvw]
      · intro ψ _ hψne
        simp [voltageBundleAdjMatrix_apply_of_adj _ _ _ hvw, hψne.symm]
      · intro hmem
        exact absurd (Finset.mem_univ (φ.toFun hvw)) hmem
    simp only [hne, ↓reduceIte, zero_mul, add_zero, false_and, or_false]
    rw [hsum]
    by_cases hf : f₂ = φ.toFun hvw f₁
    · simp [hf, hvw]
    · simp [hf, Ne.symm hf]
  · have hsum : (∑ ψ : F ≃g F,
        voltageBundleAdjMatrix Γ φ ψ R v w * if ψ.toEquiv f₁ = f₂ then (1 : R) else 0) = 0 :=
      Finset.sum_eq_zero fun ψ _ ↦ by
        rw [voltageBundleAdjMatrix_apply_of_not_adj _ _ _ hvw, zero_mul]
    rw [hsum, zero_add]
    by_cases hveq : v = w
    · subst hveq
      simp only [hvw, IsEmpty.exists_iff, true_and, false_or, ↓reduceIte, one_mul]
    · simp only [hvw, IsEmpty.exists_iff, hveq, false_and, or_self, ↓reduceIte, zero_mul]

end AdjacencyMatrix

/-! ### 5. Concrete Möbius Ladder Witness -/

section ConcreteWitness

/-- The nontrivial automorphism of `K₂` (`completeGraph (Fin 2)`) swapping `0` and `1`. -/
def fin2SwapIso : completeGraph (Fin 2) ≃g completeGraph (Fin 2) where
  toEquiv := Equiv.swap (0 : Fin 2) 1
  map_rel_iff' := by simp [top_adj]

/-- The swap automorphism `fin2SwapIso` on `K₂` is an involution. -/
@[simp]
theorem fin2SwapIso_inv : fin2SwapIso⁻¹ = fin2SwapIso := by
  refine RelIso.ext fun x ↦ ?_
  change (Equiv.swap (0 : Fin 2) 1).symm x = Equiv.swap (0 : Fin 2) 1 x
  rw [Equiv.symm_swap]

/-- Voltage function on `cycleGraph 3` with fiber `K₂` (`completeGraph (Fin 2)`) assigning the swap
`fin2SwapIso` to the twisted edge `{0, 2}` and `1` to all other edges. -/
def moebiusLadder3Voltage : VoltageFn (cycleGraph 3) (completeGraph (Fin 2)) where
  toFun {v w} _ := if (v = 2 ∧ w = 0) ∨ (v = 0 ∧ w = 2) then fin2SwapIso else 1
  symm' {v w} _ := by
    fin_cases v <;> fin_cases w <;> simp

/-- The Möbius ladder `moebiusLadder3` is literally equal to the voltage product graph of
`moebiusLadder3Voltage`. -/
theorem moebiusLadder3_eq_voltageProd :
    moebiusLadder3 = voltageProd (cycleGraph 3) (completeGraph (Fin 2)) moebiusLadder3Voltage := by
  ext u v
  exact (by decide : ∀ a b : Fin 3 × Fin 2, moebiusLadder3.Adj a b ↔
    (voltageProd (cycleGraph 3) (completeGraph (Fin 2)) moebiusLadder3Voltage).Adj a b) u v

/-- Bundle equivalence between `(moebiusLadder3, moebiusLadder3Proj)` and the voltage product
bundle of `moebiusLadder3Voltage` over `cycleGraph 3`. -/
theorem bundleEquiv_moebiusLadder3_voltageProd :
    BundleEquiv moebiusLadder3 moebiusLadder3Proj
      (voltageProd (cycleGraph 3) (completeGraph (Fin 2)) moebiusLadder3Voltage)
      (voltageProj (cycleGraph 3) (completeGraph (Fin 2)) moebiusLadder3Voltage) := by
  refine ⟨⟨Equiv.refl _, fun {a b} ↦ ?_⟩, fun _ ↦ rfl⟩
  change (voltageProd (cycleGraph 3) (completeGraph (Fin 2)) moebiusLadder3Voltage).Adj a b ↔
    moebiusLadder3.Adj a b
  rw [moebiusLadder3_eq_voltageProd]

private lemma aut_completeGraph_fin_two_eq (ψ : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) :
    ψ = 1 ∨ ψ = fin2SwapIso := by
  have hne : ψ 0 ≠ ψ 1 := ψ.injective.ne (by decide)
  generalize h0 : ψ 0 = a
  generalize h1 : ψ 1 = b
  fin_cases a <;> fin_cases b
  · exact absurd (h0.trans h1.symm) hne
  · left; refine RelIso.ext fun x ↦ ?_; fin_cases x <;> [exact h0; exact h1]
  · right; refine RelIso.ext fun x ↦ ?_; fin_cases x <;> [exact h0; exact h1]
  · exact absurd (h0.trans h1.symm) hne

/-- Explicit verification of `adjMatrix_voltageProd` on `moebiusLadder3Voltage` over `ℤ`:
`moebiusLadder3.adjMatrix ℤ` decomposes into the untwisted `1`-component, the twisted
`fin2SwapIso`-component, and `I₃ ⊗ₖ A_{K₂}`. -/
theorem adjMatrix_moebiusLadder3Voltage_eq :
    (voltageProd (cycleGraph 3) (completeGraph (Fin 2)) moebiusLadder3Voltage).adjMatrix ℤ =
      (Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        then (1 : ℤ) else 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℤ) +
      (Matrix.of fun i j : Fin 3 ↦
        if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (1 : ℤ) else 0) ⊗ₖ
          Equiv.Perm.permMatrix ℤ fin2SwapIso.toEquiv +
      (1 : Matrix (Fin 3) (Fin 3) ℤ) ⊗ₖ (completeGraph (Fin 2)).adjMatrix ℤ ∧
    moebiusLadder3.adjMatrix ℤ =
      (voltageProd (cycleGraph 3) (completeGraph (Fin 2)) moebiusLadder3Voltage).adjMatrix ℤ := by
  constructor
  · rw [adjMatrix_voltageProd]
    have huniv : (Finset.univ : Finset (completeGraph (Fin 2) ≃g completeGraph (Fin 2))) =
        {1, fin2SwapIso} := by
      ext ψ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact aut_completeGraph_fin_two_eq ψ
    have hne : (1 : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) ≠ fin2SwapIso := by
      intro h
      have h0 : (1 : completeGraph (Fin 2) ≃g completeGraph (Fin 2)) 0 = fin2SwapIso 0 :=
        congrArg (fun e ↦ e 0) h
      revert h0
      decide
    rw [huniv, Finset.sum_pair hne]
    have h1 : voltageBundleAdjMatrix (cycleGraph 3) moebiusLadder3Voltage 1 ℤ =
        Matrix.of fun i j : Fin 3 ↦
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
          then (1 : ℤ) else 0 := by
      ext i j
      rw [voltageBundleAdjMatrix_apply]
      fin_cases i <;> fin_cases j <;> decide
    have h2 : voltageBundleAdjMatrix (cycleGraph 3) moebiusLadder3Voltage fin2SwapIso ℤ =
        Matrix.of fun i j : Fin 3 ↦
          if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (1 : ℤ) else 0 := by
      ext i j
      rw [voltageBundleAdjMatrix_apply]
      fin_cases i <;> fin_cases j <;> decide
    rw [h1, h2]
    exact congrArg (· + _) (congrArg (· + _)
      (congrArg (_ ⊗ₖ ·) (Matrix.permMatrix_refl (n := Fin 2) (R := ℤ))))
  · ext u v
    simp only [adjMatrix_apply, moebiusLadder3_eq_voltageProd]

end ConcreteWitness

end Papers.arxiv_2507_14530
