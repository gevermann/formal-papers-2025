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

public import Papers.arxiv_2507_14530.PullbackBundles

/-!
# Subdirect Product of Graph Bundles

Formalization of Section 4 (*Subdirect product of graph bundles*, lines 888–929 and 1040–1116) of
Yanga Bavuma, Francesco G. Russo, and Stefano Spessato, *On the subdirect product of graph bundles*
(`arXiv:2507.14530`), inside `namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Subdirect product**: `subdirectGraph`, `subdirectGraph_def`, `subdirectGraph_adj`,
  `subdirectGraph_adj_iff_cases`, `instDecidableRelSubdirectGraphAdj`, `subdirectProjFst`,
  `subdirectProjSnd`, `subdirectProj`, `subdirectProj_eq_comp_snd`, `subdirectFiberIso`,
  `isGraphBundle_subdirectGraph`, `GraphBundle.subdirectProd`.
- **Invariance & pullback**: `BundleIso.subdirectProd`, `BundleEquiv.subdirectProd`,
  `pullbackSubdirectBundleIso`, `pullback_subdirect_bundleEquiv`.
- **Universal property & sections**: `subdirectUniversal`, `preservesEdges_subdirectUniversal`,
  `subdirectProjFst_comp_subdirectUniversal`, `subdirectProjSnd_comp_subdirectUniversal`,
  `subdirectProj_comp_subdirectUniversal`, `eq_subdirectUniversal`,
  `not_exists_subdirectUniversal_without_preservesEdges`, `IsSection`, `IsGlobalSection`,
  `IsSection.preservesEdges`, `IsGlobalSection.preservesEdges`, `isSection_subdirectUniversal`,
  `isGlobalSection_subdirectUniversal`, `isGlobalSection_subdirect_triv_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section 4:
- ,  (888–929): `subdirectGraph`,
  `subdirectProjFst`, `subdirectProjSnd`, `subdirectProj`, `subdirectFiberIso`,
  `isGraphBundle_subdirectGraph`, `GraphBundle.subdirectProd`.
-  (1040–1045): `BundleIso.subdirectProd`, `BundleEquiv.subdirectProd`.
-  (1049–1079): `pullbackSubdirectBundleIso`, `pullback_subdirect_bundleEquiv`
  (proved unconditionally via `map_rel_iff'`, noting minor typos in lines 1064–1077 writing
  `\Gamma` for `\Gamma'` and type II for type III).
- , line 1108 (1081–1109): `subdirectUniversal`, `eq_subdirectUniversal`,
  `not_exists_subdirectUniversal_without_preservesEdges`.
-  (1110–1116): `IsSection`, `IsGlobalSection`,
  `IsSection.preservesEdges`, `IsGlobalSection.preservesEdges`, `isSection_subdirectUniversal`,
  `isGlobalSection_subdirectUniversal`, `isGlobalSection_subdirect_triv_witness`.

## Formalization notes

See `SubdirectAdjMatrix.lean` for Example 4.3 and Figure 3 (lines 933–1035).
-/

@[expose] public section

namespace Papers.arxiv_2507_14530

open SimpleGraph

private def boxProdCongr {V₁ W₁ V₂ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁} {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) : G₁ □ G₂ ≃g H₁ □ H₂ where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' := by rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [boxProd_adj, e₁.map_rel_iff, e₂.map_rel_iff]

/-! ### 1. Subdirect Product of Graph Bundles -/

section SubdirectGraph

variable {V_X₁ V_X₂ V_Γ : Type*} {Γ : SimpleGraph V_Γ}

section Core

variable (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
  (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ)

/-- The **subdirect product graph** `subdirectGraph X₁ p₁ X₂ p₂` of `(X₁, p₁, Γ)` and
`(X₂, p₂, Γ)`, defined as `pullbackGraph p₁ X₂ p₂` on `{xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}`.
-/
def subdirectGraph : SimpleGraph {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2} :=
  pullbackGraph p₁ X₂ p₂

/-- Definitional expansion of `subdirectGraph`. -/
theorem subdirectGraph_def : subdirectGraph X₁ p₁ X₂ p₂ = pullbackGraph p₁ X₂ p₂ :=
  rfl

@[simp, grind =]
theorem subdirectGraph_adj (u v : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}) :
    (subdirectGraph X₁ p₁ X₂ p₂).Adj u v ↔
      (u.1.1 = v.1.1 ∧ X₂.Adj u.1.2 v.1.2) ∨
      (X₁.Adj u.1.1 v.1.1 ∧ p₁ u.1.1 = p₁ v.1.1 ∧ u.1.2 = v.1.2) ∨
      (X₁.Adj u.1.1 v.1.1 ∧ Γ.Adj (p₁ u.1.1) (p₁ v.1.1) ∧ X₂.Adj u.1.2 v.1.2) :=
  pullbackGraph_adj p₁ X₂ p₂ u v

/-- Symmetric three-case characterization of adjacency in `subdirectGraph X₁ p₁ X₂ p₂`. -/
theorem subdirectGraph_adj_iff_cases (u v : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}) :
    (subdirectGraph X₁ p₁ X₂ p₂).Adj u v ↔
      (u.1.1 = v.1.1 ∧ X₂.Adj u.1.2 v.1.2) ∨
      (X₁.Adj u.1.1 v.1.1 ∧ u.1.2 = v.1.2) ∨
      (X₁.Adj u.1.1 v.1.1 ∧ X₂.Adj u.1.2 v.1.2 ∧ Γ.Adj (p₁ u.1.1) (p₁ v.1.1)) := by
  rw [subdirectGraph_adj]
  exact ⟨fun h ↦ h.elim Or.inl (fun h ↦ h.elim (fun ⟨h1, _, h3⟩ ↦ Or.inr (Or.inl ⟨h1, h3⟩))
      (fun ⟨h1, h2, h3⟩ ↦ Or.inr (Or.inr ⟨h1, h3, h2⟩))),
    fun h ↦ h.elim Or.inl (fun h ↦ h.elim
      (fun ⟨h1, h3⟩ ↦ Or.inr (Or.inl ⟨h1, u.2.trans ((congrArg p₂ h3).trans v.2.symm), h3⟩))
      (fun ⟨h1, h3, h2⟩ ↦ Or.inr (Or.inr ⟨h1, h2, h3⟩)))⟩

end Core

/-- Adjacency in `subdirectGraph X₁ p₁ X₂ p₂` is decidable when vertex equality in `V_X₁`,
`V_X₂` and adjacency in `X₁`, `X₂`, `Γ` are decidable. -/
instance instDecidableRelSubdirectGraphAdj [DecidableEq V_X₁] [DecidableEq V_X₂]
    (X₁ : SimpleGraph V_X₁) [DecidableRel X₁.Adj] (p₁ : WeakHom X₁ Γ)
    (X₂ : SimpleGraph V_X₂) [DecidableRel X₂.Adj] (p₂ : WeakHom X₂ Γ) [DecidableRel Γ.Adj] :
    DecidableRel (subdirectGraph X₁ p₁ X₂ p₂).Adj := fun u v ↦
  decidable_of_iff' _ (subdirectGraph_adj_iff_cases X₁ p₁ X₂ p₂ u v)

end SubdirectGraph

section SubdirectProj

variable {V_X₁ V_X₂ V_Γ : Type*} {Γ : SimpleGraph V_Γ}
  {X₁ : SimpleGraph V_X₁} {X₂ : SimpleGraph V_X₂}
  (p₁ : WeakHom X₁ Γ) (p₂ : WeakHom X₂ Γ)

/-- Canonical first-factor projection `subdirectProjFst p₁ p₂` (`p₁^* p₂`). -/
def subdirectProjFst : WeakHom (subdirectGraph X₁ p₁ X₂ p₂) X₁ := pullbackProj p₁ X₂ p₂

/-- Definitional expansion of `subdirectProjFst`. -/
theorem subdirectProjFst_def : subdirectProjFst p₁ p₂ = pullbackProj p₁ X₂ p₂ := rfl

@[simp, grind =]
theorem subdirectProjFst_apply (u : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}) :
    subdirectProjFst p₁ p₂ u = u.1.1 := rfl

/-- Canonical second-factor projection `subdirectProjSnd p₁ p₂` (`𝒬₁`). -/
def subdirectProjSnd : WeakHom (subdirectGraph X₁ p₁ X₂ p₂) X₂ := pullbackLift p₁ X₂ p₂

/-- Definitional expansion of `subdirectProjSnd`. -/
theorem subdirectProjSnd_def : subdirectProjSnd p₁ p₂ = pullbackLift p₁ X₂ p₂ := rfl

@[simp, grind =]
theorem subdirectProjSnd_apply (u : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}) :
    subdirectProjSnd p₁ p₂ u = u.1.2 := rfl

/-- Canonical bundle projection `subdirectProj p₁ p₂` given by `p₁.comp (pullbackProj p₁ X₂ p₂)`. -/
def subdirectProj : WeakHom (subdirectGraph X₁ p₁ X₂ p₂) Γ := p₁.comp (pullbackProj p₁ X₂ p₂)

/-- Definitional expansion of `subdirectProj`. -/
theorem subdirectProj_def : subdirectProj p₁ p₂ = p₁.comp (subdirectProjFst p₁ p₂) := rfl

@[simp, grind =]
theorem subdirectProj_apply (u : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}) :
    subdirectProj p₁ p₂ u = p₁ u.1.1 := rfl

/-- The diagonal projection `subdirectProj p₁ p₂` also factors through `p₂` and
`subdirectProjSnd p₁ p₂`. -/
theorem subdirectProj_eq_comp_snd : subdirectProj p₁ p₂ = p₂.comp (subdirectProjSnd p₁ p₂) :=
  WeakHom.ext fun u ↦ u.2

end SubdirectProj

section SubdirectBundle

variable {V_F₁ V_F₂ V_X₁ V_X₂ V_Γ : Type*}
  {F₁ : SimpleGraph V_F₁} {F₂ : SimpleGraph V_F₂}
  {X₁ : SimpleGraph V_X₁} {X₂ : SimpleGraph V_X₂} {Γ : SimpleGraph V_Γ}

/-- Explicit graph isomorphism `(subdirectProj p₁ p₂).fiberGraph v ≃g p₁.fiberGraph v □
p₂.fiberGraph v`. -/
def subdirectFiberIso (p₁ : WeakHom X₁ Γ) (p₂ : WeakHom X₂ Γ) (v : V_Γ) :
    (subdirectProj p₁ p₂).fiberGraph v ≃g (p₁.fiberGraph v □ p₂.fiberGraph v) where
  toFun u := (⟨u.1.1.1, u.2⟩, ⟨u.1.1.2, u.1.2.symm.trans u.2⟩)
  invFun xy := ⟨⟨(xy.1.1, xy.2.1), xy.1.2.trans xy.2.2.symm⟩, xy.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    have ha : p₁ a.1.1.1 = v := a.2; have hb : p₁ b.1.1.1 = v := b.2
    simp only [Equiv.coe_fn_mk, boxProd_adj, WeakHom.fiberGraph_adj, Subtype.ext_iff,
      subdirectGraph_adj_iff_cases, ha, hb, Γ.loopless.irrefl v, and_false, or_false]
    tauto

@[simp]
theorem subdirectFiberIso_apply (p₁ : WeakHom X₁ Γ) (p₂ : WeakHom X₂ Γ) (v : V_Γ)
    (u : (subdirectProj p₁ p₂) ⁻¹' {v}) :
    subdirectFiberIso p₁ p₂ v u = (⟨u.1.1.1, u.2⟩, ⟨u.1.1.2, u.1.2.symm.trans u.2⟩) := rfl

@[simp]
theorem subdirectFiberIso_symm_apply (p₁ : WeakHom X₁ Γ) (p₂ : WeakHom X₂ Γ) (v : V_Γ)
    (xy : (p₁ ⁻¹' {v}) × (p₂ ⁻¹' {v})) :
    ((subdirectFiberIso p₁ p₂ v).symm xy).1.1 = (xy.1.1, xy.2.1) := rfl

private lemma subdirect_fiberEquiv_map {V_X V_Γ : Type*} {X : SimpleGraph V_X}
    {Γ : SimpleGraph V_Γ} {p : WeakHom X Γ}
    (hcov : IsCovering (baseLiftGraph X p) Γ p.toBaseLift)
    {v w : V_Γ} (hvw : Γ.Adj v w) {z' : p.toBaseLift ⁻¹' {v}}
    {y : p.toBaseLift ⁻¹' {w}} (hadj : X.Adj z'.1 y.1) :
    y.1 = (hcov.fiberEquivOfAdj hvw z').1 :=
  (congrArg Subtype.val ((hcov.fiberEquivOfAdj_eq_iff hvw (x := z') (y := y)).mpr ⟨hadj, by
    have hz' : p z'.1 = v := z'.2; have hy : p y.1 = w := y.2
    rw [hz', hy]; exact Γ.ne_of_adj hvw⟩)).symm

/-- **Existence of subdirect products for graph bundles**:
if `(X₁, p₁, Γ)` is an `F₁`-graph bundle and `(X₂, p₂, Γ)` is an `F₂`-graph bundle over the same
base `Γ`, then `(subdirectGraph X₁ p₁ X₂ p₂, subdirectProj p₁ p₂, Γ)` is an
`(F₁ □ F₂)`-graph bundle. -/
theorem isGraphBundle_subdirectGraph {p₁ : WeakHom X₁ Γ} {p₂ : WeakHom X₂ Γ}
    (hB₁ : IsGraphBundle F₁ X₁ Γ p₁) (hB₂ : IsGraphBundle F₂ X₂ Γ p₂) :
    IsGraphBundle (F₁ □ F₂) (subdirectGraph X₁ p₁ X₂ p₂) Γ (subdirectProj p₁ p₂) := by
  have hsurj : Function.Surjective (subdirectProj p₁ p₂) := fun v ↦
    let ⟨x, hx⟩ := hB₁.surjective v; let ⟨y, hy⟩ := hB₂.surjective v
    ⟨⟨(x, y), hx.trans hy.symm⟩, hx⟩
  have hfib : ∀ v : V_Γ, Nonempty ((subdirectProj p₁ p₂).fiberGraph v ≃g (F₁ □ F₂)) := fun v ↦
    let ⟨e₁⟩ := hB₁.nonempty_fiberIso v; let ⟨e₂⟩ := hB₂.nonempty_fiberIso v
    ⟨(subdirectFiberIso p₁ p₂ v).trans (boxProdCongr e₁ e₂)⟩
  have hcov : IsCovering (baseLiftGraph (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂))
      Γ (subdirectProj p₁ p₂).toBaseLift := by
    rw [isCovering_iff]
    refine ⟨hsurj, (subdirectProj p₁ p₂).preservesEdges_toBaseLift, fun u w huw ↦ ?_⟩
    rw [WeakHom.toBaseLift_apply, subdirectProj_apply] at huw
    have huw₂ : Γ.Adj (p₂ u.1.2) w := by rw [← u.2]; exact huw
    obtain ⟨x', ⟨hxadj, hxp⟩, hxuniq⟩ := hB₁.isCovering.existsUnique_adj_lift u.1.1 w huw
    obtain ⟨y', ⟨hyadj, hyp⟩, hyuniq⟩ := hB₂.isCovering.existsUnique_adj_lift u.1.2 w huw₂
    have hpx' : p₁ x' = w := hxp; have hpy' : p₂ y' = w := hyp
    refine ⟨⟨(x', y'), hpx'.trans hpy'.symm⟩,
      ⟨⟨(subdirectGraph_adj_iff_cases X₁ p₁ X₂ p₂ _ _).mpr
          (Or.inr (Or.inr ⟨hxadj.1, hyadj.1, by rw [hpx']; exact huw⟩)),
        by rw [subdirectProj_apply, subdirectProj_apply, hpx']; exact Γ.ne_of_adj huw⟩, hpx'⟩,
      fun z ⟨hzadj, hzp⟩ ↦ ?_⟩
    have hzw₁ : p₁ z.1.1 = w := hzp; have hzw₂ : p₂ z.1.2 = w := z.2.symm.trans hzw₁
    rw [baseLiftGraph_adj, subdirectGraph_adj_iff_cases, subdirectProj_apply,
      subdirectProj_apply] at hzadj
    rcases hzadj.1 with ⟨heq, _⟩ | ⟨_, heq⟩ | ⟨hx', hy', _⟩
    · exact absurd (congrArg p₁ heq) hzadj.2
    · exact absurd (u.2.trans ((congrArg p₂ heq).trans z.2.symm)) hzadj.2
    · exact Subtype.ext (Prod.ext
        (hxuniq z.1.1 ⟨⟨hx', by rw [hzw₁]; exact Γ.ne_of_adj huw⟩, hzw₁⟩)
        (hyuniq z.1.2 ⟨⟨hy', by rw [hzw₂, ← u.2]; exact Γ.ne_of_adj huw⟩, hzw₂⟩))
  refine ⟨hsurj, hfib, hcov, fun {v w} hvw a b ↦ ?_⟩
  let mk₁ : (subdirectProj p₁ p₂).toBaseLift ⁻¹' {v} → p₁.toBaseLift ⁻¹' {v} :=
    fun z ↦ ⟨z.1.1.1, z.2⟩
  let mk₂ : (subdirectProj p₁ p₂).toBaseLift ⁻¹' {v} → p₂.toBaseLift ⁻¹' {v} :=
    fun z ↦ ⟨z.1.1.2, z.1.2.symm.trans z.2⟩
  have hdiag : ∀ z : (subdirectProj p₁ p₂).toBaseLift ⁻¹' {v},
      X₁.Adj z.1.1.1 (hcov.fiberEquivOfAdj hvw z).1.1.1 ∧
      X₂.Adj z.1.1.2 (hcov.fiberEquivOfAdj hvw z).1.1.2 := fun z ↦ by
    have hadj := hcov.adj_fiberEquivOfAdj hvw z
    rw [baseLiftGraph_adj, subdirectGraph_adj_iff_cases, subdirectProj_apply,
      subdirectProj_apply] at hadj
    rcases hadj.1 with ⟨heq, _⟩ | ⟨_, heq⟩ | ⟨hx, hy, _⟩
    · exact absurd (congrArg p₁ heq) hadj.2
    · exact absurd (z.1.2.trans ((congrArg p₂ heq).trans
        (hcov.fiberEquivOfAdj hvw z).1.2.symm)) hadj.2
    · exact ⟨hx, hy⟩
  have hmap₁ : ∀ z, (hcov.fiberEquivOfAdj hvw z).1.1.1 =
      (hB₁.isCovering.fiberEquivOfAdj hvw (mk₁ z)).1 := fun z ↦
    subdirect_fiberEquiv_map hB₁.isCovering hvw (z' := mk₁ z)
      (y := ⟨_, (hcov.fiberEquivOfAdj hvw z).2⟩) (hdiag z).1
  have hmap₂ : ∀ z, (hcov.fiberEquivOfAdj hvw z).1.1.2 =
      (hB₂.isCovering.fiberEquivOfAdj hvw (mk₂ z)).1 := fun z ↦
    subdirect_fiberEquiv_map hB₂.isCovering hvw (z' := mk₂ z)
      (y := ⟨_, (hcov.fiberEquivOfAdj hvw z).1.2.symm.trans (hcov.fiberEquivOfAdj hvw z).2⟩)
      (hdiag z).2
  have hfib_adj : ∀ {u : V_Γ} (x y : (subdirectProj p₁ p₂).toBaseLift ⁻¹' {u}),
      (subdirectGraph X₁ p₁ X₂ p₂).Adj x.1 y.1 ↔
        (x.1.1.1 = y.1.1.1 ∧ X₂.Adj x.1.1.2 y.1.1.2) ∨
        (X₁.Adj x.1.1.1 y.1.1.1 ∧ x.1.1.2 = y.1.1.2) := fun {u} x y ↦ by
    have hx : p₁ x.1.1.1 = u := x.2; have hy : p₁ y.1.1.1 = u := y.2
    rw [subdirectGraph_adj_iff_cases, hx, hy]; simp
  have heq₁ : (hB₁.isCovering.fiberEquivOfAdj hvw (mk₁ a)).1 =
      (hB₁.isCovering.fiberEquivOfAdj hvw (mk₁ b)).1 ↔ a.1.1.1 = b.1.1.1 :=
    (Subtype.ext_iff.symm.trans
      (hB₁.isCovering.fiberEquivOfAdj hvw).injective.eq_iff).trans Subtype.ext_iff
  have heq₂ : (hB₂.isCovering.fiberEquivOfAdj hvw (mk₂ a)).1 =
      (hB₂.isCovering.fiberEquivOfAdj hvw (mk₂ b)).1 ↔ a.1.1.2 = b.1.1.2 :=
    (Subtype.ext_iff.symm.trans
      (hB₂.isCovering.fiberEquivOfAdj hvw).injective.eq_iff).trans Subtype.ext_iff
  rw [hfib_adj a b, hfib_adj (hcov.fiberEquivOfAdj hvw a) (hcov.fiberEquivOfAdj hvw b),
    hmap₁ a, hmap₁ b, hmap₂ a, hmap₂ b,
    ← hB₁.2.2.2 hvw (mk₁ a) (mk₁ b), ← hB₂.2.2.2 hvw (mk₂ a) (mk₂ b), heq₁, heq₂]

/-- Bundled **subdirect product** of two graph bundles `B₁ : GraphBundle Γ F₁` and
`B₂ : GraphBundle Γ F₂` over the same base `Γ`. -/
def GraphBundle.subdirectProd (B₁ : GraphBundle Γ F₁) (B₂ : GraphBundle Γ F₂) :
    GraphBundle Γ (F₁ □ F₂) where
  total := subdirectGraph B₁.total B₁.proj B₂.total B₂.proj
  proj := subdirectProj B₁.proj B₂.proj
  isGraphBundle := isGraphBundle_subdirectGraph B₁.isGraphBundle B₂.isGraphBundle

@[simp]
theorem GraphBundle.subdirectProd_total (B₁ : GraphBundle Γ F₁) (B₂ : GraphBundle Γ F₂) :
    (B₁.subdirectProd B₂).total = subdirectGraph B₁.total B₁.proj B₂.total B₂.proj :=
  rfl

@[simp]
theorem GraphBundle.subdirectProd_proj (B₁ : GraphBundle Γ F₁) (B₂ : GraphBundle Γ F₂) :
    (B₁.subdirectProd B₂).proj = subdirectProj B₁.proj B₂.proj :=
  rfl

end SubdirectBundle

/-! ### 2. Equivalence Invariance and Pullback Commutation -/

section BundleEquivSubdirect

variable {V_X₁ V_X₂ V_Y₁ V_Y₂ V_Γ : Type*} {Γ : SimpleGraph V_Γ}
  {X₁ : SimpleGraph V_X₁} {p₁ : WeakHom X₁ Γ} {Y₁ : SimpleGraph V_Y₁} {q₁ : WeakHom Y₁ Γ}
  {X₂ : SimpleGraph V_X₂} {p₂ : WeakHom X₂ Γ} {Y₂ : SimpleGraph V_Y₂} {q₂ : WeakHom Y₂ Γ}

/-- Subdirect product preserves explicit bundle isomorphisms. -/
def BundleIso.subdirectProd (Φ₁ : BundleIso X₁ p₁ Y₁ q₁) (Φ₂ : BundleIso X₂ p₂ Y₂ q₂) :
    BundleIso (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂)
      (subdirectGraph Y₁ q₁ Y₂ q₂) (subdirectProj q₁ q₂) where
  toIso :=
    { toFun := fun u ↦ ⟨(Φ₁ u.1.1, Φ₂ u.1.2),
        (Φ₁.map_proj u.1.1).trans (u.2.trans (Φ₂.map_proj u.1.2).symm)⟩
      invFun := fun v ↦ ⟨(Φ₁.symm v.1.1, Φ₂.symm v.1.2),
        (Φ₁.symm.map_proj v.1.1).trans (v.2.trans (Φ₂.symm.map_proj v.1.2).symm)⟩
      left_inv := fun u ↦ Subtype.ext (Prod.ext (Φ₁.toIso.left_inv u.1.1)
        (Φ₂.toIso.left_inv u.1.2))
      right_inv := fun v ↦ Subtype.ext (Prod.ext (Φ₁.toIso.right_inv v.1.1)
        (Φ₂.toIso.right_inv v.1.2))
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, subdirectGraph_adj_iff_cases, Φ₁.map_adj_iff,
          Φ₂.map_adj_iff, (EquivLike.injective Φ₁).eq_iff, (EquivLike.injective Φ₂).eq_iff,
          Φ₁.map_proj] }
  proj_comp := fun u ↦ Φ₁.map_proj u.1.1

@[simp]
theorem BundleIso.subdirectProd_apply (Φ₁ : BundleIso X₁ p₁ Y₁ q₁)
    (Φ₂ : BundleIso X₂ p₂ Y₂ q₂) (u : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}) :
    (Φ₁.subdirectProd Φ₂ u).1 = (Φ₁ u.1.1, Φ₂ u.1.2) :=
  rfl

@[simp]
theorem BundleIso.subdirectProd_symm_apply (Φ₁ : BundleIso X₁ p₁ Y₁ q₁)
    (Φ₂ : BundleIso X₂ p₂ Y₂ q₂) (v : {xy : V_Y₁ × V_Y₂ // q₁ xy.1 = q₂ xy.2}) :
    ((Φ₁.subdirectProd Φ₂).symm v).1 = (Φ₁.symm v.1.1, Φ₂.symm v.1.2) :=
  rfl

/-- Subdirect product preserves bundle equivalence. -/
theorem BundleEquiv.subdirectProd (h₁ : BundleEquiv X₁ p₁ Y₁ q₁)
    (h₂ : BundleEquiv X₂ p₂ Y₂ q₂) :
    BundleEquiv (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂)
      (subdirectGraph Y₁ q₁ Y₂ q₂) (subdirectProj q₁ q₂) :=
  let ⟨Φ₁, hΦ₁⟩ := h₁; let ⟨Φ₂, hΦ₂⟩ := h₂
  (BundleIso.subdirectProd ⟨Φ₁, hΦ₁⟩ ⟨Φ₂, hΦ₂⟩).toBundleEquiv

end BundleEquivSubdirect

section PullbackSubdirect

variable {V_X₁ V_X₂ V_Γ V_Γ' : Type*} {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
  (f : WeakHom Γ' Γ) (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
  (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ)

/-- Explicit bundle isomorphism identifying `f^*(X₁ ⊞ X₂)` with `f^* X₁ ⊞ f^* X₂`. -/
def pullbackSubdirectBundleIso :
    BundleIso
      (pullbackGraph f (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂))
      (pullbackProj f (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂))
      (subdirectGraph (pullbackGraph f X₁ p₁) (pullbackProj f X₁ p₁)
        (pullbackGraph f X₂ p₂) (pullbackProj f X₂ p₂))
      (subdirectProj (pullbackProj f X₁ p₁) (pullbackProj f X₂ p₂)) where
  toIso :=
    { toFun := fun u ↦ ⟨(⟨(u.1.1, u.1.2.1.1), u.2⟩, ⟨(u.1.1, u.1.2.1.2),
        u.2.trans u.1.2.2⟩), rfl⟩
      invFun := fun w ↦ ⟨(w.1.1.1.1, ⟨(w.1.1.1.2, w.1.2.1.2),
        w.1.1.2.symm.trans ((congrArg f w.2).trans w.1.2.2)⟩), w.1.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext w.2 rfl)))
      map_rel_iff' := fun {a b} ↦ by
        have ha₁ : f a.1.1 = p₁ a.1.2.1.1 := a.2; have hb₁ : f b.1.1 = p₁ b.1.2.1.1 := b.2
        have ha₂ : f a.1.1 = p₂ a.1.2.1.2 := ha₁.trans a.1.2.2
        have hb₂ : f b.1.1 = p₂ b.1.2.1.2 := hb₁.trans b.1.2.2
        dsimp only [Equiv.coe_fn_mk]; rw [subdirectGraph_adj_iff_cases, pullbackGraph_adj]
        by_cases hvw : a.1.1 = b.1.1
        · have hfeq : f a.1.1 = f b.1.1 := congrArg f hvw
          have hirrf : ¬ Γ.Adj (p₁ a.1.2.1.1) (p₁ b.1.2.1.1) := fun h ↦
            Γ.loopless.irrefl _ (by rw [← ha₁, ← hb₁, hfeq] at h; exact h)
          simp only [hvw, hirrf, pullbackProj_apply, pullbackGraph_adj,
            subdirectGraph_adj_iff_cases, Subtype.ext_iff, Prod.ext_iff,
            Γ'.loopless.irrefl b.1.1, Γ.loopless.irrefl (f b.1.1),
            false_and, and_false, or_false, true_and]
        · have hne₁ : (⟨(a.1.1, a.1.2.1.1), ha₁⟩ : {vx // f vx.1 = p₁ vx.2}) ≠
              ⟨(b.1.1, b.1.2.1.1), hb₁⟩ := fun h ↦ hvw (congrArg (fun z ↦ z.1.1) h)
          have hne₂ : (⟨(a.1.1, a.1.2.1.2), ha₂⟩ : {vx // f vx.1 = p₂ vx.2}) ≠
              ⟨(b.1.1, b.1.2.1.2), hb₂⟩ := fun h ↦ hvw (congrArg (fun z ↦ z.1.1) h)
          simp only [hvw, hne₁, hne₂, pullbackProj_apply, pullbackGraph_adj,
            subdirectGraph_adj_iff_cases, Subtype.ext_iff, Prod.ext_iff,
            false_and, and_false, false_or]
          constructor
          · rintro ⟨h1, h2, hΓ'⟩
            rcases h1 with ⟨_, hfeq₁, hx⟩ | ⟨_, hfadj₁, hx⟩ <;>
              rcases h2 with ⟨_, hfeq₂, hy⟩ | ⟨_, hfadj₂, hy⟩
            · exact Or.inl ⟨hΓ', hfeq₁, hx, hy⟩
            · exact absurd hfadj₂ (by rw [hfeq₁]; exact Γ.loopless.irrefl _)
            · exact absurd hfadj₁ (by rw [hfeq₂]; exact Γ.loopless.irrefl _)
            · exact Or.inr ⟨hΓ', hfadj₁,
                Or.inr (Or.inr ⟨hx, hy, by rw [← ha₁, ← hb₁]; exact hfadj₁⟩)⟩
          · rintro (⟨hΓ', hfeq, hx, hy⟩ | ⟨hΓ', hfadj, hsub⟩)
            · exact ⟨Or.inl ⟨hΓ', hfeq, hx⟩, Or.inl ⟨hΓ', hfeq, hy⟩, hΓ'⟩
            · rcases hsub with ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hx, hy, _⟩
              · exact absurd (ha₁.trans ((congrArg p₁ hx).trans hb₁.symm)) (Γ.ne_of_adj hfadj)
              · exact absurd (ha₂.trans ((congrArg p₂ hy).trans hb₂.symm)) (Γ.ne_of_adj hfadj)
              · exact ⟨Or.inr ⟨hΓ', hfadj, hx⟩, Or.inr ⟨hΓ', hfadj, hy⟩, hΓ'⟩ }
  proj_comp := fun _ ↦ rfl

theorem pullbackSubdirectBundleIso_apply
    (u : {vx : V_Γ' × {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2} //
      f vx.1 = subdirectProj p₁ p₂ vx.2}) :
    (pullbackSubdirectBundleIso f X₁ p₁ X₂ p₂ u).1 =
      (⟨(u.1.1, u.1.2.1.1), u.2⟩, ⟨(u.1.1, u.1.2.1.2), u.2.trans u.1.2.2⟩) :=
  rfl

theorem pullbackSubdirectBundleIso_symm_apply
    (w : {xy : {vx₁ : V_Γ' × V_X₁ // f vx₁.1 = p₁ vx₁.2} ×
        {vx₂ : V_Γ' × V_X₂ // f vx₂.1 = p₂ vx₂.2} //
      pullbackProj f X₁ p₁ xy.1 = pullbackProj f X₂ p₂ xy.2}) :
    ((pullbackSubdirectBundleIso f X₁ p₁ X₂ p₂).symm w).1 =
      (w.1.1.1.1, ⟨(w.1.1.1.2, w.1.2.1.2),
        w.1.1.2.symm.trans ((congrArg f w.2).trans w.1.2.2)⟩) :=
  rfl

/-- Pullback commutes with the subdirect product up to bundle equivalence:
`f^*(X₁ ⊞ X₂)` is bundle-equivalent to `f^* X₁ ⊞ f^* X₂`. -/
theorem pullback_subdirect_bundleEquiv :
    BundleEquiv
      (pullbackGraph f (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂))
      (pullbackProj f (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂))
      (subdirectGraph (pullbackGraph f X₁ p₁) (pullbackProj f X₁ p₁)
        (pullbackGraph f X₂ p₂) (pullbackProj f X₂ p₂))
      (subdirectProj (pullbackProj f X₁ p₁) (pullbackProj f X₂ p₂)) :=
  (pullbackSubdirectBundleIso f X₁ p₁ X₂ p₂).toBundleEquiv

end PullbackSubdirect

/-! ### 3. Universal Property, Sharpness Counterexample, and Sections -/

section SubdirectUniversal

variable {V_X₁ V_X₂ V_Γ V_Y : Type*} {X₁ : SimpleGraph V_X₁} {X₂ : SimpleGraph V_X₂}
  {Γ : SimpleGraph V_Γ} {Y : SimpleGraph V_Y} {p₁ : WeakHom X₁ Γ} {p₂ : WeakHom X₂ Γ}
  (α₁ : WeakHom Y X₁) (α₂ : WeakHom Y X₂)
  (hcomm : p₁.comp α₁ = p₂.comp α₂) (hpres : (p₁.comp α₁).PreservesEdges)

/-- **Universal property of the subdirect product**: given weak
morphisms `α₁ : WeakHom Y X₁` and `α₂ : WeakHom Y X₂` with `p₁.comp α₁ = p₂.comp α₂` and
`(p₁.comp α₁).PreservesEdges`, there is a weak morphism
`subdirectUniversal α₁ α₂ hcomm hpres : WeakHom Y (subdirectGraph X₁ p₁ X₂ p₂)` sending
`y ↦ (α₁ y, α₂ y)`. -/
def subdirectUniversal : WeakHom Y (subdirectGraph X₁ p₁ X₂ p₂) where
  toFun y := ⟨(α₁ y, α₂ y), DFunLike.congr_fun hcomm y⟩
  map_adj_or_eq' {y z} hyz := by
    have hΓ : Γ.Adj (p₁ (α₁ y)) (p₁ (α₁ z)) := hpres hyz
    have hΓ' : Γ.Adj (p₂ (α₂ y)) (p₂ (α₂ z)) := by
      have hy := DFunLike.congr_fun hcomm y; have hz := DFunLike.congr_fun hcomm z
      simp only [WeakHom.comp_apply] at hy hz; rw [← hy, ← hz]; exact hΓ
    have h₁ : X₁.Adj (α₁ y) (α₁ z) :=
      (α₁.map_adj_or_eq hyz).resolve_left fun h ↦ Γ.loopless.irrefl _ (by rw [h] at hΓ; exact hΓ)
    have h₂ : X₂.Adj (α₂ y) (α₂ z) :=
      (α₂.map_adj_or_eq hyz).resolve_left fun h ↦ Γ.loopless.irrefl _ (by rw [h] at hΓ'; exact hΓ')
    exact Or.inr ((subdirectGraph_adj_iff_cases X₁ p₁ X₂ p₂ _ _).mpr (Or.inr (Or.inr ⟨h₁, h₂, hΓ⟩)))

/-- Definitional expansion of `subdirectUniversal`. -/
theorem subdirectUniversal_def (y : V_Y) :
    (subdirectUniversal α₁ α₂ hcomm hpres y).1 = (α₁ y, α₂ y) := rfl

@[simp, grind =]
theorem subdirectUniversal_apply (y : V_Y) :
    (subdirectUniversal α₁ α₂ hcomm hpres y).1 = (α₁ y, α₂ y) := rfl

/-- The universal map `subdirectUniversal α₁ α₂ hcomm hpres` preserves edges. -/
theorem preservesEdges_subdirectUniversal :
    (subdirectUniversal α₁ α₂ hcomm hpres).PreservesEdges := fun {y z} hyz ↦
  ((subdirectUniversal α₁ α₂ hcomm hpres).map_adj_or_eq hyz).resolve_left fun heq ↦
    Γ.loopless.irrefl _ (by
      have hΓ : Γ.Adj (p₁ (α₁ y)) (p₁ (α₁ z)) := hpres hyz
      have h1 : α₁ y = α₁ z := congrArg (fun w ↦ w.1.1) heq
      rw [h1] at hΓ; exact hΓ)

@[simp]
theorem subdirectProjFst_comp_subdirectUniversal :
    (subdirectProjFst p₁ p₂).comp (subdirectUniversal α₁ α₂ hcomm hpres) = α₁ :=
  WeakHom.ext fun _ ↦ rfl

@[simp]
theorem subdirectProjSnd_comp_subdirectUniversal :
    (subdirectProjSnd p₁ p₂).comp (subdirectUniversal α₁ α₂ hcomm hpres) = α₂ :=
  WeakHom.ext fun _ ↦ rfl

@[simp]
theorem subdirectProj_comp_subdirectUniversal :
    (subdirectProj p₁ p₂).comp (subdirectUniversal α₁ α₂ hcomm hpres) = p₁.comp α₁ :=
  WeakHom.ext fun _ ↦ rfl

/-- Uniqueness in the universal property of the subdirect product. -/
theorem eq_subdirectUniversal (β : WeakHom Y (subdirectGraph X₁ p₁ X₂ p₂))
    (h₁ : (subdirectProjFst p₁ p₂).comp β = α₁) (h₂ : (subdirectProjSnd p₁ p₂).comp β = α₂) :
    β = subdirectUniversal α₁ α₂ hcomm hpres :=
  WeakHom.ext fun y ↦ Subtype.ext (Prod.ext (DFunLike.congr_fun h₁ y) (DFunLike.congr_fun h₂ y))

end SubdirectUniversal

section SharpnessAndSections

variable {V_X₁ V_X₂ V_X V_Γ : Type*}
  {X₁ : SimpleGraph V_X₁} {X₂ : SimpleGraph V_X₂} {X : SimpleGraph V_X} {Γ : SimpleGraph V_Γ}

/-- Sharpness counterexample (`main.tex` line 1108): without `(p₁.comp α₁).PreservesEdges`, the
universal lift into `subdirectGraph` need not exist even for genuine `K₂`-graph bundles over
`K₁` (`Γ = completeGraph (Fin 1)`, `X₁ = X₂ = Y = completeGraph (Fin 2)`, `α₁ = α₂ = id`). -/
theorem not_exists_subdirectUniversal_without_preservesEdges :
    let Γ := completeGraph (Fin 1)
    let X := completeGraph (Fin 2)
    let p : WeakHom X Γ := ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl⟩
    let α := WeakHom.id X
    IsGraphBundle X X Γ p ∧ ¬ (p.comp α).PreservesEdges ∧
    ¬ ∃ β : WeakHom X (subdirectGraph X p X p),
        (subdirectProjFst p p).comp β = α ∧ (subdirectProjSnd p p).comp β = α := by
  dsimp only
  let Γ := completeGraph (Fin 1); let X := completeGraph (Fin 2)
  let p : WeakHom X Γ := ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl⟩; let α := WeakHom.id X
  have hB : IsGraphBundle X X Γ p := by
    have hsurj : Function.Surjective p := fun v ↦ ⟨0, Subsingleton.elim _ v⟩
    have hfib : ∀ v : Fin 1, Nonempty (p.fiberGraph v ≃g X) := fun v ↦
      ⟨{ toFun := Subtype.val, invFun := fun x ↦ ⟨x, Subsingleton.elim _ v⟩,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }⟩
    have hcov : IsCovering (baseLiftGraph X p) Γ p.toBaseLift := by
      rw [isCovering_iff]
      refine ⟨hsurj, p.preservesEdges_toBaseLift, fun x u hxu ↦ ?_⟩
      rw [Subsingleton.elim (p.toBaseLift x) u] at hxu; exact absurd hxu (Γ.loopless.irrefl u)
    exact ⟨hsurj, hfib, hcov,
      fun {v w} hvw ↦ absurd (Subsingleton.elim v w ▸ hvw) (Γ.loopless.irrefl w)⟩
  refine ⟨hB, fun hp ↦ Γ.loopless.irrefl 0 (hp (by decide : X.Adj 0 1)), ?_⟩
  rintro ⟨β, h₁, h₂⟩
  have hβ0 : (β 0).1 = (0, 0) := Prod.ext (DFunLike.congr_fun h₁ 0) (DFunLike.congr_fun h₂ 0)
  have hβ1 : (β 1).1 = (1, 1) := Prod.ext (DFunLike.congr_fun h₁ 1) (DFunLike.congr_fun h₂ 1)
  rcases β.map_adj_or_eq (by decide : X.Adj 0 1) with heq | hadj
  · exact (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1))
      (hβ0.symm.trans ((congrArg Subtype.val heq).trans hβ1))
  · rw [subdirectGraph_adj_iff_cases] at hadj
    rcases hadj with ⟨hxy, _⟩ | ⟨_, hxy⟩ | ⟨_, _, hΓ⟩
    · simp [hβ0, hβ1] at hxy
    · simp [hβ0, hβ1] at hxy
    · exact Γ.loopless.irrefl 0 hΓ

/-- A **section** of `p : WeakHom X Γ` over a subgraph `S : Γ.Subgraph` is a weak morphism
`β : WeakHom S.coe X` satisfying `p.comp β = WeakHom.ofHom S.hom`. -/
def IsSection (p : WeakHom X Γ) (S : Γ.Subgraph) (β : WeakHom S.coe X) : Prop :=
  p.comp β = WeakHom.ofHom S.hom

/-- Definitional expansion of `IsSection`. -/
theorem isSection_def (p : WeakHom X Γ) (S : Γ.Subgraph) (β : WeakHom S.coe X) :
    IsSection p S β = (p.comp β = WeakHom.ofHom S.hom) := rfl

@[simp, grind =]
theorem isSection_iff (p : WeakHom X Γ) (S : Γ.Subgraph)
    (β : WeakHom S.coe X) : IsSection p S β ↔ p.comp β = WeakHom.ofHom S.hom := Iff.rfl

/-- Every section `β` of `p : WeakHom X Γ` over `S : Γ.Subgraph` preserves edges. -/
theorem IsSection.preservesEdges {p : WeakHom X Γ} {S : Γ.Subgraph} {β : WeakHom S.coe X}
    (h : IsSection p S β) : β.PreservesEdges := fun {u v} huv ↦
  (β.map_adj_or_eq huv).resolve_left fun heq ↦ (S.adj_sub huv).ne <| by
    have hu := DFunLike.congr_fun h u; have hv := DFunLike.congr_fun h v
    simp only [WeakHom.comp_apply, WeakHom.ofHom_apply, Subgraph.hom_apply] at hu hv
    rw [← hu, ← hv, heq]

/-- For any section `β` of `p` over `S`, the composition `p.comp β` preserves edges. -/
theorem IsSection.comp_preservesEdges {p : WeakHom X Γ} {S : Γ.Subgraph} {β : WeakHom S.coe X}
    (h : IsSection p S β) : (p.comp β).PreservesEdges := by
  rw [isSection_def] at h; rw [h]; exact WeakHom.preservesEdges_ofHom S.hom

/-- A **global section** of `p : WeakHom X Γ` is a weak morphism `β : WeakHom Γ X` satisfying
`p.comp β = WeakHom.id Γ`. -/
def IsGlobalSection (p : WeakHom X Γ) (β : WeakHom Γ X) : Prop := p.comp β = WeakHom.id Γ

/-- Definitional expansion of `IsGlobalSection`. -/
theorem isGlobalSection_def (p : WeakHom X Γ) (β : WeakHom Γ X) :
    IsGlobalSection p β = (p.comp β = WeakHom.id Γ) := rfl

@[simp, grind =]
theorem isGlobalSection_iff (p : WeakHom X Γ) (β : WeakHom Γ X) :
    IsGlobalSection p β ↔ p.comp β = WeakHom.id Γ := Iff.rfl

/-- Every global section `β` of `p : WeakHom X Γ` preserves edges. -/
theorem IsGlobalSection.preservesEdges {p : WeakHom X Γ} {β : WeakHom Γ X}
    (h : IsGlobalSection p β) : β.PreservesEdges := fun {u v} huv ↦
  (β.map_adj_or_eq huv).resolve_left fun heq ↦ Γ.ne_of_adj huv <| by
    have hu := DFunLike.congr_fun h u; have hv := DFunLike.congr_fun h v
    simp only [WeakHom.comp_apply, WeakHom.id_apply] at hu hv; rw [← hu, ← hv, heq]

/-- For any global section `β` of `p`, the composition `p.comp β` preserves edges. -/
theorem IsGlobalSection.comp_preservesEdges {p : WeakHom X Γ} {β : WeakHom Γ X}
    (h : IsGlobalSection p β) : (p.comp β).PreservesEdges := by
  rw [isGlobalSection_def] at h; rw [h]; exact WeakHom.preservesEdges_id Γ

/-- The subdirect universal lift of two sections `α₁, α₂` over `S` is a section of
`subdirectProj p₁ p₂` over `S`. -/
theorem isSection_subdirectUniversal {p₁ : WeakHom X₁ Γ} {p₂ : WeakHom X₂ Γ}
    {S : Γ.Subgraph} {α₁ : WeakHom S.coe X₁} {α₂ : WeakHom S.coe X₂}
    (h₁ : IsSection p₁ S α₁) (h₂ : IsSection p₂ S α₂) :
    IsSection (subdirectProj p₁ p₂) S
      (subdirectUniversal α₁ α₂ (h₁.trans h₂.symm) h₁.comp_preservesEdges) :=
  WeakHom.ext fun u ↦ DFunLike.congr_fun h₁ u

/-- The subdirect universal lift of two global sections `α₁, α₂` is a global section of
`subdirectProj p₁ p₂`. -/
theorem isGlobalSection_subdirectUniversal {p₁ : WeakHom X₁ Γ} {p₂ : WeakHom X₂ Γ}
    {α₁ : WeakHom Γ X₁} {α₂ : WeakHom Γ X₂}
    (h₁ : IsGlobalSection p₁ α₁) (h₂ : IsGlobalSection p₂ α₂) :
    IsGlobalSection (subdirectProj p₁ p₂)
      (subdirectUniversal α₁ α₂ (h₁.trans h₂.symm) h₁.comp_preservesEdges) :=
  WeakHom.ext fun v ↦ DFunLike.congr_fun h₁ v

/-- Non-vacuity witness for `isGlobalSection_subdirectUniversal` on trivial `K₂`-bundles. -/
theorem isGlobalSection_subdirect_triv_witness :
    let Γ := cycleGraph 3; let K₂ := completeGraph (Fin 2); let p := trivProj Γ K₂
    let α₁ : WeakHom Γ (Γ □ K₂) := ⟨fun v ↦ (v, 0), fun h ↦ Or.inr (Or.inl ⟨h, rfl⟩)⟩
    let α₂ : WeakHom Γ (Γ □ K₂) := ⟨fun v ↦ (v, 1), fun h ↦ Or.inr (Or.inl ⟨h, rfl⟩)⟩
    IsGlobalSection p α₁ ∧ IsGlobalSection p α₂ ∧
      IsGlobalSection (subdirectProj p p)
        (subdirectUniversal α₁ α₂ (WeakHom.ext fun _ ↦ rfl) (WeakHom.preservesEdges_id Γ)) :=
  ⟨WeakHom.ext fun _ ↦ rfl, WeakHom.ext fun _ ↦ rfl,
   isGlobalSection_subdirectUniversal (WeakHom.ext fun _ ↦ rfl) (WeakHom.ext fun _ ↦ rfl)⟩

end SharpnessAndSections

end Papers.arxiv_2507_14530
