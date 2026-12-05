module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengming Bai, Li Guo, Yunhe Sheng, You
   Wang, "Braided dynamical groups, the dynamical Yang-Baxter equation and related structures",
   arXiv:2509.21708 (v1), https://arxiv.org/abs/2509.21708v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_21708.Groupoids

/-!
# Braided Groupoids and Quiver-Theoretical Yang-Baxter Solutions

This module formalizes the second half of Section 2.3 of Bai, Guo, Sheng, and Wang
(`arXiv:2509.21708v1`): matched pairs of groupoids induced by matched pairs of dynamical groups,
braided groupoids, quiver-theoretical solutions of the Yang-Baxter equation (`BraidedQuiver Λ`),
Andruskiewitsch's theorem on braided groupoids, Matsumoto–Shimizu's embedding
`Br(DSet_Λ) ⥤ Br(Quiv_Λ)`, and the commutative square relating braided dynamical groups, braided
groupoids, braided dynamical sets, and braided quivers.

## Main declarations

- `matchedPairDynGroupSigma`, `dynGroupToGroupoid_double_homEquiv`, `matchedPairDynGroupToGroupoid`,
  `dynGroupToGroupoid_double_iso`: Proposition 2.32 (`mp-groupoid-double`).
- `BraidedGroupoid`, `braidedDynGroupToBraidedGroupoid`: Definition 2.33 and Theorem 2.34
  (`braided-d-group-braided-gpd`).
- `quiverYBE12`, `quiverYBE23`, `SatisfiesQuiverYBE`, `IsQuiverYBESolution`,
  `IsNondegenerateQuiverYBE`, `BraidedQuiver`, `BraidedQuiverHom`, `instCategoryBraidedQuiver`:
  Definition 2.35 (quiver-theoretical solutions of the YBE and `Br(Quiv_Λ)`).
- `BraidedGroupoid.isNondegenerateQuiverYBE`, `BraidedGroupoid.toBraidedQuiver`: Theorem 2.37
  (`QYBE`).
- `functorBrQ`, `functorBrQ_fullyFaithful`: Theorem 2.38 (`br-dset-br-quiver`).
- `braidedDynGroup_isNondegenerateQuiverYBE`, `braidedDynGroup_toBraidedQuiver_comm`: Corollary
  2.39 (`c:twoconst`).

## Source correspondence

- `DynGpYBE-final.tex` (`arXiv:2509.21708v1`): Section 2.3 (lines 1052–1154, including
  `mp-groupoid-double`, `mp-mp-groupoid`, `braided-d-group-braided-gpd`, `braided-braided-groupoid`,
  `QYBE`, `br-dset-br-quiver`, and `c:twoconst`).
-/

@[expose] public section

namespace Papers.arxiv_2509_21708

open CategoryTheory

universe u v w

/-! ### Matched pairs of groupoids from dynamical groups (Proposition `mp-groupoid-double`) -/

/-- The quiver map `σ̂` of equation `mp-mp-groupoid` (lines 1056–1057) associated to a matched pair
`M` of dynamical groups `(G, H, σ)`. -/
def matchedPairDynGroupSigma {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) {l ν : Λ}
    (p : Σ μ : Λ, (dynGroupToGroupoid G).toCategory.Hom l μ ×
      (dynGroupToGroupoid H).toCategory.Hom μ ν) :
    Σ m : Λ, (dynGroupToGroupoid H).toCategory.Hom l m ×
      (dynGroupToGroupoid G).toCategory.Hom m ν :=
  ⟨H.phi l (M.actL l p.2.1.1 p.2.2.1),
    ⟨M.actL l p.2.1.1 p.2.2.1, rfl⟩,
    ⟨M.actR l p.2.1.1 p.2.2.1, by rw [M.isMatchedPair.map_phi, p.2.1.2, p.2.2.2]⟩⟩

/-- Canonical fiberwise bijection between the vacant double hom-sets of `(Q(G), Q(H))` and the
hom-sets of `Q(H ⋈ G)`. -/
def dynGroupToGroupoid_double_homEquiv {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) (l ν : Λ) :
    VacantDoubleHom (dynGroupToGroupoid G) (dynGroupToGroupoid H) l ν ≃
      (dynGroupToGroupoid M.doubleDynGroup).toCategory.Hom l ν where
  toFun := fun ⟨_, ⟨x, hx⟩, ⟨a, ha⟩⟩ ↦ ⟨(x, a), by change G.phi (H.phi l x) a = ν; rw [hx, ha]⟩
  invFun := fun ⟨(x, a), h⟩ ↦ ⟨H.phi l x, ⟨x, rfl⟩, ⟨a, h⟩⟩
  left_inv := by rintro ⟨y, ⟨x, rfl⟩, ⟨a, ha⟩⟩; rfl
  right_inv := by rintro ⟨⟨x, a⟩, h⟩; rfl

/-- `dynGroupToGroupoid_double_homEquiv` preserves identity morphisms. -/
lemma dynGroupToGroupoid_double_homEquiv_id {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) (l : Λ) :
    dynGroupToGroupoid_double_homEquiv M l l
        (vacantDoubleId (dynGroupToGroupoid G) (dynGroupToGroupoid H) l) =
      (dynGroupToGroupoid M.doubleDynGroup).id l := rfl

/-- `dynGroupToGroupoid_double_homEquiv` preserves composition, showing `Q(H) ⋈ Q(G) ≅ Q(H ⋈ G)`.
-/
lemma dynGroupToGroupoid_double_homEquiv_comp {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) {l μ ν : Λ}
    (f : VacantDoubleHom (dynGroupToGroupoid G) (dynGroupToGroupoid H) l μ)
    (g : VacantDoubleHom (dynGroupToGroupoid G) (dynGroupToGroupoid H) μ ν) :
    dynGroupToGroupoid_double_homEquiv M l ν
        (vacantDoubleComp (dynGroupToGroupoid G) (dynGroupToGroupoid H)
          (matchedPairDynGroupSigma M) f g) =
      (dynGroupToGroupoid M.doubleDynGroup).comp
        (dynGroupToGroupoid_double_homEquiv M l μ f)
        (dynGroupToGroupoid_double_homEquiv M μ ν g) := by
  rcases f with ⟨y₁, ⟨x, rfl⟩, ⟨a, ha⟩⟩
  rcases g with ⟨y₂, ⟨y, hy⟩, ⟨b, hb⟩⟩
  apply Subtype.ext
  change (H.mul l x (M.actL (H.phi l x) a y),
    G.mul (H.phi (H.phi l x) (M.actL (H.phi l x) a y))
      (M.actR (H.phi l x) a y) b) =
    doubleMul G H M.actL M.actR l (x, a) (y, b)
  simp only [doubleMul_apply, H.phi_mul]

/-- Proposition 2.32 (`mp-groupoid-double`): A matched pair `M` of dynamical groups `(G, H, σ)`
induces a matched pair of groupoids `(Q(G), Q(H), σ̂)`, proved via the isomorphism
`Q(H) ⋈ Q(G) ≅ Q(H ⋈ G)` and Proposition 2.31. -/
theorem matchedPairDynGroup_isMatchedPair {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) :
    IsMatchedPairGroupoid (dynGroupToGroupoid G) (dynGroupToGroupoid H)
      (matchedPairDynGroupSigma M) := by
  rw [isMatchedPairGroupoid_iff_vacantDouble]
  let D := dynGroupToGroupoid M.doubleDynGroup
  let e := dynGroupToGroupoid_double_homEquiv M
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y f
    apply (e x y).injective
    rw [dynGroupToGroupoid_double_homEquiv_comp, dynGroupToGroupoid_double_homEquiv_id, D.id_comp]
  · intro x y f
    apply (e x y).injective
    rw [dynGroupToGroupoid_double_homEquiv_comp, dynGroupToGroupoid_double_homEquiv_id, D.comp_id]
  · intro w x y z f g h
    apply (e w z).injective
    dsimp only [e]
    simp only [dynGroupToGroupoid_double_homEquiv_comp]
    exact D.assoc _ _ _
  · intro x y f
    refine ⟨(e y x).symm (D.inv (e x y f)), ?_, ?_⟩
    · apply (e x x).injective
      rw [dynGroupToGroupoid_double_homEquiv_comp, Equiv.apply_symm_apply, D.comp_inv,
        dynGroupToGroupoid_double_homEquiv_id]
    · apply (e y y).injective
      rw [dynGroupToGroupoid_double_homEquiv_comp, Equiv.apply_symm_apply, D.inv_comp,
        dynGroupToGroupoid_double_homEquiv_id]

/-- Bundled matched pair of groupoids `(Q(G), Q(H), σ̂)` from Proposition 2.32. -/
def matchedPairDynGroupToGroupoid {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) :
    MatchedPairGroupoid (dynGroupToGroupoid G) (dynGroupToGroupoid H) where
  sigma := matchedPairDynGroupSigma M
  isMatchedPair := matchedPairDynGroup_isMatchedPair M

/-- Explicit groupoid isomorphism `Q(H) ⋈ Q(G) ≃ Q(H ⋈ G)` (identity on objects, bijection on
hom-sets preserving identities and composition). -/
def dynGroupToGroupoid_double_iso {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) :
    ∀ l ν : Λ,
      (vacantDoubleGroupoid (matchedPairDynGroupToGroupoid M)).toCategory.Hom l ν ≃
        (dynGroupToGroupoid M.doubleDynGroup).toCategory.Hom l ν :=
  dynGroupToGroupoid_double_homEquiv M

/-! ### Braided groupoids, QYBE (Def. 2.33, Thm. 2.34, Def. 2.35, Thms. 2.37–2.38, Cor. 2.39) -/

/-- Definition 2.33 (Andruskiewitsch, Matsumoto–Shimizu): A braided groupoid `(G, σ)` over `M` is
a groupoid `G` together with a matched pair structure `(G, G, σ)` satisfying
`(γ ⇀ δ) ⋆ (γ ↼ δ) = γ ⋆ δ` for all composable arrows `γ, δ`. -/
structure BraidedGroupoid (M : Type w) : Type (max w (v + 1)) where
  /-- The underlying groupoid structure on `M`. -/
  toGroupoid : Groupoid.{v} M
  /-- The braiding quiver map `σ : G_β ×_α G → G_β ×_α G`. -/
  sigma : ∀ {x z : M},
    (Σ y : M, toGroupoid.toCategory.Hom x y × toGroupoid.toCategory.Hom y z) →
      (Σ m : M, toGroupoid.toCategory.Hom x m × toGroupoid.toCategory.Hom m z)
  /-- Matched pair axioms for `(G, G, σ)`. -/
  isMatchedPair : IsMatchedPairGroupoid toGroupoid toGroupoid sigma
  /-- Braiding compatibility `(γ ⇀ δ) ⋆ (γ ↼ δ) = γ ⋆ δ`. -/
  braided_compat : ∀ {x y z : M}
      (γ : toGroupoid.toCategory.Hom x y) (δ : toGroupoid.toCategory.Hom y z),
    let p := sigma ⟨y, γ, δ⟩
    toGroupoid.comp p.2.1 p.2.2 = toGroupoid.comp γ δ

namespace BraidedGroupoid

/-- View the underlying quiver of a braided groupoid as an object of `QuivOver M`. -/
abbrev toQuivOver {M : Type w} (G : BraidedGroupoid.{v} M) : QuivOver.{v} M :=
  ⟨G.toGroupoid.toQuiver⟩

/-- View a braided groupoid as a matched pair of `G.toGroupoid` with itself. -/
def toMatchedPair {M : Type w} (G : BraidedGroupoid.{v} M) :
    MatchedPairGroupoid G.toGroupoid G.toGroupoid where
  sigma := G.sigma
  isMatchedPair := G.isMatchedPair

end BraidedGroupoid

/-- Theorem 2.34 (`braided-d-group-braided-gpd`): Every braided dynamical group `(G, σ)` induces
a braided groupoid `(Q(G), σ̂)` with `σ̂` given by equation `braided-braided-groupoid`. -/
def braidedDynGroupToBraidedGroupoid {Λ : Type w} (G : BraidedDynGroup.{u} Λ) :
    BraidedGroupoid.{u} Λ where
  toGroupoid := dynGroupToGroupoid G.toDynGroup
  sigma := matchedPairDynGroupSigma G.toMatchedPair
  isMatchedPair := matchedPairDynGroup_isMatchedPair G.toMatchedPair
  braided_compat {l _ _} γ δ := Subtype.ext (G.braided_compat l γ.1 δ.1)

/-- The map `R₁₂ = R × id_A` acting on composable triples in a quiver `A` over `Λ`. -/
def quiverYBE12 {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z))
    {x z : Λ} (t : Σ y w : Λ, A.Hom x y × A.Hom y w × A.Hom w z) :
    Σ y w : Λ, A.Hom x y × A.Hom y w × A.Hom w z :=
  let p := R ⟨t.1, t.2.2.1, t.2.2.2.1⟩
  ⟨p.1, t.2.1, p.2.1, p.2.2, t.2.2.2.2⟩

/-- The map `R₂₃ = id_A × R` acting on composable triples in a quiver `A` over `Λ`. -/
def quiverYBE23 {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z))
    {x z : Λ} (t : Σ y w : Λ, A.Hom x y × A.Hom y w × A.Hom w z) :
    Σ y w : Λ, A.Hom x y × A.Hom y w × A.Hom w z :=
  let p := R ⟨t.2.1, t.2.2.2.1, t.2.2.2.2⟩
  ⟨t.1, p.1, t.2.2.1, p.2.1, p.2.2⟩

/-- The quiver-theoretical Yang-Baxter equation `R₁₂ ∘ R₂₃ ∘ R₁₂ = R₂₃ ∘ R₁₂ ∘ R₂₃` on composable
triples of a quiver `A` over `Λ` (Definition 2.35). -/
def SatisfiesQuiverYBE {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z)) : Prop :=
  ∀ {x z : Λ} (t : Σ y w : Λ, A.Hom x y × A.Hom y w × A.Hom w z),
    quiverYBE12 A R (quiverYBE23 A R (quiverYBE12 A R t)) =
      quiverYBE23 A R (quiverYBE12 A R (quiverYBE23 A R t))

lemma satisfiesQuiverYBE_def {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z)) :
    SatisfiesQuiverYBE A R =
      (∀ {x z : Λ} (t : Σ y w : Λ, A.Hom x y × A.Hom y w × A.Hom w z),
        quiverYBE12 A R (quiverYBE23 A R (quiverYBE12 A R t)) =
          quiverYBE23 A R (quiverYBE12 A R (quiverYBE23 A R t))) := rfl

@[simp]
lemma satisfiesQuiverYBE_iff {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z)) :
    SatisfiesQuiverYBE A R ↔
      ∀ {x z : Λ} (t : Σ y w : Λ, A.Hom x y × A.Hom y w × A.Hom w z),
        quiverYBE12 A R (quiverYBE23 A R (quiverYBE12 A R t)) =
          quiverYBE23 A R (quiverYBE12 A R (quiverYBE23 A R t)) := Iff.rfl

/-- Definition 2.35 (Andruskiewitsch): A quiver-theoretical solution of the Yang-Baxter equation
on `A` is a quiver isomorphism `R : A_β ×_α A → A_β ×_α A` (fiberwise bijective) satisfying the
quiver YBE. -/
def IsQuiverYBESolution {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z)) : Prop :=
  (∀ x z : Λ, Function.Bijective (R (x := x) (z := z))) ∧ SatisfiesQuiverYBE A R

lemma isQuiverYBESolution_def {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z)) :
    IsQuiverYBESolution A R =
      ((∀ x z : Λ, Function.Bijective (R (x := x) (z := z))) ∧ SatisfiesQuiverYBE A R) := rfl

@[simp]
lemma isQuiverYBESolution_iff {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z)) :
    IsQuiverYBESolution A R ↔
      (∀ x z : Λ, Function.Bijective (R (x := x) (z := z))) ∧ SatisfiesQuiverYBE A R := Iff.rfl

/-- A quiver-theoretical solution of the YBE is non-degenerate if both its left component maps
`(z, δ) ↦ (t(γ ⇀ δ), γ ⇀ δ)` (for fixed `γ : x ⟶ y`) and its right component maps
`(x, γ) ↦ (α(γ ↼ δ), γ ↼ δ)` (for fixed `δ : y ⟶ z`) are bijective. -/
def IsNondegenerateQuiverYBE {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z)) : Prop :=
  IsQuiverYBESolution A R ∧
    (∀ {x y : Λ} (γ : A.Hom x y),
      Function.Bijective
        (fun p : Σ z : Λ, A.Hom y z ↦
          (⟨(R ⟨y, γ, p.2⟩).1, (R ⟨y, γ, p.2⟩).2.1⟩ : Σ m : Λ, A.Hom x m))) ∧
    (∀ {y z : Λ} (δ : A.Hom y z),
      Function.Bijective
        (fun p : Σ x : Λ, A.Hom x y ↦
          (⟨(R ⟨y, p.2, δ⟩).1, (R ⟨y, p.2, δ⟩).2.2⟩ : Σ m : Λ, A.Hom m z)))

lemma isNondegenerateQuiverYBE_def {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z)) :
    IsNondegenerateQuiverYBE A R =
      (IsQuiverYBESolution A R ∧
        (∀ {x y : Λ} (γ : A.Hom x y),
          Function.Bijective
            (fun p : Σ z : Λ, A.Hom y z ↦
              (⟨(R ⟨y, γ, p.2⟩).1, (R ⟨y, γ, p.2⟩).2.1⟩ : Σ m : Λ, A.Hom x m))) ∧
        (∀ {y z : Λ} (δ : A.Hom y z),
          Function.Bijective
            (fun p : Σ x : Λ, A.Hom x y ↦
              (⟨(R ⟨y, p.2, δ⟩).1, (R ⟨y, p.2, δ⟩).2.2⟩ : Σ m : Λ, A.Hom m z)))) := rfl

@[simp]
lemma isNondegenerateQuiverYBE_iff {Λ : Type w} (A : QuivOver.{u} Λ)
    (R : ∀ {x z : Λ},
      (Σ y : Λ, A.Hom x y × A.Hom y z) → (Σ y : Λ, A.Hom x y × A.Hom y z)) :
    IsNondegenerateQuiverYBE A R ↔
      IsQuiverYBESolution A R ∧
        (∀ {x y : Λ} (γ : A.Hom x y),
          Function.Bijective
            (fun p : Σ z : Λ, A.Hom y z ↦
              (⟨(R ⟨y, γ, p.2⟩).1, (R ⟨y, γ, p.2⟩).2.1⟩ : Σ m : Λ, A.Hom x m))) ∧
        (∀ {y z : Λ} (δ : A.Hom y z),
          Function.Bijective
            (fun p : Σ x : Λ, A.Hom x y ↦
              (⟨(R ⟨y, p.2, δ⟩).1, (R ⟨y, p.2, δ⟩).2.2⟩ : Σ m : Λ, A.Hom m z))) := Iff.rfl

/-- A braided quiver `(A, R)` over `Λ` consists of a quiver `A` over `Λ` equipped with a
quiver-theoretical solution `R` of the Yang-Baxter equation (Definition 2.35). -/
@[ext]
structure BraidedQuiver (Λ : Type w) : Type (max u w + 1) where
  /-- The underlying quiver over `Λ`. -/
  toQuivOver : QuivOver.{u} Λ
  /-- The quiver-theoretical Yang-Baxter map `R : A_β ×_α A → A_β ×_α A`. -/
  sol : ∀ {x z : Λ},
    (Σ y : Λ, toQuivOver.Hom x y × toQuivOver.Hom y z) →
      (Σ y : Λ, toQuivOver.Hom x y × toQuivOver.Hom y z)
  /-- Proof that `sol` is a quiver-theoretical solution of the YBE. -/
  isSol : IsQuiverYBESolution toQuivOver sol

/-- A morphism of braided quivers over `Λ` is a quiver morphism `f : A → B` intertwining the
braiding maps: `(f ⊗ f) ∘ R_A = R_B ∘ (f ⊗ f)`. -/
@[ext]
structure BraidedQuiverHom {Λ : Type w} (A B : BraidedQuiver.{u} Λ) : Type (max u w)
    extends QuivOverHom A.toQuivOver B.toQuivOver where
  /-- Intertwining condition `(f ⊗ f) ∘ R_A = R_B ∘ (f ⊗ f)`. -/
  map_sol : ∀ {x y z : Λ} (f : A.toQuivOver.Hom x y) (g : A.toQuivOver.Hom y z),
    let p := A.sol ⟨y, f, g⟩
    (⟨p.1, toFun p.2.1, toFun p.2.2⟩ :
        Σ m : Λ, B.toQuivOver.Hom x m × B.toQuivOver.Hom m z) =
      B.sol ⟨y, toFun f, toFun g⟩

namespace BraidedQuiverHom

variable {Λ : Type w} {A B C : BraidedQuiver.{u} Λ}

/-- Identity morphism of a braided quiver. -/
def id (A : BraidedQuiver.{u} Λ) : BraidedQuiverHom A A where
  toQuivOverHom := QuivOverHom.id A.toQuivOver
  map_sol _ _ := rfl

/-- Composition of morphisms of braided quivers. -/
def comp (g : BraidedQuiverHom B C) (f : BraidedQuiverHom A B) : BraidedQuiverHom A C where
  toQuivOverHom := QuivOverHom.comp g.toQuivOverHom f.toQuivOverHom
  map_sol {x y z} a b := by
    have hf := f.map_sol a b
    have hg := g.map_sol (f.toFun a) (f.toFun b)
    dsimp only at hf hg ⊢
    rcases hp : A.sol ⟨y, a, b⟩ with ⟨m, a', b'⟩
    rw [hp] at hf
    dsimp only at hf ⊢
    rw [← hf] at hg
    simpa only [QuivOverHom.comp_toFun] using hg

end BraidedQuiverHom

/-- The category `Br(Quiv_Λ)` of braided quivers over `Λ` (Definition 2.35). -/
instance instCategoryBraidedQuiver (Λ : Type w) : Category.{max u w} (BraidedQuiver.{u} Λ) where
  Hom A B := BraidedQuiverHom A B
  id A := BraidedQuiverHom.id A
  comp f g := BraidedQuiverHom.comp g f
  id_comp _ := BraidedQuiverHom.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
  comp_id _ := BraidedQuiverHom.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
  assoc _ _ _ := BraidedQuiverHom.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)

@[ext]
theorem braidedQuiver_hom_ext {Λ : Type w} {A B : BraidedQuiver.{u} Λ} {f g : A ⟶ B}
    (h : ∀ {x y : Λ} (a : A.toQuivOver.Hom x y),
      (f : BraidedQuiverHom A B).toFun a = (g : BraidedQuiverHom A B).toFun a) : f = g :=
  BraidedQuiverHom.ext (funext fun _ ↦ funext fun _ ↦ funext fun a ↦ h a)

/-- The braiding map of any braided groupoid satisfies the quiver-theoretical Yang-Baxter equation
(key step of Theorem 2.37). -/
theorem BraidedGroupoid.satisfiesQuiverYBE {M : Type w} (G : BraidedGroupoid.{v} M) :
    SatisfiesQuiverYBE G.toQuivOver G.sigma := by
  intro x z ⟨y, w, γ, δ, ε⟩
  dsimp only [quiverYBE12, quiverYBE23]
  rcases h1 : G.sigma ⟨y, γ, δ⟩ with ⟨m₁, a₁, b₁⟩
  rcases h2 : G.sigma ⟨w, b₁, ε⟩ with ⟨m₂, c₁, d₁⟩
  rcases h3 : G.sigma ⟨m₁, a₁, c₁⟩ with ⟨m₃, e₁, f₁⟩
  rcases k1 : G.sigma ⟨w, δ, ε⟩ with ⟨n₁, a₂, b₂⟩
  rcases k2 : G.sigma ⟨y, γ, a₂⟩ with ⟨n₂, c₂, d₂⟩
  rcases k3 : G.sigma ⟨n₁, d₂, b₂⟩ with ⟨n₃, e₂, f₂⟩
  dsimp only
  have hc1 : G.toGroupoid.comp a₁ b₁ = G.toGroupoid.comp γ δ := by
    have hc := G.braided_compat γ δ; rwa [h1] at hc
  have hc2 : G.toGroupoid.comp c₁ d₁ = G.toGroupoid.comp b₁ ε := by
    have hc := G.braided_compat b₁ ε; rwa [h2] at hc
  have hc3 : G.toGroupoid.comp e₁ f₁ = G.toGroupoid.comp a₁ c₁ := by
    have hc := G.braided_compat a₁ c₁; rwa [h3] at hc
  have kd1 : G.toGroupoid.comp a₂ b₂ = G.toGroupoid.comp δ ε := by
    have hc := G.braided_compat δ ε; rwa [k1] at hc
  have kd2 : G.toGroupoid.comp c₂ d₂ = G.toGroupoid.comp γ a₂ := by
    have hc := G.braided_compat γ a₂; rwa [k2] at hc
  have kd3 : G.toGroupoid.comp e₂ f₂ = G.toGroupoid.comp d₂ b₂ := by
    have hc := G.braided_compat d₂ b₂; rwa [k3] at hc
  have hfirst : (⟨m₃, e₁⟩ : Σ m : M, G.toGroupoid.toCategory.Hom x m) = ⟨n₂, c₂⟩ := by
    have hl := G.isMatchedPair.comp_actL a₁ b₁ ε
    have hr := G.isMatchedPair.comp_actL γ δ ε
    simp only [gpdActL_apply] at hl hr
    rw [h2, h3] at hl; rw [k1, k2] at hr
    dsimp only at hl hr
    rw [hc1] at hl; exact hl.trans hr.symm
  have hthird : (⟨m₂, d₁⟩ : Σ m : M, G.toGroupoid.toCategory.Hom m z) = ⟨n₃, f₂⟩ := by
    have hl := G.isMatchedPair.actR_comp γ δ ε
    have hr := G.isMatchedPair.actR_comp γ a₂ b₂
    simp only [gpdActR_apply] at hl hr
    rw [h1, h2] at hl; rw [k2, k3] at hr
    dsimp only at hl hr
    rw [kd1] at hr; exact hl.trans hr.symm
  cases hfirst
  cases hthird
  have hlhs_prod : G.toGroupoid.comp (G.toGroupoid.comp e₁ f₁) d₁ =
      G.toGroupoid.comp (G.toGroupoid.comp γ δ) ε := by
    rw [hc3, G.toGroupoid.assoc, hc2, ← G.toGroupoid.assoc, hc1]
  have hrhs_prod : G.toGroupoid.comp (G.toGroupoid.comp e₁ e₂) d₁ =
      G.toGroupoid.comp (G.toGroupoid.comp γ δ) ε := by
    rw [G.toGroupoid.assoc, kd3, ← G.toGroupoid.assoc, kd2, G.toGroupoid.assoc, kd1,
      ← G.toGroupoid.assoc]
  have hmid : f₁ = e₂ := groupoid_left_cancel G.toGroupoid
    (groupoid_right_cancel G.toGroupoid (hlhs_prod.trans hrhs_prod.symm))
  rw [hmid]

/-- Theorem 2.37 (`QYBE`, Andruskiewitsch): For every braided groupoid `(G, σ)`, the braiding
`σ : G_β ×_α G → G_β ×_α G` is a non-degenerate quiver-theoretical solution of the Yang-Baxter
equation on `G`. -/
theorem BraidedGroupoid.isNondegenerateQuiverYBE {M : Type w} (G : BraidedGroupoid.{v} M) :
    IsNondegenerateQuiverYBE G.toQuivOver G.sigma := by
  refine ⟨⟨fun x z ↦ G.toMatchedPair.sigma_bijective x z, G.satisfiesQuiverYBE⟩, ?_, ?_⟩
  · intro x y γ
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q : Σ m : M, G.toGroupoid.toCategory.Hom x m ↦
          gpdActL G.sigma (G.toGroupoid.inv γ) q.2, ?_, ?_⟩
    · rintro ⟨z, δ⟩
      change gpdActL G.sigma (G.toGroupoid.inv γ) (G.sigma ⟨y, γ, δ⟩).2.1 = ⟨z, δ⟩
      rw [G.isMatchedPair.comp_actL, G.toGroupoid.inv_comp, G.isMatchedPair.id_actL]
    · rintro ⟨m, ε⟩
      change gpdActL G.sigma γ (G.sigma ⟨x, G.toGroupoid.inv γ, ε⟩).2.1 = ⟨m, ε⟩
      rw [G.isMatchedPair.comp_actL, G.toGroupoid.comp_inv, G.isMatchedPair.id_actL]
  · intro y z δ
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun q : Σ m : M, G.toGroupoid.toCategory.Hom m z ↦
          gpdActR G.sigma q.2 (G.toGroupoid.inv δ), ?_, ?_⟩
    · rintro ⟨x, γ⟩
      change gpdActR G.sigma (G.sigma ⟨y, γ, δ⟩).2.2 (G.toGroupoid.inv δ) = ⟨x, γ⟩
      rw [G.isMatchedPair.actR_comp, G.toGroupoid.comp_inv, G.isMatchedPair.actR_id]
    · rintro ⟨m, η⟩
      change gpdActR G.sigma (G.sigma ⟨z, η, G.toGroupoid.inv δ⟩).2.2 δ = ⟨m, η⟩
      rw [G.isMatchedPair.actR_comp, G.toGroupoid.inv_comp, G.isMatchedPair.actR_id]

/-- The braided quiver `(G, σ)` induced by a braided groupoid (Theorem 2.37). -/
def BraidedGroupoid.toBraidedQuiver {M : Type w} (G : BraidedGroupoid.{v} M) :
    BraidedQuiver.{v} M where
  toQuivOver := G.toQuivOver
  sol := G.sigma
  isSol := G.isNondegenerateQuiverYBE.1

/-- The quiver braiding `σ̃ = (Q^{(2)}_{X,X})⁻¹ ∘ Q(σ) ∘ Q^{(2)}_{X,X}` induced by a braided
dynamical set `(X, σ)` (Theorem 2.38). -/
def functorBrQSol {Λ : Type w} (X : BraidedDynSet.{u} Λ) {l ν : Λ}
    (p : Σ μ : Λ, (functorQ.obj X.toDynSet).Hom l μ × (functorQ.obj X.toDynSet).Hom μ ν) :
    Σ μ : Λ, (functorQ.obj X.toDynSet).Hom l μ × (functorQ.obj X.toDynSet).Hom μ ν :=
  (functorQTensorEquiv X.toDynSet X.toDynSet l ν).symm
    ((functorQ.map X.solHom).toFun (functorQTensorEquiv X.toDynSet X.toDynSet l ν p))

@[simp]
lemma functorBrQSol_apply {Λ : Type w} (X : BraidedDynSet.{u} Λ) {l μ ν : Λ}
    (x : X.toDynSet.carrier) (hx : X.toDynSet.phi l x = μ)
    (y : X.toDynSet.carrier) (hy : X.toDynSet.phi μ y = ν) :
    functorBrQSol X ⟨μ, ⟨x, hx⟩, ⟨y, hy⟩⟩ =
      ⟨X.toDynSet.phi l (X.sol l (x, y)).1,
        ⟨(X.sol l (x, y)).1, rfl⟩,
        ⟨(X.sol l (x, y)).2, by rw [X.isSol.1, hx, hy]⟩⟩ := rfl

/-- For every braided dynamical set `(X, σ)`, the conjugated map `σ̃` is a quiver-theoretical
solution of the Yang-Baxter equation on `Q(X)` (Theorem 2.38). -/
theorem functorBrQSol_isQuiverYBESolution {Λ : Type w} (X : BraidedDynSet.{u} Λ) :
    IsQuiverYBESolution (functorQ.obj X.toDynSet) (functorBrQSol X) := by
  constructor
  · intro l ν
    have hbij : Function.Bijective ((functorQ.map X.solHom).toFun (x := l) (y := ν)) := by
      rcases Function.bijective_iff_has_inverse.mp (X.isSol.2.1 l) with ⟨g, hgL, hgR⟩
      have hg_phi : ∀ q : X.toDynSet.carrier × X.toDynSet.carrier,
          (X.toDynSet.tensor X.toDynSet).phi l (g q) =
            (X.toDynSet.tensor X.toDynSet).phi l q := fun q ↦ by
        have h : (X.toDynSet.tensor X.toDynSet).phi l (X.sol l (g q)) =
            (X.toDynSet.tensor X.toDynSet).phi l (g q) := X.isSol.1 l (g q).1 (g q).2
        rw [hgR q] at h
        exact h.symm
      refine Function.bijective_iff_has_inverse.mpr
        ⟨fun q ↦ ⟨g q.1, (hg_phi q.1).trans q.2⟩,
          fun ⟨p, _⟩ ↦ Subtype.ext (hgL p), fun ⟨q, _⟩ ↦ Subtype.ext (hgR q)⟩
    exact ((functorQTensorEquiv X.toDynSet X.toDynSet l ν).symm.bijective.comp hbij).comp
      (functorQTensorEquiv X.toDynSet X.toDynSet l ν).bijective
  · rintro l ν ⟨μ₁, μ₂, ⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩
    have hdybe := X.isSol.2.2 l x y z
    simp only [dybeMap12_apply, dybeMap23_apply] at hdybe
    have h1 : (X.sol l ((X.sol l (x, y)).1,
        (X.sol (X.toDynSet.phi l (X.sol l (x, y)).1) ((X.sol l (x, y)).2, z)).1)).1 =
        (X.sol l (x, (X.sol (X.toDynSet.phi l x) (y, z)).1)).1 := congrArg (fun t ↦ t.1) hdybe
    have h2 : (X.sol l ((X.sol l (x, y)).1,
        (X.sol (X.toDynSet.phi l (X.sol l (x, y)).1) ((X.sol l (x, y)).2, z)).1)).2 =
        (X.sol (X.toDynSet.phi l (X.sol l (x, (X.sol (X.toDynSet.phi l x) (y, z)).1)).1)
          ((X.sol l (x, (X.sol (X.toDynSet.phi l x) (y, z)).1)).2,
            (X.sol (X.toDynSet.phi l x) (y, z)).2)).1 := congrArg (fun t ↦ t.2.1) hdybe
    have h3 : (X.sol (X.toDynSet.phi l (X.sol l (x, y)).1) ((X.sol l (x, y)).2, z)).2 =
        (X.sol (X.toDynSet.phi l (X.sol l (x, (X.sol (X.toDynSet.phi l x) (y, z)).1)).1)
          ((X.sol l (x, (X.sol (X.toDynSet.phi l x) (y, z)).1)).2,
            (X.sol (X.toDynSet.phi l x) (y, z)).2)).2 := congrArg (fun t ↦ t.2.2) hdybe
    simp only [quiverYBE12, quiverYBE23, functorBrQSol_apply]
    set ν₀ := X.toDynSet.phi (X.toDynSet.phi (X.toDynSet.phi l x) y) z
    have hphi1 : X.toDynSet.phi l (X.sol l ((X.sol l (x, y)).1,
        (X.sol (X.toDynSet.phi l (X.sol l (x, y)).1) ((X.sol l (x, y)).2, z)).1)).1 =
        X.toDynSet.phi l (X.sol l (x, (X.sol (X.toDynSet.phi l x) (y, z)).1)).1 := by rw [h1]
    have hphi_mid : X.toDynSet.phi (X.toDynSet.phi l (X.sol l (x, y)).1)
        (X.sol (X.toDynSet.phi l (X.sol l (x, y)).1) ((X.sol l (x, y)).2, z)).1 =
        X.toDynSet.phi (X.toDynSet.phi l (X.sol l (x, (X.sol (X.toDynSet.phi l x) (y, z)).1)).1)
          (X.sol (X.toDynSet.phi l (X.sol l (x, (X.sol (X.toDynSet.phi l x) (y, z)).1)).1)
            ((X.sol l (x, (X.sol (X.toDynSet.phi l x) (y, z)).1)).2,
              (X.sol (X.toDynSet.phi l x) (y, z)).2)).1 := by
      rw [← X.isSol.1 l, h1, h2]
    have hsub3 : ∀ {m₁ n₁ m₂ n₂ : Λ}
        {u₁ : (functorQ.obj X.toDynSet).Hom l m₁} {v₁ : (functorQ.obj X.toDynSet).Hom m₁ n₁}
        {w₁ : (functorQ.obj X.toDynSet).Hom n₁ ν₀}
        {u₂ : (functorQ.obj X.toDynSet).Hom l m₂} {v₂ : (functorQ.obj X.toDynSet).Hom m₂ n₂}
        {w₂ : (functorQ.obj X.toDynSet).Hom n₂ ν₀},
        m₁ = m₂ → n₁ = n₂ → u₁.1 = u₂.1 → v₁.1 = v₂.1 → w₁.1 = w₂.1 →
          (⟨m₁, n₁, u₁, v₁, w₁⟩ :
            Σ y' w' : Λ, (functorQ.obj X.toDynSet).Hom l y' ×
              (functorQ.obj X.toDynSet).Hom y' w' × (functorQ.obj X.toDynSet).Hom w' ν₀) =
            ⟨m₂, n₂, u₂, v₂, w₂⟩ := by
      rintro m₁ n₁ m₂ n₂ ⟨u₁, _⟩ ⟨v₁, _⟩ ⟨w₁, _⟩ ⟨u₂, _⟩ ⟨v₂, _⟩ ⟨w₂, _⟩ rfl rfl rfl rfl rfl
      rfl
    exact hsub3 hphi1 hphi_mid h1 h2 h3

/-- Theorem 2.38 (`br-dset-br-quiver`, Matsumoto–Shimizu): The functor
`Br(Q) : Br(DSet_Λ) ⥤ Br(Quiv_Λ)` sending `(X, σ)` to `(Q(X), σ̃)`. -/
def functorBrQ {Λ : Type w} : BraidedDynSet.{u} Λ ⥤ BraidedQuiver.{u} Λ where
  obj X :=
    { toQuivOver := functorQ.obj X.toDynSet
      sol := functorBrQSol X
      isSol := functorBrQSol_isQuiverYBESolution X }
  map {X Y} f :=
    { toQuivOverHom := functorQ.map f.toDynSetHom
      map_sol := fun {l μ ν} ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        rcases hx with rfl; rcases hy with rfl
        have h := f.map_sol l x y
        have h1 : f.toFun l (X.sol l (x, y)).1 =
            (Y.sol l (f.toFun l x, f.toFun (X.toDynSet.phi l x) y)).1 := congrArg Prod.fst h
        have h2 : f.toFun (X.toDynSet.phi l (X.sol l (x, y)).1) (X.sol l (x, y)).2 =
            (Y.sol l (f.toFun l x, f.toFun (X.toDynSet.phi l x) y)).2 := congrArg Prod.snd h
        have hphi_eq : X.toDynSet.phi l (X.sol l (x, y)).1 =
            Y.toDynSet.phi l (Y.sol l (f.toFun l x, f.toFun (X.toDynSet.phi l x) y)).1 := by
          rw [← f.map_phi l (X.sol l (x, y)).1, h1]
        set ν₀ := X.toDynSet.phi (X.toDynSet.phi l x) y
        have hsub : ∀ {m₁ m₂ : Λ}
            {u₁ : (functorQ.obj Y.toDynSet).Hom l m₁} {v₁ : (functorQ.obj Y.toDynSet).Hom m₁ ν₀}
            {u₂ : (functorQ.obj Y.toDynSet).Hom l m₂} {v₂ : (functorQ.obj Y.toDynSet).Hom m₂ ν₀},
            m₁ = m₂ → u₁.1 = u₂.1 → v₁.1 = v₂.1 →
              (⟨m₁, u₁, v₁⟩ : Σ m, (functorQ.obj Y.toDynSet).Hom l m ×
                (functorQ.obj Y.toDynSet).Hom m ν₀) = ⟨m₂, u₂, v₂⟩ := by
          rintro m₁ m₂ ⟨u₁, _⟩ ⟨v₁, _⟩ ⟨u₂, _⟩ ⟨v₂, _⟩ rfl rfl rfl; rfl
        exact hsub hphi_eq h1 h2 }
  map_id _ := BraidedQuiverHom.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)
  map_comp _ _ := BraidedQuiverHom.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl)

/-- Theorem 2.38 (`br-dset-br-quiver`, Matsumoto–Shimizu): `Br(Q)` is a fully faithful functor. -/
def functorBrQ_fullyFaithful {Λ : Type w} : (functorBrQ (Λ := Λ)).FullyFaithful where
  preimage {X Y} g :=
    { toDynSetHom := functorQ_fullyFaithful.preimage g.toQuivOverHom
      map_sol := fun l x y ↦ by
        have h := g.map_sol (x := l) (y := X.toDynSet.phi l x)
          (z := X.toDynSet.phi (X.toDynSet.phi l x) y) ⟨x, rfl⟩ ⟨y, rfl⟩
        simp only [functorBrQ, functorBrQSol_apply] at h
        set ν₀ := X.toDynSet.phi (X.toDynSet.phi l x) y
        have hf1 : ∀ {m₁ m₂ : Λ}
            {u₁ : (functorQ.obj Y.toDynSet).Hom l m₁} {v₁ : (functorQ.obj Y.toDynSet).Hom m₁ ν₀}
            {u₂ : (functorQ.obj Y.toDynSet).Hom l m₂} {v₂ : (functorQ.obj Y.toDynSet).Hom m₂ ν₀},
            (⟨m₁, u₁, v₁⟩ : Σ m, (functorQ.obj Y.toDynSet).Hom l m ×
              (functorQ.obj Y.toDynSet).Hom m ν₀) = ⟨m₂, u₂, v₂⟩ → u₁.1 = u₂.1 ∧ v₁.1 = v₂.1 := by
          rintro m₁ m₂ ⟨u₁, _⟩ ⟨v₁, _⟩ ⟨u₂, _⟩ ⟨v₂, _⟩ heq; cases heq; exact ⟨rfl, rfl⟩
        have hp := hf1 h
        have hval : ∀ {m ν₁ ν₂ : Λ} (b : X.toDynSet.carrier)
            (hb₁ : X.toDynSet.phi m b = ν₁) (hb₂ : X.toDynSet.phi m b = ν₂),
            (g.toFun (x := m) (y := ν₁) ⟨b, hb₁⟩).1 =
              (g.toFun (x := m) (y := ν₂) ⟨b, hb₂⟩).1 := by
          rintro m _ _ b rfl rfl; rfl
        have hsol2 := hval (X.sol l (x, y)).2 (X.isSol.1 l x y) rfl
        exact Prod.ext hp.1 (hsol2.symm.trans hp.2) }
  map_preimage {X Y} g := by
    apply BraidedQuiverHom.ext
    ext l μ a; rcases a with ⟨x, rfl⟩; rfl
  preimage_map {X Y} f := BraidedDynSetHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)

/-- Corollary 2.39 (`c:twoconst`, first part): For every braided dynamical group `(G, σ)`, the map
`σ̂` of equation `braided-braided-groupoid` is a non-degenerate quiver-theoretical solution of the
Yang-Baxter equation on `Q(G)`. -/
theorem braidedDynGroup_isNondegenerateQuiverYBE {Λ : Type w} (G : BraidedDynGroup.{u} Λ) :
    IsNondegenerateQuiverYBE (functorQ.obj G.toDynSet)
      (matchedPairDynGroupSigma G.toMatchedPair) :=
  (braidedDynGroupToBraidedGroupoid G).isNondegenerateQuiverYBE

/-- Corollary 2.39 (`c:twoconst`, commutative diagram): Passing from a braided dynamical group
`(G, σ)` to a braided quiver via braided groupoids (Theorems 2.34 and 2.37) coincides strictly
with passing via braided dynamical sets and `Br(Q)` (Theorems 2.25 and 2.38). -/
theorem braidedDynGroup_toBraidedQuiver_comm {Λ : Type w} (G : BraidedDynGroup.{u} Λ) :
    (braidedDynGroupToBraidedGroupoid G).toBraidedQuiver =
      functorBrQ.obj G.toBraidedDynSet := by
  ext
  · rfl
  · rfl

end Papers.arxiv_2509_21708
