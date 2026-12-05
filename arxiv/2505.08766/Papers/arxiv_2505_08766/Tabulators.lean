module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivia Caramello, Axel Osmond, "Morphisms
   and comorphisms of sites I -- Double categories of sites", arXiv:2505.08766,
   https://arxiv.org/abs/2505.08766, DOI: https://doi.org/10.1007/s10485-026-09853-3. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08766.Defs
public import Papers.arxiv_2505_08766.ExtensionsAndSites
public import Papers.arxiv_2505_08766.DoubleCatOfSites
public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Vertical Tabulators of Sites and the Giraud Topology

This module formalizes Section 3.4 of O. Caramello and A. Osmond,
*Morphisms and comorphisms of sites I -- Double categories of sites* (`arXiv:2505.08766`):

- **Giraud topology and Case-1 disproof of Proposition 3.4.2** (`giraudTopology`,
  `giraudPiD_isSiteMorphism`, `giraudPiD_isDenseSubsite`, `giraudTabulatorCone`,
  `not_isVerticalTabulator_giraudTopology`, `giraudTabulatorCone_nonvacuous`): the Giraud
  topology `K_f` on `D ↓ f` makes `π_D^f` a dense site morphism and both projections comorphisms
  of sites, but fails the 1-cell universal property of a vertical tabulator in `Site^♮_lax`.
- **Sharp repair of Proposition 3.4.2** (`tabulatorTopology`, `tabulatorCone`,
  `isVerticalTabulator_tabulatorTopology`, `tabulatorTopology_le_giraudTopology`): the coarsest
  Grothendieck topology making `π_C^f` and `π_D^f` comorphisms of sites equips `D ↓ f` with the
  genuine vertical tabulator in `Site^♮_lax` (both 1-cell universal property and 2-cell
  tetrahedron condition).

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_08766

open CategoryTheory Opposite Limits StrictDoubleCategory

universe u

/-! ## Section 3.4: Giraud topology, Case-1 disproof, and vertical tabulators (Prop 3.4.2) -/

private lemma functorPushforward_pullback_le {X Y : Type u} [Category.{u} X] [Category.{u} Y]
    (F : X ⥤ Y) {x₁ x₂ : X} (R : Sieve x₂) (m : x₁ ⟶ x₂) :
    (R.pullback m).functorPushforward F ≤ (R.functorPushforward F).pullback (F.map m) := by
  rintro y g ⟨z, n, h, hn, rfl⟩
  exact ⟨z, n ≫ m, h, hn, by simp [F.map_comp, Category.assoc]⟩

/-- The **Giraud topology** `K_f` on the comma category `D ↓ f = Comma (𝟭 D.cat) f.functor`:
a sieve `R` on `u` is `K_f`-covering iff its pushforward along `π_D^f = Comma.fst (𝟭 D.cat) f`
is `D`-covering at `u.left`. -/
def giraudTopology {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    GrothendieckTopology (Comma (𝟭 D.cat) f.functor) where
  sieves u := { R | R.functorPushforward (Comma.fst (𝟭 D.cat) f.functor) ∈ D.topology u.left }
  top_mem' u :=
    D.topology.covering_of_eq_top
      (Sieve.id_mem_iff_eq_top.mp ⟨u, 𝟙 u, 𝟙 u.left, trivial, by simp⟩)
  pullback_stable' u v S p hS := by
    have := f.isSiteMorphism
    have hpb : (S.functorPushforward (Comma.fst (𝟭 D.cat) f.functor)).pullback p.left ∈
        D.topology v.left :=
      D.topology.pullback_stable p.left hS
    refine D.topology.transitive hpb _ ?_
    rintro d'' g ⟨w, m, h, hm, hfac⟩
    have hfac' : g ≫ p.left = h ≫ m.left := hfac
    refine D.topology.transitive
      (Functor.IsCoveringFlat.cone_objs_mem (G := f.functor) (K := D.topology)
        (g ≫ v.hom) (h ≫ w.hom)) _ ?_
    rintro d₃ q ⟨c₂, a₁, a₂, s, hs₁, hs₂⟩
    have hpar : s ≫ f.functor.map (a₁ ≫ p.right) = s ≫ f.functor.map (a₂ ≫ m.right) := by
      have hp_w : p.left ≫ u.hom = v.hom ≫ f.functor.map p.right := p.w
      have hm_w : m.left ≫ u.hom = w.hom ≫ f.functor.map m.right := m.w
      calc
        s ≫ f.functor.map (a₁ ≫ p.right)
          = (s ≫ f.functor.map a₁) ≫ f.functor.map p.right := by simp [Category.assoc]
        _ = q ≫ g ≫ (v.hom ≫ f.functor.map p.right) := by rw [hs₁]; simp [Category.assoc]
        _ = q ≫ (g ≫ p.left) ≫ u.hom := by rw [← hp_w]; simp [Category.assoc]
        _ = q ≫ (h ≫ m.left) ≫ u.hom := by rw [hfac']
        _ = q ≫ h ≫ (w.hom ≫ f.functor.map m.right) := by rw [Category.assoc, hm_w]
        _ = (q ≫ h ≫ w.hom) ≫ f.functor.map m.right := by simp [Category.assoc]
        _ = (s ≫ f.functor.map a₂) ≫ f.functor.map m.right := by rw [← hs₂]
        _ = s ≫ f.functor.map (a₂ ≫ m.right) := by simp [Category.assoc]
    refine D.topology.superset_covering ?_
      (Functor.IsCoveringFlat.cone_maps_mem (G := f.functor) (K := D.topology) s hpar)
    rintro d₄ r ⟨c₃, k, t, hk, ht⟩
    let z : Comma (𝟭 D.cat) f.functor := ⟨d₄, c₃, t⟩
    let n : z ⟶ v := ⟨r ≫ q ≫ g, k ≫ a₁, by
      change (r ≫ q ≫ g) ≫ v.hom = t ≫ f.functor.map (k ≫ a₁)
      rw [f.functor.map_comp, ← Category.assoc t, ht, Category.assoc r s, hs₁]
      simp [Category.assoc]⟩
    let n' : z ⟶ w := ⟨r ≫ q ≫ h, k ≫ a₂, by
      change (r ≫ q ≫ h) ≫ w.hom = t ≫ f.functor.map (k ≫ a₂)
      rw [f.functor.map_comp, ← Category.assoc t, ht, Category.assoc r s, hs₂]
      simp [Category.assoc]⟩
    have hcomp : n ≫ p = n' ≫ m := by
      apply CommaMorphism.ext
      · change (r ≫ q ≫ g) ≫ p.left = (r ≫ q ≫ h) ≫ m.left
        simp only [Category.assoc, hfac']
      · change (k ≫ a₁) ≫ p.right = (k ≫ a₂) ≫ m.right
        simpa [Category.assoc] using hk
    have hn : (S.pullback p) n := by
      change S (n ≫ p)
      rw [hcomp]
      exact S.downward_closed hm n'
    exact ⟨z, n, 𝟙 d₄, hn, by simp [n, Category.assoc]⟩
  transitive' u S hS R hR := by
    refine D.topology.transitive hS _ fun d' w hw ↦ ?_
    obtain ⟨v, m, h, hm, rfl⟩ := hw
    rw [Sieve.pullback_comp]
    refine D.topology.pullback_stable h ?_
    exact D.topology.superset_covering
      (functorPushforward_pullback_le (Comma.fst (𝟭 D.cat) f.functor) R m) (hR hm)

@[simp]
theorem mem_giraudTopology_iff {C D : SmallSite.{u}} (f : SiteMorphism C D)
    {u : Comma (𝟭 D.cat) f.functor} (R : Sieve u) :
    R ∈ giraudTopology f u ↔
      R.functorPushforward (Comma.fst (𝟭 D.cat) f.functor) ∈ D.topology u.left := Iff.rfl

/-- The bundled site `(D ↓ f, K_f)` equipped with the Giraud topology. -/
@[expose]
def giraudSite {C D : SmallSite.{u}} (f : SiteMorphism C D) : SmallSite.{u} where
  cat := Cat.of (Comma (𝟭 D.cat) f.functor)
  topology := giraudTopology f

/-- The projection `π_C^f : (D ↓ f, K_f) ⟶ (C, J)` is a comorphism of sites. -/
theorem giraudPiC_isCocontinuous {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    (Comma.snd (𝟭 D.cat) f.functor).IsCocontinuous (giraudTopology f) C.topology := by
  refine ⟨fun {u S} hS ↦ ?_⟩
  have := f.isSiteMorphism
  have h1 : (S.functorPushforward f.functor).pullback u.hom ∈ D.topology u.left :=
    D.topology.pullback_stable u.hom (f.isSiteMorphism.coverPreserving.cover_preserve hS)
  refine D.topology.superset_covering ?_ h1
  rintro d' g ⟨c', γ, u', hγ, hfac⟩
  let v : Comma (𝟭 D.cat) f.functor := ⟨d', c', u'⟩
  let m : v ⟶ u := ⟨g, γ, hfac⟩
  exact ⟨v, m, 𝟙 d', hγ, (Category.id_comp g).symm⟩

/-- The projection `π_D^f : (D ↓ f, K_f) ⟶ (D, K)` is a comorphism of sites. -/
theorem giraudPiD_isCocontinuous {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    (Comma.fst (𝟭 D.cat) f.functor).IsCocontinuous (giraudTopology f) D.topology := by
  refine ⟨fun {u R} hR ↦ ?_⟩
  refine D.topology.superset_covering ?_ hR
  intro d' g hg
  let v : Comma (𝟭 D.cat) f.functor := ⟨d', u.right, g ≫ u.hom⟩
  let m : v ⟶ u := ⟨g, 𝟙 u.right, by simp [v]⟩
  exact ⟨v, m, 𝟙 d', hg, (Category.id_comp g).symm⟩

/-- The projection `π_D^f : (D ↓ f, K_f) ⟶ (D, K)` is a morphism of sites (Division 3.2.4). -/
theorem giraudPiD_isSiteMorphism {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    (Comma.fst (𝟭 D.cat) f.functor).IsSiteMorphism (giraudTopology f) D.topology := by
  have := f.isSiteMorphism
  have hflat : (Comma.fst (𝟭 D.cat) f.functor).IsCoveringFlat D.topology := by
    refine ⟨?_, ?_, ?_⟩
    · intro d
      refine D.topology.superset_covering ?_
        (Functor.IsCoveringFlat.nonempty_mem (G := f.functor) (K := D.topology) d)
      rintro d' w ⟨s⟩
      exact ⟨StructuredArrow.mk (Y := (⟨d', s.right, s.hom⟩ : Comma (𝟭 D.cat) f.functor)) (𝟙 d')⟩
    · intro d u₁ u₂ g₁ g₂
      refine D.topology.superset_covering ?_
        (Functor.IsCoveringFlat.cone_objs_mem (G := f.functor) (K := D.topology)
          (g₁ ≫ u₁.hom) (g₂ ≫ u₂.hom))
      rintro d' w ⟨c, a₁, a₂, s, h₁, h₂⟩
      let v : Comma (𝟭 D.cat) f.functor := ⟨d', c, s⟩
      let m₁ : v ⟶ u₁ := ⟨w ≫ g₁, a₁, by dsimp [v]; rw [Category.assoc, ← h₁]⟩
      let m₂ : v ⟶ u₂ := ⟨w ≫ g₂, a₂, by dsimp [v]; rw [Category.assoc, ← h₂]⟩
      exact ⟨v, m₁, m₂, 𝟙 d', by simp [m₁], by simp [m₂]⟩
    · intro d u₁ u₂ g m₁ m₂ hm
      have hm' : g ≫ m₁.left = g ≫ m₂.left := hm
      have hgm : (g ≫ u₁.hom) ≫ f.functor.map m₁.right =
          (g ≫ u₁.hom) ≫ f.functor.map m₂.right := by
        rw [Category.assoc, ← m₁.w, ← Category.assoc]
        change (g ≫ m₁.left) ≫ u₂.hom = (g ≫ u₁.hom) ≫ f.functor.map m₂.right
        rw [hm', Category.assoc]
        change g ≫ (𝟭 D.cat).map m₂.left ≫ u₂.hom = _
        rw [m₂.w, ← Category.assoc]
      refine D.topology.superset_covering ?_
        (Functor.IsCoveringFlat.cone_maps_mem (G := f.functor) (K := D.topology)
          (g ≫ u₁.hom) hgm)
      rintro d' w ⟨c, a, s, ha, hs⟩
      let v : Comma (𝟭 D.cat) f.functor := ⟨d', c, s⟩
      let n : v ⟶ u₁ := ⟨w ≫ g, a, by dsimp [v]; rw [Category.assoc, ← hs]⟩
      refine ⟨v, n, 𝟙 d', CommaMorphism.ext ?_ ha, by simp [n]⟩
      dsimp [n]; rw [Category.assoc, hm', Category.assoc]
  exact Functor.IsSiteMorphism.of_coverPreserving ⟨fun hR ↦ hR⟩

/-- **Division 3.2.4**: The projection `π_D^f : (D ↓ f, K_f) ⟶ (D, K)` is a dense subsite functor
(Caramello 2020, Theorem 3.16), inducing an equivalence of sheaf topoi
`Sh(D ↓ f, K_f) ≌ Sh(D, K)`. -/
theorem giraudPiD_isDenseSubsite {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    (Comma.fst (𝟭 D.cat) f.functor).IsDenseSubsite (giraudTopology f) D.topology := by
  have := f.isSiteMorphism
  refine ⟨⟨fun d ↦ ?_⟩, ⟨fun {u v} g ↦ ?_⟩, ⟨fun {u v} m₁ m₂ hm ↦ ?_⟩, fun {_ _} ↦ Iff.rfl⟩
  · refine D.topology.superset_covering ?_
      (Functor.IsCoveringFlat.nonempty_mem (G := f.functor) (K := D.topology) d)
    rintro d' w ⟨s⟩
    let u : Comma (𝟭 D.cat) f.functor := ⟨d', s.right, s.hom⟩
    exact ⟨u, 𝟙 d', w, Category.id_comp w⟩
  · refine D.topology.superset_covering ?_
      (Functor.IsCoveringFlat.cone_objs_mem (G := f.functor) (K := D.topology)
        u.hom (g ≫ v.hom))
    rintro d' q ⟨c, a₁, a₂, s, h₁, h₂⟩
    let w : Comma (𝟭 D.cat) f.functor := ⟨d', c, s⟩
    let j : w ⟶ u := ⟨q, a₁, h₁.symm⟩
    let m : w ⟶ v := ⟨q ≫ g, a₂, by
      change (q ≫ g) ≫ v.hom = s ≫ f.functor.map a₂
      rw [Category.assoc, ← h₂]⟩
    exact ⟨w, j, 𝟙 d', ⟨m, rfl⟩, (Category.id_comp q).symm⟩
  · have hm' : m₁.left = m₂.left := hm
    have hpar : u.hom ≫ f.functor.map m₁.right = u.hom ≫ f.functor.map m₂.right := by
      rw [← m₁.w, hm', m₂.w]
    refine D.topology.superset_covering ?_
      (Functor.IsCoveringFlat.cone_maps_mem (G := f.functor) (K := D.topology) u.hom hpar)
    rintro d' q ⟨c, a, s, ha, hs⟩
    let w : Comma (𝟭 D.cat) f.functor := ⟨d', c, s⟩
    let j : w ⟶ u := ⟨q, a, hs.symm⟩
    refine ⟨w, j, 𝟙 d', ?_, (Category.id_comp q).symm⟩
    apply CommaMorphism.ext
    · change q ≫ m₁.left = q ≫ m₂.left
      rw [hm']
    · exact ha

/-- The vertical comorphism `π_C^f : (D ↓ f, K_f) ⟶ (C, J)`. -/
@[expose]
def giraudPiC {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    SiteComorphism (giraudSite f) C where
  functor := Comma.snd (𝟭 D.cat) f.functor
  isCocontinuous := giraudPiC_isCocontinuous f

/-- The vertical comorphism `π_D^f : (D ↓ f, K_f) ⟶ (D, K)`. -/
@[expose]
def giraudPiD {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    SiteComorphism (giraudSite f) D where
  functor := Comma.fst (𝟭 D.cat) f.functor
  isCocontinuous := giraudPiD_isCocontinuous f

/-- The vertical tabulator cone for `f` built on the Giraud topology `(D ↓ f, K_f)` as claimed in
Proposition 3.4.2 of the paper. -/
@[expose]
def giraudTabulatorCone {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    VerticalTabulatorCone (D := SiteLaxDouble.{u})
      (a := SiteLaxDouble.of C) (b := SiteLaxDouble.of D) f where
  pt := SiteLaxDouble.of (giraudSite f)
  π₀ := giraudPiC f
  π₁ := giraudPiD f
  cell :=
    { app := fun u ↦ u.hom
      naturality := fun _ _ m ↦ m.w }

private abbrev fin2Site : SmallSite.{0} := ⟨Cat.of (Fin 2), ⊥⟩
private abbrev punitSite : SmallSite.{0} := ⟨Cat.of (Discrete PUnit.{1}), ⊥⟩

private abbrev fin2ToPUnitFun : Fin 2 ⥤ Discrete PUnit.{1} :=
  (Functor.const (Fin 2)).obj (Discrete.mk PUnit.unit)

private lemma fin2ToPUnit_isSiteMorphism :
    fin2ToPUnitFun.IsSiteMorphism (⊥ : GrothendieckTopology (Fin 2))
      (⊥ : GrothendieckTopology (Discrete PUnit.{1})) := by
  have hfFlat : fin2ToPUnitFun.IsCoveringFlat (⊥ : GrothendieckTopology (Discrete PUnit.{1})) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine (⊥ : GrothendieckTopology (Discrete PUnit.{1})).covering_of_eq_top
        (Sieve.id_mem_iff_eq_top.mp ?_)
      exact ⟨StructuredArrow.mk (Y := (0 : Fin 2)) (𝟙 x)⟩
    · intro x U₁ U₂ _ _
      refine (⊥ : GrothendieckTopology (Discrete PUnit.{1})).covering_of_eq_top
        (Sieve.id_mem_iff_eq_top.mp ?_)
      exact ⟨(0 : Fin 2), homOfLE (Fin.zero_le U₁), homOfLE (Fin.zero_le U₂), 𝟙 x,
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    · intro x U₁ _ g _ _ _
      refine (⊥ : GrothendieckTopology (Discrete PUnit.{1})).covering_of_eq_top
        (Sieve.id_mem_iff_eq_top.mp ?_)
      exact ⟨U₁, 𝟙 U₁, g, Subsingleton.elim _ _, by simp⟩
  have hfCP : CoverPreserving (⊥ : GrothendieckTopology (Fin 2))
      (⊥ : GrothendieckTopology (Discrete PUnit.{1})) fin2ToPUnitFun := by
    refine ⟨fun {c S} hS ↦ ?_⟩
    have htop : S = ⊤ := hS
    subst htop
    refine (⊥ : GrothendieckTopology (Discrete PUnit.{1})).covering_of_eq_top
      (Sieve.id_mem_iff_eq_top.mp ?_)
    exact ⟨c, 𝟙 c, 𝟙 (fin2ToPUnitFun.obj c), trivial, by simp⟩
  exact Functor.IsSiteMorphism.of_coverPreserving hfCP

private abbrev fin2ToPUnitMorphism : SiteMorphism fin2Site punitSite where
  functor := fin2ToPUnitFun
  isSiteMorphism := fin2ToPUnit_isSiteMorphism

private lemma fin2Hom_le {x y : Fin 2} (f : x ⟶ y) : x ≤ y := f.le

private lemma punitHom_eq {x y : Discrete PUnit.{1}} (f g : x ⟶ y) : f = g :=
  Subsingleton.elim f g

/-- **Case-1 Disproof of Proposition 3.4.2 (Giraud topology)**: Equipped with the Giraud topology
`K_f`, the comma cone `giraudTabulatorCone f` is NOT in general a vertical tabulator in
`SiteLaxDouble`. Specifically, for `C = (Fin 2, ⊥)`, `D = (Discrete PUnit, ⊥)`, and the unique
morphism of sites `f : C ⟶ D`, the cone `(B = D, G = const 1, H = id, φ = 𝟙 _)` admits no
comorphism lift `k : B ⟶ (D ↓ f, K_f)`. -/
theorem not_isVerticalTabulator_giraudTopology :
    ∃ (C D : SmallSite.{0}) (f : SiteMorphism C D),
      ¬ IsVerticalTabulator (giraudTabulatorCone f) := by
  let fin2Val : fin2Site.cat → Fin 2 := id
  refine ⟨fin2Site, punitSite, fin2ToPUnitMorphism, fun hTab ↦ ?_⟩
  let GFun : Discrete PUnit.{1} ⥤ Fin 2 := (Functor.const (Discrete PUnit.{1})).obj (1 : Fin 2)
  have hGcoc : GFun.IsCocontinuous punitSite.topology fin2Site.topology := by
    refine ⟨fun {x S} hS ↦ ?_⟩
    have htop : S = ⊤ := hS
    subst htop
    exact punitSite.topology.top_mem x
  let G : SiteLaxDouble.of punitSite ⟶ SiteLaxDouble.of fin2Site := ⟨GFun, hGcoc⟩
  let H : SiteLaxDouble.of punitSite ⟶ SiteLaxDouble.of punitSite := 𝟙 (SiteLaxDouble.of punitSite)
  let φ : Sq (D := SiteLaxDouble.{0}) (hId (SiteLaxDouble.of punitSite)) G H fin2ToPUnitMorphism :=
    { app := fun _ ↦ (𝟙 (Discrete.mk PUnit.unit) : Discrete.mk PUnit.unit ⟶ Discrete.mk PUnit.unit)
      naturality := fun _ _ _ ↦ punitHom_eq _ _ }
  obtain ⟨k, ⟨hk₀, _, _⟩, _⟩ := hTab.uniq_lift φ
  let u : Comma (𝟭 punitSite.cat) fin2ToPUnitMorphism.functor :=
    k.functor.obj (Discrete.mk PUnit.unit)
  have hu_right : fin2Val u.right = (1 : Fin 2) :=
    congrArg (fun (m : SiteLaxDouble.of punitSite ⟶ SiteLaxDouble.of fin2Site) ↦
      fin2Val (m.functor.obj (Discrete.mk PUnit.unit))) hk₀
  let R : Sieve u :=
    { arrows := fun v _ ↦ fin2Val v.right = (0 : Fin 2)
      downward_closed := fun {v w} _ hv n ↦ by
        have hle : fin2Val w.right ≤ fin2Val v.right := fin2Hom_le n.right
        rw [hv] at hle
        exact Fin.le_zero_iff.mp hle }
  have hR_mem : R ∈ giraudTopology fin2ToPUnitMorphism u := by
    rw [mem_giraudTopology_iff]
    refine punitSite.topology.covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp ?_)
    let v₀ : Comma (𝟭 punitSite.cat) fin2ToPUnitMorphism.functor :=
      ⟨Discrete.mk PUnit.unit, (0 : Fin 2), 𝟙 (Discrete.mk PUnit.unit)⟩
    let m₀ : v₀ ⟶ u :=
      ⟨eqToHom (Subsingleton.elim (α := Discrete PUnit.{1}) _ _),
        @homOfLE (Fin 2) _ 0 (fin2Val u.right) (Fin.zero_le (fin2Val u.right)),
        punitHom_eq _ _⟩
    exact ⟨v₀, m₀, eqToHom (Subsingleton.elim (α := Discrete PUnit.{1}) _ _), rfl,
      punitHom_eq _ _⟩
  have hpull : R.functorPullback k.functor ∈ punitSite.topology (Discrete.mk PUnit.unit) :=
    k.isCocontinuous.cover_lift hR_mem
  have htop : R.functorPullback k.functor = (⊤ : Sieve (Discrete.mk PUnit.unit : punitSite.cat)) :=
    hpull
  have h0 : fin2Val u.right = (0 : Fin 2) := by
    have hmem : (R.functorPullback k.functor).arrows
        (𝟙 (Discrete.mk PUnit.unit : punitSite.cat)) := by
      rw [htop]; trivial
    exact hmem
  exact absurd (hu_right.symm.trans h0) (by decide)

/-- Non-vacuity witness for the standing hypotheses of Proposition 3.4.2: the counterexample
morphism `f : (Fin 2, ⊥) ⟶ (Discrete PUnit, ⊥)` is a genuine morphism of sites whose Giraud
topology is strictly between `⊥` and `⊤`. -/
theorem giraudTabulatorCone_nonvacuous :
    ∃ (C D : SmallSite.{0}) (f : SiteMorphism C D),
      giraudTopology f ≠ ⊥ ∧ giraudTopology f ≠ ⊤ := by
  let fin2Val : fin2Site.cat → Fin 2 := id
  refine ⟨fin2Site, punitSite, fin2ToPUnitMorphism, ?_, ?_⟩
  · intro hbot
    let u : Comma (𝟭 punitSite.cat) fin2ToPUnitMorphism.functor :=
      ⟨Discrete.mk PUnit.unit, (1 : Fin 2), 𝟙 (Discrete.mk PUnit.unit)⟩
    let R : Sieve u :=
      { arrows := fun v _ ↦ fin2Val v.right = (0 : Fin 2)
        downward_closed := fun {v w} _ hv n ↦ by
          have hle : fin2Val w.right ≤ fin2Val v.right := fin2Hom_le n.right
          rw [hv] at hle; exact Fin.le_zero_iff.mp hle }
    have hR : R ∈ giraudTopology fin2ToPUnitMorphism u := by
      rw [mem_giraudTopology_iff]
      refine punitSite.topology.covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp ?_)
      let v₀ : Comma (𝟭 punitSite.cat) fin2ToPUnitMorphism.functor :=
        ⟨Discrete.mk PUnit.unit, (0 : Fin 2), 𝟙 (Discrete.mk PUnit.unit)⟩
      let m₀ : v₀ ⟶ u :=
        ⟨𝟙 _, @homOfLE (Fin 2) _ 0 1 (by decide), punitHom_eq _ _⟩
      exact ⟨v₀, m₀, 𝟙 _, rfl, by simp [m₀]⟩
    rw [hbot] at hR
    have h1 : (1 : Fin 2) = 0 := by
      change R.arrows (𝟙 u); rw [hR]; trivial
    exact absurd h1 (by decide)
  · intro htop
    let u : Comma (𝟭 punitSite.cat) fin2ToPUnitMorphism.functor :=
      ⟨Discrete.mk PUnit.unit, (0 : Fin 2), 𝟙 (Discrete.mk PUnit.unit)⟩
    have hbot : (⊥ : Sieve u) ∈ giraudTopology fin2ToPUnitMorphism u := by rw [htop]; trivial
    rw [mem_giraudTopology_iff] at hbot
    have hmem : ((⊥ : Sieve u).functorPushforward
        (Comma.fst (𝟭 punitSite.cat) fin2ToPUnitMorphism.functor)).arrows (𝟙 u.left) := by
      have heq : (⊥ : Sieve u).functorPushforward
          (Comma.fst (𝟭 punitSite.cat) fin2ToPUnitMorphism.functor) = ⊤ := hbot
      rw [heq]; trivial
    obtain ⟨_, _, _, hm, _⟩ := hmem
    exact hm

/-! ### Sharp repair of Proposition 3.4.2: the tabulator topology -/

/-- The generating coverage for the sharp tabulator topology on `D ↓ f`, generated by the
functorial pullbacks of `C`-covering sieves along `π_C^f` and `D`-covering sieves along `π_D^f`. -/
def tabulatorCoverage {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    Coverage (Comma (𝟭 D.cat) f.functor) where
  coverings u :=
    { P | (∃ S ∈ C.topology u.right,
        P = (S.functorPullback (Comma.snd (𝟭 D.cat) f.functor)).arrows) ∨
      (∃ R ∈ D.topology u.left,
        P = (R.functorPullback (Comma.fst (𝟭 D.cat) f.functor)).arrows) }
  pullback := by
    rintro u v p P (⟨S, hS, rfl⟩ | ⟨R, hR, rfl⟩)
    · refine ⟨((S.pullback p.right).functorPullback (Comma.snd (𝟭 D.cat) f.functor)).arrows,
        Or.inl ⟨S.pullback p.right, C.topology.pullback_stable p.right hS, rfl⟩, ?_⟩
      intro w m hm
      exact ⟨w, 𝟙 w, m ≫ p, hm, Category.id_comp _⟩
    · refine ⟨((R.pullback p.left).functorPullback (Comma.fst (𝟭 D.cat) f.functor)).arrows,
        Or.inr ⟨R.pullback p.left, D.topology.pullback_stable p.left hR, rfl⟩, ?_⟩
      intro w m hm
      exact ⟨w, 𝟙 w, m ≫ p, hm, Category.id_comp _⟩

/-- The **tabulator topology** on `D ↓ f`: the coarsest Grothendieck topology making both
projections `π_C^f` and `π_D^f` comorphisms of sites. -/
def tabulatorTopology {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    GrothendieckTopology (Comma (𝟭 D.cat) f.functor) :=
  (tabulatorCoverage f).toGrothendieck

/-- The tabulator topology is coarser than or equal to the Giraud topology. -/
theorem tabulatorTopology_le_giraudTopology {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    tabulatorTopology f ≤ giraudTopology f := by
  rw [tabulatorTopology, (Coverage.gi (C := Comma (𝟭 D.cat) f.functor)).gc]
  rintro u P (⟨S, hS, rfl⟩ | ⟨R, hR, rfl⟩)
  · rw [GrothendieckTopology.mem_toCoverage_iff, Sieve.generate_sieve]
    exact (giraudPiC_isCocontinuous f).cover_lift hS
  · rw [GrothendieckTopology.mem_toCoverage_iff, Sieve.generate_sieve]
    exact (giraudPiD_isCocontinuous f).cover_lift hR

/-- `π_C^f` is a comorphism of sites for `tabulatorTopology f`. -/
theorem tabulatorPiC_isCocontinuous {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    (Comma.snd (𝟭 D.cat) f.functor).IsCocontinuous (tabulatorTopology f) C.topology :=
  ⟨fun hS ↦ Coverage.mem_toGrothendieck_sieves_of_superset (tabulatorCoverage f) le_rfl
    (Or.inl ⟨_, hS, rfl⟩)⟩

/-- `π_D^f` is a comorphism of sites for `tabulatorTopology f`. -/
theorem tabulatorPiD_isCocontinuous {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    (Comma.fst (𝟭 D.cat) f.functor).IsCocontinuous (tabulatorTopology f) D.topology :=
  ⟨fun hR ↦ Coverage.mem_toGrothendieck_sieves_of_superset (tabulatorCoverage f) le_rfl
    (Or.inr ⟨_, hR, rfl⟩)⟩

private def functorPushforwardUpperTopology {B E : Type u} [Category.{u} B] [Category.{u} E]
    (L : GrothendieckTopology B) (k : B ⥤ E) : GrothendieckTopology E where
  sieves e := { T | ∀ (b : B) (φ : k.obj b ⟶ e), (T.pullback φ).functorPullback k ∈ L b }
  top_mem' _ _ _ := L.top_mem _
  pullback_stable' _ _ _ p hS b φ := by
    simpa [Sieve.pullback_comp] using hS b (φ ≫ p)
  transitive' _ S hS R hR b φ := by
    refine L.transitive (hS b φ) _ fun b' w hw ↦ ?_
    have hRw := hR (f := k.map w ≫ φ) hw b' (𝟙 (k.obj b'))
    have hEq : ((R.pullback φ).functorPullback k).pullback w =
        ((R.pullback (k.map w ≫ φ)).pullback (𝟙 (k.obj b'))).functorPullback k := by
      ext b'' u
      simp [Sieve.pullback_apply, Category.assoc]
    rw [hEq]
    exact hRw

/-- Universal property of `tabulatorTopology f` for comorphisms: a functor `k : B ⥤ D ↓ f` is
cocontinuous into `tabulatorTopology f` iff its composites `k ⋙ π_C^f` and `k ⋙ π_D^f` are
cocontinuous. -/
theorem isCocontinuous_to_tabulatorTopology {B C D : SmallSite.{u}} (f : SiteMorphism C D)
    (k : B.cat ⥤ Comma (𝟭 D.cat) f.functor)
    (hC : (k ⋙ Comma.snd (𝟭 D.cat) f.functor).IsCocontinuous B.topology C.topology)
    (hD : (k ⋙ Comma.fst (𝟭 D.cat) f.functor).IsCocontinuous B.topology D.topology) :
    k.IsCocontinuous B.topology (tabulatorTopology f) := by
  have hle : tabulatorTopology f ≤ functorPushforwardUpperTopology B.topology k := by
    rw [tabulatorTopology, (Coverage.gi (C := Comma (𝟭 D.cat) f.functor)).gc]
    rintro u P (⟨S, hS, rfl⟩ | ⟨R, hR, rfl⟩)
    · rw [GrothendieckTopology.mem_toCoverage_iff, Sieve.generate_sieve]
      intro b φ
      have hpb : S.pullback φ.right ∈ C.topology ((k ⋙ Comma.snd (𝟭 D.cat) f.functor).obj b) :=
        C.topology.pullback_stable φ.right hS
      exact hC.cover_lift hpb
    · rw [GrothendieckTopology.mem_toCoverage_iff, Sieve.generate_sieve]
      intro b φ
      have hpb : R.pullback φ.left ∈ D.topology ((k ⋙ Comma.fst (𝟭 D.cat) f.functor).obj b) :=
        D.topology.pullback_stable φ.left hR
      exact hD.cover_lift hpb
  refine ⟨fun {b T} hT ↦ ?_⟩
  have h := hle (k.obj b) hT b (𝟙 (k.obj b))
  simpa using h

/-- The bundled tabulator site `(D ↓ f, tabulatorTopology f)`. -/
@[expose]
def tabulatorSite {C D : SmallSite.{u}} (f : SiteMorphism C D) : SmallSite.{u} where
  cat := Cat.of (Comma (𝟭 D.cat) f.functor)
  topology := tabulatorTopology f

/-- The vertical comorphism `π_C^f : tabulatorSite f ⟶ C`. -/
@[expose]
def tabulatorPiC {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    SiteComorphism (tabulatorSite f) C where
  functor := Comma.snd (𝟭 D.cat) f.functor
  isCocontinuous := tabulatorPiC_isCocontinuous f

/-- The vertical comorphism `π_D^f : tabulatorSite f ⟶ D`. -/
@[expose]
def tabulatorPiD {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    SiteComorphism (tabulatorSite f) D where
  functor := Comma.fst (𝟭 D.cat) f.functor
  isCocontinuous := tabulatorPiD_isCocontinuous f

/-- The repaired vertical tabulator cone for `f` in `SiteLaxDouble.{u}`. -/
@[expose]
def tabulatorCone {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    VerticalTabulatorCone (D := SiteLaxDouble.{u})
      (a := SiteLaxDouble.of C) (b := SiteLaxDouble.of D) f where
  pt := SiteLaxDouble.of (tabulatorSite f)
  π₀ := tabulatorPiC f
  π₁ := tabulatorPiD f
  cell :=
    { app := fun u ↦ u.hom
      naturality := fun _ _ m ↦ m.w }

private lemma natTrans_app_heq {X Y : Type u} [Category.{u} X] [Category.{u} Y]
    {F₁ F₂ G₁ G₂ : X ⥤ Y} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {α₁ : F₁ ⟶ G₁} {α₂ : F₂ ⟶ G₂} (hα : HEq α₁ α₂) (x : X) :
    HEq (α₁.app x) (α₂.app x) := by
  subst hF hG
  cases hα
  rfl

private lemma tabulator_vCompSq_app {C D : SmallSite.{u}} (f : SiteMorphism C D)
    {c : SiteLaxDouble.{u}} (k : c ⟶ (tabulatorCone f).pt) (x : c.toSite.cat) :
    (vCompSq (D := SiteLaxDouble.{u}) (hIdSq k) (tabulatorCone f).cell).app x =
      (k.functor.obj x).hom := by
  change 𝟙 (k.functor.obj x).left ≫ (k.functor.obj x).hom = (k.functor.obj x).hom
  exact Category.id_comp _

private lemma tabulator_lift_eq {C D : SmallSite.{u}} (f : SiteMorphism C D)
    {c : SiteLaxDouble.{u}} (k₁ k₂ : c ⟶ (tabulatorCone f).pt)
    (h₀ : k₁ ≫ (tabulatorCone f).π₀ = k₂ ≫ (tabulatorCone f).π₀)
    (h₁ : k₁ ≫ (tabulatorCone f).π₁ = k₂ ≫ (tabulatorCone f).π₁)
    (hφ : HEq (vCompSq (D := SiteLaxDouble.{u}) (hIdSq k₁) (tabulatorCone f).cell)
              (vCompSq (D := SiteLaxDouble.{u}) (hIdSq k₂) (tabulatorCone f).cell)) :
    k₁ = k₂ := by
  apply SiteComorphism.ext
  have hF0 : k₁.functor ⋙ Comma.snd (𝟭 D.cat) f.functor =
      k₂.functor ⋙ Comma.snd (𝟭 D.cat) f.functor :=
    congrArg SiteComorphism.functor h₀
  have hF1 : k₁.functor ⋙ Comma.fst (𝟭 D.cat) f.functor =
      k₂.functor ⋙ Comma.fst (𝟭 D.cat) f.functor :=
    congrArg SiteComorphism.functor h₁
  have hobj : ∀ x : c.toSite.cat, k₁.functor.obj x = k₂.functor.obj x := by
    intro x
    have hl : (k₁.functor.obj x).left = (k₂.functor.obj x).left :=
      congrArg (fun F ↦ F.obj x) hF1
    have hr : (k₁.functor.obj x).right = (k₂.functor.obj x).right :=
      congrArg (fun F ↦ F.obj x) hF0
    have hhom : HEq (k₁.functor.obj x).hom (k₂.functor.obj x).hom := by
      have hcomp := natTrans_app_heq
        (congrArg (fun m : c ⟶ SiteLaxDouble.of D ↦ (hId c).functor ⋙ m.functor) h₁)
        (congrArg (fun m : c ⟶ SiteLaxDouble.of C ↦ m.functor ⋙ f.functor) h₀)
        hφ x
      rw [tabulator_vCompSq_app f k₁ x, tabulator_vCompSq_app f k₂ x] at hcomp
      exact hcomp
    cases hx₁ : k₁.functor.obj x with
    | mk l₁ r₁ hom₁ =>
      cases hx₂ : k₂.functor.obj x with
      | mk l₂ r₂ hom₂ =>
        rw [hx₁, hx₂] at hl hr hhom
        dsimp at hl hr hhom
        subst hl hr
        cases eq_of_heq hhom
        rfl
  refine CategoryTheory.Functor.ext hobj fun x y g ↦ ?_
  have hL : ∀ {u v : (tabulatorCone f).pt.toSite.cat} (h : u = v),
      (Comma.fst (𝟭 D.cat) f.functor).map (eqToHom h) =
        eqToHom (congrArg (Comma.fst (𝟭 D.cat) f.functor).obj h) := fun h ↦ by subst h; rfl
  have hR : ∀ {u v : (tabulatorCone f).pt.toSite.cat} (h : u = v),
      (Comma.snd (𝟭 D.cat) f.functor).map (eqToHom h) =
        eqToHom (congrArg (Comma.snd (𝟭 D.cat) f.functor).obj h) := fun h ↦ by subst h; rfl
  apply CommaMorphism.ext
  · have hm1 := Functor.congr_hom hF1 g
    rw [← hL (hobj x), ← hL (hobj y).symm] at hm1
    exact hm1
  · have hm0 := Functor.congr_hom hF0 g
    rw [← hR (hobj x), ← hR (hobj y).symm] at hm0
    exact hm0

/-- **Sharp Repair of Proposition 3.4.2**: Equipped with `tabulatorTopology f`, the comma cone
`tabulatorCone f` is a genuine vertical tabulator for the horizontal morphism `f` in
`SiteLaxDouble.{u}`, satisfying both the 1-cell universal property and the 2-cell tetrahedron
condition. -/
theorem isVerticalTabulator_tabulatorTopology {C D : SmallSite.{u}} (f : SiteMorphism C D) :
    IsVerticalTabulator (tabulatorCone f) := by
  refine ⟨?_, ?_⟩
  · intro c u v φ
    let kFun : c.toSite.cat ⥤ Comma (𝟭 D.cat) f.functor :=
      { obj := fun x ↦ ⟨v.functor.obj x, u.functor.obj x, φ.app x⟩
        map := fun g ↦ ⟨v.functor.map g, u.functor.map g, φ.naturality g⟩
        map_id := fun x ↦ by
          apply CommaMorphism.ext <;> simp
        map_comp := fun g₁ g₂ ↦ by
          apply CommaMorphism.ext <;> simp }
    have hkC : kFun ⋙ Comma.snd (𝟭 D.cat) f.functor = u.functor := rfl
    have hkD : kFun ⋙ Comma.fst (𝟭 D.cat) f.functor = v.functor := rfl
    have hkcoc : kFun.IsCocontinuous c.toSite.topology (tabulatorTopology f) :=
      isCocontinuous_to_tabulatorTopology f kFun
        (hkC.symm ▸ u.isCocontinuous) (hkD.symm ▸ v.isCocontinuous)
    let k : c ⟶ (tabulatorCone f).pt := ⟨kFun, hkcoc⟩
    have hk₀ : k ≫ (tabulatorCone f).π₀ = u := SiteComorphism.ext hkC
    have hk₁ : k ≫ (tabulatorCone f).π₁ = v := SiteComorphism.ext hkD
    have hkφ : HEq (vCompSq (D := SiteLaxDouble.{u}) (hIdSq k) (tabulatorCone f).cell) φ := by
      refine heq_of_eq ?_
      apply NatTrans.ext
      funext x
      exact tabulator_vCompSq_app f k x
    refine ⟨k, ⟨hk₀, hk₁, hkφ⟩, fun k' ⟨hk'₀, hk'₁, hk'φ⟩ ↦ ?_⟩
    exact tabulator_lift_eq f k' k (hk'₀.trans hk₀.symm) (hk'₁.trans hk₁.symm)
      (hk'φ.trans hkφ.symm)
  · intro c₁ c₂ h u₁ v₁ u₂ v₂ φ₁ φ₂ k₁ k₂ hk₁₀ hk₁₁ hφ₁ hk₂₀ hk₂₁ hφ₂ γ κ hcompat
    subst hk₁₀ hk₁₁ hk₂₀ hk₂₁
    have hφ₁' := eq_of_heq hφ₁
    have hφ₂' := eq_of_heq hφ₂
    subst hφ₁' hφ₂'
    have hcompat_app : ∀ x : c₁.toSite.cat,
        κ.app x ≫ (k₁.functor.obj x).hom =
          (k₂.functor.obj (h.functor.obj x)).hom ≫ f.functor.map (γ.app x) := by
      intro x
      have hEq := natTrans_app_heq
        (show (h.comp (hId c₂)).functor ⋙ (k₂ ≫ (tabulatorCone f).π₁).functor =
            ((hId c₁).comp h).functor ⋙ (k₂ ≫ (tabulatorCone f).π₁).functor from rfl)
        (show (k₁ ≫ (tabulatorCone f).π₀).functor ⋙ ((hId (SiteLaxDouble.of C)).comp f).functor =
            (k₁ ≫ (tabulatorCone f).π₀).functor ⋙ (f.comp (hId (SiteLaxDouble.of D))).functor
            from rfl)
        hcompat x
      have heq := eq_of_heq hEq
      have hL : (hCompSq (D := SiteLaxDouble.{u}) γ
          (vCompSq (D := SiteLaxDouble.{u}) (hIdSq k₂) (tabulatorCone f).cell)).app x =
          (k₂.functor.obj (h.functor.obj x)).hom ≫ f.functor.map (γ.app x) := by
        change (vCompSq (D := SiteLaxDouble.{u}) (hIdSq k₂) (tabulatorCone f).cell).app
            (h.functor.obj x) ≫ f.functor.map (γ.app x) = _
        rw [tabulator_vCompSq_app f k₂ (h.functor.obj x)]
        rfl
      have hR : (hCompSq (D := SiteLaxDouble.{u})
          (vCompSq (D := SiteLaxDouble.{u}) (hIdSq k₁) (tabulatorCone f).cell) κ).app x =
          κ.app x ≫ (k₁.functor.obj x).hom := by
        change κ.app x ≫ (vCompSq (D := SiteLaxDouble.{u}) (hIdSq k₁)
            (tabulatorCone f).cell).app x = _
        rw [tabulator_vCompSq_app f k₁ x]
        rfl
      rw [hL, hR] at heq
      exact heq.symm
    let θ : Sq (D := SiteLaxDouble.{u}) h k₁ k₂ (hId (tabulatorCone f).pt) :=
      { app := fun x ↦ ⟨κ.app x, γ.app x, hcompat_app x⟩
        naturality := fun x y g ↦ by
          apply CommaMorphism.ext
          · exact κ.naturality g
          · exact γ.naturality g }
    have hθ₀ : HEq (vCompSq (D := SiteLaxDouble.{u}) θ (hIdSq (tabulatorCone f).π₀)) γ := by
      refine heq_of_eq ?_
      apply NatTrans.ext
      funext x
      change γ.app x ≫ 𝟙 _ = γ.app x
      exact Category.comp_id _
    have hθ₁ : HEq (vCompSq (D := SiteLaxDouble.{u}) θ (hIdSq (tabulatorCone f).π₁)) κ := by
      refine heq_of_eq ?_
      apply NatTrans.ext
      funext x
      change κ.app x ≫ 𝟙 _ = κ.app x
      exact Category.comp_id _
    refine ⟨θ, ⟨hθ₀, hθ₁⟩, fun θ' ⟨hθ'₀, hθ'₁⟩ ↦ ?_⟩
    have h0 := eq_of_heq hθ'₀
    have h1 := eq_of_heq hθ'₁
    apply NatTrans.ext
    funext x
    apply CommaMorphism.ext
    · have hx1 : (θ'.app x).left ≫ 𝟙 _ = κ.app x := congr_app h1 x
      simpa [θ] using hx1
    · have hx0 : (θ'.app x).right ≫ 𝟙 _ = γ.app x := congr_app h0 x
      simpa [θ] using hx0

end Papers.arxiv_2505_08766
