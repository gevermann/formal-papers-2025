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

public import Papers.arxiv_2505_08766.CoalgebrasOfSites

/-!
# Section 4.4: The Indexed Cofree Site Construction and `p`-Coverages

Formalization of Section 4.4 of Caramello–Osmond (*Morphisms and comorphisms of sites I -- Double
categories of sites*, `arXiv:2505.08766`): the strict slice 2-category `StrictSliceCat`,
`p`-saturation `IsPSaturated` / `pSaturation`, the indexed cofree site `IndexedCofreeSite`,
pointwise comultiplication and coassociativity, Case-2 refutation of `𝕋(m)` functoriality and
global 2-comonad structure, Proposition 4.4.2, Lemma 4.4.3, and Theorem 4.4.4. Standard Lean
axioms only.
-/

public section
namespace Papers.arxiv_2505_08766
open CategoryTheory Bicategory
universe w v v₁ v₂ u u₁ u₂

private lemma mem_transport_sieve {E : Type u} [Category.{v} E] {a b d : E} (h : a = b)
    (S : Sieve a) (w : d ⟶ b) : (h ▸ S : Sieve b) w ↔ S (w ≫ eqToHom h.symm) := by
  subst h; simp only [eqToHom_refl, Category.comp_id]
private lemma sieve_functorPullback_pullback {C : Type u} [Category.{v} C]
    {D : Type u₂} [Category.{v₂} D] (f : C ⥤ D) {c c' : C} (u : c ⟶ c') (R : Sieve (f.obj c')) :
    (R.pullback (f.map u)).functorPullback f = (R.functorPullback f).pullback u := by
  ext Y g; change R (f.map g ≫ f.map u) ↔ R (f.map (g ≫ u)); rw [f.map_comp]
private lemma transport_sieveFilter_sieves {C : Type u} [Category.{v} C]
    {a b : C} (h : a = b) (F : SieveFilter a) (S : Sieve b) :
    S ∈ (h ▸ F : SieveFilter b).sieves ↔ (h.symm ▸ S : Sieve a) ∈ F.sieves := by subst h; rfl
private lemma pullback_transport_sieve {C : Type u} [Category.{v} C]
    {X Y X' Y' : C} (hX : X' = X) (hY : Y' = Y) (f : Y ⟶ X) (g : Y' ⟶ X')
    (hg : g = eqToHom hY ≫ f ≫ eqToHom hX.symm) (S : Sieve X) :
    (hX.symm ▸ S : Sieve X').pullback g = (hY.symm ▸ S.pullback f : Sieve Y') := by
  subst hX hY; rw [hg]; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-! ## Section 4.4: The indexed construction `𝕋_C` -/

section IndexedConstruction
/-- Objects of the strict slice 2-category `Cat / C`: pairs `(D, p)` with `p : D ⥤ C`. -/
structure StrictSliceCat (C : Cat.{u, u}) where
  /-- Domain small category `D`. -/
  cat : Cat.{u, u}
  /-- Projection functor `p : D ⥤ C`. -/
  proj : cat ⥤ C
/-- Strict 1-morphisms in `StrictSliceCat C`: functors `m : D ⥤ B` with `m ⋙ q = p`. -/
@[ext] structure StrictSliceHom {C : Cat.{u, u}} (X Y : StrictSliceCat C) where
  /-- Underlying functor `m : X.cat ⥤ Y.cat`. -/
  functor : X.cat ⥤ Y.cat
  /-- Strict triangle commutation `m ⋙ Y.proj = X.proj`. -/
  comm : functor ⋙ Y.proj = X.proj
/-- 2-morphisms in `StrictSliceCat C`: natural transformations `α : m₁ ⟶ m₂` over `C`. -/
@[ext] structure StrictSliceTwoHom {C : Cat.{u, u}} {X Y : StrictSliceCat C}
    (m₁ m₂ : StrictSliceHom X Y) where
  /-- Underlying natural transformation `α : m₁.functor ⟶ m₂.functor`. -/
  natTrans : m₁.functor ⟶ m₂.functor
  /-- Verticality over `C`: `whiskerRight α Y.proj = eqToHom (m₁.comm.trans m₂.comm.symm)`. -/
  whisker_eq : Functor.whiskerRight natTrans Y.proj = eqToHom (m₁.comm.trans m₂.comm.symm)
private lemma slice_whiskerRight_eq {C D B E : Type u} [Category.{u} C] [Category.{u} D]
    [Category.{u} B] [Category.{u} E] {m₁ m₂ : D ⥤ B} (β : m₁ ⟶ m₂) (k : B ⥤ E)
    {p : D ⥤ C} {q : B ⥤ C} {r : E ⥤ C} (hm₁ : m₁ ⋙ q = p) (hm₂ : m₂ ⋙ q = p) (hk : k ⋙ r = q)
    (hβ : Functor.whiskerRight β q = eqToHom (hm₁.trans hm₂.symm)) :
    Functor.whiskerRight (Functor.whiskerRight β k) r =
      eqToHom ((by rw [Functor.assoc, hk, hm₁] : (m₁ ⋙ k) ⋙ r = p).trans
        (by rw [Functor.assoc, hk, hm₂] : (m₂ ⋙ k) ⋙ r = p).symm) := by
  subst hk; ext x; have hx := congrArg (fun η ↦ η.app x) hβ
  simpa only [Functor.whiskerRight_app, Functor.comp_map, eqToHom_app] using hx
private lemma slice_refl_comp {E : Type u} [Category.{u} E] {a b : E} (f : a ⟶ b) :
    f = 𝟙 a ≫ f ≫ 𝟙 b := by rw [Category.comp_id, Category.id_comp]
/-- Category structure on morphisms between two objects of `StrictSliceCat C`. -/
@[expose, instance_reducible] def sliceHomCat {C : Cat.{u, u}} (X Y : StrictSliceCat C) :
    Category (StrictSliceHom X Y) where
  Hom := StrictSliceTwoHom
  id m := ⟨𝟙 m.functor, by simp only [Functor.whiskerRight_id', eqToHom_refl]⟩
  comp α β := ⟨α.natTrans ≫ β.natTrans, by
    rw [Functor.whiskerRight_comp, α.whisker_eq, β.whisker_eq, eqToHom_trans]⟩
  id_comp _ := StrictSliceTwoHom.ext (Category.id_comp _)
  comp_id _ := StrictSliceTwoHom.ext (Category.comp_id _)
  assoc _ _ _ := StrictSliceTwoHom.ext (Category.assoc _ _ _)
instance StrictSliceCat.instBicategory (C : Cat.{u, u}) : Bicategory (StrictSliceCat C) where
  Hom X Y := StrictSliceHom X Y; id X := ⟨𝟭 X.cat, Functor.id_comp _⟩
  comp m n := ⟨m.functor ⋙ n.functor, by rw [Functor.assoc, n.comm, m.comm]⟩
  homCategory := sliceHomCat
  whiskerLeft m _ _ α := ⟨Functor.whiskerLeft m.functor α.natTrans, by
    ext x; have hx := congrArg (fun η ↦ η.app (m.functor.obj x)) α.whisker_eq
    simpa only [Functor.whiskerRight_app, Functor.whiskerLeft_app, eqToHom_app] using hx⟩
  whiskerRight {a b c f g} α n := ⟨Functor.whiskerRight α.natTrans n.functor, by
    exact slice_whiskerRight_eq α.natTrans n.functor f.comm g.comm n.comm α.whisker_eq⟩
  associator _ _ _ := @Iso.refl _ (sliceHomCat _ _) _
  leftUnitor _ := @Iso.refl _ (sliceHomCat _ _) _; rightUnitor _ := @Iso.refl _ (sliceHomCat _ _) _
  whiskerLeft_id _ _ := StrictSliceTwoHom.ext (by ext; rfl)
  whiskerLeft_comp _ _ _ _ _ _ := StrictSliceTwoHom.ext (by ext; rfl)
  id_whiskerRight f g := StrictSliceTwoHom.ext (by ext x; exact g.functor.map_id (f.functor.obj x))
  comp_whiskerRight _ _ h := StrictSliceTwoHom.ext (by ext x; exact h.functor.map_comp _ _)
  whisker_exchange _ θ := StrictSliceTwoHom.ext (by ext x; exact (θ.natTrans.naturality _).symm)
  id_whiskerLeft _ := StrictSliceTwoHom.ext (by ext x; exact slice_refl_comp _)
  whiskerRight_id _ := StrictSliceTwoHom.ext (by ext x; exact slice_refl_comp _)
  comp_whiskerLeft _ _ _ _ _ := StrictSliceTwoHom.ext (by ext x; exact slice_refl_comp _)
  whiskerRight_comp _ _ _ := StrictSliceTwoHom.ext (by ext x; exact slice_refl_comp _)
  whisker_assoc _ _ _ _ _ := StrictSliceTwoHom.ext (by ext x; exact slice_refl_comp _)
  pentagon _ _ _ i := StrictSliceTwoHom.ext (by
    ext x; change i.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [i.functor.map_id, Category.id_comp])
  triangle _ g := StrictSliceTwoHom.ext (by
    ext x; change 𝟙 _ ≫ 𝟙 _ = g.functor.map (𝟙 _); rw [g.functor.map_id, Category.id_comp])
instance StrictSliceCat.instStrict (C : Cat.{u, u}) : Bicategory.Strict (StrictSliceCat C) where
  id_comp _ := by rfl
  comp_id _ := by rfl
  assoc _ _ _ := by rfl
  leftUnitor_eqToIso _ := by exact Iso.ext (StrictSliceTwoHom.ext (by ext; rfl))
  rightUnitor_eqToIso _ := by exact Iso.ext (StrictSliceTwoHom.ext (by ext; rfl))
  associator_eqToIso _ _ _ := by exact Iso.ext (StrictSliceTwoHom.ext (by ext; rfl))
/-- Underlying functor of a 1-morphism in `StrictSliceCat C`. -/
def StrictSliceCat.homFunctor {C : Cat.{u, u}} {X Y : StrictSliceCat C}
    (m : X ⟶ Y) : X.cat ⥤ Y.cat := (@StrictSliceHom.functor C X Y m)
@[simp] lemma StrictSliceCat.homFunctor_comp {C : Cat.{u, u}} {X Y Z : StrictSliceCat C}
    (m : X ⟶ Y) (n : Y ⟶ Z) :
    StrictSliceCat.homFunctor (m ≫ n) = StrictSliceCat.homFunctor m ⋙ StrictSliceCat.homFunctor n :=
  by rfl

section IndexedAPI
variable {C : Type u₂} [Category.{v₂} C] {D : Type u₁} [Category.{v₁} D]
/-- A sieve filter `F` on `d : D` is `p`-saturated along `p : D ⥤ C` (Section 4.4). -/
@[expose] def IsPSaturated (p : D ⥤ C) {d : D} (F : SieveFilter d) : Prop :=
  ∀ R S : Sieve d, R ∈ F.sieves → R.functorPushforward p = S.functorPushforward p → S ∈ F.sieves
/-- The `p`-saturation `pSaturation p F` of a sieve filter `F` along `p : D ⥤ C`. -/
@[expose] def pSaturation (p : D ⥤ C) {d : D} (F : SieveFilter d) : SieveFilter d where
  sieves := { R : Sieve d | ∃ S ∈ F.sieves, S.functorPushforward p ≤ R.functorPushforward p }
  top_mem := ⟨⊤, F.top_mem, by rw [Sieve.functorPushforward_top]⟩
  up_closed _ _ := fun ⟨S, hS, hle⟩ hRT ↦
    ⟨S, hS, hle.trans (Sieve.functorPushforward_monotone p d hRT)⟩
@[simp] lemma mem_pSaturation_iff (p : D ⥤ C) {d : D} (F : SieveFilter d) (R : Sieve d) :
    R ∈ (pSaturation p F).sieves ↔
      ∃ S ∈ F.sieves, S.functorPushforward p ≤ R.functorPushforward p := by
  simp only [pSaturation, Set.mem_ofPred_eq]
private lemma sieve_functorPushforward_sup (p : D ⥤ C) {d : D} (S R : Sieve d) :
    (S ⊔ R).functorPushforward p = S.functorPushforward p ⊔ R.functorPushforward p := by
  ext c g; refine ⟨fun ⟨Y, u, h, hu, e⟩ ↦ hu.elim (fun h1 ↦ Or.inl ⟨Y, u, h, h1, e⟩)
    (fun h2 ↦ Or.inr ⟨Y, u, h, h2, e⟩), fun h ↦ h.elim (fun ⟨Y, u, k, hu, e⟩ ↦
      ⟨Y, u, k, Or.inl hu, e⟩) (fun ⟨Y, u, k, hu, e⟩ ↦ ⟨Y, u, k, Or.inr hu, e⟩)⟩
/-- Equality-based characterization of `pSaturation` for any upset `F`. -/
theorem mem_pSaturation_iff_eq (p : D ⥤ C) {d : D} (F : SieveFilter d) (R : Sieve d) :
    R ∈ (pSaturation p F).sieves ↔
      ∃ S ∈ F.sieves, S.functorPushforward p = R.functorPushforward p := by
  rw [mem_pSaturation_iff]
  exact ⟨fun ⟨S, hS, hle⟩ ↦ ⟨S ⊔ R, F.up_closed hS le_sup_left, by
    rw [sieve_functorPushforward_sup, sup_eq_right.mpr hle]⟩, fun ⟨S, hS, heq⟩ ↦ ⟨S, hS, heq.le⟩⟩
theorem isPSaturated_pSaturation (p : D ⥤ C) {d : D} (F : SieveFilter d) :
    IsPSaturated p (pSaturation p F) := fun _ _ hR heq ↦ by
  rw [mem_pSaturation_iff] at hR ⊢; rcases hR with ⟨T, hT, hle⟩; exact ⟨T, hT, heq ▸ hle⟩
theorem isPSaturated_maximal (p : D ⥤ C) (d : D) : IsPSaturated p (SieveFilter.maximal d) :=
  fun _ _ _ _ ↦ trivial
theorem pSaturation_eq_self_iff (p : D ⥤ C) {d : D} (F : SieveFilter d) :
    pSaturation p F = F ↔ IsPSaturated p F :=
  ⟨fun h ↦ h ▸ isPSaturated_pSaturation p F, fun hsat ↦ by
    ext R; rw [mem_pSaturation_iff_eq]
    exact ⟨fun ⟨S, hS, heq⟩ ↦ hsat S R hS heq, fun hR ↦ ⟨R, hR, rfl⟩⟩⟩
/-- Lemma 4.4.3: Every sieve filter on `c : C` is `(𝟭 C)`-saturated. -/
theorem isPSaturated_id {E : Type u} [Category.{v} E] {c : E} (F : SieveFilter c) :
    IsPSaturated (𝟭 E) F := fun _ _ hR heq ↦ by
  rw [Sieve.functorPushforward_id, Sieve.functorPushforward_id] at heq; exact heq ▸ hR
/-- The indexed cofree site `𝕋(D, p)` over `p : D ⥤ C` (Section 4.4). -/
@[ext] structure IndexedCofreeSite (D : Type u₁) [Category.{v₁} D] (p : D ⥤ C) where
  /-- Underlying object in `D`. -/
  obj : D
  /-- `p`-saturated sieve filter on `obj`. -/
  filter : SieveFilter obj
  /-- Proof that `filter` is `p`-saturated. -/
  saturated : IsPSaturated p filter
instance IndexedCofreeSite.instCategory (D : Type u₁) [Category.{v₁} D] (p : D ⥤ C) :
    Category.{v₁} (IndexedCofreeSite D p) where
  Hom x y := { u : x.obj ⟶ y.obj // ∀ S ∈ y.filter.sieves, S.pullback u ∈ x.filter.sieves }
  id x := ⟨𝟙 x.obj, fun _ hS ↦ by simpa only [Sieve.pullback_id] using hS⟩
  comp u v := ⟨u.1 ≫ v.1, fun S hS ↦ by rw [Sieve.pullback_comp]; exact u.2 _ (v.2 _ hS)⟩
  id_comp _ := Subtype.ext (Category.id_comp _); comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)
/-- Canonical projection `π_{(D, p)} : 𝕋(D, p) ⥤ D`. -/
abbrev indexedCofreeProj (D : Type u₁) [Category.{v₁} D] (p : D ⥤ C) :
    IndexedCofreeSite D p ⥤ D where
  obj x := x.obj; map u := u.1
private lemma indexedCofree_heq_hom {p : D ⥤ C} {d d' : D} {F₁ F₂ : SieveFilter d}
    {G₁ G₂ : SieveFilter d'} {hF₁ : IsPSaturated p F₁} {hF₂ : IsPSaturated p F₂}
    {hG₁ : IsPSaturated p G₁} {hG₂ : IsPSaturated p G₂} (hF : F₁ = F₂) (hG : G₁ = G₂)
    {u : (⟨d, F₁, hF₁⟩ : IndexedCofreeSite D p) ⟶ ⟨d', G₁, hG₁⟩}
    {v : (⟨d, F₂, hF₂⟩ : IndexedCofreeSite D p) ⟶ ⟨d', G₂, hG₂⟩} (hval : u.1 = v.1) :
    HEq u v := by subst hF hG; exact heq_of_eq (Subtype.ext hval)
private lemma indexed_pullback_pushforward_eq (p : D ⥤ C) (x : IndexedCofreeSite D p)
    (S : Sieve x.obj) :
    (Sieve.functorPullback (X := x) (indexedCofreeProj D p) S).functorPushforward
        (indexedCofreeProj D p) = S := by
  ext d' w; exact ⟨fun ⟨_, _, h, hu, hEq⟩ ↦ hEq.symm ▸ S.downward_closed hu h, fun hw ↦
    ⟨⟨d', SieveFilter.maximal d', isPSaturated_maximal p d'⟩, ⟨w, fun _ _ ↦ trivial⟩, 𝟙 d',
      hw, (Category.id_comp w).symm⟩⟩
private lemma pullback_pushforward_le_of_indexed (p : D ⥤ C) {x y : IndexedCofreeSite D p}
    (u : x ⟶ y) (R : Sieve y) :
    (R.functorPushforward (indexedCofreeProj D p)).pullback u.1 ≤
      (R.pullback u).functorPushforward (indexedCofreeProj D p) := fun d'' w ⟨a, v, h, hv, hwu⟩ ↦
  let top : IndexedCofreeSite D p := ⟨d'', SieveFilter.maximal d'', isPSaturated_maximal p d''⟩
  let wTop : top ⟶ x := ⟨w, fun _ _ ↦ trivial⟩; let hTop : top ⟶ a := ⟨h, fun _ _ ↦ trivial⟩
  ⟨top, wTop, 𝟙 d'', by
    change R (wTop ≫ u); rw [show wTop ≫ u = hTop ≫ v from Subtype.ext hwu]
    exact R.downward_closed hv hTop, (Category.id_comp w).symm⟩
private lemma isPSaturated_transport {p : D ⥤ C} (x : IndexedCofreeSite D p) {d : D}
    (h : x.obj = d) : IsPSaturated p (h ▸ x.filter) := by
  cases x; dsimp only at h; subst h; assumption
private lemma indexedCofreeSite_mk_transport {p : D ⥤ C} (x : IndexedCofreeSite D p) {d : D}
    (h : x.obj = d) (F : SieveFilter d) (hF : F = h ▸ x.filter) (hs : IsPSaturated p F) :
    (⟨d, F, hs⟩ : IndexedCofreeSite D p) = x := by cases x; dsimp only at h hF; subst h hF; rfl
private lemma indexedCofreeSite_hom_heq_transport {p : D ⥤ C} {X Y : D} {f : X ⟶ Y}
    (a b : IndexedCofreeSite D p) (ha : a.obj = X) (hb : b.obj = Y)
    {Fa : SieveFilter X} {Fb : SieveFilter Y} (hFa : Fa = ha ▸ a.filter) (hFb : Fb = hb ▸ b.filter)
    {hsa : IsPSaturated p Fa} {hsb : IsPSaturated p Fb}
    (u : (⟨X, Fa, hsa⟩ : IndexedCofreeSite D p) ⟶ ⟨Y, Fb, hsb⟩) (v : a ⟶ b)
    (hu : u.1 = f) (hv : v.1 = eqToHom ha ≫ f ≫ eqToHom hb.symm) : HEq u v := by
  cases a; cases b; dsimp only at ha hb hFa hFb; subst ha hb hFa hFb
  exact heq_of_eq (Subtype.ext (hu.trans (by
    rw [hv]; simp only [eqToHom_refl, Category.id_comp, Category.comp_id])))
/-- The `(π ⋙ p)`-saturated stabilizing filter on `x : 𝕋(D, p)` (Section 4.4). -/
@[expose] def indexedStabilizingFilter (p : D ⥤ C) (x : IndexedCofreeSite D p) : SieveFilter x where
  sieves := { R : Sieve x | ∃ S ∈ x.filter.sieves,
    S.functorPushforward p ≤ R.functorPushforward (indexedCofreeProj D p ⋙ p) }
  top_mem := ⟨⊤, x.filter.top_mem, by
    rw [Sieve.functorPushforward_top, Sieve.functorPushforward_top]⟩
  up_closed _ _ := fun ⟨S, hS, hle⟩ hRT ↦
    ⟨S, hS, hle.trans (Sieve.functorPushforward_monotone (indexedCofreeProj D p ⋙ p) x hRT)⟩
@[simp] lemma mem_indexedStabilizingFilter_iff (p : D ⥤ C) (x : IndexedCofreeSite D p)
    (R : Sieve x) :
    R ∈ (indexedStabilizingFilter p x).sieves ↔ ∃ S ∈ x.filter.sieves,
      S.functorPushforward p ≤ R.functorPushforward (indexedCofreeProj D p ⋙ p) := by
  simp only [indexedStabilizingFilter, Set.mem_ofPred_eq]
lemma isPSaturated_indexedStabilizingFilter (p : D ⥤ C) (x : IndexedCofreeSite D p) :
    IsPSaturated (indexedCofreeProj D p ⋙ p) (indexedStabilizingFilter p x) := fun _ _ hR heq ↦ by
  rcases (mem_indexedStabilizingFilter_iff p x _).mp hR with ⟨T, hT, hle⟩
  exact (mem_indexedStabilizingFilter_iff p x _).mpr ⟨T, hT, heq ▸ hle⟩
/-- Pointwise comultiplication functor `δ_{(D, p)} : 𝕋(D, p) ⥤ 𝕋(𝕋(D, p), π ⋙ p)` (Section 4.4). -/
def indexedCofreeComul (D : Type u₁) [Category.{v₁} D] (p : D ⥤ C) :
    IndexedCofreeSite D p ⥤
      IndexedCofreeSite (IndexedCofreeSite D p) (indexedCofreeProj D p ⋙ p) where
  obj x := ⟨x, indexedStabilizingFilter p x, isPSaturated_indexedStabilizingFilter p x⟩
  map {x y} u := ⟨u, fun (R : Sieve y) hR ↦ (mem_indexedStabilizingFilter_iff p x _).mpr <| by
    rcases (mem_indexedStabilizingFilter_iff p y R).mp hR with ⟨S, hS, hle⟩
    have hRπ : (R.functorPushforward (indexedCofreeProj D p) : Sieve y.obj) ∈ y.filter.sieves := by
      rw [← (pSaturation_eq_self_iff p y.filter).mpr y.saturated, mem_pSaturation_iff]
      exact ⟨S, hS, by rwa [← Sieve.functorPushforward_comp]⟩
    refine ⟨(R.functorPushforward (indexedCofreeProj D p)).pullback u.1, u.2 _ hRπ, ?_⟩
    rw [Sieve.functorPushforward_comp]
    exact Sieve.functorPushforward_monotone p x.obj (pullback_pushforward_le_of_indexed p u R)⟩
  map_id _ := Subtype.ext rfl; map_comp _ _ := Subtype.ext rfl
/-- Action `𝕋(π_{(D, p)}) : 𝕋𝕋(D, p) ⥤ 𝕋(D, p)` along the projection `π_{(D, p)}`. -/
def indexedCofreeMapProj (D : Type u₁) [Category.{v₁} D] (p : D ⥤ C) :
    IndexedCofreeSite (IndexedCofreeSite D p) (indexedCofreeProj D p ⋙ p) ⥤
      IndexedCofreeSite D p where
  obj X := ⟨X.obj.obj, pSaturation p (filterPushforward (indexedCofreeProj D p) X.filter),
    isPSaturated_pSaturation p _⟩
  map {X Y} u := ⟨u.1.1, fun (R : Sieve Y.obj.obj) hR ↦ (mem_pSaturation_iff p _ _).mpr <| by
    rcases (mem_pSaturation_iff p _ R).mp hR with ⟨T, hT, hle⟩
    have hRpull :
        Sieve.functorPullback (X := Y.obj) (indexedCofreeProj D p) R ∈ Y.filter.sieves := by
      rw [← (pSaturation_eq_self_iff _ Y.filter).mpr Y.saturated, mem_pSaturation_iff]
      refine ⟨Sieve.functorPullback (X := Y.obj) (indexedCofreeProj D p) T,
        (mem_filterPushforward_iff _ _ _).mp hT, ?_⟩
      rw [Sieve.functorPushforward_comp, Sieve.functorPushforward_comp,
        indexed_pullback_pushforward_eq, indexed_pullback_pushforward_eq]; exact hle
    exact ⟨R.pullback u.1.1, (mem_filterPushforward_iff _ _ _).mpr
      (by rw [sieve_functorPullback_pullback (indexedCofreeProj D p) u.1 R]; exact u.2 _ hRpull),
      le_rfl⟩⟩
  map_id _ := Subtype.ext rfl; map_comp _ _ := Subtype.ext rfl
/-- Action `𝕋(J) : 𝕋(D, p) ⥤ 𝕋𝕋(D, p)` along any section `J : D ⥤ 𝕋(D, p)` of `π_{(D, p)}`. -/
def indexedCofreeMapSection (p : D ⥤ C) (J : D ⥤ IndexedCofreeSite D p)
    (hJ : J ⋙ indexedCofreeProj D p = 𝟭 D) :
    IndexedCofreeSite D p ⥤
      IndexedCofreeSite (IndexedCofreeSite D p) (indexedCofreeProj D p ⋙ p) where
  obj x := ⟨J.obj x.obj, pSaturation (indexedCofreeProj D p ⋙ p) (filterPushforward J x.filter),
    isPSaturated_pSaturation _ _⟩
  map {x y} u := ⟨J.map u.1,
    fun (R : Sieve (J.obj y.obj)) hR ↦ (mem_pSaturation_iff _ _ _).mpr <| by
    rcases (mem_pSaturation_iff _ _ R).mp hR with ⟨T, hT, hle⟩
    have hobj : ∀ d : D, (J.obj d).obj = d := fun d ↦ congrArg (fun F : D ⥤ D ↦ F.obj d) hJ
    have hmap : ∀ {d₁ d₂ : D} (w : d₁ ⟶ d₂),
        (J.map w).1 = eqToHom (hobj d₁) ≫ w ≫ eqToHom (hobj d₂).symm := Functor.congr_hom hJ
    let Rπ : Sieve (J.obj y.obj).obj := R.functorPushforward (indexedCofreeProj D p)
    let Sy : Sieve y.obj := hobj y.obj ▸ Rπ
    have hSy : Sy ∈ y.filter.sieves := by
      rw [← (pSaturation_eq_self_iff p y.filter).mpr y.saturated, mem_pSaturation_iff]
      refine ⟨T.functorPullback J, (mem_filterPushforward_iff _ _ _).mp hT,
        fun c g ⟨d', w, h, hw, hgw⟩ ↦ ?_⟩
      rcases hle _ ⟨J.obj d', J.map w, h ≫ p.map (eqToHom (hobj d').symm), hw, by
        change g ≫ p.map (eqToHom (hobj y.obj).symm) = _ ≫ p.map (J.map w).1
        rw [hmap w, p.map_comp, p.map_comp, Category.assoc, ← Category.assoc (p.map _),
          ← p.map_comp, eqToHom_trans, eqToHom_refl, p.map_id, Category.id_comp,
          ← Category.assoc, hgw]⟩ with ⟨a, v, h', hv, hvEq⟩
      refine ⟨a.obj, v.1 ≫ eqToHom (hobj y.obj), h', (mem_transport_sieve (hobj y.obj) Rπ _).mpr (by
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact ⟨a, v, 𝟙 a.obj, hv, (Category.id_comp _).symm⟩), ?_⟩
      change g ≫ p.map (eqToHom (hobj y.obj).symm) = h' ≫ p.map v.1 at hvEq
      rw [p.map_comp, ← Category.assoc, ← hvEq, Category.assoc, ← p.map_comp,
        eqToHom_trans, eqToHom_refl, p.map_id, Category.comp_id]
    refine ⟨(Sy.pullback u.1).functorPushforward J, ⟨Sy.pullback u.1, u.2 Sy hSy, le_rfl⟩, ?_⟩
    rintro c g ⟨a, v, h, ⟨d', w, k, hw, rfl⟩, rfl⟩
    have hRpull : (Rπ.pullback (J.map u.1).1) (k ≫ J.map w).1 := by
      change Rπ ((k.1 ≫ (J.map w).1) ≫ (J.map u.1).1)
      rw [show (k.1 ≫ (J.map w).1) ≫ (J.map u.1).1 =
          (k.1 ≫ eqToHom (hobj d')) ≫ (w ≫ u.1 ≫ eqToHom (hobj y.obj).symm) by
        rw [hmap w, hmap u.1]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]]
      exact Rπ.downward_closed (by simpa only [Category.assoc] using
        (mem_transport_sieve (hobj y.obj) Rπ (w ≫ u.1)).mp hw) _
    rcases pullback_pushforward_le_of_indexed p (J.map u.1) R _ hRpull with ⟨b, v', k', hv', hkv⟩
    exact ⟨b, v', h ≫ p.map k', hv', by
      change h ≫ p.map (k ≫ J.map w).1 = (h ≫ p.map k') ≫ p.map ((indexedCofreeProj D p).map v')
      rw [Category.assoc, ← p.map_comp, ← hkv]⟩⟩
  map_id _ := Subtype.ext (J.map_id _); map_comp _ _ := Subtype.ext (J.map_comp _ _)
/-- First pointwise comonad counit law for `𝕋`: `δ_{(D, p)} ⋙ π_{𝕋(D, p)} = 𝟭 (𝕋(D, p))`. -/
theorem indexedCofreeProj_comp_comul (D : Type u₁) [Category.{v₁} D] (p : D ⥤ C) :
    indexedCofreeComul D p ⋙ indexedCofreeProj _ _ = 𝟭 (IndexedCofreeSite D p) :=
  Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
/-- Action `𝕋(δ_{(D, p)}) : 𝕋𝕋(D, p) ⥤ 𝕋𝕋𝕋(D, p)` along `δ_{(D, p)}`. -/
abbrev indexedCofreeMapComul (D : Type u₁) [Category.{v₁} D] (p : D ⥤ C) :=
  indexedCofreeMapSection (indexedCofreeProj D p ⋙ p) (indexedCofreeComul D p)
    (indexedCofreeProj_comp_comul D p)
/-- Second pointwise comonad counit law for `𝕋`: `δ_{(D, p)} ⋙ 𝕋(π_{(D, p)}) = 𝟭 (𝕋(D, p))`. -/
theorem indexedCofreeMapProj_comp_comul (D : Type u₁) [Category.{v₁} D] (p : D ⥤ C) :
    indexedCofreeComul D p ⋙ indexedCofreeMapProj D p = 𝟭 (IndexedCofreeSite D p) := by
  have hfilt : ∀ x : IndexedCofreeSite D p,
      pSaturation p (filterPushforward (indexedCofreeProj D p) (indexedStabilizingFilter p x)) =
        x.filter := fun x ↦ by
    ext R; rw [← (pSaturation_eq_self_iff p x.filter).mpr x.saturated,
      mem_pSaturation_iff, mem_pSaturation_iff]
    refine ⟨fun ⟨_, hT, hTR⟩ ↦ ?_, fun ⟨S, hS, hSR⟩ ↦ ⟨S, (mem_filterPushforward_iff _ _ _).mpr
      ((mem_indexedStabilizingFilter_iff _ _ _).mpr ⟨S, hS, by
        rw [Sieve.functorPushforward_comp, indexed_pullback_pushforward_eq]⟩), hSR⟩⟩
    rcases (mem_indexedStabilizingFilter_iff _ _ _).mp
      ((mem_filterPushforward_iff _ _ _).mp hT) with ⟨S, hS, hST⟩
    exact ⟨S, hS, hST.trans (by
      rw [Sieve.functorPushforward_comp, indexed_pullback_pushforward_eq]; exact hTR)⟩
  exact Functor.hext (fun x ↦ IndexedCofreeSite.ext rfl (heq_of_eq (hfilt x)))
    fun x y _ ↦ indexedCofree_heq_hom (hfilt x) (hfilt y) rfl
/-- Pointwise coassociativity law for `𝕋`: `δ_{(D, p)} ⋙ δ_{𝕋(D, p)} = δ_{(D, p)} ⋙ 𝕋(δ)`. -/
theorem indexedCofreeComul_coassoc (D : Type u₁) [Category.{v₁} D] (p : D ⥤ C) :
    indexedCofreeComul D p ⋙ indexedCofreeComul _ _ =
      indexedCofreeComul D p ⋙ indexedCofreeMapComul D p := by
  have hfilt : ∀ x : IndexedCofreeSite D p,
      indexedStabilizingFilter (indexedCofreeProj D p ⋙ p) ((indexedCofreeComul D p).obj x) =
        pSaturation (indexedCofreeProj (IndexedCofreeSite D p) (indexedCofreeProj D p ⋙ p) ⋙
          indexedCofreeProj D p ⋙ p)
          (filterPushforward (indexedCofreeComul D p) (indexedStabilizingFilter p x)) := fun x ↦ by
    ext M; rw [mem_indexedStabilizingFilter_iff, mem_pSaturation_iff]
    refine ⟨fun ⟨(R : Sieve x), hR, hRM⟩ ↦ ⟨R.functorPushforward (indexedCofreeComul D p),
      ⟨R, hR, le_rfl⟩, by rwa [← Sieve.functorPushforward_comp]⟩, fun ⟨T, hT, hTM⟩ ↦
      ⟨T.functorPullback (indexedCofreeComul D p), (mem_filterPushforward_iff _ _ _).mp hT,
        fun _ g ⟨a, (w : a ⟶ x), h, hw, hEq⟩ ↦
          hTM g ⟨(indexedCofreeComul D p).obj a, (indexedCofreeComul D p).map w, h, hw, hEq⟩⟩⟩
  exact Functor.hext (fun x ↦ IndexedCofreeSite.ext rfl (heq_of_eq (hfilt x)))
    fun x y _ ↦ indexedCofree_heq_hom (hfilt x) (hfilt y) rfl
end IndexedAPI

/-! ### Case-2 Refutation of `𝕋(m)` Functoriality on `StrictSliceCat C` (`Coalg.tex` Section 4.4) -/
private inductive WalkArrow : Type u
  | up (down : Fin 2) : WalkArrow
private def WalkArrow.down : WalkArrow.{u} → Fin 2
  | .up d => d
@[instance_reducible] private local instance walkArrowCat : SmallCategory WalkArrow.{u} where
  Hom x y := ULift.{u} (PLift (x.down ≤ y.down))
  id _ := ⟨⟨le_rfl⟩⟩; comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
private inductive WalkCospan : Type u
  | up (down : Fin 3) : WalkCospan
private def WalkCospan.down : WalkCospan.{u} → Fin 3
  | .up d => d
private def walkCospanRel : Fin 3 → Fin 3 → Bool
  | 0, 0 | 0, 1 | 1, 1 | 2, 1 | 2, 2 => true | _, _ => false
@[instance_reducible] private local instance walkCospanCat : SmallCategory WalkCospan.{u} where
  Hom x y := ULift.{u} (PLift (walkCospanRel x.down y.down = true))
  id x := ⟨⟨by cases x with | up v => fin_cases v <;> rfl⟩⟩
  comp {x y z} f g := ⟨⟨by
    have hf := f.down.down; have hg := g.down.down
    cases x with | up vx => cases y with | up vy => cases z with | up vz =>
    fin_cases vx <;> fin_cases vy <;> fin_cases vz <;> first | exact hf | exact hg | rfl⟩⟩
/-- Case-2 Refutation of `Coalg.tex` Section 4.4 (L796): For every nonempty small category `C`,
`𝕋(m) : (d, F) ↦ (m d, pSaturation q (filterPushforward m F))` fails to preserve morphisms. -/
theorem not_functorial_indexedCofreeMap {C : Cat.{u, u}} (c₀ : C) :
    ∃ (X Y : StrictSliceCat C) (m : StrictSliceHom X Y)
      (x y : IndexedCofreeSite X.cat X.proj) (_ : x ⟶ y),
      ¬ (∀ R ∈ (pSaturation Y.proj (filterPushforward m.functor y.filter)).sieves,
          R.pullback (m.functor.map (‹x ⟶ y›).1) ∈
            (pSaturation Y.proj (filterPushforward m.functor x.filter)).sieves) := by
  let X : StrictSliceCat C := ⟨Cat.of WalkArrow.{u}, (Functor.const _).obj c₀⟩
  let Y : StrictSliceCat C := ⟨Cat.of WalkCospan.{u}, (Functor.const _).obj c₀⟩
  let mF : WalkArrow.{u} ⥤ WalkCospan.{u} :=
    { obj := fun i ↦ ⟨⟨i.down.val, Nat.lt_trans i.down.isLt (by decide)⟩⟩
      map := fun {i j} f ↦ ⟨⟨by
        have hf := f.down.down; cases i with | up vi => cases j with | up vj =>
        fin_cases vi <;> fin_cases vj <;> first | rfl | exact absurd hf (by decide)⟩⟩ }
  let a0 : WalkArrow.{u} := ⟨0⟩; let a1 : WalkArrow.{u} := ⟨1⟩; let u0 : a0 ⟶ a1 :=
    ⟨⟨Nat.zero_le 1⟩⟩
  have hpc : ∀ {E : Type u} [Category.{u} E] {e : E} (S : Sieve e),
      S.functorPushforward ((Functor.const E).obj c₀) = ⊤ ↔ ∃ (e' : E) (g : e' ⟶ e), S g :=
    fun S ↦ ⟨fun h ↦ let ⟨e', g, _, hg, _⟩ := (h ▸ trivial :
      (S.functorPushforward ((Functor.const _) |>.obj c₀)) (𝟙 c₀)); ⟨e', g, hg⟩,
      fun ⟨e', g, hg⟩ ↦ by ext c f; simp only [Sieve.top_apply, iff_true]
                           exact ⟨e', g, f, hg, (Category.comp_id f).symm⟩⟩
  let x : IndexedCofreeSite X.cat X.proj := ⟨a0, SieveFilter.minimal a0, fun R S hR heq ↦ by
    rw [(hR : R = ⊤), Sieve.functorPushforward_top] at heq
    rcases (hpc S).mp heq.symm with ⟨⟨k⟩, g, hg⟩; have hk : k ≤ 0 := g.down.down
    fin_cases k; exacts [Sieve.id_mem_iff_eq_top.mp hg, absurd hk (by decide)]⟩
  let y : IndexedCofreeSite X.cat X.proj :=
    ⟨a1, { sieves := { S | S u0 }, top_mem := trivial, up_closed := fun _ _ h hle ↦ hle _ h },
      fun R S hR heq ↦ by
        rw [(hpc R).mpr ⟨a0, u0, hR⟩] at heq; rcases (hpc S).mp heq.symm with ⟨⟨k⟩, g, hg⟩
        fin_cases k; exacts [hg, S.downward_closed hg u0]⟩
  refine ⟨X, Y, ⟨mF, rfl⟩, x, y, ⟨u0, fun S hS ↦ Sieve.id_mem_iff_eq_top.mp (by
    rw [Sieve.pullback_apply, Category.id_comp]; exact hS)⟩, fun hall ↦ ?_⟩
  let R : Sieve (mF.obj a1) :=
    { arrows := fun z _ ↦ z.down = 2
      downward_closed := fun {z w} _ hz g ↦ by
        have hg := g.down.down; rw [hz] at hg
        cases w with | up vw => fin_cases vw <;> first | rfl | contradiction }
  have hRmem : R ∈ (pSaturation Y.proj (filterPushforward mF y.filter)).sieves :=
    (mem_pSaturation_iff _ _ _).mpr ⟨⊤, (filterPushforward mF y.filter).top_mem, by
      rw [Sieve.functorPushforward_top]; exact ((hpc R).mpr ⟨⟨2⟩, ⟨⟨rfl⟩⟩, rfl⟩).ge⟩
  rcases (mem_pSaturation_iff _ _ _).mp (hall R hRmem) with ⟨T, hT, hTle⟩
  have hTtop : T.functorPullback mF = ⊤ := (mem_filterPushforward_iff _ _ _).mp hT
  rw [(hpc T).mpr ⟨mF.obj a0, 𝟙 _, (hTtop ▸ trivial : (T.functorPullback mF) (𝟙 a0))⟩] at hTle
  rcases (hpc _).mp (le_antisymm le_top hTle) with ⟨⟨z⟩, g, hg⟩
  have hz0 : z = 0 := by have hgd := g.down.down; fin_cases z <;> first | rfl | contradiction
  exact absurd (hz0.symm.trans (hg : z = 2)) (by decide)
/-- Non-vacuity witness for the Section 4.4 counterexample over `C = Discrete PUnit`. -/
theorem indexedCofree_counterexample_nonvacuity :
    ∃ (X Y : StrictSliceCat (Cat.of (Discrete PUnit.{1}))) (m : StrictSliceHom X Y)
      (x y : IndexedCofreeSite X.cat X.proj) (_ : x ⟶ y),
      ¬ (∀ R ∈ (pSaturation Y.proj (filterPushforward m.functor y.filter)).sieves,
          R.pullback (m.functor.map (‹x ⟶ y›).1) ∈
            (pSaturation Y.proj (filterPushforward m.functor x.filter)).sieves) :=
  not_functorial_indexedCofreeMap (C := Cat.of (Discrete PUnit.{1})) (Discrete.mk PUnit.unit)
/-- Case-2 Refutation of `Coalg.tex` Section 4.4: For every nonempty small category `C`, there is
no `TwoComonad` on `StrictSliceCat C` whose object action is `𝕋(D, p)`, counit is `π_{(D, p)}`,
and morphism action sends `(d, F)` to `(m d, pSaturation q (filterPushforward m F))`. -/
theorem not_twoComonad_indexedCofree {C : Cat.{u, u}} (c₀ : C) :
    ¬ ∃ (M : TwoComonad (StrictSliceCat C)),
        (∀ X : StrictSliceCat C, M.T.obj X = ⟨Cat.of (IndexedCofreeSite X.cat X.proj),
            indexedCofreeProj X.cat X.proj ⋙ X.proj⟩) ∧
        (∀ X : StrictSliceCat C,
          HEq (StrictSliceCat.homFunctor (M.counitApp X)) (indexedCofreeProj X.cat X.proj)) ∧
        (∀ {X Y : StrictSliceCat C} (m : X ⟶ Y)
          (hx : M.T.obj X = ⟨Cat.of (IndexedCofreeSite X.cat X.proj),
            indexedCofreeProj X.cat X.proj ⋙ X.proj⟩) (x : IndexedCofreeSite X.cat X.proj),
          HEq ((StrictSliceCat.homFunctor (M.T.map m)).obj
              ((congrArg (fun Z : StrictSliceCat C ↦ (Z.cat : Type u)) hx).symm ▸ x))
            (⟨(StrictSliceCat.homFunctor m).obj x.obj,
              pSaturation Y.proj (filterPushforward (StrictSliceCat.homFunctor m) x.filter),
              isPSaturated_pSaturation Y.proj _⟩ : IndexedCofreeSite Y.cat Y.proj)) := by
  rintro ⟨M, hobj, hcounit, hmap⟩
  rcases not_functorial_indexedCofreeMap c₀ with ⟨X, Y, m, x, y, u, hbad⟩
  let tgt (Z : StrictSliceCat C) : StrictSliceCat C :=
    ⟨Cat.of (IndexedCofreeSite Z.cat Z.proj), indexedCofreeProj Z.cat Z.proj ⋙ Z.proj⟩
  let img (z : IndexedCofreeSite X.cat X.proj) : IndexedCofreeSite Y.cat Y.proj :=
    ⟨m.functor.obj z.obj, pSaturation Y.proj (filterPushforward m.functor z.filter),
      isPSaturated_pSaturation Y.proj _⟩
  have haux : ∀ (TX TY : StrictSliceCat C) (hTX : TX = tgt X) (hTY : TY = tgt Y)
      (Tm : TX.cat ⥤ TY.cat) (εX : TX.cat ⥤ X.cat) (εY : TY.cat ⥤ Y.cat),
      Tm ⋙ εY = εX ⋙ m.functor → HEq εX (indexedCofreeProj X.cat X.proj) →
      HEq εY (indexedCofreeProj Y.cat Y.proj) →
      (∀ z : IndexedCofreeSite X.cat X.proj,
        HEq (Tm.obj ((congrArg (fun Z : StrictSliceCat C ↦ (Z.cat : Type u)) hTX).symm ▸ z))
          (img z)) → False := by
    rintro _ _ rfl rfl Tm εX εY hnat hεX hεY hTmObj
    rw [eq_of_heq hεX, eq_of_heq hεY] at hnat
    exact (fun (a b : IndexedCofreeSite Y.cat Y.proj) (ha : a = img x) (hb : b = img y) (w : a ⟶ b)
        (hw : w.1 = eqToHom (congrArg IndexedCofreeSite.obj ha) ≫ m.functor.map u.1 ≫
          eqToHom (congrArg IndexedCofreeSite.obj hb).symm) ↦ by
      subst ha hb; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hw
      exact hbad fun R hR ↦ hw ▸ w.2 R hR) _ _ (eq_of_heq (hTmObj x)) (eq_of_heq (hTmObj y))
      (Tm.map u) (Functor.congr_hom hnat u)
  have hnat := congrArg StrictSliceCat.homFunctor (M.counitApp_naturality₁ (m : X ⟶ Y))
  rw [StrictSliceCat.homFunctor_comp, StrictSliceCat.homFunctor_comp] at hnat
  exact haux _ _ (hobj X) (hobj Y) (StrictSliceCat.homFunctor (M.T.map (m : X ⟶ Y)))
    (StrictSliceCat.homFunctor (M.counitApp X)) (StrictSliceCat.homFunctor (M.counitApp Y))
    hnat (hcounit X) (hcounit Y) (hmap (m : X ⟶ Y) (hobj X))

/-! ### `p`-Coverages, Proposition 4.4.2, Lemma 4.4.3, and Theorem 4.4.4 -/
section PCoverageBijection
variable {C : Type u₂} [Category.{v₂} C] {D : Type u₁} [Category.{v₁} D]
/-- Definition 4.4.1: A `p`-coverage on `D` relative to `p : D ⥤ C`. -/
@[ext] structure PCoverage (p : D ⥤ C) extends GrothendieckCoverage D where
  /-- Every covering filter `J(d)` is `p`-saturated. -/
  saturated : ∀ d : D, IsPSaturated p (toGrothendieckCoverage.filter d)
/-- A pointwise strict coalgebra structure for `(𝕋, π, δ)` on `(D, p)`. -/
@[ext] structure IndexedPointwiseCoalgebra (p : D ⥤ C) where
  /-- Coaction section functor `J : D ⥤ 𝕋(D, p)`. -/
  coact : D ⥤ IndexedCofreeSite D p
  /-- Counit retraction `J ⋙ π_{(D, p)} = 𝟭 D`. -/
  counit_coact : coact ⋙ indexedCofreeProj D p = 𝟭 D
  /-- Strict coassociativity `J ⋙ δ_{(D, p)} = J ⋙ 𝕋(J)`. -/
  coassoc : coact ⋙ indexedCofreeComul D p = coact ⋙ indexedCofreeMapSection p coact counit_coact
/-- The section functor `D ⥤ 𝕋(D, p)` associated to a `p`-coverage `J`. -/
abbrev PCoverage.toFunctor {p : D ⥤ C} (J : PCoverage p) : D ⥤ IndexedCofreeSite D p where
  obj d := ⟨d, J.toGrothendieckCoverage.filter d, J.saturated d⟩
  map u := ⟨u, fun _ hS ↦ J.pullback_stable u hS⟩
  map_id _ := Subtype.ext rfl; map_comp _ _ := Subtype.ext rfl
private def indexedCoalgebraToPCoverage {p : D ⥤ C} (A : IndexedPointwiseCoalgebra p) :
    PCoverage p := by
  have hobj : ∀ d : D, (A.coact.obj d).obj = d :=
    fun d ↦ congrArg (fun F : D ⥤ D ↦ F.obj d) A.counit_coact
  exact
    { sieves := fun d ↦ (hobj d ▸ (A.coact.obj d).filter : SieveFilter d).sieves
      top_mem := fun d ↦ (hobj d ▸ (A.coact.obj d).filter : SieveFilter d).top_mem
      up_closed := fun {d} _ _ hS hle ↦
        (hobj d ▸ (A.coact.obj d).filter : SieveFilter d).up_closed hS hle
      pullback_stable := fun {X Y} f S hS ↦ by
        rw [transport_sieveFilter_sieves] at hS ⊢
        have hpb := (A.coact.map f).2 ((hobj X).symm ▸ S) hS
        rwa [pullback_transport_sieve (hobj X) (hobj Y) f (A.coact.map f).1
          (Functor.congr_hom A.counit_coact f) S] at hpb
      saturated := fun d ↦ isPSaturated_transport (A.coact.obj d) (hobj d) }
private lemma indexedCoalgebraToPCoverage_filter {p : D ⥤ C} (A : IndexedPointwiseCoalgebra p)
    (d : D) (h : (A.coact.obj d).obj = d) :
    (indexedCoalgebraToPCoverage A).toGrothendieckCoverage.filter d =
      (h ▸ (A.coact.obj d).filter : SieveFilter d) := SieveFilter.ext rfl
/-- Proposition 4.4.2: `p`-coverages on `D` are in bijection with pointwise strict
`(𝕋, π, δ)`-coalgebra structures on `(D, p)`. -/
def pCoverageEquivIndexedCoalgebra (p : D ⥤ C) : PCoverage p ≃ IndexedPointwiseCoalgebra p where
  toFun J :=
    { coact := J.toFunctor, counit_coact := rfl
      coassoc := by
        have hfilt : ∀ d : D, indexedStabilizingFilter p (J.toFunctor.obj d) =
            pSaturation (indexedCofreeProj D p ⋙ p)
              (filterPushforward J.toFunctor (J.toGrothendieckCoverage.filter d)) := fun d ↦ by
          ext R; rw [mem_indexedStabilizingFilter_iff, mem_pSaturation_iff]
          exact ⟨fun ⟨S, hS, hle⟩ ↦ ⟨S.functorPushforward J.toFunctor, ⟨S, hS, le_rfl⟩,
            by rwa [← Sieve.functorPushforward_comp]⟩, fun ⟨_, ⟨S, hS, hST⟩, hTR⟩ ↦ ⟨S, hS,
              (Sieve.functorPushforward_comp J.toFunctor (indexedCofreeProj D p ⋙ p) S).le.trans
                ((Sieve.functorPushforward_monotone _ _ hST).trans hTR)⟩⟩
        exact Functor.hext (fun d ↦ IndexedCofreeSite.ext rfl (heq_of_eq (hfilt d)))
          fun d₁ d₂ _ ↦ indexedCofree_heq_hom (hfilt d₁) (hfilt d₂) rfl }
  invFun := indexedCoalgebraToPCoverage; left_inv _ := by ext d S; rfl
  right_inv A := by
    apply IndexedPointwiseCoalgebra.ext
    have hobj : ∀ d : D, (A.coact.obj d).obj = d :=
      fun d ↦ congrArg (fun F : D ⥤ D ↦ F.obj d) A.counit_coact
    refine Functor.hext (fun d ↦ indexedCofreeSite_mk_transport (A.coact.obj d) (hobj d) _
      (indexedCoalgebraToPCoverage_filter A d (hobj d)) _) fun X Y f ↦
        indexedCofreeSite_hom_heq_transport (A.coact.obj X) (A.coact.obj Y) (hobj X) (hobj Y)
          (indexedCoalgebraToPCoverage_filter A X (hobj X))
          (indexedCoalgebraToPCoverage_filter A Y (hobj Y))
          ((indexedCoalgebraToPCoverage A).toFunctor.map f) (A.coact.map f) rfl
          (Functor.congr_hom A.counit_coact f)
/-- Theorem 4.4.4: Grothendieck coverages on `C` are in bijection with pointwise strict
`(𝕋, π, δ)`-coalgebra structures on `(C, 𝟭 C)`. -/
def grothendieckCoverageEquivIdIndexedCoalgebra (E : Type u) [Category.{v} E] :
    GrothendieckCoverage E ≃ IndexedPointwiseCoalgebra (𝟭 E) :=
  (Equiv.mk (fun J ↦ ⟨J, fun c ↦ isPSaturated_id (J.filter c)⟩)
    PCoverage.toGrothendieckCoverage (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    (pCoverageEquivIndexedCoalgebra (𝟭 E))
end PCoverageBijection
end IndexedConstruction
end Papers.arxiv_2505_08766
