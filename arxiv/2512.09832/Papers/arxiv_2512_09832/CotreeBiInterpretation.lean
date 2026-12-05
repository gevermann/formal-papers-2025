module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.CotreeFunctors

/-!
# Cograph–Cotree BBF-Equivalence and Non-Universality (Theorems 4.10 and 4.11)

This module completes the proof of Theorem 4.10 (BBF-equivalence between `FreeClass (pathGraph 4)`
and `CotreeClass`) and proves Theorem 4.11 (`not_onTopBBF_free_pathGraph_four`,
`not_onTopCBF_free_pathGraph_four`): cographs are not on top for infinitary bi-interpretability.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory SimpleGraph TauCeti
open TauCeti.RelationalConfiguration
open scoped Pointwise

namespace Papers.arxiv_2512_09832

section Theorem410BBF

/-- Any Borel equivalence `(F, G, ΛC, ΛD)` between isomorphism-invariant classes `C` and `D`
satisfying both triangle identities yields `BBFReducible C D` (and symmetrically
`BBFReducible D C`). -/
theorem bbfReducible_of_borelEquiv {L₁ L₂ : Language.{0, 0}} [L₁.IsRelational] [L₂.IsRelational]
    {C : Set (RelationalConfiguration L₁ ℕ)} {D : Set (RelationalConfiguration L₂ ℕ)}
    (hD : IsomorphismInvariant D)
    (F : BorelFunctor C D) (G : BorelFunctor D C)
    (ΛC : BorelIso (G.comp F) (BorelFunctor.id C))
    (ΛD : BorelIso (F.comp G) (BorelFunctor.id D))
    (htriC : ∀ c ∈ C, F.map (G.obj (F.obj c)) c (ΛC.iso c) = ΛD.iso (F.obj c))
    (htriD : ∀ d ∈ D, G.map (F.obj (G.obj d)) d (ΛD.iso d) = ΛC.iso (G.obj d)) :
    BBFReducible C D := by
  have hcl_sub : isoClosure (F.obj '' C) ⊆ D :=
    isoClosure_subset_of_isomorphismInvariant
      (by rintro _ ⟨c, hc, rfl⟩; exact F.obj_mem c hc) hD
  let G' : BorelFunctor (isoClosure (F.obj '' C)) C := G.restrict hcl_sub subset_rfl
  let ΛC' : BorelIso (G'.comp F.toIsoClosure) (BorelFunctor.id C) :=
    { iso := ΛC.iso
      iso_mem := ΛC.iso_mem
      naturality := ΛC.naturality
      iso_borel := ΛC.iso_borel }
  let ΛD' : BorelIso (F.toIsoClosure.comp G') (BorelFunctor.id (isoClosure (F.obj '' C))) :=
    { iso := ΛD.iso
      iso_mem := fun d hd => ΛD.iso_mem d (hcl_sub hd)
      naturality := fun d₁ hd₁ d₂ hd₂ g hg => ΛD.naturality d₁ (hcl_sub hd₁) d₂ (hcl_sub hd₂) g hg
      iso_borel :=
        let ⟨Λ, hΛm, hΛeq⟩ := ΛD.iso_borel
        ⟨Λ, hΛm, fun d hd => hΛeq d (hcl_sub hd)⟩ }
  exact ⟨F, G', ΛC', ΛD', htriC, fun d hd => htriD d (hcl_sub hd)⟩

/-- `Cotree.toConfig` is injective on `Cotree ℕ`. -/
theorem cotree_toConfig_injective : Function.Injective (Cotree.toConfig : Cotree ℕ → _) := by
  intro T₁ T₂ hcEq
  cases T₁ with
  | mk o₁ l₁ p₁ lf₁ r₁ d₁ =>
    cases T₂ with
    | mk o₂ l₂ p₂ lf₂ r₂ d₂ =>
      have hle : ∀ x y, o₁.le x y ↔ o₂.le x y := fun x y => by
        have h := congrArg (fun c : RelationalConfiguration Language.cotree ℕ =>
          c.eval (atom (L := Language.cotree) (R := (CotreeRel.le : Language.cotree.Relations 2))
            ![x, y])) hcEq
        have h' := Bool.eq_iff_iff.mp h
        rwa [eval_cotree_toConfig_le, eval_cotree_toConfig_le] at h'
      have hlab : l₁ = l₂ := funext fun x => by
        have h0 := Bool.eq_iff_iff.mp (congrArg
          (fun c : RelationalConfiguration Language.cotree ℕ =>
            c.eval (atom (L := Language.cotree)
              (R := (CotreeRel.lab0 : Language.cotree.Relations 1)) ![x])) hcEq)
        have h1 := Bool.eq_iff_iff.mp (congrArg
          (fun c : RelationalConfiguration Language.cotree ℕ =>
            c.eval (atom (L := Language.cotree)
              (R := (CotreeRel.lab1 : Language.cotree.Relations 1)) ![x])) hcEq)
        have h2 := Bool.eq_iff_iff.mp (congrArg
          (fun c : RelationalConfiguration Language.cotree ℕ =>
            c.eval (atom (L := Language.cotree)
              (R := (CotreeRel.lab2 : Language.cotree.Relations 1)) ![x])) hcEq)
        rw [eval_cotree_toConfig_lab0, eval_cotree_toConfig_lab0] at h0
        rw [eval_cotree_toConfig_lab1, eval_cotree_toConfig_lab1] at h1
        rw [eval_cotree_toConfig_lab2, eval_cotree_toConfig_lab2] at h2
        match hx : l₁ x with
        | 0 => exact (h0.mp hx).symm
        | 1 => exact (h1.mp hx).symm
        | 2 => exact (h2.mp hx).symm
      have ho : o₁ = o₂ := by
        have hpo : o₁.toPartialOrder = o₂.toPartialOrder :=
          @PartialOrder.ext ℕ o₁.toPartialOrder o₂.toPartialOrder hle
        have hinf : ∀ x y, o₁.inf x y = o₂.inf x y := fun x y =>
          o₁.le_antisymm _ _
            ((hle _ _).mpr (o₂.le_inf _ _ _ ((hle _ _).mp (o₁.inf_le_left x y))
              ((hle _ _).mp (o₁.inf_le_right x y))))
            (o₁.le_inf _ _ _ ((hle _ _).mpr (o₂.inf_le_left x y))
              ((hle _ _).mpr (o₂.inf_le_right x y)))
        cases o₁; cases o₂
        congr 1
        funext x y
        exact hinf x y
      subst ho; subst hlab; rfl

/-- `pairToRobustModule G u v` has carrier `{w}` iff `u = w ∧ v = w`. -/
theorem pairToRobustModule_val_eq_singleton_iff {V : Type*} (G : SimpleGraph V) (u v w : V) :
    (pairToRobustModule G u v).val = {w} ↔ u = w ∧ v = w := by
  constructor
  · intro h
    by_cases huv : u = v
    · subst huv
      rw [pairToRobustModule_val_self, Set.singleton_eq_singleton_iff] at h
      exact ⟨h, h⟩
    · rw [pairToRobustModule_val_of_ne G huv] at h
      have h1 : u ∈ ({w} : Set V) := h ▸ fun _ hS => hS.2.1
      have h2 : v ∈ ({w} : Set V) := h ▸ fun _ hS => hS.2.2
      exact absurd ((Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm) huv
  · rintro ⟨rfl, rfl⟩
    exact pairToRobustModule_val_self G _

/-- Transport robust modules along a graph isomorphism `g : G ≃g H`. -/
def isoRobustModuleEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (g : G ≃g H) :
    RobustModule G ≃ RobustModule H where
  toFun M := ⟨g '' M.val, by
    rcases M.property with ⟨u, hu⟩ | ⟨u, v, huv, hM⟩
    · exact .inl ⟨g u, by rw [hu, Set.image_singleton]⟩
    · exact .inr ⟨g u, g v, g.injective.ne huv, by rw [hM, iso_image_leastStrongModule g]⟩⟩
  invFun N := ⟨g.symm '' N.val, by
    rcases N.property with ⟨u, hu⟩ | ⟨u, v, huv, hN⟩
    · exact .inl ⟨g.symm u, by rw [hu, Set.image_singleton]⟩
    · exact .inr ⟨g.symm u, g.symm v, g.symm.injective.ne huv, by
        rw [hN, iso_image_leastStrongModule g.symm]⟩⟩
  left_inv M := Subtype.ext (by ext x; simp [g.symm_apply_apply])
  right_inv N := Subtype.ext (by ext y; simp [g.apply_symm_apply])

/-- A graph isomorphism `g : G ≃g H` between cographs preserves decomposition tree labels. -/
theorem iso_decompTree_label {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsEmpty (pathGraph 4 ↪g G)) (hH : IsEmpty (pathGraph 4 ↪g H))
    (g : G ≃g H) (M : RobustModule G) :
    (decompTree H hH).label (isoRobustModuleEquiv g M) = (decompTree G hG).label M := by
  rcases M with ⟨S, ⟨u, rfl⟩ | ⟨u, v, huv, rfl⟩⟩
  · have h1 : isoRobustModuleEquiv g ⟨{u}, .inl ⟨u, rfl⟩⟩ = ⟨{g u}, .inl ⟨g u, rfl⟩⟩ :=
      Subtype.ext Set.image_singleton
    rw [h1, decompTree_label_singleton, decompTree_label_singleton]
  · have hguv : g u ≠ g v := g.injective.ne huv
    have h1 : isoRobustModuleEquiv g ⟨leastStrongModule G u v, .inr ⟨u, v, huv, rfl⟩⟩ =
        ⟨leastStrongModule H (g u) (g v), .inr ⟨g u, g v, hguv, rfl⟩⟩ :=
      Subtype.ext (iso_image_leastStrongModule g u v)
    rw [h1]
    by_cases hadj : G.Adj u v
    · have hadj' : H.Adj (g u) (g v) := g.map_adj_iff.mpr hadj
      rw [decompTree_label_pair_eq_one G hG huv hadj,
        decompTree_label_pair_eq_one H hH hguv hadj']
    · have hadj' : ¬ H.Adj (g u) (g v) := fun h => hadj (g.map_adj_iff.mp h)
      rw [decompTree_label_pair_eq_zero G hG huv hadj,
        decompTree_label_pair_eq_zero H hH hguv hadj']

/-- For `c ∈ FreeClass (pathGraph 4)`, node `m` of `cographToCotreeObj c` is a leaf iff
`cographNodeEquiv hc m` is a singleton `{v}`. -/
theorem isCotreeLeaf_cographToCotreeObj_iff {c : RelationalConfiguration Language.graph ℕ}
    (hc : c ∈ FreeClass (pathGraph 4)) (m : ℕ) :
    isCotreeLeaf (cographToCotreeObj c) m ↔ ∃ v : ℕ, (cographNodeEquiv hc m).val = {v} := by
  have hsg := (mem_freeClass_iff.mp hc).1
  have hfree := (mem_freeClass_iff.mp hc).2
  rw [isCotreeLeaf_iff, cographToCotreeObj_eq hc, eval_cotree_toConfig_lab2]
  change (decompTree (c.toSimpleGraph hsg) hfree).label (cographNodeEquiv hc m) = 2 ↔ _
  rcases hM : cographNodeEquiv hc m with ⟨S, ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩⟩
  · rw [decompTree_label_singleton]
    exact ⟨fun _ => ⟨v, rfl⟩, fun _ => rfl⟩
  · constructor
    · intro h2
      by_cases hadj : (c.toSimpleGraph hsg).Adj u v
      · rw [decompTree_label_pair_eq_one _ hfree huv hadj] at h2; exact absurd h2 (by decide)
      · rw [decompTree_label_pair_eq_zero _ hfree huv hadj] at h2; exact absurd h2 (by decide)
    · rintro ⟨w, hw⟩
      have h1 : u ∈ ({w} : Set ℕ) := hw ▸ fun _ hS => hS.2.1
      have h2 : v ∈ ({w} : Set ℕ) := hw ▸ fun _ hS => hS.2.2
      exact absurd ((Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm) huv

/-- Full Borel equivalence between `FreeClass (pathGraph 4)` and `CotreeClass` via
`cographToCotreeFunctor` and `cotreeToCographFunctor`. -/
theorem cographCotreeBorelEquiv :
    ∃ (ΛC : BorelIso (cotreeToCographFunctor.comp cographToCotreeFunctor)
        (BorelFunctor.id (FreeClass (pathGraph 4))))
      (ΛD : BorelIso (cographToCotreeFunctor.comp cotreeToCographFunctor)
        (BorelFunctor.id CotreeClass)),
      (∀ c ∈ FreeClass (pathGraph 4),
        cographToCotreeFunctor.map (cotreeToCographFunctor.obj (cographToCotreeFunctor.obj c)) c
          (ΛC.iso c) = ΛD.iso (cographToCotreeFunctor.obj c)) ∧
      (∀ t ∈ CotreeClass,
        cotreeToCographFunctor.map (cographToCotreeFunctor.obj (cotreeToCographFunctor.obj t)) t
          (ΛD.iso t) = ΛC.iso (cotreeToCographFunctor.obj t)) := by
  classical
  let F := cographToCotreeFunctor
  let G := cotreeToCographFunctor
  let singMod : ∀ (c : RelationalConfiguration Language.graph ℕ)
      (hc : c ∈ FreeClass (pathGraph 4)) (v : ℕ),
      RobustModule (c.toSimpleGraph (mem_freeClass_iff.mp hc).1) :=
    fun c hc v => pairToRobustModule (c.toSimpleGraph (mem_freeClass_iff.mp hc).1) v v
  have hsingMod_val : ∀ {c} (hc : c ∈ FreeClass (pathGraph 4)) (v : ℕ),
      (singMod c hc v).val = {v} := fun _ v =>
    pairToRobustModule_val_self _ v
  have hsing_idx : ∀ (c : RelationalConfiguration Language.graph ℕ)
      (hc : c ∈ FreeClass (pathGraph 4)) (v : ℕ),
      isCotreeLeaf (cographToCotreeObj c)
        ((cographNodeEquiv hc).symm (singMod c hc v)) := by
    intro c hc v
    rw [isCotreeLeaf_cographToCotreeObj_iff hc]
    exact ⟨v, by rw [Equiv.apply_symm_apply, hsingMod_val hc]⟩
  -- Build `lamC : c ↦ (G(F(c)) ≃ c)`.
  let lamC : RelationalConfiguration Language.graph ℕ → Equiv.Perm ℕ := fun c =>
    if hc : c ∈ FreeClass (pathGraph 4) then
      have hinf := infinite_isCotreeLeaf (cographToCotreeObj_mem hc)
      { toFun := fun n =>
          let m := nthSat isCotreeLeaf (cographToCotreeObj c) n
          (nthSat isMinTreeNode c m).unpair.1
        invFun := fun v =>
          Nat.count (isCotreeLeaf (cographToCotreeObj c))
            ((cographNodeEquiv hc).symm (singMod c hc v))
        left_inv := fun n => by
          dsimp only
          have hm : isCotreeLeaf (cographToCotreeObj c)
              (nthSat isCotreeLeaf (cographToCotreeObj c) n) := by
            rw [nthSat_of_infinite hinf]; exact Nat.nth_mem_of_infinite hinf n
          obtain ⟨v, hv⟩ := (isCotreeLeaf_cographToCotreeObj_iff hc _).mp hm
          have hv1 : (nthSat isMinTreeNode c
              (nthSat isCotreeLeaf (cographToCotreeObj c) n)).unpair.1 = v :=
            ((pairToRobustModule_val_eq_singleton_iff _ _ _ v).mp hv).1
          rw [hv1]
          have hM : cographNodeEquiv hc (nthSat isCotreeLeaf (cographToCotreeObj c) n) =
              singMod c hc v := Subtype.ext (hv.trans (hsingMod_val hc v).symm)
          have hsymm : (cographNodeEquiv hc).symm (singMod c hc v) =
              nthSat isCotreeLeaf (cographToCotreeObj c) n :=
            (cographNodeEquiv hc).injective (by rw [Equiv.apply_symm_apply, hM])
          rw [hsymm, nthSat_of_infinite hinf, Nat.count_nth_of_infinite hinf n]
        right_inv := fun v => by
          dsimp only
          have hm := hsing_idx c hc v
          rw [nthSat_of_infinite hinf, Nat.nth_count hm]
          have hval : (cographNodeEquiv hc ((cographNodeEquiv hc).symm
              (singMod c hc v))).val = {v} := by
            rw [Equiv.apply_symm_apply, hsingMod_val hc]
          exact ((pairToRobustModule_val_eq_singleton_iff _ _ _ v).mp hval).1 }
    else 1
  have hlamC_leaf : ∀ (c : RelationalConfiguration Language.graph ℕ)
      (hc : c ∈ FreeClass (pathGraph 4)) (n : ℕ),
      (cographNodeEquiv hc (nthSat isCotreeLeaf (F.obj c) n)).val = {lamC c n} := by
    intro c hc n
    have hinf := infinite_isCotreeLeaf (cographToCotreeObj_mem hc)
    have hm : isCotreeLeaf (cographToCotreeObj c)
        (nthSat isCotreeLeaf (cographToCotreeObj c) n) := by
      rw [nthSat_of_infinite hinf]; exact Nat.nth_mem_of_infinite hinf n
    obtain ⟨v, hv⟩ := (isCotreeLeaf_cographToCotreeObj_iff hc _).mp hm
    have hv1 : (nthSat isMinTreeNode c
        (nthSat isCotreeLeaf (cographToCotreeObj c) n)).unpair.1 = v :=
      ((pairToRobustModule_val_eq_singleton_iff _ _ _ v).mp hv).1
    have hlamv : lamC c n = v := by
      dsimp only [lamC]
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      exact hv1
    rw [hlamv]; exact hv
  -- Construct `ΛC : G ∘ F ≅ Id`.
  let ΛC : BorelIso (G.comp F) (BorelFunctor.id (FreeClass (pathGraph 4))) :=
    { iso := lamC
      iso_mem := fun c hc => by
        have hsg := (mem_freeClass_iff.mp hc).1
        have hfree := (mem_freeClass_iff.mp hc).2
        have hinf := infinite_isCotreeLeaf (cographToCotreeObj_mem hc)
        let T := (decompTree (c.toSimpleGraph hsg) hfree).mapEquiv (cographNodeEquiv hc).symm
        have hFc : F.obj c = T.toConfig := cographToCotreeObj_eq hc
        have hGFc : (G.comp F).obj c =
            ((graphOfCotree T).comap (cotreeLeafEquiv T)).toRelationalConfiguration := by
          change cotreeToCographObj (F.obj c) = _
          rw [hFc, cotreeToCographObj_eq T]
        rw [hGFc]
        ext a
        induction a using Atom.induction_atom with
        | h R x =>
          cases R
          have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
          have harg : (⇑(Equiv.symm (lamC c)) ∘ ![x 0, x 1]) =
              ![(lamC c).symm (x 0), (lamC c).symm (x 1)] := by ext i; fin_cases i <;> rfl
          have hmap : Atom.map (⇑(Equiv.symm (lamC c)))
                (atom (L := Language.graph) (R := Language.adj) ![x 0, x 1]) =
              atom (L := Language.graph) (R := Language.adj)
                ![(lamC c).symm (x 0), (lamC c).symm (x 1)] :=
            (Atom.map_atom (L := Language.graph) (⇑(Equiv.symm (lamC c))) Language.adj
              ![x 0, x 1]).trans (congrArg (atom (L := Language.graph) (R := Language.adj)) harg)
          rw [hx, eval_perm_smul, hmap,
            eval_atom_adj_eq_adjAtom_of_isSimpleGraph
              (SimpleGraph.isSimpleGraph_toRelationalConfiguration _)]
          change _ = c.eval (atom Language.adj ![x 0, x 1])
          rw [eval_atom_adj_eq_adjAtom_of_isSimpleGraph hsg,
            Bool.eq_iff_iff, SimpleGraph.eval_toRelationalConfiguration_adjAtom,
            decide_eq_true_eq, SimpleGraph.comap_adj]
          have hleaf_symm : ∀ v : ℕ,
              (cotreeLeafEquiv T ((lamC c).symm v)).1 =
                (cographNodeEquiv hc).symm (singMod c hc v) := fun v => by
            change nthSat isCotreeLeaf T.toConfig ((lamC c).symm v) = _
            have hsym : (lamC c).symm v =
                Nat.count (isCotreeLeaf (F.obj c))
                  ((cographNodeEquiv hc).symm (singMod c hc v)) := by
              dsimp only [lamC]
              rw [dite_eq_left_of_eq_true (eq_true hc)]
              rfl
            rw [hsym, ← hFc]
            change nthSat isCotreeLeaf (cographToCotreeObj c)
                (Nat.count (isCotreeLeaf (cographToCotreeObj c))
                  ((cographNodeEquiv hc).symm (singMod c hc v))) = _
            rw [nthSat_of_infinite hinf, Nat.nth_count (hsing_idx c hc v)]
          have h0 := hleaf_symm (x 0)
          have h1 := hleaf_symm (x 1)
          have hne_iff : cotreeLeafEquiv T ((lamC c).symm (x 0)) ≠
              cotreeLeafEquiv T ((lamC c).symm (x 1)) ↔ x 0 ≠ x 1 := by
            rw [ne_eq, ne_eq, Subtype.ext_iff, h0, h1, Equiv.apply_eq_iff_eq]
            exact not_congr
              ⟨fun h => Set.singleton_eq_singleton_iff.mp
                ((hsingMod_val hc _).symm.trans
                  ((congrArg Subtype.val h).trans (hsingMod_val hc _))),
               fun h => congrArg (singMod c hc) h⟩
          have hinf_eq : T.order.inf (cotreeLeafEquiv T ((lamC c).symm (x 0))).1
              (cotreeLeafEquiv T ((lamC c).symm (x 1))).1 =
              (cographNodeEquiv hc).symm ((decompTree (c.toSimpleGraph hsg) hfree).order.inf
                (singMod c hc (x 0)) (singMod c hc (x 1))) := by
            rw [h0, h1]
            change (cographNodeEquiv hc).symm
              ((decompTree (c.toSimpleGraph hsg) hfree).order.inf
                ((cographNodeEquiv hc) ((cographNodeEquiv hc).symm (singMod c hc (x 0))))
                ((cographNodeEquiv hc) ((cographNodeEquiv hc).symm (singMod c hc (x 1))))) = _
            simp only [Equiv.apply_symm_apply]
          change (cotreeLeafEquiv T ((lamC c).symm (x 0)) ≠
              cotreeLeafEquiv T ((lamC c).symm (x 1)) ∧ T.label (T.order.inf _ _) = 1) ↔
            c.eval (adjAtom (x 0) (x 1)) = true
          rw [hne_iff, hinf_eq]
          have hTlab : T.label ((cographNodeEquiv hc).symm
              ((decompTree (c.toSimpleGraph hsg) hfree).order.inf
                (singMod c hc (x 0)) (singMod c hc (x 1)))) =
              (decompTree (c.toSimpleGraph hsg) hfree).label
                ((decompTree (c.toSimpleGraph hsg) hfree).order.inf
                  (singMod c hc (x 0)) (singMod c hc (x 1))) := by
            simp [T, Cotree.mapEquiv_label]
          rw [hTlab, ← toSimpleGraph_adj c hsg]
          by_cases hne : x 0 = x 1
          · simp [hne, SimpleGraph.irrefl]
          · simp only [hne, ne_eq, not_false_eq_true, true_and]
            have hM_eq : (decompTree (c.toSimpleGraph hsg) hfree).order.inf
                (singMod c hc (x 0)) (singMod c hc (x 1)) =
                pairToRobustModule (c.toSimpleGraph hsg) (x 0) (x 1) := by
              apply Subtype.ext
              apply Set.Subset.antisymm
              · have hle := (decompTree (c.toSimpleGraph hsg) hfree).order.le_inf
                  (pairToRobustModule (c.toSimpleGraph hsg) (x 0) (x 1))
                  (singMod c hc (x 0)) (singMod c hc (x 1))
                  (by rw [decompTree_order_le, hsingMod_val hc,
                        pairToRobustModule_val_of_ne _ hne]
                      rintro _ rfl S hS; exact hS.2.1)
                  (by rw [decompTree_order_le, hsingMod_val hc,
                        pairToRobustModule_val_of_ne _ hne]
                      rintro _ rfl S hS; exact hS.2.2)
                rwa [decompTree_order_le] at hle
              · have hL := (decompTree (c.toSimpleGraph hsg) hfree).order.inf_le_left
                  (singMod c hc (x 0)) (singMod c hc (x 1))
                have hR := (decompTree (c.toSimpleGraph hsg) hfree).order.inf_le_right
                  (singMod c hc (x 0)) (singMod c hc (x 1))
                rw [decompTree_order_le, hsingMod_val hc] at hL hR
                rw [pairToRobustModule_val_of_ne _ hne]
                exact Set.sInter_subset_of_mem
                  ⟨((decompTree (c.toSimpleGraph hsg) hfree).order.inf
                      (singMod c hc (x 0)) (singMod c hc (x 1))).isStrong,
                   hL (Set.mem_singleton _), hR (Set.mem_singleton _)⟩
            have hM_eq' : pairToRobustModule (c.toSimpleGraph hsg) (x 0) (x 1) =
                ⟨leastStrongModule (c.toSimpleGraph hsg) (x 0) (x 1),
                  .inr ⟨x 0, x 1, hne, rfl⟩⟩ :=
              Subtype.ext (pairToRobustModule_val_of_ne _ hne)
            rw [hM_eq, hM_eq']
            by_cases hadj : (c.toSimpleGraph hsg).Adj (x 0) (x 1)
            · rw [decompTree_label_pair_eq_one _ hfree hne hadj]
              exact iff_of_true rfl hadj
            · rw [decompTree_label_pair_eq_zero _ hfree hne hadj]
              exact iff_of_false (by decide) hadj
      naturality := fun c hc d hd f hf => by
        have hsg_c := (mem_freeClass_iff.mp hc).1
        have hsg_d := (mem_freeClass_iff.mp hd).1
        ext n
        apply (lamC d).symm.injective
        rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.symm_apply_apply]
        have hsym_d : ∀ w, (lamC d).symm w = Nat.count (isCotreeLeaf (F.obj d))
            ((cographNodeEquiv hd).symm (singMod d hd w)) := fun w => by
          dsimp only [lamC]
          rw [dite_eq_left_of_eq_true (eq_true hd)]
          rfl
        have hGmap : (G.comp F).map c d f n =
            Nat.count (isCotreeLeaf (F.obj d))
              (F.map c d f (nthSat isCotreeLeaf (F.obj c) n)) :=
          cotreeToCographFunctor_map_apply (F.obj_mem c hc) (F.obj_mem d hd)
            (F.map_iso c hc d hd f hf) n
        rw [hGmap, Equiv.Perm.coe_mul, Function.comp_apply, hsym_d]
        congr 1
        apply (cographNodeEquiv hd).injective
        rw [Equiv.apply_symm_apply]
        have hFmap : cographNodeEquiv hd (F.map c d f (nthSat isCotreeLeaf (F.obj c) n)) =
            permRobustModule hsg_c hsg_d f hf
              (cographNodeEquiv hc (nthSat isCotreeLeaf (F.obj c) n)) := by
          dsimp only [F]
          rw [cographToCotreeFunctor_map hc hd hf]
          simp
        rw [hFmap]
        have hnode : cographNodeEquiv hc (nthSat isCotreeLeaf (F.obj c) n) =
            singMod c hc (lamC c n) :=
          Subtype.ext ((hlamC_leaf c hc n).trans (hsingMod_val hc (lamC c n)).symm)
        rw [hnode]
        exact permRobustModule_pair hsg_c hsg_d f hf (lamC c n) (lamC c n)
      iso_borel := by
        let Φ : RelationalConfiguration Language.graph ℕ → (ℕ → ℕ) := fun c n =>
          (nthSat isMinTreeNode c (nthSat isCotreeLeaf (cographToCotreeObj c) n)).unpair.1
        have hΦm : Measurable Φ := by
          refine measurable_pi_iff.mpr fun n => ?_
          have h1 : Measurable (fun c => nthSat isCotreeLeaf (cographToCotreeObj c) n) :=
            (measurable_nthSat measurableSet_isCotreeLeaf n).comp measurable_cographToCotreeObj
          have h2 : Measurable (fun c => nthSat isMinTreeNode c
              (nthSat isCotreeLeaf (cographToCotreeObj c) n)) := by
            refine measurable_nat_of_singleton fun k => ?_
            have hEq : (fun c => nthSat isMinTreeNode c
                (nthSat isCotreeLeaf (cographToCotreeObj c) n)) ⁻¹' {k} =
                ⋃ m : ℕ, ((fun c => nthSat isCotreeLeaf (cographToCotreeObj c) n) ⁻¹' {m}) ∩
                  ((fun c => nthSat isMinTreeNode c m) ⁻¹' {k}) := by
              ext c; simp
            rw [hEq]
            exact MeasurableSet.iUnion fun m =>
              (h1 (measurableSet_singleton m)).inter
                ((measurable_nthSat measurableSet_isMinTreeNode m) (measurableSet_singleton k))
          exact (measurable_of_countable (fun k : ℕ => k.unpair.1)).comp h2
        refine ⟨Φ, hΦm, fun c hc => funext fun n => ?_⟩
        dsimp only [Φ, lamC]
        rw [dite_eq_left_of_eq_true (eq_true hc)]
        rfl }
  -- Helper: canonical graph isomorphism `G(T.toConfig) ≃g graphOfCotree T`.
  let hGt_iso : ∀ (T : Cotree ℕ) (hGt : G.obj T.toConfig ∈ FreeClass (pathGraph 4)),
      ((G.obj T.toConfig).toSimpleGraph (mem_freeClass_iff.mp hGt).1) ≃g graphOfCotree T :=
    fun T hGt =>
      { toEquiv := cotreeLeafEquiv T
        map_rel_iff' := fun {u v} => by
          have h1 : G.obj T.toConfig =
              ((graphOfCotree T).comap (cotreeLeafEquiv T)).toRelationalConfiguration :=
            cotreeToCographObj_eq T
          rw [toSimpleGraph_adj, h1, SimpleGraph.eval_toRelationalConfiguration_adjAtom,
            decide_eq_true_eq, SimpleGraph.comap_adj] }
  -- Build `lamD : t ↦ (F(G(t)) ≃ t)` on ALL of `CotreeClass` cleanly via `lamD_of T`.
  let lamD_of (T : Cotree ℕ) : Equiv.Perm ℕ :=
    let hGt : G.obj T.toConfig ∈ FreeClass (pathGraph 4) := G.obj_mem _ ⟨T, rfl⟩
    ((cographNodeEquiv hGt).trans (isoRobustModuleEquiv (hGt_iso T hGt))).trans
      (decompTree_graphOfCotree_iso T).toEquiv.symm
  let lamD : RelationalConfiguration Language.cotree ℕ → Equiv.Perm ℕ := fun t =>
    if ht : t ∈ CotreeClass then lamD_of ht.choose else 1
  have hlamD_eq (T : Cotree ℕ) : lamD T.toConfig = lamD_of T := by
    have ht : T.toConfig ∈ CotreeClass := ⟨T, rfl⟩
    dsimp only [lamD]
    rw [dite_eq_left_of_eq_true (eq_true ht), cotree_toConfig_injective ht.choose_spec]
  -- Key characterization of `lamD t n`: it equals `leaf(u) ⊓_T leaf(v)`!
  have hlamD_char : ∀ (T : Cotree ℕ) (n : ℕ),
      lamD T.toConfig n = T.order.inf
        (nthSat isCotreeLeaf T.toConfig (nthSat isMinTreeNode (G.obj T.toConfig) n).unpair.1)
        (nthSat isCotreeLeaf T.toConfig (nthSat isMinTreeNode (G.obj T.toConfig) n).unpair.2) := by
    intro T n
    rw [hlamD_eq T]
    let hGt : G.obj T.toConfig ∈ FreeClass (pathGraph 4) := G.obj_mem _ ⟨T, rfl⟩
    let eLeaf := hGt_iso T hGt
    let u := (nthSat isMinTreeNode (G.obj T.toConfig) n).unpair.1
    let v := (nthSat isMinTreeNode (G.obj T.toConfig) n).unpair.2
    apply (decompTree_graphOfCotree_iso T).toEquiv.injective
    dsimp only [lamD_of]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [decompTree_graphOfCotree_iso_val]
    ext w
    change w ∈ eLeaf '' (cographNodeEquiv hGt n).val ↔
      T.order.le (T.order.inf (nthSat isCotreeLeaf T.toConfig u)
        (nthSat isCotreeLeaf T.toConfig v)) w.1
    have hMval : (cographNodeEquiv hGt n).val =
        (pairToRobustModule ((G.obj T.toConfig).toSimpleGraph (mem_freeClass_iff.mp hGt).1)
          u v).val := rfl
    rw [hMval]
    let lu := cotreeLeafEquiv T u
    let lv := cotreeLeafEquiv T v
    have hlu : lu.1 = nthSat isCotreeLeaf T.toConfig u := rfl
    have hlv : lv.1 = nthSat isCotreeLeaf T.toConfig v := rfl
    rw [← hlu, ← hlv]
    by_cases huv : u = v
    · have hlv_eq : lv = lu := by dsimp only [lu, lv]; rw [huv]
      let _ : SemilatticeInf ℕ := T.order
      have hidem : T.order.inf lu.1 lu.1 = lu.1 := inf_idem lu.1
      rw [hlv_eq, ← huv, pairToRobustModule_val_self]
      simp only [Set.image_singleton, Set.mem_singleton_iff, hidem]
      constructor
      · rintro rfl; exact T.order.le_refl _
      · intro hle
        exact Subtype.ext ((T.leaf_iff lu.1).mp lu.2 w.1 hle)
    · have hne : lu ≠ lv := (cotreeLeafEquiv T).injective.ne huv
      rw [← mem_leastStrongModule_graphOfCotree_iff T hne w, pairToRobustModule_val_of_ne _ huv]
      rw [iso_image_leastStrongModule eLeaf u v]
      rfl
  -- Construct `ΛD : F ∘ G ≅ Id` on ALL of `CotreeClass`.
  let ΛD : BorelIso (F.comp G) (BorelFunctor.id CotreeClass) :=
    { iso := lamD
      iso_mem := fun t ht => by
        obtain ⟨T, rfl⟩ := ht
        have hGt : G.obj T.toConfig ∈ FreeClass (pathGraph 4) := G.obj_mem _ ⟨T, rfl⟩
        have hsg := (mem_freeClass_iff.mp hGt).1
        have hfree := (mem_freeClass_iff.mp hGt).2
        have hFG : (F.comp G).obj T.toConfig =
            ((decompTree ((G.obj T.toConfig).toSimpleGraph hsg) hfree).mapEquiv
              (cographNodeEquiv hGt).symm).toConfig := cographToCotreeObj_eq hGt
        change lamD T.toConfig • (F.comp G).obj T.toConfig = T.toConfig
        rw [hFG, ← Cotree.toConfig_mapEquiv]
        let eLeaf := hGt_iso T hGt
        let eTree := decompTree_graphOfCotree_iso T
        have hE : ∀ z : ℕ,
            isoRobustModuleEquiv eLeaf (cographNodeEquiv hGt ((lamD T.toConfig).symm z)) =
              eTree.toEquiv z := fun z => by
          rw [hlamD_eq T]
          simp [lamD_of, eLeaf, eTree]
        ext a
        induction a using Atom.induction_atom with
        | h R x =>
          rw [Bool.eq_iff_iff]
          cases R with
          | le =>
            rw [eval_cotree_toConfig_le, eval_cotree_toConfig_le]
            change (decompTree ((G.obj T.toConfig).toSimpleGraph hsg) hfree).order.le
                (cographNodeEquiv hGt ((lamD T.toConfig).symm (x 0)))
                (cographNodeEquiv hGt ((lamD T.toConfig).symm (x 1))) ↔ T.order.le (x 0) (x 1)
            rw [decompTree_order_le, ← Set.image_subset_image_iff eLeaf.injective]
            change (isoRobustModuleEquiv eLeaf
                (cographNodeEquiv hGt ((lamD T.toConfig).symm (x 1)))).val ⊆
              (isoRobustModuleEquiv eLeaf
                (cographNodeEquiv hGt ((lamD T.toConfig).symm (x 0)))).val ↔ T.order.le (x 0) (x 1)
            rw [hE (x 0), hE (x 1),
              ← decompTree_order_le (graphOfCotree T) (isCograph_graphOfCotree T)]
            exact eTree.map_le_iff'
          | lab0 =>
            rw [eval_cotree_toConfig_lab0, eval_cotree_toConfig_lab0]
            change (decompTree ((G.obj T.toConfig).toSimpleGraph hsg) hfree).label
                (cographNodeEquiv hGt ((lamD T.toConfig).symm (x 0))) = 0 ↔ T.label (x 0) = 0
            rw [← iso_decompTree_label hfree (isCograph_graphOfCotree T) eLeaf, hE (x 0)]
            exact (eTree.map_label' (x 0)).symm ▸ Iff.rfl
          | lab1 =>
            rw [eval_cotree_toConfig_lab1, eval_cotree_toConfig_lab1]
            change (decompTree ((G.obj T.toConfig).toSimpleGraph hsg) hfree).label
                (cographNodeEquiv hGt ((lamD T.toConfig).symm (x 0))) = 1 ↔ T.label (x 0) = 1
            rw [← iso_decompTree_label hfree (isCograph_graphOfCotree T) eLeaf, hE (x 0)]
            exact (eTree.map_label' (x 0)).symm ▸ Iff.rfl
          | lab2 =>
            rw [eval_cotree_toConfig_lab2, eval_cotree_toConfig_lab2]
            change (decompTree ((G.obj T.toConfig).toSimpleGraph hsg) hfree).label
                (cographNodeEquiv hGt ((lamD T.toConfig).symm (x 0))) = 2 ↔ T.label (x 0) = 2
            rw [← iso_decompTree_label hfree (isCograph_graphOfCotree T) eLeaf, hE (x 0)]
            exact (eTree.map_label' (x 0)).symm ▸ Iff.rfl
      naturality := fun t₁ ht₁ t₂ ht₂ g hg => by
        obtain ⟨T₁, rfl⟩ := ht₁
        have hT₂ : (T₁.mapEquiv g).toConfig = t₂ := by rw [T₁.toConfig_mapEquiv, hg]
        subst hT₂
        let T₂ := T₁.mapEquiv g
        ext n
        change lamD T₂.toConfig (F.map (G.obj T₁.toConfig) (G.obj T₂.toConfig)
          (G.map T₁.toConfig T₂.toConfig g) n) = g (lamD T₁.toConfig n)
        rw [hlamD_char T₁ n, hlamD_char T₂]
        have hG1 := G.obj_mem T₁.toConfig ⟨T₁, rfl⟩
        have hG2 := G.obj_mem T₂.toConfig ⟨T₂, rfl⟩
        have hsg1 := (mem_freeClass_iff.mp hG1).1
        have hsg2 := (mem_freeClass_iff.mp hG2).1
        have hGg := G.map_iso T₁.toConfig ⟨T₁, rfl⟩ T₂.toConfig ⟨T₂, rfl⟩ g hg
        let k₁ := nthSat isMinTreeNode (G.obj T₁.toConfig) n
        let k₂ := nthSat isMinTreeNode (G.obj T₂.toConfig)
          (F.map (G.obj T₁.toConfig) (G.obj T₂.toConfig) (G.map T₁.toConfig T₂.toConfig g) n)
        have hpair_eq : pairToRobustModule ((G.obj T₂.toConfig).toSimpleGraph hsg2)
              k₂.unpair.1 k₂.unpair.2 =
            pairToRobustModule ((G.obj T₂.toConfig).toSimpleGraph hsg2)
              (G.map T₁.toConfig T₂.toConfig g k₁.unpair.1)
              (G.map T₁.toConfig T₂.toConfig g k₁.unpair.2) := by
          rw [← permRobustModule_pair hsg1 hsg2 (G.map T₁.toConfig T₂.toConfig g) hGg]
          change cographNodeEquiv hG2
              (F.map (G.obj T₁.toConfig) (G.obj T₂.toConfig) (G.map T₁.toConfig T₂.toConfig g) n) =
            permRobustModule hsg1 hsg2 (G.map T₁.toConfig T₂.toConfig g) hGg
              (cographNodeEquiv hG1 n)
          dsimp only [F]
          rw [cographToCotreeFunctor_map hG1 hG2 hGg]
          simp
        have hleaf_g : ∀ u : ℕ, nthSat isCotreeLeaf T₂.toConfig
            (G.map T₁.toConfig T₂.toConfig g u) = g (nthSat isCotreeLeaf T₁.toConfig u) := by
          intro u
          have hinf1 := infinite_isCotreeLeaf (⟨T₁, rfl⟩ : T₁.toConfig ∈ CotreeClass)
          have hinf2 := infinite_isCotreeLeaf (⟨T₂, rfl⟩ : T₂.toConfig ∈ CotreeClass)
          have hmem1 : isCotreeLeaf T₁.toConfig (nthSat isCotreeLeaf T₁.toConfig u) := by
            rw [nthSat_of_infinite hinf1]; exact Nat.nth_mem_of_infinite hinf1 u
          have hmem2 : isCotreeLeaf T₂.toConfig (g (nthSat isCotreeLeaf T₁.toConfig u)) :=
            (isCotreeLeaf_of_perm_smul hg _).mp hmem1
          have hGu : G.map T₁.toConfig T₂.toConfig g u =
              Nat.count (isCotreeLeaf T₂.toConfig) (g (nthSat isCotreeLeaf T₁.toConfig u)) :=
            cotreeToCographFunctor_map_apply ⟨T₁, rfl⟩ ⟨T₂, rfl⟩ hg u
          rw [hGu, nthSat_of_infinite hinf2, Nat.nth_count hmem2]
        have hT2_eq : ∀ u v : ℕ,
            ((decompTree_graphOfCotree_iso T₂).toEquiv
              (T₂.order.inf (nthSat isCotreeLeaf T₂.toConfig u)
                (nthSat isCotreeLeaf T₂.toConfig v))).val =
            (cotreeLeafEquiv T₂) ''
              (pairToRobustModule ((G.obj T₂.toConfig).toSimpleGraph hsg2) u v).val := by
          intro u v
          let eLeaf := hGt_iso T₂ hG2
          rw [decompTree_graphOfCotree_iso_val]
          ext w
          change T₂.order.le (T₂.order.inf (cotreeLeafEquiv T₂ u).1 (cotreeLeafEquiv T₂ v).1) w.1 ↔
            _
          by_cases huv : u = v
          · subst huv
            let _ : SemilatticeInf ℕ := T₂.order
            have hidem : T₂.order.inf (cotreeLeafEquiv T₂ u).1 (cotreeLeafEquiv T₂ u).1 =
                (cotreeLeafEquiv T₂ u).1 := inf_idem _
            rw [pairToRobustModule_val_self]
            simp only [Set.image_singleton, Set.mem_singleton_iff, hidem]
            exact ⟨fun hle => Subtype.ext ((T₂.leaf_iff _).mp (cotreeLeafEquiv T₂ u).2 w.1 hle),
              fun hw => hw ▸ T₂.order.le_refl _⟩
          · have hne : cotreeLeafEquiv T₂ u ≠ cotreeLeafEquiv T₂ v :=
              (cotreeLeafEquiv T₂).injective.ne huv
            rw [← mem_leastStrongModule_graphOfCotree_iff T₂ hne w,
              pairToRobustModule_val_of_ne _ huv]
            change w ∈ leastStrongModule (graphOfCotree T₂) (eLeaf u) (eLeaf v) ↔
              w ∈ eLeaf '' leastStrongModule ((G.obj T₂.toConfig).toSimpleGraph hsg2) u v
            rw [iso_image_leastStrongModule eLeaf u v]
        have hmeet_eq : T₂.order.inf
            (nthSat isCotreeLeaf T₂.toConfig k₂.unpair.1)
            (nthSat isCotreeLeaf T₂.toConfig k₂.unpair.2) =
            T₂.order.inf
              (nthSat isCotreeLeaf T₂.toConfig (G.map T₁.toConfig T₂.toConfig g k₁.unpair.1))
              (nthSat isCotreeLeaf T₂.toConfig (G.map T₁.toConfig T₂.toConfig g k₁.unpair.2)) := by
          apply (decompTree_graphOfCotree_iso T₂).toEquiv.injective
          apply Subtype.ext
          rw [hT2_eq, hT2_eq, hpair_eq]
        rw [hmeet_eq, hleaf_g, hleaf_g]
        change g (T₁.order.inf (g.symm (g _)) (g.symm (g _))) = _
        simp only [Equiv.symm_apply_apply]
        rfl
      iso_borel := by
        let P : RelationalConfiguration Language.cotree ℕ → ℕ → ℕ → Prop := fun t n m =>
          let k := nthSat isMinTreeNode (cotreeToCographObj t) n
          let u := nthSat isCotreeLeaf t k.unpair.1
          let v := nthSat isCotreeLeaf t k.unpair.2
          @Formula.Realize Language.cotree ℕ t.toStructure _ cotreeMeetFormula ![u, v, m]
        let Λ : RelationalConfiguration Language.cotree ℕ → (ℕ → ℕ) := fun t n =>
          if h : ∃ m, P t n m then Nat.find h else 0
        have hPmeas : ∀ n m, MeasurableSet {t | P t n m} := by
          intro n m
          have hk : Measurable (fun t => nthSat isMinTreeNode (cotreeToCographObj t) n) :=
            (measurable_nthSat measurableSet_isMinTreeNode n).comp measurable_cotreeToCographObj
          have hu : Measurable (fun t => nthSat isCotreeLeaf t
              (nthSat isMinTreeNode (cotreeToCographObj t) n).unpair.1) := by
            refine measurable_nat_of_singleton fun u => ?_
            have hEq : (fun t => nthSat isCotreeLeaf t
                (nthSat isMinTreeNode (cotreeToCographObj t) n).unpair.1) ⁻¹' {u} =
                ⋃ k : ℕ, ((fun t => nthSat isMinTreeNode (cotreeToCographObj t) n) ⁻¹' {k}) ∩
                  ((fun t => nthSat isCotreeLeaf t k.unpair.1) ⁻¹' {u}) := by ext t; simp
            rw [hEq]
            exact MeasurableSet.iUnion fun k =>
              (hk (measurableSet_singleton k)).inter
                ((measurable_nthSat measurableSet_isCotreeLeaf k.unpair.1)
                  (measurableSet_singleton u))
          have hv : Measurable (fun t => nthSat isCotreeLeaf t
              (nthSat isMinTreeNode (cotreeToCographObj t) n).unpair.2) := by
            refine measurable_nat_of_singleton fun v => ?_
            have hEq : (fun t => nthSat isCotreeLeaf t
                (nthSat isMinTreeNode (cotreeToCographObj t) n).unpair.2) ⁻¹' {v} =
                ⋃ k : ℕ, ((fun t => nthSat isMinTreeNode (cotreeToCographObj t) n) ⁻¹' {k}) ∩
                  ((fun t => nthSat isCotreeLeaf t k.unpair.2) ⁻¹' {v}) := by ext t; simp
            rw [hEq]
            exact MeasurableSet.iUnion fun k =>
              (hk (measurableSet_singleton k)).inter
                ((measurable_nthSat measurableSet_isCotreeLeaf k.unpair.2)
                  (measurableSet_singleton v))
          have hEq : {t | P t n m} = ⋃ u : ℕ, ⋃ v : ℕ,
              ((fun t => nthSat isCotreeLeaf t
                (nthSat isMinTreeNode (cotreeToCographObj t) n).unpair.1) ⁻¹' {u}) ∩
              ((fun t => nthSat isCotreeLeaf t
                (nthSat isMinTreeNode (cotreeToCographObj t) n).unpair.2) ⁻¹' {v}) ∩
              {t | @BoundedFormula.Realize Language.cotree ℕ t.toStructure (Fin 3) 0
                cotreeMeetFormula ![u, v, m] ![]} := by
            ext t
            simp only [Set.mem_ofPred_eq, P, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
              Set.mem_singleton_iff]
            constructor
            · intro h
              refine ⟨_, _, ⟨rfl, rfl⟩, ?_⟩
              rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
            · rintro ⟨u, v, ⟨rfl, rfl⟩, h⟩
              rwa [Subsingleton.elim (![] : Fin 0 → ℕ) (@default (Fin 0 → ℕ) Unique.instInhabited)]
                at h
          rw [hEq]
          exact MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
            ((hu (measurableSet_singleton u)).inter (hv (measurableSet_singleton v))).inter
              (measurableSet_realize_boundedFormula cotreeMeetFormula ![u, v, m] ![])
        have hΛm : Measurable Λ := by
          refine measurable_pi_iff.mpr fun n => measurable_nat_of_singleton fun m => ?_
          have hmin : ∀ r : ℕ, MeasurableSet {t | P t n r ∧ ∀ j < r, ¬ P t n j} := fun r =>
            (hPmeas n r).inter (by
              have hI : {t | ∀ j < r, ¬ P t n j} = ⋂ j : Fin r, {t | P t n j.1}ᶜ := by
                ext t; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
                exact ⟨fun h ⟨j, hj⟩ => h j hj, fun h j hj => h ⟨j, hj⟩⟩
              change MeasurableSet {t | ∀ j < r, ¬ P t n j}
              rw [hI]
              exact MeasurableSet.iInter fun j => (hPmeas n j.1).compl)
          by_cases hm : m = 0
          · subst hm
            have hEq : (fun t => Λ t n) ⁻¹' {0} =
                (⋃ r : ℕ, {t | P t n r})ᶜ ∪ {t | P t n 0 ∧ ∀ j < 0, ¬ P t n j} := by
              ext t
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_compl_iff,
                Set.mem_iUnion, Set.mem_ofPred_eq, Λ]
              split_ifs with h
              · simp [h, Nat.find_eq_zero]
              · simp [h]
            rw [hEq]
            exact (MeasurableSet.iUnion fun r => hPmeas n r).compl.union (hmin 0)
          · have hEq : (fun t => Λ t n) ⁻¹' {m} = {t | P t n m ∧ ∀ j < m, ¬ P t n j} := by
              ext t
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Λ]
              split_ifs with h
              · rw [Nat.find_eq_iff h]
              · constructor
                · intro h0; exact absurd h0.symm hm
                · rintro ⟨hp, _⟩; exact absurd ⟨m, hp⟩ h
            rw [hEq]
            exact hmin m
        refine ⟨Λ, hΛm, fun t ht => funext fun n => ?_⟩
        obtain ⟨T, rfl⟩ := ht
        rw [hlamD_char T n]
        let m₀ := T.order.inf
          (nthSat isCotreeLeaf T.toConfig (nthSat isMinTreeNode (G.obj T.toConfig) n).unpair.1)
          (nthSat isCotreeLeaf T.toConfig (nthSat isMinTreeNode (G.obj T.toConfig) n).unpair.2)
        have hPiff : ∀ m : ℕ, P T.toConfig n m ↔ m = m₀ := fun m => by
          dsimp only [P]
          exact (cotree_fo_interpretation T).1 _ _ m
        have hex : ∃ m, P T.toConfig n m := ⟨m₀, (hPiff m₀).mpr rfl⟩
        simp only [Λ, hex, ↓reduceDIte]
        exact (Nat.find_eq_iff hex).mpr ⟨(hPiff m₀).mpr rfl, fun j hj hPj =>
          Nat.ne_of_lt hj ((hPiff j).mp hPj)⟩ }
  -- Verify BOTH triangle identities!
  refine ⟨ΛC, ΛD, fun c hc => ?_, fun t ht => ?_⟩
  · -- Triangle 1: `F.map (G (F c)) c (ΛC.iso c) = ΛD.iso (F c)`
    have hsg := (mem_freeClass_iff.mp hc).1
    have hfree := (mem_freeClass_iff.mp hc).2
    let T := (decompTree (c.toSimpleGraph hsg) hfree).mapEquiv (cographNodeEquiv hc).symm
    have hFc : F.obj c = T.toConfig := cographToCotreeObj_eq hc
    have hGFc := G.obj_mem (F.obj c) (F.obj_mem c hc)
    have hsg_GF := (mem_freeClass_iff.mp hGFc).1
    ext n
    change F.map (G.obj (F.obj c)) c (lamC c) n = lamD (F.obj c) n
    rw [hFc, hlamD_char T n, ← hFc]
    apply (cographNodeEquiv hc).injective
    have hLHS : cographNodeEquiv hc (F.map (G.obj (F.obj c)) c (lamC c) n) =
        pairToRobustModule (c.toSimpleGraph hsg)
          (lamC c (nthSat isMinTreeNode (G.obj (F.obj c)) n).unpair.1)
          (lamC c (nthSat isMinTreeNode (G.obj (F.obj c)) n).unpair.2) := by
      rw [← permRobustModule_pair hsg_GF hsg (lamC c) (ΛC.iso_mem c hc)]
      change cographNodeEquiv hc (F.map (G.obj (F.obj c)) c (lamC c) n) =
        permRobustModule hsg_GF hsg (lamC c) (ΛC.iso_mem c hc) (cographNodeEquiv hGFc n)
      dsimp only [F]
      rw [cographToCotreeFunctor_map hGFc hc (ΛC.iso_mem c hc)]
      simp
      rfl
    rw [hLHS]
    have hleaf_sub : ∀ u : ℕ, cographNodeEquiv hc (nthSat isCotreeLeaf (F.obj c) u) =
        singMod c hc (lamC c u) := fun u =>
      Subtype.ext ((hlamC_leaf c hc u).trans (hsingMod_val hc _).symm)
    have hRHS : cographNodeEquiv hc (T.order.inf
        (nthSat isCotreeLeaf (F.obj c) (nthSat isMinTreeNode (G.obj (F.obj c)) n).unpair.1)
        (nthSat isCotreeLeaf (F.obj c) (nthSat isMinTreeNode (G.obj (F.obj c)) n).unpair.2)) =
        (decompTree (c.toSimpleGraph hsg) hfree).order.inf
          (singMod c hc (lamC c (nthSat isMinTreeNode (G.obj (F.obj c)) n).unpair.1))
          (singMod c hc (lamC c (nthSat isMinTreeNode (G.obj (F.obj c)) n).unpair.2)) := by
      change cographNodeEquiv hc ((cographNodeEquiv hc).symm
        ((decompTree (c.toSimpleGraph hsg) hfree).order.inf
          (cographNodeEquiv hc _) (cographNodeEquiv hc _))) = _
      simp only [Equiv.apply_symm_apply, hleaf_sub]
    rw [hRHS]
    generalize lamC c (nthSat isMinTreeNode (G.obj (F.obj c)) n).unpair.1 = a
    generalize lamC c (nthSat isMinTreeNode (G.obj (F.obj c)) n).unpair.2 = b
    by_cases hab : a = b
    · subst hab
      let _ : SemilatticeInf (RobustModule (c.toSimpleGraph hsg)) :=
        (decompTree (c.toSimpleGraph hsg) hfree).order
      exact (inf_idem (singMod c hc a)).symm
    · apply Subtype.ext
      apply Set.Subset.antisymm
      · rw [pairToRobustModule_val_of_ne _ hab]
        have hL := (decompTree (c.toSimpleGraph hsg) hfree).order.inf_le_left
          (singMod c hc a) (singMod c hc b)
        have hR := (decompTree (c.toSimpleGraph hsg) hfree).order.inf_le_right
          (singMod c hc a) (singMod c hc b)
        rw [decompTree_order_le, hsingMod_val hc] at hL hR
        exact Set.sInter_subset_of_mem
          ⟨((decompTree (c.toSimpleGraph hsg) hfree).order.inf
              (singMod c hc a) (singMod c hc b)).isStrong,
           hL (Set.mem_singleton _), hR (Set.mem_singleton _)⟩
      · have hle := (decompTree (c.toSimpleGraph hsg) hfree).order.le_inf
          (pairToRobustModule (c.toSimpleGraph hsg) a b)
          (singMod c hc a) (singMod c hc b)
          (by rw [decompTree_order_le, hsingMod_val hc, pairToRobustModule_val_of_ne _ hab]
              rintro _ rfl S hS; exact hS.2.1)
          (by rw [decompTree_order_le, hsingMod_val hc, pairToRobustModule_val_of_ne _ hab]
              rintro _ rfl S hS; exact hS.2.2)
        rwa [decompTree_order_le] at hle
  · -- Triangle 2: `G.map (F (G t)) t (ΛD.iso t) = ΛC.iso (G t)`
    obtain ⟨T, rfl⟩ := ht
    have hGt := G.obj_mem T.toConfig ⟨T, rfl⟩
    have hinf_t := infinite_isCotreeLeaf (⟨T, rfl⟩ : T.toConfig ∈ CotreeClass)
    ext n
    have hGmap : G.map (F.obj (G.obj T.toConfig)) T.toConfig (ΛD.iso T.toConfig) n =
        Nat.count (isCotreeLeaf T.toConfig)
          (lamD T.toConfig (nthSat isCotreeLeaf (F.obj (G.obj T.toConfig)) n)) :=
      cotreeToCographFunctor_map_apply (F.obj_mem _ hGt) ⟨T, rfl⟩
        (ΛD.iso_mem T.toConfig ⟨T, rfl⟩) n
    rw [hGmap, hlamD_char T]
    let k := nthSat isMinTreeNode (G.obj T.toConfig)
      (nthSat isCotreeLeaf (F.obj (G.obj T.toConfig)) n)
    have hk_eq : k.unpair.1 = lamC (G.obj T.toConfig) n ∧
        k.unpair.2 = lamC (G.obj T.toConfig) n :=
      (pairToRobustModule_val_eq_singleton_iff _ _ _ _).mp (hlamC_leaf (G.obj T.toConfig) hGt n)
    change Nat.count (isCotreeLeaf T.toConfig)
        (T.order.inf (nthSat isCotreeLeaf T.toConfig k.unpair.1)
          (nthSat isCotreeLeaf T.toConfig k.unpair.2)) = lamC (G.obj T.toConfig) n
    let _ : SemilatticeInf ℕ := T.order
    have hidem : T.order.inf (nthSat isCotreeLeaf T.toConfig (lamC (G.obj T.toConfig) n))
        (nthSat isCotreeLeaf T.toConfig (lamC (G.obj T.toConfig) n)) =
        nthSat isCotreeLeaf T.toConfig (lamC (G.obj T.toConfig) n) := inf_idem _
    rw [hk_eq.1, hk_eq.2, hidem, nthSat_of_infinite hinf_t,
      Nat.count_nth_of_infinite hinf_t]

/-- **Theorem 4.10 (`theorem:cotreescographsBBF`, forward direction)**: The class of cographs
`FreeClass (pathGraph 4)` is BBF-reducible to `CotreeClass`. -/
theorem bbfReducible_free_pathGraph_four_cotreeClass :
    BBFReducible (FreeClass (pathGraph 4)) CotreeClass := by
  obtain ⟨ΛC, ΛD, htriC, htriD⟩ := cographCotreeBorelEquiv
  exact bbfReducible_of_borelEquiv isomorphismInvariant_cotreeClass
    cographToCotreeFunctor cotreeToCographFunctor ΛC ΛD htriC htriD

/-- **Theorem 4.10 (`theorem:cotreescographsBBF`, backward direction)**: `CotreeClass` is
BBF-reducible to `FreeClass (pathGraph 4)`, establishing full BBF-equivalence. -/
theorem bbfReducible_cotreeClass_free_pathGraph_four :
    BBFReducible CotreeClass (FreeClass (pathGraph 4)) := by
  obtain ⟨ΛC, ΛD, htriC, htriD⟩ := cographCotreeBorelEquiv
  exact bbfReducible_of_borelEquiv (isomorphismInvariant_freeClass (pathGraph 4))
    cotreeToCographFunctor cographToCotreeFunctor ΛD ΛC htriD htriC

end Theorem410BBF

/-! ### 5. Theorem 4.11: Cographs are not on top for infinitary bi-interpretability -/

section Theorem411

/-- Language of directed graphs: a single binary relation symbol `dirEdge`. -/
inductive DigraphRel : ℕ → Type
  | dirEdge : DigraphRel 2
  deriving DecidableEq

/-- The relational first-order language `Language.digraph` of directed graphs. -/
@[expose] def Language.digraph : Language.{0, 0} where
  Functions _ := Empty
  Relations := DigraphRel

instance : Language.digraph.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

instance instCountableDigraphRel (n : ℕ) : Countable (Language.digraph.Relations n) := by
  refine ⟨⟨fun r => match r with | .dirEdge => 0, ?_⟩⟩
  intro r₁ r₂ _; cases r₁; cases r₂; rfl

/-- The `Language.digraph` structure on `ℕ` with directed 3-cycle `0 → 1 → 2 → 0` disjoint from
the rigid ray `3 → 4 → 5 → ⋯`. -/
@[instance_reducible] def z3DigraphStructure : Language.digraph.Structure ℕ where
  funMap := fun {_} (f : Empty) => Empty.elim f
  RelMap := fun {_} R x =>
    match R with
    | .dirEdge =>
      (x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 2) ∨ (x 0 = 2 ∧ x 1 = 0) ∨
        (3 ≤ x 0 ∧ x 1 = x 0 + 1)

/-- Concrete countable directed graph on `ℕ` whose automorphism group is `ℤ/3ℤ`:
a directed 3-cycle `0 → 1 → 2 → 0` disjoint from a rigid ray `3 → 4 → 5 → ⋯`. -/
noncomputable def z3Digraph : RelationalConfiguration Language.digraph ℕ :=
  @ofStructure Language.digraph ℕ z3DigraphStructure

@[simp]
theorem z3Digraph_eval (u v : ℕ) :
    z3Digraph.eval (atom (L := Language.digraph)
      (R := (DigraphRel.dirEdge : Language.digraph.Relations 2)) ![u, v]) = true ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (3 ≤ u ∧ v = u + 1) := by
  classical
  rw [z3Digraph, (@eval_ofStructure Language.digraph ℕ z3DigraphStructure _
    (DigraphRel.dirEdge : Language.digraph.Relations 2) ![u, v])]
  simp; rfl

/-- Every automorphism of `z3Digraph` fixes every vertex `n ≥ 3` and acts on `{0, 1, 2}` as a
cyclic shift `x ↦ (x + k) % 3`. -/
theorem autConfig_z3Digraph_iso_zmod3 :
    Nonempty (AutConfig z3Digraph ≃* Multiplicative (ZMod 3)) := by
  let dirR : Language.digraph.Relations 2 := DigraphRel.dirEdge
  have hrel : ∀ (f : AutConfig z3Digraph) (u v : ℕ),
      z3Digraph.eval (atom (L := Language.digraph) dirR ![u, v]) = true ↔
      z3Digraph.eval (atom (L := Language.digraph) dirR ![f.1 u, f.1 v]) = true := fun f u v => by
    have hf : f.1 • z3Digraph = z3Digraph := mem_autConfig_iff.mp f.2
    have hev := congrArg (fun d : RelationalConfiguration Language.digraph ℕ =>
      d.eval (atom (L := Language.digraph) dirR ![f.1 u, f.1 v])) hf
    rw [eval_perm_smul] at hev
    have harg : (⇑(Equiv.symm f.1) ∘ ![f.1 u, f.1 v]) = ![u, v] := by
      ext i; fin_cases i <;> simp
    have hmap : Atom.map (⇑(Equiv.symm f.1)) (atom (L := Language.digraph) dirR ![f.1 u, f.1 v]) =
        atom (L := Language.digraph) dirR ![u, v] :=
      (Atom.map_atom (L := Language.digraph) (⇑(Equiv.symm f.1)) dirR ![f.1 u, f.1 v]).trans
        (congrArg (atom (L := Language.digraph) dirR) harg)
    rw [hmap] at hev
    exact Bool.eq_iff_iff.mp hev
  -- Vertex `3` is the UNIQUE vertex with no incoming edge.
  have hno_in : ∀ v : ℕ, (∀ u : ℕ, z3Digraph.eval (atom (L := Language.digraph) dirR ![u, v]) ≠
      true) ↔ v = 3 := by
    intro v
    constructor
    · intro h
      by_contra hv
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · interval_cases v
        · exact h 2 ((z3Digraph_eval 2 0).mpr (by omega))
        · exact h 0 ((z3Digraph_eval 0 1).mpr (by omega))
        · exact h 1 ((z3Digraph_eval 1 2).mpr (by omega))
      · exact h (v - 1) ((z3Digraph_eval (v - 1) v).mpr (by omega))
    · rintro rfl u hu
      rw [z3Digraph_eval] at hu
      omega
  have hfix_ge3 : ∀ (f : AutConfig z3Digraph) (n : ℕ), 3 ≤ n → f.1 n = n := by
    intro f n hn
    have hf3 : f.1 3 = 3 := by
      rw [← hno_in]
      intro u hu
      have hu' : z3Digraph.eval (atom (L := Language.digraph) dirR ![f.1.symm u, 3]) = true := by
        rw [hrel f, Equiv.apply_symm_apply]; exact hu
      exact (hno_in 3).mpr rfl (f.1.symm u) hu'
    obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
    induction k with
    | zero => simpa using hf3
    | succ k ih =>
      have hadj : z3Digraph.eval (atom (L := Language.digraph) dirR ![3 + k, 3 + (k + 1)]) = true :=
        (z3Digraph_eval _ _).mpr (by omega)
      rw [hrel f, ih (by omega), z3Digraph_eval] at hadj
      omega
  have hlt3 : ∀ (f : AutConfig z3Digraph) (x : ℕ), x < 3 → f.1 x < 3 := by
    intro f x hx
    by_contra hge
    have hge3 : 3 ≤ f.1 x := by omega
    have hfix := hfix_ge3 f (f.1 x) hge3
    have := f.1.injective hfix
    omega
  have hshift : ∀ (f : AutConfig z3Digraph) (x : ℕ), x < 3 → f.1 x = (x + f.1 0) % 3 := by
    intro f x hx
    have h0 := hlt3 f 0 (by omega)
    have h01 : z3Digraph.eval (atom (L := Language.digraph) dirR ![0, 1]) = true :=
      (z3Digraph_eval 0 1).mpr (by omega)
    have h12 : z3Digraph.eval (atom (L := Language.digraph) dirR ![1, 2]) = true :=
      (z3Digraph_eval 1 2).mpr (by omega)
    rw [hrel f, z3Digraph_eval] at h01 h12
    interval_cases x <;> omega
  -- Construct the cyclic shift automorphism `shiftPerm (k : ZMod 3) : AutConfig z3Digraph`.
  let shiftFun (k : ℕ) (x : ℕ) : ℕ := if x < 3 then (x + k) % 3 else x
  let shiftEquiv (k : ZMod 3) : Equiv.Perm ℕ :=
    { toFun := shiftFun k.val
      invFun := shiftFun (3 - k.val)
      left_inv := fun x => by
        dsimp only [shiftFun]
        have hk : k.val < 3 := k.val_lt
        split_ifs with h1 h2
        · omega
        · omega
        · rfl
      right_inv := fun x => by
        dsimp only [shiftFun]
        have hk : k.val < 3 := k.val_lt
        split_ifs with h1 h2
        · omega
        · omega
        · rfl }
  let shiftPerm (k : ZMod 3) : AutConfig z3Digraph :=
    ⟨shiftEquiv k, by
      rw [mem_autConfig_iff]
      ext a
      induction a using Atom.induction_atom with
      | h R x =>
        cases R
        have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
        rw [hx, eval_perm_smul, Bool.eq_iff_iff]
        have harg : (⇑(Equiv.symm (shiftEquiv k)) ∘ ![x 0, x 1]) =
            ![shiftFun (3 - k.val) (x 0), shiftFun (3 - k.val) (x 1)] := by
          ext i; fin_cases i <;> rfl
        have hmap : Atom.map (⇑(Equiv.symm (shiftEquiv k)))
              (atom (L := Language.digraph) dirR ![x 0, x 1]) =
            atom (L := Language.digraph) dirR
              ![shiftFun (3 - k.val) (x 0), shiftFun (3 - k.val) (x 1)] :=
          (Atom.map_atom (L := Language.digraph) (⇑(Equiv.symm (shiftEquiv k))) dirR
            ![x 0, x 1]).trans (congrArg (atom (L := Language.digraph) dirR) harg)
        rw [hmap, z3Digraph_eval, z3Digraph_eval]
        dsimp only [shiftFun]
        have hk : k.val < 3 := k.val_lt
        by_cases h0 : x 0 < 3 <;> by_cases h1 : x 1 < 3 <;>
          simp only [h0, h1, ↓reduceIte] <;> omega⟩
  refine ⟨{
    toFun := fun f => Multiplicative.ofAdd (f.1 0 : ZMod 3)
    invFun := fun k => shiftPerm (Multiplicative.toAdd k)
    left_inv := fun f => by
      apply Subtype.ext
      ext x
      have h0 : f.1 0 < 3 := hlt3 f 0 (by omega)
      have hval : ((f.1 0 : ZMod 3)).val = f.1 0 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt h0]
      change shiftFun ((f.1 0 : ZMod 3)).val x = f.1 x
      rw [hval]
      dsimp only [shiftFun]
      by_cases hx : x < 3
      · simp only [hx, ↓reduceIte]
        exact (hshift f x hx).symm
      · simp only [hx, ↓reduceIte]
        exact (hfix_ge3 f x (by omega)).symm
    right_inv := fun k => by
      change Multiplicative.ofAdd ((shiftFun (Multiplicative.toAdd k).val 0 : ℕ) : ZMod 3) = k
      dsimp only [shiftFun]
      have hk : (Multiplicative.toAdd k).val < 3 := (Multiplicative.toAdd k).val_lt
      simp only [Nat.zero_lt_succ, ↓reduceIte, zero_add, Nat.mod_eq_of_lt hk, ZMod.natCast_zmod_val,
        ofAdd_toAdd]
    map_mul' := fun f g => by
      change Multiplicative.ofAdd (((f.1 (g.1 0) : ℕ) : ZMod 3)) =
        Multiplicative.ofAdd ((f.1 0 : ZMod 3)) * Multiplicative.ofAdd ((g.1 0 : ZMod 3))
      rw [← ofAdd_add]
      congr 1
      have hg0 : g.1 0 < 3 := hlt3 g 0 (by omega)
      rw [hshift f (g.1 0) hg0, ZMod.natCast_mod, Nat.cast_add, add_comm] }⟩

/-- **Theorem 4.11 (`theorem:cotreesnotuniversal`)**: The class of cographs
`FreeClass (pathGraph 4)` is NOT on top for infinitary bi-interpretability (`OnTopBBF`). -/
theorem not_onTopBBF_free_pathGraph_four : ¬ OnTopBBF (FreeClass (pathGraph 4)) := by
  intro htop
  have hred : BBFReducible (Set.univ : Set (RelationalConfiguration Language.digraph ℕ))
      (FreeClass (pathGraph 4)) :=
    htop Language.digraph Set.univ
      (isomorphismInvariant_iff.mpr fun _ _ _ _ => Set.mem_univ _)
      MeasurableSet.univ
  obtain ⟨c, hc, ⟨eAut⟩⟩ := hred.exists_autGroup_iso (Set.mem_univ z3Digraph)
  obtain ⟨eZ3⟩ := autConfig_z3Digraph_iso_zmod3
  have hsg := (mem_freeClass_iff.mp hc).1
  have hfree := (mem_freeClass_iff.mp hc).2
  let eGraph : (c.toSimpleGraph hsg ≃g c.toSimpleGraph hsg) ≃* Multiplicative (ZMod 3) :=
    ((autConfigGraphEquiv c hsg).symm.trans eAut.symm).trans eZ3
  exact (not_autGroup_iso_zmod3_of_isCograph hfree).false eGraph

/-- Corollary of **Theorem 4.11**: `FreeClass (pathGraph 4)` is also NOT on top for effective
bi-interpretability (`OnTopCBF`). -/
theorem not_onTopCBF_free_pathGraph_four : ¬ OnTopCBF (FreeClass (pathGraph 4)) :=
  fun h => not_onTopBBF_free_pathGraph_four h.toOnTopBBF

end Theorem411

end Papers.arxiv_2512_09832
