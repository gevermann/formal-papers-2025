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

/-!
# Pullback of Graph Bundles

Formalization of Section 3 (*Pullback of graph bundles*, lines 578–745, excluding Remark 3.4
and Section 3.1) of Yanga Bavuma, Francesco G. Russo, and Stefano Spessato,
*On the subdirect product of graph bundles* (`arXiv:2507.14530`), inside
`namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Pullback construction**: `pullbackGraph`, `pullbackGraph_def`, `pullbackGraph_adj`,
  `instDecidableRelPullbackGraphAdj`, `pullbackProj`, `pullbackProj_def`, `pullbackProj_apply`.
- **Well-posedness and bundled pullback**: `pullbackFiberIso`, `isGraphBundle_pullback`,
  `GraphBundle.pullback`.
- **Invariance and triviality**: `BundleIso.pullback`, `BundleEquiv.pullback`,
  `pullbackTrivBundleIso`, `isTrivialBundle_pullback_triv`, `IsTrivialBundle.pullback`.
- **Functoriality and tree-image triviality**: `pullbackCompBundleIso`,
  `pullback_comp_bundleEquiv`, `pullbackIdBundleIso`, `pullback_id_bundleEquiv`,
  `isTrivialBundle_pullback_of_isTree_image`.
- **Universal pullback lift**: `pullbackLift`, `pullbackLift_def`, `pullbackLift_apply`,
  `comp_pullbackLift`.
- **Concrete example**: `bundleIsoPullbackCycleCover6To3MoebiusLadder3`,
  `bundleEquiv_pullback_cycleCover6To3_moebiusLadder3`,
  `isGraphBundle_pullback_cycleCover6To3_moebiusLadder3`,
  `isTrivialBundle_pullback_cycleCover6To3_moebiusLadder3`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (, lines
578–745, excluding Remark 3.4 and Section 3.1):
-  (lines 584–596): `pullbackGraph`, `pullbackProj`.
- Example 3.2 (lines 600–602): `bundleIsoPullbackCycleCover6To3MoebiusLadder3`,
  `bundleEquiv_pullback_cycleCover6To3_moebiusLadder3`,
  `isTrivialBundle_pullback_cycleCover6To3_moebiusLadder3`.
- Proposition 3.3 (lines 606–624): `pullbackFiberIso`, `isGraphBundle_pullback`,
  `GraphBundle.pullback`.
-  (lines 647–654): `BundleIso.pullback`, `BundleEquiv.pullback`.
-  (lines 655–663): `pullbackTrivBundleIso`, `isTrivialBundle_pullback_triv`,
  `IsTrivialBundle.pullback`.
-  (lines 683–703): `pullbackCompBundleIso`, `pullback_comp_bundleEquiv`,
  `pullbackIdBundleIso`, `pullback_id_bundleEquiv`.
- Corollary 3.9 (lines 705–714): `isTrivialBundle_pullback_of_isTree_image`.
-  (lines 720–745): `pullbackLift`, `comp_pullbackLift`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_14530

open SimpleGraph

/-! ### 1. Pullback Graph and Projection -/

section PullbackDef

variable {V_Γ V_Γ' V_X : Type*} {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}

/-- The **pullback graph** `pullbackGraph f X p` of `(X, p, Γ')` along a weak morphism
`f : WeakHom Γ Γ'`, with vertex set `{vx : V_Γ × V_X // f vx.1 = p vx.2}` and edges of
type I (vertical), type II (horizontal over equal images), and type III (diagonal over
adjacent images). -/
def pullbackGraph (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ') :
    SimpleGraph {vx : V_Γ × V_X // f vx.1 = p vx.2} where
  Adj u v := (u.1.1 = v.1.1 ∧ X.Adj u.1.2 v.1.2) ∨
    (Γ.Adj u.1.1 v.1.1 ∧ f u.1.1 = f v.1.1 ∧ u.1.2 = v.1.2) ∨
    (Γ.Adj u.1.1 v.1.1 ∧ Γ'.Adj (f u.1.1) (f v.1.1) ∧ X.Adj u.1.2 v.1.2)
  symm.symm _ _ := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)
  loopless.irrefl u := by
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact X.loopless.irrefl _ h
    · exact Γ.loopless.irrefl _ h
    · exact Γ.loopless.irrefl _ h

/-- Definitional expansion of adjacency in `pullbackGraph`. -/
theorem pullbackGraph_def (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ') :
    (pullbackGraph f X p).Adj = fun u v ↦
      (u.1.1 = v.1.1 ∧ X.Adj u.1.2 v.1.2) ∨
      (Γ.Adj u.1.1 v.1.1 ∧ f u.1.1 = f v.1.1 ∧ u.1.2 = v.1.2) ∨
      (Γ.Adj u.1.1 v.1.1 ∧ Γ'.Adj (f u.1.1) (f v.1.1) ∧ X.Adj u.1.2 v.1.2) :=
  rfl

@[simp, grind =]
theorem pullbackGraph_adj (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ')
    (u v : {vx : V_Γ × V_X // f vx.1 = p vx.2}) :
    (pullbackGraph f X p).Adj u v ↔
      (u.1.1 = v.1.1 ∧ X.Adj u.1.2 v.1.2) ∨
      (Γ.Adj u.1.1 v.1.1 ∧ f u.1.1 = f v.1.1 ∧ u.1.2 = v.1.2) ∨
      (Γ.Adj u.1.1 v.1.1 ∧ Γ'.Adj (f u.1.1) (f v.1.1) ∧ X.Adj u.1.2 v.1.2) :=
  Iff.rfl

/-- Adjacency in `pullbackGraph f X p` is decidable when vertex equality and adjacency in
`Γ`, `Γ'`, and `X` are decidable. -/
instance instDecidableRelPullbackGraphAdj [DecidableEq V_Γ] [DecidableEq V_Γ']
    (f : WeakHom Γ Γ') (X : SimpleGraph V_X) [DecidableEq V_X] [DecidableRel Γ.Adj]
    [DecidableRel Γ'.Adj] [DecidableRel X.Adj] (p : WeakHom X Γ') :
    DecidableRel (pullbackGraph f X p).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.1.1 = v.1.1 ∧ X.Adj u.1.2 v.1.2) ∨
    (Γ.Adj u.1.1 v.1.1 ∧ f u.1.1 = f v.1.1 ∧ u.1.2 = v.1.2) ∨
    (Γ.Adj u.1.1 v.1.1 ∧ Γ'.Adj (f u.1.1) (f v.1.1) ∧ X.Adj u.1.2 v.1.2)))

/-- Canonical **pullback projection** `pullbackProj f X p : WeakHom (pullbackGraph f X p) Γ`,
sending `(v, x)` to `v`. -/
def pullbackProj (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ') :
    WeakHom (pullbackGraph f X p) Γ where
  toFun u := u.1.1
  map_adj_or_eq' := by
    rintro _ _ (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h

/-- Definitional expansion of `pullbackProj`. -/
theorem pullbackProj_def (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ')
    (u : {vx : V_Γ × V_X // f vx.1 = p vx.2}) : pullbackProj f X p u = u.1.1 :=
  rfl

@[simp, grind =]
theorem pullbackProj_apply (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ')
    (u : {vx : V_Γ × V_X // f vx.1 = p vx.2}) : pullbackProj f X p u = u.1.1 :=
  rfl

end PullbackDef

/-! ### 2. Well-Posedness and Bundled Pullback -/

section WellPosedness

/-- Canonical graph isomorphism between the pullback fiber over `v : V_Γ` and the fiber
`p.fiberGraph (f v)` of `p`. -/
def pullbackFiberIso {V_Γ V_Γ' V_X : Type*} {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ') (v : V_Γ) :
    (pullbackProj f X p).fiberGraph v ≃g p.fiberGraph (f v) where
  toFun u := ⟨u.1.1.2, by
    have hu : u.1.1.1 = v := u.2
    rw [Set.mem_preimage, Set.mem_singleton_iff, ← u.1.2, hu]⟩
  invFun x := ⟨⟨(v, x.1), by
    have hx : p x.1 = f v := x.2
    exact hx.symm⟩, rfl⟩
  left_inv u := Subtype.ext (Subtype.ext (Prod.ext u.2.symm rfl))
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    have ha : a.1.1.1 = v := a.2
    have hb : b.1.1.1 = v := b.2
    simp [WeakHom.fiberGraph_adj, ha, hb]

@[simp]
theorem pullbackFiberIso_apply {V_Γ V_Γ' V_X : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ') (v : V_Γ)
    (u : (pullbackProj f X p) ⁻¹' {v}) :
    (pullbackFiberIso f X p v u).1 = u.1.1.2 :=
  rfl

@[simp]
theorem pullbackFiberIso_symm_apply {V_Γ V_Γ' V_X : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ') (v : V_Γ)
    (x : p ⁻¹' {f v}) :
    ((pullbackFiberIso f X p v).symm x).1.1 = (v, x.1) :=
  rfl

/-- Well-posedness of the pullback: if `(X, p, Γ')` is an $F$-graph bundle and
`f : WeakHom Γ Γ'`, then `(pullbackGraph f X p, pullbackProj f X p, Γ)` is an $F$-graph
bundle. -/
theorem isGraphBundle_pullback {V_F V_X V_Γ V_Γ' : Type*}
    {F : SimpleGraph V_F} {X : SimpleGraph V_X} {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    (f : WeakHom Γ Γ') {p : WeakHom X Γ'} (hB : IsGraphBundle F X Γ' p) :
    IsGraphBundle F (pullbackGraph f X p) Γ (pullbackProj f X p) := by
  have hsurj : Function.Surjective (pullbackProj f X p) := fun v ↦
    let ⟨x, hx⟩ := hB.surjective (f v)
    ⟨⟨(v, x), hx.symm⟩, rfl⟩
  have hfib : ∀ v : V_Γ, Nonempty ((pullbackProj f X p).fiberGraph v ≃g F) := fun v ↦
    let ⟨e⟩ := hB.nonempty_fiberIso (f v)
    ⟨(pullbackFiberIso f X p v).trans e⟩
  have hcov : IsCovering (baseLiftGraph (pullbackGraph f X p) (pullbackProj f X p))
      Γ (pullbackProj f X p).toBaseLift := by
    rw [isCovering_iff]
    refine ⟨hsurj, (pullbackProj f X p).preservesEdges_toBaseLift, fun u w huw ↦ ?_⟩
    rw [WeakHom.toBaseLift_apply, pullbackProj_apply] at huw
    have hne : u.1.1 ≠ w := Γ.ne_of_adj huw
    rcases f.map_adj_or_eq huw with hfeq | hfadj
    · refine ⟨⟨(w, u.1.2), hfeq.symm.trans u.2⟩,
        ⟨⟨Or.inr (Or.inl ⟨huw, hfeq, rfl⟩), hne⟩, rfl⟩, fun z ⟨hzadj, hzp⟩ ↦ ?_⟩
      have hzw : z.1.1 = w := hzp
      rw [baseLiftGraph_adj, pullbackGraph_adj, pullbackProj_apply, pullbackProj_apply] at hzadj
      rcases hzadj.1 with ⟨huv, _⟩ | ⟨_, _, hxz⟩ | ⟨_, hf', _⟩
      · exact absurd huv hzadj.2
      · exact Subtype.ext (Prod.ext hzw hxz.symm)
      · rw [hzw, ← hfeq] at hf'
        exact absurd hf' (Γ'.loopless.irrefl (f u.1.1))
    · obtain ⟨x', ⟨hxadj, hxp⟩, hxuniq⟩ := hB.isCovering.existsUnique_adj_lift u.1.2 (f w)
        (by rw [WeakHom.toBaseLift_apply, ← u.2]; exact hfadj)
      have hpx' : p x' = f w := hxp
      refine ⟨⟨(w, x'), hpx'.symm⟩,
        ⟨⟨Or.inr (Or.inr ⟨huw, hfadj, hxadj.1⟩), hne⟩, rfl⟩, fun z ⟨hzadj, hzp⟩ ↦ ?_⟩
      have hzw : z.1.1 = w := hzp
      rw [baseLiftGraph_adj, pullbackGraph_adj, pullbackProj_apply, pullbackProj_apply] at hzadj
      rcases hzadj.1 with ⟨huv, _⟩ | ⟨_, hfeq, _⟩ | ⟨_, _, hxz⟩
      · exact absurd huv hzadj.2
      · rw [hzw] at hfeq; exact absurd hfeq (Γ'.ne_of_adj hfadj)
      · have hpz : p z.1.2 = f w := by rw [← z.2, hzw]
        have hlift_z : (baseLiftGraph X p).Adj u.1.2 z.1.2 ∧ p.toBaseLift z.1.2 = f w :=
          ⟨⟨hxz, by rw [hpz, ← u.2]; exact Γ'.ne_of_adj hfadj⟩, hpz⟩
        exact Subtype.ext (Prod.ext hzw (hxuniq z.1.2 hlift_z))
  refine ⟨hsurj, hfib, hcov, fun {v w} hvw x y ↦ ?_⟩
  have hfib_adj : ∀ {u : V_Γ} (a b : (pullbackProj f X p).toBaseLift ⁻¹' {u}),
      (pullbackGraph f X p).Adj a.1 b.1 ↔ X.Adj a.1.1.2 b.1.1.2 := fun {u} a b ↦ by
    have ha : a.1.1.1 = u := a.2
    have hb : b.1.1.1 = u := b.2
    simp [ha, hb]
  rw [hfib_adj x y, hfib_adj (hcov.fiberEquivOfAdj hvw x) (hcov.fiberEquivOfAdj hvw y)]
  rcases f.map_adj_or_eq hvw with hfeq | hfadj
  · have hsnd : ∀ z : (pullbackProj f X p).toBaseLift ⁻¹' {v},
        (hcov.fiberEquivOfAdj hvw z).1.1.2 = z.1.1.2 := fun z ↦ by
      have hadj := hcov.adj_fiberEquivOfAdj hvw z
      rw [baseLiftGraph_adj, pullbackGraph_adj, pullbackProj_apply, pullbackProj_apply] at hadj
      have hz1 : z.1.1.1 = v := z.2
      have hz2 : (hcov.fiberEquivOfAdj hvw z).1.1.1 = w := (hcov.fiberEquivOfAdj hvw z).2
      rcases hadj.1 with ⟨heq, _⟩ | ⟨_, _, heq⟩ | ⟨_, hf', _⟩
      · exact absurd heq hadj.2
      · exact heq.symm
      · rw [hz1, hz2, hfeq] at hf'; exact absurd hf' (Γ'.loopless.irrefl (f w))
    rw [hsnd x, hsnd y]
  · let mkX : ∀ z : (pullbackProj f X p).toBaseLift ⁻¹' {v}, p.toBaseLift ⁻¹' {f v} := fun z ↦
      ⟨z.1.1.2, by
        have hz1 : z.1.1.1 = v := z.2
        rw [Set.mem_preimage, Set.mem_singleton_iff, WeakHom.toBaseLift_apply, ← z.1.2, hz1]⟩
    have hmap : ∀ z : (pullbackProj f X p).toBaseLift ⁻¹' {v},
        (hcov.fiberEquivOfAdj hvw z).1.1.2 = (hB.isCovering.fiberEquivOfAdj hfadj (mkX z)).1 :=
      fun z ↦ by
        let yX : p.toBaseLift ⁻¹' {f w} := ⟨(hcov.fiberEquivOfAdj hvw z).1.1.2, by
          have hz2 : (hcov.fiberEquivOfAdj hvw z).1.1.1 = w := (hcov.fiberEquivOfAdj hvw z).2
          rw [Set.mem_preimage, Set.mem_singleton_iff, WeakHom.toBaseLift_apply,
            ← (hcov.fiberEquivOfAdj hvw z).1.2, hz2]⟩
        have hadj := hcov.adj_fiberEquivOfAdj hvw z
        rw [baseLiftGraph_adj, pullbackGraph_adj, pullbackProj_apply, pullbackProj_apply] at hadj
        have hz1 : z.1.1.1 = v := z.2
        have hz2 : (hcov.fiberEquivOfAdj hvw z).1.1.1 = w := (hcov.fiberEquivOfAdj hvw z).2
        have hxadj : X.Adj z.1.1.2 yX.1 := by
          rcases hadj.1 with ⟨heq, _⟩ | ⟨_, hfeq, _⟩ | ⟨_, _, hxz⟩
          · exact absurd heq hadj.2
          · rw [hz1, hz2] at hfeq; exact absurd hfeq (Γ'.ne_of_adj hfadj)
          · exact hxz
        have hbase : (baseLiftGraph X p).Adj (mkX z).1 yX.1 :=
          ⟨hxadj, by
            have hp1 : p (mkX z).1 = f v := (mkX z).2
            have hp2 : p yX.1 = f w := yX.2
            rw [hp1, hp2]; exact Γ'.ne_of_adj hfadj⟩
        exact (congrArg Subtype.val
          ((hB.isCovering.fiberEquivOfAdj_eq_iff hfadj).mpr hbase)).symm
    rw [hmap x, hmap y]
    exact hB.2.2.2 hfadj (mkX x) (mkX y)

/-- Bundled **pullback of an $F$-graph bundle** `B` over `Γ'` along `f : WeakHom Γ Γ'`. -/
def GraphBundle.pullback {V_Γ V_Γ' V_F : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'} {F : SimpleGraph V_F}
    (f : WeakHom Γ Γ') (B : GraphBundle Γ' F) : GraphBundle Γ F where
  total := pullbackGraph f B.total B.proj
  proj := pullbackProj f B.total B.proj
  isGraphBundle := isGraphBundle_pullback f B.isGraphBundle

end WellPosedness

/-! ### 3. Invariance Under Bundle Equivalence and Triviality -/

section InvarianceAndTriviality

/-- Pullback along `f : WeakHom Γ Γ'` preserves explicit bundle isomorphisms. -/
def BundleIso.pullback {V_Γ V_Γ' V_X V_Y : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    {X : SimpleGraph V_X} {p : WeakHom X Γ'}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ'}
    (Φ : BundleIso X p Y q) (f : WeakHom Γ Γ') :
    BundleIso (pullbackGraph f X p) (pullbackProj f X p)
      (pullbackGraph f Y q) (pullbackProj f Y q) where
  toIso :=
    { toFun := fun u ↦ ⟨(u.1.1, Φ u.1.2), u.2.trans (Φ.map_proj u.1.2).symm⟩
      invFun := fun v ↦ ⟨(v.1.1, Φ.symm v.1.2), v.2.trans (Φ.symm.map_proj v.1.2).symm⟩
      left_inv := fun u ↦ Subtype.ext (Prod.ext rfl (Φ.toIso.left_inv u.1.2))
      right_inv := fun v ↦ Subtype.ext (Prod.ext rfl (Φ.toIso.right_inv v.1.2))
      map_rel_iff' := fun {a b} ↦ by
        simp only [Equiv.coe_fn_mk, pullbackGraph_adj, Φ.map_adj_iff,
          (EquivLike.injective Φ).eq_iff] }
  proj_comp := fun _ ↦ rfl

@[simp]
theorem BundleIso.pullback_apply {V_Γ V_Γ' V_X V_Y : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    {X : SimpleGraph V_X} {p : WeakHom X Γ'}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ'}
    (Φ : BundleIso X p Y q) (f : WeakHom Γ Γ')
    (u : {vx : V_Γ × V_X // f vx.1 = p vx.2}) :
    (Φ.pullback f u).1 = (u.1.1, Φ u.1.2) :=
  rfl

@[simp]
theorem BundleIso.pullback_symm_apply {V_Γ V_Γ' V_X V_Y : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    {X : SimpleGraph V_X} {p : WeakHom X Γ'}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ'}
    (Φ : BundleIso X p Y q) (f : WeakHom Γ Γ')
    (v : {vy : V_Γ × V_Y // f vy.1 = q vy.2}) :
    ((Φ.pullback f).symm v).1 = (v.1.1, Φ.symm v.1.2) :=
  rfl

/-- Pullback along `f : WeakHom Γ Γ'` preserves bundle equivalence. -/
theorem BundleEquiv.pullback {V_Γ V_Γ' V_X V_Y : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    {X : SimpleGraph V_X} {p : WeakHom X Γ'}
    {Y : SimpleGraph V_Y} {q : WeakHom Y Γ'}
    (h : BundleEquiv X p Y q) (f : WeakHom Γ Γ') :
    BundleEquiv (pullbackGraph f X p) (pullbackProj f X p)
      (pullbackGraph f Y q) (pullbackProj f Y q) :=
  let ⟨Φ, hΦ⟩ := h; (BundleIso.pullback ⟨Φ, hΦ⟩ f).toBundleEquiv

/-- Explicit bundle isomorphism identifying the pullback of the trivial bundle `(Γ' □ F, trivProj)`
along `f : WeakHom Γ Γ'` with `(Γ □ F, trivProj)`. -/
def pullbackTrivBundleIso {V_Γ V_Γ' V_F : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    (f : WeakHom Γ Γ') (F : SimpleGraph V_F) :
    BundleIso (pullbackGraph f (Γ' □ F) (trivProj Γ' F))
      (pullbackProj f (Γ' □ F) (trivProj Γ' F)) (Γ □ F) (trivProj Γ F) where
  toIso :=
    { toFun := fun u ↦ (u.1.1, u.1.2.2)
      invFun := fun x ↦ ⟨(x.1, (f x.1, x.2)), rfl⟩
      left_inv := fun u ↦ by
        dsimp only
        exact Subtype.ext (Prod.ext rfl (Prod.ext (by simpa [trivProj_apply] using u.2) rfl))
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have ha : f a.1.1 = a.1.2.1 := a.2
        have hb : f b.1.1 = b.1.2.1 := b.2
        dsimp only [Equiv.coe_fn_mk]
        rw [boxProd_adj, pullbackGraph_adj]
        constructor
        · rintro (⟨hΓ, hab⟩ | ⟨hF, hvw⟩)
          · rcases f.map_adj_or_eq hΓ with hfeq | hfadj
            · exact Or.inr (Or.inl ⟨hΓ, hfeq, Prod.ext (ha.symm.trans (hfeq.trans hb)) hab⟩)
            · exact Or.inr (Or.inr ⟨hΓ, hfadj,
                boxProd_adj.mpr (Or.inl ⟨by rw [← ha, ← hb]; exact hfadj, hab⟩)⟩)
          · exact Or.inl ⟨hvw, boxProd_adj.mpr (Or.inr ⟨hF, by rw [← ha, ← hb, hvw]⟩)⟩
        · rintro (⟨hvw, hbox⟩ | ⟨hΓ, _, heq⟩ | ⟨hΓ, hfadj, hbox⟩)
          · rw [boxProd_adj, ← ha, ← hb] at hbox
            rcases hbox with ⟨hfl, _⟩ | ⟨hF, _⟩
            · exact absurd (congrArg f hvw) (Γ'.ne_of_adj hfl)
            · exact Or.inr ⟨hF, hvw⟩
          · exact Or.inl ⟨hΓ, (congrArg Prod.snd heq : a.1.2.2 = b.1.2.2)⟩
          · rw [boxProd_adj, ← ha, ← hb] at hbox
            rcases hbox with ⟨_, hab⟩ | ⟨_, hne⟩
            · exact Or.inl ⟨hΓ, hab⟩
            · exact absurd hne (Γ'.ne_of_adj hfadj) }
  proj_comp := fun _ ↦ rfl

theorem pullbackTrivBundleIso_apply {V_Γ V_Γ' V_F : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    (f : WeakHom Γ Γ') (F : SimpleGraph V_F)
    (u : {vx : V_Γ × (V_Γ' × V_F) // f vx.1 = trivProj Γ' F vx.2}) :
    pullbackTrivBundleIso f F u = (u.1.1, u.1.2.2) :=
  rfl

theorem pullbackTrivBundleIso_symm_apply {V_Γ V_Γ' V_F : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    (f : WeakHom Γ Γ') (F : SimpleGraph V_F) (x : V_Γ × V_F) :
    ((pullbackTrivBundleIso f F).symm x).1 = (x.1, (f x.1, x.2)) :=
  rfl

/-- The pullback of the trivial product bundle `(Γ' □ F, trivProj Γ' F)` along `f` is equivalent
to `(Γ □ F, trivProj Γ F)`. -/
theorem isTrivialBundle_pullback_triv {V_Γ V_Γ' V_F : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    (f : WeakHom Γ Γ') (F : SimpleGraph V_F) :
    BundleEquiv (pullbackGraph f (Γ' □ F) (trivProj Γ' F))
      (pullbackProj f (Γ' □ F) (trivProj Γ' F)) (Γ □ F) (trivProj Γ F) :=
  (pullbackTrivBundleIso f F).toBundleEquiv

/-- The pullback of a trivial bundle is trivial. -/
theorem IsTrivialBundle.pullback {V_Γ V_Γ' V_X V_F : Type*}
    {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'} {X : SimpleGraph V_X} {F : SimpleGraph V_F}
    {p : WeakHom X Γ'} (h : IsTrivialBundle F X Γ' p) (f : WeakHom Γ Γ') :
    IsTrivialBundle F (pullbackGraph f X p) Γ (pullbackProj f X p) :=
  (BundleEquiv.pullback h f).trans (isTrivialBundle_pullback_triv f F)

end InvarianceAndTriviality

/-! ### 4. Functoriality and Tree-Image Triviality -/

section Functoriality

/-- Explicit bundle isomorphism between the iterated pullback `f^*(g^*(X, p))` and
`(g.comp f)^*(X, p)`. -/
def pullbackCompBundleIso {V_Γ₁ V_Γ₂ V_Γ₃ V_X : Type*}
    {Γ₁ : SimpleGraph V_Γ₁} {Γ₂ : SimpleGraph V_Γ₂} {Γ₃ : SimpleGraph V_Γ₃}
    (f : WeakHom Γ₁ Γ₂) (g : WeakHom Γ₂ Γ₃)
    (X : SimpleGraph V_X) (p : WeakHom X Γ₃) :
    BundleIso (pullbackGraph f (pullbackGraph g X p) (pullbackProj g X p))
      (pullbackProj f (pullbackGraph g X p) (pullbackProj g X p))
      (pullbackGraph (g.comp f) X p) (pullbackProj (g.comp f) X p) where
  toIso :=
    { toFun := fun u ↦
        ⟨(u.1.1, u.1.2.1.2), by rw [WeakHom.comp_apply, u.2, pullbackProj_apply, u.1.2.2]⟩
      invFun := fun w ↦ ⟨(w.1.1, ⟨(f w.1.1, w.1.2), w.2⟩), rfl⟩
      left_inv := fun u ↦ by
        dsimp only
        exact Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
          (by simpa [pullbackProj_apply] using u.2) rfl)))
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have ha : f a.1.1 = a.1.2.1.1 := by simpa [pullbackProj_apply] using a.2
        have hb : f b.1.1 = b.1.2.1.1 := by simpa [pullbackProj_apply] using b.2
        dsimp only [Equiv.coe_fn_mk]
        simp only [pullbackGraph_adj, WeakHom.comp_apply]
        constructor
        · rintro (⟨h1, hx⟩ | ⟨h1, hg, hx⟩ | ⟨h1, hg, hx⟩)
          · exact Or.inl ⟨h1, Or.inl ⟨by rw [← ha, ← hb, h1], hx⟩⟩
          · rcases f.map_adj_or_eq h1 with hfeq | hfadj
            · exact Or.inr (Or.inl ⟨h1, hfeq, Subtype.ext (Prod.ext (by rw [← ha, ← hb, hfeq]) hx)⟩)
            · exact Or.inr (Or.inr ⟨h1, hfadj, Or.inr (Or.inl
                ⟨by rw [← ha, ← hb]; exact hfadj, by rw [← ha, ← hb]; exact hg, hx⟩)⟩)
          · have hfne : f a.1.1 ≠ f b.1.1 := fun heq ↦ Γ₃.ne_of_adj hg (congrArg g heq)
            have hfadj : Γ₂.Adj (f a.1.1) (f b.1.1) := (f.map_adj_or_eq h1).resolve_left hfne
            exact Or.inr (Or.inr ⟨h1, hfadj, Or.inr (Or.inr
              ⟨by rw [← ha, ← hb]; exact hfadj, by rw [← ha, ← hb]; exact hg, hx⟩)⟩)
        · rintro (⟨h1, h2⟩ | ⟨h1, hfeq, heq⟩ | ⟨h1, hfadj, h2⟩)
          · rcases h2 with ⟨_, hx⟩ | ⟨hfadj, _⟩ | ⟨hfadj, _⟩
            · exact Or.inl ⟨h1, hx⟩
            · rw [← ha, ← hb, h1] at hfadj; exact absurd hfadj (Γ₂.loopless.irrefl _)
            · rw [← ha, ← hb, h1] at hfadj; exact absurd hfadj (Γ₂.loopless.irrefl _)
          · exact Or.inr (Or.inl ⟨h1, congrArg g hfeq, congrArg (fun z ↦ z.1.2) heq⟩)
          · rcases h2 with ⟨heq, _⟩ | ⟨_, hg, hx⟩ | ⟨_, hg, hx⟩
            · rw [← ha, ← hb] at heq; exact absurd heq (Γ₂.ne_of_adj hfadj)
            · rw [← ha, ← hb] at hg; exact Or.inr (Or.inl ⟨h1, hg, hx⟩)
            · rw [← ha, ← hb] at hg; exact Or.inr (Or.inr ⟨h1, hg, hx⟩) }
  proj_comp := fun _ ↦ rfl

theorem pullbackCompBundleIso_apply {V_Γ₁ V_Γ₂ V_Γ₃ V_X : Type*}
    {Γ₁ : SimpleGraph V_Γ₁} {Γ₂ : SimpleGraph V_Γ₂} {Γ₃ : SimpleGraph V_Γ₃}
    (f : WeakHom Γ₁ Γ₂) (g : WeakHom Γ₂ Γ₃)
    (X : SimpleGraph V_X) (p : WeakHom X Γ₃)
    (u : {vx : V_Γ₁ × {wy : V_Γ₂ × V_X // g wy.1 = p wy.2} //
      f vx.1 = pullbackProj g X p vx.2}) :
    (pullbackCompBundleIso f g X p u).1 = (u.1.1, u.1.2.1.2) :=
  rfl

theorem pullbackCompBundleIso_symm_apply {V_Γ₁ V_Γ₂ V_Γ₃ V_X : Type*}
    {Γ₁ : SimpleGraph V_Γ₁} {Γ₂ : SimpleGraph V_Γ₂} {Γ₃ : SimpleGraph V_Γ₃}
    (f : WeakHom Γ₁ Γ₂) (g : WeakHom Γ₂ Γ₃)
    (X : SimpleGraph V_X) (p : WeakHom X Γ₃)
    (w : {vx : V_Γ₁ × V_X // (g.comp f) vx.1 = p vx.2}) :
    ((pullbackCompBundleIso f g X p).symm w).1 =
      (w.1.1, ⟨(f w.1.1, w.1.2), w.2⟩) :=
  rfl

/-- Composition functoriality of pullback up to bundle equivalence:
`f^*(g^*(X, p))` is equivalent to `(g.comp f)^*(X, p)`. -/
theorem pullback_comp_bundleEquiv {V_Γ₁ V_Γ₂ V_Γ₃ V_X : Type*}
    {Γ₁ : SimpleGraph V_Γ₁} {Γ₂ : SimpleGraph V_Γ₂} {Γ₃ : SimpleGraph V_Γ₃}
    (f : WeakHom Γ₁ Γ₂) (g : WeakHom Γ₂ Γ₃)
    (X : SimpleGraph V_X) (p : WeakHom X Γ₃) :
    BundleEquiv (pullbackGraph f (pullbackGraph g X p) (pullbackProj g X p))
      (pullbackProj f (pullbackGraph g X p) (pullbackProj g X p))
      (pullbackGraph (g.comp f) X p) (pullbackProj (g.comp f) X p) :=
  (pullbackCompBundleIso f g X p).toBundleEquiv

/-- Explicit bundle isomorphism between the identity pullback `(WeakHom.id Γ')^*(X, p)` and
`(X, p)`. -/
def pullbackIdBundleIso {V_Γ' V_X : Type*} {Γ' : SimpleGraph V_Γ'}
    (X : SimpleGraph V_X) (p : WeakHom X Γ') :
    BundleIso (pullbackGraph (WeakHom.id Γ') X p)
      (pullbackProj (WeakHom.id Γ') X p) X p where
  toIso :=
    { toFun := fun u ↦ u.1.2
      invFun := fun x ↦ ⟨(p x, x), rfl⟩
      left_inv := fun u ↦ by
        dsimp only
        exact Subtype.ext (Prod.ext (by simpa [WeakHom.id_apply] using u.2.symm) rfl)
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have ha : a.1.1 = p a.1.2 := by simpa [WeakHom.id_apply] using a.2
        have hb : b.1.1 = p b.1.2 := by simpa [WeakHom.id_apply] using b.2
        dsimp only [Equiv.coe_fn_mk]
        simp only [pullbackGraph_adj, WeakHom.id_apply, ha, hb]
        constructor
        · intro h
          rcases p.map_adj_or_eq h with heq | hadj
          · exact Or.inl ⟨heq, h⟩
          · exact Or.inr (Or.inr ⟨hadj, hadj, h⟩)
        · rintro (⟨_, h⟩ | ⟨hadj, heq, _⟩ | ⟨_, _, h⟩)
          · exact h
          · exact absurd heq (Γ'.ne_of_adj hadj)
          · exact h }
  proj_comp := fun u ↦ u.2.symm

theorem pullbackIdBundleIso_apply {V_Γ' V_X : Type*} {Γ' : SimpleGraph V_Γ'}
    (X : SimpleGraph V_X) (p : WeakHom X Γ')
    (u : {vx : V_Γ' × V_X // WeakHom.id Γ' vx.1 = p vx.2}) :
    pullbackIdBundleIso X p u = u.1.2 :=
  rfl

theorem pullbackIdBundleIso_symm_apply {V_Γ' V_X : Type*} {Γ' : SimpleGraph V_Γ'}
    (X : SimpleGraph V_X) (p : WeakHom X Γ') (x : V_X) :
    ((pullbackIdBundleIso X p).symm x).1 = (p x, x) :=
  rfl

/-- Identity functoriality of pullback up to bundle equivalence:
`(WeakHom.id Γ')^*(X, p)` is equivalent to `(X, p)`. -/
theorem pullback_id_bundleEquiv {V_Γ' V_X : Type*} {Γ' : SimpleGraph V_Γ'}
    (X : SimpleGraph V_X) (p : WeakHom X Γ') :
    BundleEquiv (pullbackGraph (WeakHom.id Γ') X p)
      (pullbackProj (WeakHom.id Γ') X p) X p :=
  (pullbackIdBundleIso X p).toBundleEquiv

/-- If the image graph `f.imageGraph` is a tree, then the pullback along `f` of any $F$-graph
bundle `(X, p, Γ')` is trivial. -/
theorem isTrivialBundle_pullback_of_isTree_image {V_F V_X V_Γ V_Γ' : Type*}
    {F : SimpleGraph V_F} {X : SimpleGraph V_X} {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}
    {f : WeakHom Γ Γ'} {p : WeakHom X Γ'}
    (hT : f.imageGraph.IsTree) (hB : IsGraphBundle F X Γ' p) :
    IsTrivialBundle F (pullbackGraph f X p) Γ (pullbackProj f X p) := by
  have h₁ : IsGraphBundle F (pullbackGraph f.imageIncl X p) f.imageGraph
      (pullbackProj f.imageIncl X p) := isGraphBundle_pullback f.imageIncl hB
  have h₂ : IsTrivialBundle F (pullbackGraph f.imageIncl X p) f.imageGraph
      (pullbackProj f.imageIncl X p) := isTrivialBundle_of_isTree hT h₁
  have h₃ : IsTrivialBundle F
      (pullbackGraph f.imageProj (pullbackGraph f.imageIncl X p)
        (pullbackProj f.imageIncl X p))
      Γ (pullbackProj f.imageProj (pullbackGraph f.imageIncl X p)
        (pullbackProj f.imageIncl X p)) := h₂.pullback f.imageProj
  have hcomp := (pullback_comp_bundleEquiv f.imageProj f.imageIncl X p).symm
  have hfac : f.imageIncl.comp f.imageProj = f := f.imageIncl_comp_imageProj
  rw [hfac] at hcomp
  exact h₃.of_bundleEquiv hcomp

end Functoriality

/-! ### 5. Universal Pullback Lift -/

section PullbackLift

variable {V_Γ V_Γ' V_X : Type*} {Γ : SimpleGraph V_Γ} {Γ' : SimpleGraph V_Γ'}

/-- Canonical **pullback lift** `pullbackLift f X p : WeakHom (pullbackGraph f X p) X`,
sending `(v, x)` to `x`. -/
def pullbackLift (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ') :
    WeakHom (pullbackGraph f X p) X where
  toFun u := u.1.2
  map_adj_or_eq' := by
    rintro _ _ (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Or.inr h
    · exact Or.inl h
    · exact Or.inr h

/-- Definitional expansion of `pullbackLift`. -/
theorem pullbackLift_def (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ')
    (u : {vx : V_Γ × V_X // f vx.1 = p vx.2}) : pullbackLift f X p u = u.1.2 :=
  rfl

@[simp, grind =]
theorem pullbackLift_apply (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ')
    (u : {vx : V_Γ × V_X // f vx.1 = p vx.2}) : pullbackLift f X p u = u.1.2 :=
  rfl

/-- Commutativity of the pullback square:
`p.comp (pullbackLift f X p) = f.comp (pullbackProj f X p)`. -/
theorem comp_pullbackLift (f : WeakHom Γ Γ') (X : SimpleGraph V_X) (p : WeakHom X Γ') :
    p.comp (pullbackLift f X p) = f.comp (pullbackProj f X p) := by
  ext u; exact u.2.symm

end PullbackLift

/-! ### 6. Concrete Möbius Ladder Pullback Example -/

section ConcreteExample

/-- Explicit bundle isomorphism between the pullback of `(moebiusLadder3, moebiusLadder3Proj)`
along `cycleCover6To3 : C₆ → C₃` and `(moebiusLadder62, moebiusLadder62Proj)` over `C₆`. -/
def bundleIsoPullbackCycleCover6To3MoebiusLadder3 :
    BundleIso (pullbackGraph cycleCover6To3 moebiusLadder3 moebiusLadder3Proj)
      (pullbackProj cycleCover6To3 moebiusLadder3 moebiusLadder3Proj)
      moebiusLadder62 moebiusLadder62Proj :=
  let toF : {vx : Fin 6 × (Fin 3 × Fin 2) // cycleCover6To3 vx.1 = moebiusLadder3Proj vx.2} →
      Fin 6 × Fin 2 :=
    fun u ↦ (u.1.1, if u.1.1 = 2 ∨ u.1.1 = 5 then u.1.2.2 + 1 else u.1.2.2)
  let invF : Fin 6 × Fin 2 →
      {vx : Fin 6 × (Fin 3 × Fin 2) // cycleCover6To3 vx.1 = moebiusLadder3Proj vx.2} :=
    fun x ↦ ⟨(x.1, (cycleCover6To3 x.1, if x.1 = 2 ∨ x.1 = 5 then x.2 + 1 else x.2)), rfl⟩
  have hfin2 : ∀ b : Fin 2, b + 1 + 1 = b := by decide
  have hleft : Function.LeftInverse invF toF := fun u ↦ by
    dsimp only [toF, invF]
    refine Subtype.ext (Prod.ext rfl (Prod.ext (by simpa [moebiusLadder3Proj_apply] using u.2) ?_))
    split_ifs
    · exact hfin2 u.1.2.2
    · rfl
  have hright : Function.RightInverse invF toF := by decide
  have hrel_inv : ∀ x y : Fin 6 × Fin 2,
      (pullbackGraph cycleCover6To3 moebiusLadder3 moebiusLadder3Proj).Adj (invF x) (invF y) ↔
        moebiusLadder62.Adj x y := by decide
  have hrel : ∀ u v :
      {vx : Fin 6 × (Fin 3 × Fin 2) // cycleCover6To3 vx.1 = moebiusLadder3Proj vx.2},
      moebiusLadder62.Adj (toF u) (toF v) ↔
        (pullbackGraph cycleCover6To3 moebiusLadder3 moebiusLadder3Proj).Adj u v := fun u v ↦ by
    have h := (hrel_inv (toF u) (toF v)).symm
    rw [hleft u, hleft v] at h
    exact h
  { toIso := ⟨⟨toF, invF, hleft, hright⟩, hrel _ _⟩
    proj_comp := fun _ ↦ rfl }

/-- The pullback of `(moebiusLadder3, moebiusLadder3Proj)` along `cycleCover6To3` is bundle
equivalent to `(moebiusLadder62, moebiusLadder62Proj)` over `C₆`. -/
theorem bundleEquiv_pullback_cycleCover6To3_moebiusLadder3 :
    BundleEquiv (pullbackGraph cycleCover6To3 moebiusLadder3 moebiusLadder3Proj)
      (pullbackProj cycleCover6To3 moebiusLadder3 moebiusLadder3Proj)
      moebiusLadder62 moebiusLadder62Proj :=
  bundleIsoPullbackCycleCover6To3MoebiusLadder3.toBundleEquiv

/-- The pullback of `(moebiusLadder3, moebiusLadder3Proj)` along `cycleCover6To3` is a
`K₂`-graph bundle over `C₆`. -/
theorem isGraphBundle_pullback_cycleCover6To3_moebiusLadder3 :
    IsGraphBundle (completeGraph (Fin 2))
      (pullbackGraph cycleCover6To3 moebiusLadder3 moebiusLadder3Proj)
      (cycleGraph 6) (pullbackProj cycleCover6To3 moebiusLadder3 moebiusLadder3Proj) :=
  isGraphBundle_pullback cycleCover6To3 isGraphBundle_moebiusLadder3

/-- Although `(moebiusLadder3, moebiusLadder3Proj)` is nontrivial, its pullback along
`cycleCover6To3` is a trivial `K₂`-graph bundle over `C₆`. -/
theorem isTrivialBundle_pullback_cycleCover6To3_moebiusLadder3 :
    IsTrivialBundle (completeGraph (Fin 2))
      (pullbackGraph cycleCover6To3 moebiusLadder3 moebiusLadder3Proj)
      (cycleGraph 6) (pullbackProj cycleCover6To3 moebiusLadder3 moebiusLadder3Proj) :=
  isTrivialBundle_moebiusLadder62.of_bundleEquiv
    bundleEquiv_pullback_cycleCover6To3_moebiusLadder3

end ConcreteExample

end Papers.arxiv_2507_14530
