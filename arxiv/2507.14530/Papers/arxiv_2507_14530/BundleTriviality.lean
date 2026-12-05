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

public import Papers.arxiv_2507_14530.GraphBundles

/-!
# Local Trivializations, Tree Triviality, and Möbius Ladder Bundles

Formalization of local trivialization characterizations, triviality over trees, and concrete Möbius
ladder / bundle-isomorphism examples from Section 2.3 (lines 425–532) of Yanga Bavuma, Francesco
G. Russo, and Stefano Spessato, *On the subdirect product of graph bundles* (`arXiv:2507.14530`),
inside `namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Local trivializations**: `isGraphBundle_iff_localTrivial`, `WeakHom.starPreimageGraph`,
  `WeakHom.starPreimageGraph_eq_induce_of_isIndepSet`,
  `IsGraphBundle.exists_starPreimage_localTrivial`,
  `IsGraphBundle.exists_neighborhood_localTrivial`,
  `IsGraphBundle.exists_neighborhood_localTrivial_of_cliqueFree`,
  `not_neighborhood_localTrivial_trivProj_top_fin_three`.
- **Tree triviality**: `IsGraphBundle.walkFiberIso`, `IsGraphBundle.walkFiberIso_concat`,
  `isTrivialBundle_of_isTree`.
- **Concrete Möbius ladder and bundle-isomorphism witnesses**: `moebiusLadder3`,
  `moebiusLadder3Proj`, `isGraphBundle_moebiusLadder3`, `moebiusLadder3Bundle`,
  `isBipartite_moebiusLadder3`, `not_isTrivialBundle_moebiusLadder3`, `moebiusLadder62`,
  `moebiusLadder62Proj`, `bundleIsoCycle6BoxProdMoebiusLadder62`,
  `bundleEquiv_cycle6_boxProd_moebiusLadder62`, `isGraphBundle_moebiusLadder62`,
  `moebiusLadder62Bundle`, `isTrivialBundle_moebiusLadder62`,
  `exists_not_bundleEquiv_of_isBundleIsomorphic`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section 2.3:
-  (425–429): `moebiusLadder3`, `isGraphBundle_moebiusLadder3`,
  `not_isTrivialBundle_moebiusLadder3`.
- Remark 2.15, Equation (2.25) (431–437): `isGraphBundle_iff_localTrivial`,
  `IsGraphBundle.exists_starPreimage_localTrivial`,
  `IsGraphBundle.exists_neighborhood_localTrivial`.
-  (439–452): `exists_not_bundleEquiv_of_isBundleIsomorphic`.
-  (454–528): `moebiusLadder62`, `isGraphBundle_moebiusLadder62`,
  `bundleEquiv_cycle6_boxProd_moebiusLadder62`.
-  (530–532): `IsGraphBundle.walkFiberIso`, `isTrivialBundle_of_isTree`.

## Formalization notes

In `main.tex` (`arXiv:2507.14530`), Remark 2.15
(, lines 435–437) states that for every vertex $x$ of $\Gamma$, the induced
subgraph on $p^{-1}(V_{N(x)})$ is isomorphic to $N(x) \square F$, where $N(x)$ (line 348) has edges
only incident to $x$. Whenever $\Gamma$ has an edge between neighbors of $x$, the induced subgraph
on $p^{-1}(V_{N(x)})$ retains edges between their fibers while $N(x) \square F$ does not; on
$K_3 \square K_1 \to K_3$, the induced preimage of $N(0)$ has $3$ edges while $N(0) \square K_1$
has $2$ (`not_neighborhood_localTrivial_trivProj_top_fin_three`). The isomorphism holds
unconditionally for `WeakHom.starPreimageGraph`
(`IsGraphBundle.exists_starPreimage_localTrivial`) and for the induced preimage when
`Γ.IsIndepSet (Γ.neighborSet v)` (`IsGraphBundle.exists_neighborhood_localTrivial`).
-/

@[expose] public section

namespace Papers.arxiv_2507_14530

open SimpleGraph

/-! ### 1. Local Trivialization Characterization -/

section LocalTrivialization

variable {V_F V_X V_Γ : Type*} {F : SimpleGraph V_F} {X : SimpleGraph V_X} {Γ : SimpleGraph V_Γ}

/-- Characterization of $F$-graph bundles via edgewise local trivializations over `K₂ □ F`. -/
theorem isGraphBundle_iff_localTrivial (F : SimpleGraph V_F) (X : SimpleGraph V_X)
    (Γ : SimpleGraph V_Γ) (p : WeakHom X Γ) :
    IsGraphBundle F X Γ p ↔
      Function.Surjective p ∧ (∀ v : V_Γ, Nonempty (p.fiberGraph v ≃g F)) ∧
        ∀ v w : V_Γ, Γ.Adj v w →
          ∃ Φ : X.induce (p ⁻¹' {v, w}) ≃g (completeGraph (Fin 2) □ F),
            ∀ x, (Φ x).1 = by classical exact if p x.1 = v then 0 else 1 := by
  classical
  constructor
  · intro hB; refine ⟨hB.surjective, hB.nonempty_fiberIso, fun v w hvw ↦ ?_⟩
    have hne : v ≠ w := Γ.ne_of_adj hvw; obtain ⟨σv⟩ := hB.nonempty_fiberIso v
    let ψ := hB.fiberAdjIso hvw; let σw : p.fiberGraph w ≃g F := ψ.symm.trans σv
    have hmem : ∀ z : p ⁻¹' {v, w}, p z.1 = v ∨ p z.1 = w := fun z ↦ z.2
    let toF : p ⁻¹' {v, w} → Fin 2 × V_F := fun z ↦
      if hz : p z.1 = v then (0, σv ⟨z.1, hz⟩) else (1, σw ⟨z.1, (hmem z).resolve_left hz⟩)
    let invF : Fin 2 × V_F → p ⁻¹' {v, w} := fun (i, f) ↦
      if i = 0 then ⟨(σv.symm f).1, Or.inl (σv.symm f).2⟩
      else ⟨(σw.symm f).1, Or.inr (σw.symm f).2⟩
    have hleft : Function.LeftInverse invF toF := fun z ↦ by
      dsimp only [toF, invF]; by_cases hz : p z.1 = v <;> simp [hz]
    have hright : Function.RightInverse invF toF := fun (i, f) ↦ by
      dsimp only [toF, invF]; fin_cases i
      · simp [show p (σv.symm f).1 = v from (σv.symm f).2]
      · have hw' : p (σw.symm f).1 ≠ v := by
          rw [show p (σw.symm f).1 = w from (σw.symm f).2]; exact hne.symm
        simp [hw']
    have hrel : ∀ a b : p ⁻¹' {v, w},
        (completeGraph (Fin 2) □ F).Adj (toF a) (toF b) ↔ (X.induce (p ⁻¹' {v, w})).Adj a b := by
      intro a b; rw [induce_adj]; dsimp only [toF]; split_ifs with ha hb hb
      · simp only [boxProd_adj, top_adj, ne_eq, not_true_eq_false, false_and, and_true, false_or]
        exact σv.map_rel_iff
      · simp only [boxProd_adj, top_adj, ne_eq, Fin.reduceEq, not_false_eq_true, true_and]
        refine (or_iff_left fun h ↦ h.2).trans ?_
        change σv ⟨a.1, ha⟩ = σv (ψ.symm ⟨b.1, (hmem b).resolve_left hb⟩) ↔ _
        rw [σv.injective.eq_iff, RelIso.eq_symm_apply]; exact hB.fiberAdjIso_eq_iff hvw
      · simp only [boxProd_adj, top_adj, ne_eq, Fin.reduceEq, not_false_eq_true, true_and]
        refine (or_iff_left fun h ↦ h.2).trans ?_
        change σv (ψ.symm ⟨a.1, (hmem a).resolve_left ha⟩) = σv ⟨b.1, hb⟩ ↔ _
        rw [σv.injective.eq_iff, eq_comm, RelIso.eq_symm_apply, hB.fiberAdjIso_eq_iff hvw, adj_comm]
      · simp only [boxProd_adj, top_adj, ne_eq, not_true_eq_false, false_and, and_true, false_or]
        exact σw.map_rel_iff
    exact ⟨⟨⟨toF, invF, hleft, hright⟩, hrel _ _⟩,
      fun x ↦ by dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk, toF]; split_ifs <;> rfl⟩
  · rintro ⟨hsurj, hfib, hloc⟩
    have hΦ_cases : ∀ {v w : V_Γ} (Φ : X.induce (p ⁻¹' {v, w}) ≃g (completeGraph (Fin 2) □ F)),
        (∀ x, (Φ x).1 = by classical exact if p x.1 = v then 0 else 1) →
        (∀ z, p z.1 = v → (Φ z).1 = 0) ∧ (∀ z, p z.1 ≠ v → (Φ z).1 = 1) := fun Φ hΦ ↦
      ⟨fun z hz ↦ by have h' := hΦ z; split_ifs at h'; exact h',
       fun z hz ↦ by
         have h' := hΦ z; split_ifs at h' with h
         · exact absurd h hz
         · exact h'⟩
    have hcov : IsCovering (baseLiftGraph X p) Γ p.toBaseLift := by
      rw [isCovering_iff]; refine ⟨hsurj, p.preservesEdges_toBaseLift, fun x w hxw ↦ ?_⟩
      obtain ⟨Φ, hΦ⟩ := hloc (p x) w hxw; obtain ⟨h0, h1⟩ := hΦ_cases Φ hΦ
      have hne := Γ.ne_of_adj hxw
      let x' : p ⁻¹' {p x, w} := ⟨x, Or.inl rfl⟩; have hx0 : (Φ x').1 = 0 := h0 x' rfl
      let y' : p ⁻¹' {p x, w} := Φ.symm (1, (Φ x').2); have hy1 : (Φ y').1 = 1 := by simp [y']
      have hyw : p y'.1 = w := (y'.2).resolve_left fun hpx ↦
        (by decide : (0 : Fin 2) ≠ 1) ((h0 y' hpx).symm.trans hy1)
      have hadjXY : (baseLiftGraph X p).Adj x y'.1 :=
        ⟨(Φ.map_rel_iff (a := x') (b := y')).mp (by
          rw [show Φ y' = (1, (Φ x').2) from Φ.apply_symm_apply _]
          exact Or.inl ⟨by rw [hx0]; exact (by decide : (0 : Fin 2) ≠ 1), rfl⟩),
          by rw [hyw]; exact hne⟩
      refine ⟨y'.1, ⟨hadjXY, hyw⟩, fun z ⟨hxz, hzw⟩ ↦ ?_⟩
      let z' : p ⁻¹' {p x, w} := ⟨z, Or.inr hzw⟩
      have hz1 : (Φ z').1 = 1 := h1 z' (by rw [show p z'.1 = w from hzw]; exact hne.symm)
      have hadjP : (completeGraph (Fin 2) □ F).Adj (Φ x') (Φ z') := (Φ.map_rel_iff).mpr hxz.1
      rw [boxProd_adj, hx0, hz1] at hadjP
      have hsnd : (Φ x').2 = (Φ z').2 := hadjP.elim And.right (fun h ↦ absurd h.2 (by decide))
      exact congrArg Subtype.val (Φ.injective (Prod.ext (hz1.trans hy1.symm)
        (hsnd.symm.trans (congrArg Prod.snd (Φ.apply_symm_apply (1, (Φ x').2))).symm)))
    refine ⟨hsurj, hfib, hcov, fun {v w} hvw x y ↦ ?_⟩
    obtain ⟨Φ, hΦ⟩ := hloc v w hvw; obtain ⟨h0, h1⟩ := hΦ_cases Φ hΦ; have hne := Γ.ne_of_adj hvw
    let x₀ : p ⁻¹' {v, w} := ⟨x.1, Or.inl x.2⟩; let y₀ : p ⁻¹' {v, w} := ⟨y.1, Or.inl y.2⟩
    let x₁ : p ⁻¹' {v, w} := ⟨(hcov.fiberEquivOfAdj hvw x).1, Or.inr (hcov.fiberEquivOfAdj hvw x).2⟩
    let y₁ : p ⁻¹' {v, w} := ⟨(hcov.fiberEquivOfAdj hvw y).1, Or.inr (hcov.fiberEquivOfAdj hvw y).2⟩
    have hx0 : (Φ x₀).1 = 0 := h0 x₀ x.2; have hy0 : (Φ y₀).1 = 0 := h0 y₀ y.2
    have hx1 : (Φ x₁).1 = 1 :=
      h1 x₁ (by rw [show p x₁.1 = w from (hcov.fiberEquivOfAdj hvw x).2]; exact hne.symm)
    have hy1 : (Φ y₁).1 = 1 :=
      h1 y₁ (by rw [show p y₁.1 = w from (hcov.fiberEquivOfAdj hvw y).2]; exact hne.symm)
    have hlift_snd : ∀ (a b : p ⁻¹' {v, w}),
        (Φ a).1 = 0 → (Φ b).1 = 1 → X.Adj a.1 b.1 → (Φ a).2 = (Φ b).2 := fun a b ha hb hab ↦ by
      have hadj : (completeGraph (Fin 2) □ F).Adj (Φ a) (Φ b) := (Φ.map_rel_iff).mpr hab
      rw [boxProd_adj, ha, hb] at hadj; exact hadj.elim And.right (fun h ↦ absurd h.2 (by decide))
    have hfibAdj : ∀ (a b : p ⁻¹' {v, w}) {c : Fin 2}, (Φ a).1 = c → (Φ b).1 = c →
        (X.Adj a.1 b.1 ↔ F.Adj (Φ a).2 (Φ b).2) := fun a b {c} ha hb ↦ by
      rw [← induce_adj (G := X) (s := p ⁻¹' {v, w}) (u := a) (v := b), ← Φ.map_adj_iff,
        boxProd_adj, ha, hb]; simp
    rw [hfibAdj x₀ y₀ hx0 hy0, hfibAdj x₁ y₁ hx1 hy1,
      hlift_snd x₀ x₁ hx0 hx1 (hcov.adj_fiberEquivOfAdj hvw x).1,
      hlift_snd y₀ y₁ hy0 hy1 (hcov.adj_fiberEquivOfAdj hvw y).1]

/-- The **star-preimage subgraph** `p.starPreimageGraph v` on `p ⁻¹' {w | w = v ∨ Γ.Adj v w}`. -/
def WeakHom.starPreimageGraph (p : WeakHom X Γ) (v : V_Γ) :
    SimpleGraph (p ⁻¹' {w : V_Γ | w = v ∨ Γ.Adj v w}) where
  Adj a b := X.Adj a.1 b.1 ∧ (p a.1 = p b.1 ∨ p a.1 = v ∨ p b.1 = v)
  symm.symm _ _ h := ⟨h.1.symm, by tauto⟩
  loopless.irrefl _ h := X.loopless.irrefl _ h.1

theorem WeakHom.starPreimageGraph_def (p : WeakHom X Γ) (v : V_Γ) :
    (p.starPreimageGraph v).Adj = fun a b ↦
      X.Adj a.1 b.1 ∧ (p a.1 = p b.1 ∨ p a.1 = v ∨ p b.1 = v) :=
  rfl

@[simp, grind =]
theorem WeakHom.starPreimageGraph_adj (p : WeakHom X Γ) (v : V_Γ)
    (a b : p ⁻¹' {w : V_Γ | w = v ∨ Γ.Adj v w}) :
    (p.starPreimageGraph v).Adj a b ↔
      X.Adj a.1 b.1 ∧ (p a.1 = p b.1 ∨ p a.1 = v ∨ p b.1 = v) :=
  Iff.rfl

/-- When `Γ.neighborSet v` is independent, `p.starPreimageGraph v` equals the induced subgraph. -/
theorem WeakHom.starPreimageGraph_eq_induce_of_isIndepSet (p : WeakHom X Γ) (v : V_Γ)
    (hv : Γ.IsIndepSet (Γ.neighborSet v)) :
    p.starPreimageGraph v = X.induce (p ⁻¹' {w : V_Γ | w = v ∨ Γ.Adj v w}) := by
  ext a b; rw [WeakHom.starPreimageGraph_adj, induce_adj]
  refine ⟨And.left, fun hadj ↦ ⟨hadj, ?_⟩⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hne, hna, hnb⟩
  exact hv (a.2.resolve_left hna) (b.2.resolve_left hnb) hne
    ((p.map_adj_or_eq hadj).resolve_left hne)

/-- Every $F$-graph bundle admits a fiber-preserving local trivialization between
`p.starPreimageGraph v` and `starNeighborhood Γ v □ F`. -/
theorem IsGraphBundle.exists_starPreimage_localTrivial {p : WeakHom X Γ}
    (hB : IsGraphBundle F X Γ p) (v : V_Γ) :
    ∃ Φ : p.starPreimageGraph v ≃g (starNeighborhood Γ v □ F), ∀ x, (Φ x).1.1 = p x.1 := by
  classical
  obtain ⟨σv⟩ := hB.nonempty_fiberIso v
  let σ : ∀ w : {w : V_Γ // w = v ∨ Γ.Adj v w}, p.fiberGraph w.1 ≃g F := fun w ↦
    if hw : w.1 = v then
      RelIso.trans ({ toFun := fun x ↦ ⟨x.1, show p x.1 = v by exact x.2.trans hw⟩
                      invFun := fun y ↦ ⟨y.1, show p y.1 = w.1 by exact y.2.trans hw.symm⟩
                      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
                      map_rel_iff' := Iff.rfl } : p.fiberGraph w.1 ≃g p.fiberGraph v) σv
    else (hB.fiberAdjIso (w.2.resolve_left hw)).symm.trans σv
  have hcongr : ∀ {u w : {w : V_Γ // w = v ∨ Γ.Adj v w}} (huw : u.1 = w.1)
      (z₁ : p ⁻¹' {u.1}) (z₂ : p ⁻¹' {w.1}), z₁.1 = z₂.1 → σ u z₁ = σ w z₂ := by
    rintro ⟨u1, hu⟩ ⟨w1, hw⟩ rfl z₁ z₂ hab; exact congrArg (σ ⟨u1, hu⟩) (Subtype.ext hab)
  have hσv : ∀ x : p ⁻¹' {v}, σ ⟨v, Or.inl rfl⟩ x = σv x := fun x ↦ by
    dsimp only [σ]; split_ifs <;> first | rfl | contradiction
  have hσ_adj : ∀ {u : V_Γ} (hu : Γ.Adj v u) (x : p ⁻¹' {v}) (y : p ⁻¹' {u}),
      σ ⟨v, Or.inl rfl⟩ x = σ ⟨u, Or.inr hu⟩ y ↔ X.Adj x.1 y.1 := fun {u} hu x y ↦ by
    have hσu : σ ⟨u, Or.inr hu⟩ y = σv ((hB.fiberAdjIso hu).symm y) := by
      dsimp only [σ]
      split_ifs with h
      · exact absurd h (Γ.ne_of_adj hu).symm
      · rfl
    rw [hσv, hσu, σv.injective.eq_iff, RelIso.eq_symm_apply]; exact hB.fiberAdjIso_eq_iff hu
  let toF : (p ⁻¹' {w : V_Γ | w = v ∨ Γ.Adj v w}) → {w : V_Γ // w = v ∨ Γ.Adj v w} × V_F :=
    fun x ↦ (⟨p x.1, x.2⟩, σ ⟨p x.1, x.2⟩ ⟨x.1, rfl⟩)
  let invF : {w : V_Γ // w = v ∨ Γ.Adj v w} × V_F → (p ⁻¹' {w : V_Γ | w = v ∨ Γ.Adj v w}) :=
    fun (w, f) ↦ ⟨((σ w).symm f).1, by
      change p ((σ w).symm f).1 = v ∨ Γ.Adj v (p ((σ w).symm f).1)
      rw [show p ((σ w).symm f).1 = w.1 from ((σ w).symm f).2]; exact w.2⟩
  have hleft : Function.LeftInverse invF toF := fun x ↦ Subtype.ext (by
    dsimp only [toF, invF]
    exact congrArg Subtype.val ((σ ⟨p x.1, x.2⟩).symm_apply_apply ⟨x.1, rfl⟩))
  have hright : Function.RightInverse invF toF := fun (w, f) ↦ by
    dsimp only [toF, invF]; let y := (σ w).symm f; refine Prod.ext (Subtype.ext y.2) ?_
    rw [hcongr (u := ⟨p y.1, _⟩) (w := w) y.2 ⟨y.1, rfl⟩ y rfl]; exact (σ w).apply_symm_apply f
  have hrel : ∀ a b : p ⁻¹' {w : V_Γ | w = v ∨ Γ.Adj v w},
      (starNeighborhood Γ v □ F).Adj (toF a) (toF b) ↔ (p.starPreimageGraph v).Adj a b := by
    intro a b
    rw [boxProd_adj, starNeighborhood_adj, WeakHom.starPreimageGraph_adj]; dsimp only [toF]
    by_cases hpab : p a.1 = p b.1
    · have hpb : ¬ (p b.1 = v ∧ Γ.Adj v (p b.1)) := fun h ↦ by
        have h' := h.2; rw [h.1] at h'; exact Γ.loopless.irrefl v h'
      rw [hcongr (u := ⟨p a.1, a.2⟩) (w := ⟨p b.1, b.2⟩) hpab ⟨a.1, rfl⟩ ⟨a.1, hpab⟩ rfl]
      simp only [hpab, hpb, or_self, false_and, and_true, false_or, true_or]
      exact (σ ⟨p b.1, b.2⟩).map_rel_iff
    · have hright_false : ¬ (F.Adj (σ ⟨p a.1, a.2⟩ ⟨a.1, rfl⟩) (σ ⟨p b.1, b.2⟩ ⟨b.1, rfl⟩) ∧
          (⟨p a.1, a.2⟩ : {w // w = v ∨ Γ.Adj v w}) = ⟨p b.1, b.2⟩) :=
        fun h ↦ hpab (congrArg Subtype.val h.2)
      simp only [hright_false, or_false]
      by_cases hav : p a.1 = v
      · have hbv : Γ.Adj v (p b.1) := b.2.resolve_left (fun h ↦ hpab (hav.trans h.symm))
        simp only [hav, hbv, and_self, (Γ.ne_of_adj hbv).symm, false_and, or_false, true_and,
          or_true, and_true]
        rw [hcongr (u := ⟨p a.1, a.2⟩) (w := ⟨v, Or.inl rfl⟩) hav ⟨a.1, rfl⟩ ⟨a.1, hav⟩ rfl,
          hcongr (u := ⟨p b.1, b.2⟩) (w := ⟨p b.1, Or.inr hbv⟩) rfl ⟨b.1, rfl⟩ ⟨b.1, rfl⟩ rfl]
        exact hσ_adj hbv ⟨a.1, hav⟩ ⟨b.1, rfl⟩
      · by_cases hbv : p b.1 = v
        · have ha_adj : Γ.Adj v (p a.1) := a.2.resolve_left hav
          simp only [hav, false_and, hbv, ha_adj, and_self, true_and, or_true]
          rw [hcongr (u := ⟨p b.1, b.2⟩) (w := ⟨v, Or.inl rfl⟩) hbv ⟨b.1, rfl⟩ ⟨b.1, hbv⟩ rfl,
            hcongr (u := ⟨p a.1, a.2⟩) (w := ⟨p a.1, Or.inr ha_adj⟩) rfl ⟨a.1, rfl⟩ ⟨a.1, rfl⟩ rfl,
            eq_comm, hσ_adj ha_adj ⟨b.1, hbv⟩ ⟨a.1, rfl⟩, adj_comm]
          exact (and_iff_left True.intro).symm
        · simp [hav, hbv, hpab]
  exact ⟨⟨⟨toF, invF, hleft, hright⟩, hrel _ _⟩, fun x ↦ rfl⟩

/-- When `Γ.neighborSet v` is an independent set, `X.induce (p ⁻¹' {w | w = v ∨ Γ.Adj v w})`
admits a fiber-preserving isomorphism onto `starNeighborhood Γ v □ F`. -/
theorem IsGraphBundle.exists_neighborhood_localTrivial {p : WeakHom X Γ}
    (hB : IsGraphBundle F X Γ p) (v : V_Γ) (hv : Γ.IsIndepSet (Γ.neighborSet v)) :
    ∃ Φ : X.induce (p ⁻¹' {w : V_Γ | w = v ∨ Γ.Adj v w}) ≃g (starNeighborhood Γ v □ F),
      ∀ x, (Φ x).1.1 = p x.1 := by
  obtain ⟨Φ, hΦ⟩ := hB.exists_starPreimage_localTrivial v
  have heq := p.starPreimageGraph_eq_induce_of_isIndepSet v hv
  refine ⟨RelIso.trans { toEquiv := Equiv.refl _, map_rel_iff' := fun {a b} ↦ ?_ } Φ, hΦ⟩
  change (p.starPreimageGraph v).Adj a b ↔ _; rw [heq]

/-- Triangle-free specialization of `IsGraphBundle.exists_neighborhood_localTrivial`. -/
theorem IsGraphBundle.exists_neighborhood_localTrivial_of_cliqueFree {p : WeakHom X Γ}
    (hB : IsGraphBundle F X Γ p) (hΓ : Γ.CliqueFree 3) (v : V_Γ) :
    ∃ Φ : X.induce (p ⁻¹' {w : V_Γ | w = v ∨ Γ.Adj v w}) ≃g (starNeighborhood Γ v □ F),
      ∀ x, (Φ x).1.1 = p x.1 :=
  hB.exists_neighborhood_localTrivial v (Γ.isIndepSet_neighborSet_of_triangleFree hΓ v)

/-- Counterexample showing `Γ.IsIndepSet (Γ.neighborSet v)` is necessary in
`IsGraphBundle.exists_neighborhood_localTrivial`. -/
theorem not_neighborhood_localTrivial_trivProj_top_fin_three :
    ¬ ∃ Φ : ((completeGraph (Fin 3) □ completeGraph (Fin 1)).induce
        ((trivProj (completeGraph (Fin 3)) (completeGraph (Fin 1))) ⁻¹'
          {w : Fin 3 | w = 0 ∨ (completeGraph (Fin 3)).Adj 0 w})) ≃g
        (starNeighborhood (completeGraph (Fin 3)) 0 □ completeGraph (Fin 1)),
      ∀ x, (Φ x).1.1 = (trivProj (completeGraph (Fin 3)) (completeGraph (Fin 1))) x.1 := by
  rintro ⟨Φ, _⟩
  let S := (trivProj (completeGraph (Fin 3)) (completeGraph (Fin 1))) ⁻¹'
    {w : Fin 3 | w = 0 ∨ (completeGraph (Fin 3)).Adj 0 w}
  have hcomplete : ∀ x y : S, x ≠ y →
      ((completeGraph (Fin 3) □ completeGraph (Fin 1)).induce S).Adj x y := fun x y hne ↦ by
    rw [induce_adj, boxProd_adj]
    exact Or.inl ⟨fun h ↦ hne (Subtype.ext (Prod.ext h (Subsingleton.elim _ _))),
      Subsingleton.elim _ _⟩
  let a : {w : Fin 3 // w = 0 ∨ (completeGraph (Fin 3)).Adj 0 w} × Fin 1 :=
    (⟨1, Or.inr (by decide)⟩, 0)
  let b : {w : Fin 3 // w = 0 ∨ (completeGraph (Fin 3)).Adj 0 w} × Fin 1 :=
    (⟨2, Or.inr (by decide)⟩, 0)
  exact (by decide :
      ¬ (starNeighborhood (completeGraph (Fin 3)) 0 □ completeGraph (Fin 1)).Adj a b)
    ((Φ.symm.map_adj_iff).mp (hcomplete (Φ.symm a) (Φ.symm b) (Φ.symm.injective.ne (by decide))))

end LocalTrivialization

/-! ### 2. Triviality of Graph Bundles over Trees -/

section TreeTriviality

variable {V_F V_X V_Γ : Type*} {F : SimpleGraph V_F} {X : SimpleGraph V_X} {Γ : SimpleGraph V_Γ}

/-- Fiber isomorphism `p.fiberGraph u ≃g p.fiberGraph v` along a walk `q : Γ.Walk u v`. -/
noncomputable def IsGraphBundle.walkFiberIso {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p) :
    ∀ {u v : V_Γ}, Γ.Walk u v → (p.fiberGraph u ≃g p.fiberGraph v)
  | _, _, .nil => SimpleGraph.Iso.refl
  | _, _, .cons hadj rest => (hB.fiberAdjIso hadj).trans (hB.walkFiberIso rest)

@[simp]
theorem IsGraphBundle.walkFiberIso_nil {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p) (u : V_Γ) :
    hB.walkFiberIso (Walk.nil : Γ.Walk u u) = SimpleGraph.Iso.refl :=
  rfl

@[simp]
theorem IsGraphBundle.walkFiberIso_cons {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p)
    {u v w : V_Γ} (huv : Γ.Adj u v) (q : Γ.Walk v w) :
    hB.walkFiberIso (Walk.cons huv q) = (hB.fiberAdjIso huv).trans (hB.walkFiberIso q) :=
  rfl

theorem IsGraphBundle.walkFiberIso_concat {p : WeakHom X Γ} (hB : IsGraphBundle F X Γ p)
    {u v w : V_Γ} (q : Γ.Walk u v) (hvw : Γ.Adj v w) :
    hB.walkFiberIso (q.concat hvw) = (hB.walkFiberIso q).trans (hB.fiberAdjIso hvw) := by
  induction q with
  | nil => rfl
  | cons _ _ ih => rw [Walk.concat_cons, walkFiberIso_cons, ih]; ext; rfl

private theorem IsGraphBundle.bundleEquiv_of_coherentFiberIso {p : WeakHom X Γ}
    (hB : IsGraphBundle F X Γ p) (σ : ∀ v : V_Γ, p.fiberGraph v ≃g F)
    (hcoh : ∀ {v w : V_Γ} (hvw : Γ.Adj v w) (x : p ⁻¹' {v}),
      σ w (hB.fiberAdjIso hvw x) = σ v x) : IsTrivialBundle F X Γ p := by
  have hcongr : ∀ {u v : V_Γ} (huv : u = v) (a : p ⁻¹' {u}) (b : p ⁻¹' {v}),
      a.1 = b.1 → σ u a = σ v b := by
    rintro u _ rfl a b hab; exact congrArg (σ u) (Subtype.ext hab)
  let toF : V_X → V_Γ × V_F := fun x ↦ (p x, σ (p x) ⟨x, rfl⟩)
  let invF : V_Γ × V_F → V_X := fun (v, f) ↦ ((σ v).symm f).1
  have hleft : Function.LeftInverse invF toF := fun x ↦ by
    dsimp only [toF, invF]; exact congrArg Subtype.val ((σ (p x)).symm_apply_apply ⟨x, rfl⟩)
  have hright : Function.RightInverse invF toF := fun (v, f) ↦ by
    dsimp only [toF, invF]; let y := (σ v).symm f
    refine Prod.ext y.2 ?_; rw [hcongr y.2 ⟨y.1, rfl⟩ y rfl]; exact (σ v).apply_symm_apply f
  have hrel : ∀ x y : V_X, (Γ □ F).Adj (toF x) (toF y) ↔ X.Adj x y := fun x y ↦ by
    rw [boxProd_adj]; dsimp only [toF]
    by_cases hp : p x = p y
    · simp only [hp, SimpleGraph.irrefl, false_and, and_true, false_or]
      rw [hcongr hp ⟨x, rfl⟩ ⟨x, hp⟩ rfl]; exact (σ (p y)).map_rel_iff
    · have hfalse : ¬ (F.Adj (σ (p x) ⟨x, rfl⟩) (σ (p y) ⟨y, rfl⟩) ∧ p x = p y) := fun h ↦ hp h.2
      simp only [hfalse, or_false]
      refine ⟨fun ⟨hvw, heq⟩ ↦ ?_, fun hxy ↦ ?_⟩
      · rw [← hcoh hvw ⟨x, rfl⟩, (σ (p y)).injective.eq_iff] at heq
        exact (hB.fiberAdjIso_eq_iff hvw).mp heq
      · have hvw : Γ.Adj (p x) (p y) := (p.map_adj_or_eq hxy).resolve_left hp
        refine ⟨hvw, ?_⟩
        rw [← hcoh hvw ⟨x, rfl⟩]; exact congrArg (σ (p y)) ((hB.fiberAdjIso_eq_iff hvw).mpr hxy)
  exact ⟨⟨⟨toF, invF, hleft, hright⟩, hrel _ _⟩, fun _ ↦ rfl⟩

/-- Every $F$-graph bundle over a tree `Γ` is trivial. -/
theorem isTrivialBundle_of_isTree {p : WeakHom X Γ} (hΓ : Γ.IsTree) (hB : IsGraphBundle F X Γ p) :
    IsTrivialBundle F X Γ p := by
  classical
  let r : V_Γ := hΓ.connected.nonempty.some; obtain ⟨σr⟩ := hB.nonempty_fiberIso r
  let pathTo : ∀ v : V_Γ, Γ.Walk r v := fun v ↦ Classical.choose (hΓ.existsUnique_path r v).exists
  have hpath : ∀ v : V_Γ, (pathTo v).IsPath := fun v ↦
    Classical.choose_spec (hΓ.existsUnique_path r v).exists
  refine hB.bundleEquiv_of_coherentFiberIso
    (fun v ↦ (hB.walkFiberIso (pathTo v)).symm.trans σr) fun {v w} hvw x ↦ ?_
  change σr _ = σr _; apply congrArg σr
  by_cases hv : v ∈ (pathTo w).support
  · rw [hΓ.isAcyclic.path_concat (hpath v) (hpath w) hvw hv, hB.walkFiberIso_concat]
    change (hB.walkFiberIso (pathTo v)).symm ((hB.fiberAdjIso hvw).symm (hB.fiberAdjIso hvw x)) = _
    rw [RelIso.symm_apply_apply]; rfl
  · have hw := hΓ.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
      (hpath v) (hpath w) hvw hv
    rw [hΓ.isAcyclic.path_concat (hpath w) (hpath v) hvw.symm hw, hB.walkFiberIso_concat]
    change (hB.walkFiberIso (pathTo w)).symm (hB.fiberAdjIso hvw x) =
      (hB.walkFiberIso (pathTo w)).symm ((hB.fiberAdjIso hvw.symm).symm x); rfl

end TreeTriviality

/-! ### 3. Möbius Ladder Examples and Bundle Isomorphism Witnesses -/

section Examples

private theorem isGraphBundle_completeGraph_of_isCovering {V_F V_X V_Γ : Type*}
    {X : SimpleGraph V_X} {Γ : SimpleGraph V_Γ} (p : WeakHom X Γ) (hsurj : Function.Surjective p)
    (hfib : ∀ v : V_Γ, Nonempty (p.fiberGraph v ≃g completeGraph V_F))
    (hcov : IsCovering (baseLiftGraph X p) Γ p.toBaseLift) :
    IsGraphBundle (completeGraph V_F) X Γ p := by
  refine ⟨hsurj, hfib, hcov, fun {v w} hvw x y ↦ ?_⟩
  obtain ⟨ev⟩ := hfib v; obtain ⟨ew⟩ := hfib w
  have hadj : ∀ {u} (eu : p.fiberGraph u ≃g completeGraph V_F) (a b : p ⁻¹' {u}),
      X.Adj a.1 b.1 ↔ a.1 ≠ b.1 := fun {u} eu a b ↦ by
    rw [← WeakHom.fiberGraph_adj p u a b, ← eu.map_adj_iff, top_adj, eu.injective.ne_iff]
    exact not_congr Subtype.ext_iff
  rw [hadj ev ⟨x.1, x.2⟩ ⟨y.1, y.2⟩, hadj ew ⟨_, (hcov.fiberEquivOfAdj hvw x).2⟩
    ⟨_, (hcov.fiberEquivOfAdj hvw y).2⟩]
  exact not_congr
    ((Subtype.ext_iff.symm.trans (hcov.fiberEquivOfAdj hvw).injective.eq_iff.symm).trans
      Subtype.ext_iff)

/-- The **Möbius ladder** `M₃` on `Fin 3 × Fin 2` with a twist between `2` and `0` in `Fin 3`. -/
def moebiusLadder3 : SimpleGraph (Fin 3 × Fin 2) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.1 + 1 = v.1 ∧ (if u.1 = 2 then u.2 ≠ v.2 else u.2 = v.2)) ∨
    (v.1 + 1 = u.1 ∧ (if v.1 = 2 then u.2 ≠ v.2 else u.2 = v.2))
  symm.symm _ _ := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> first
      | exact Or.inl ⟨h1.symm, h2.symm⟩
      | (refine Or.inr (Or.inr ⟨h1, ?_⟩); split_ifs at h2 ⊢ <;> exact h2.symm)
      | (refine Or.inr (Or.inl ⟨h1, ?_⟩); split_ifs at h2 ⊢ <;> exact h2.symm)
  loopless.irrefl u := by
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
      first | exact h rfl | exact (by decide : ∀ x : Fin 3, x + 1 ≠ x) u.1 h

/-- Definitional expansion of `moebiusLadder3`. -/
theorem moebiusLadder3_def :
    moebiusLadder3.Adj = fun u v ↦ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.1 + 1 = v.1 ∧ (if u.1 = 2 then u.2 ≠ v.2 else u.2 = v.2)) ∨
      (v.1 + 1 = u.1 ∧ (if v.1 = 2 then u.2 ≠ v.2 else u.2 = v.2)) :=
  rfl

@[simp, grind =]
theorem moebiusLadder3_adj (u v : Fin 3 × Fin 2) :
    moebiusLadder3.Adj u v ↔ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.1 + 1 = v.1 ∧ (if u.1 = 2 then u.2 ≠ v.2 else u.2 = v.2)) ∨
      (v.1 + 1 = u.1 ∧ (if v.1 = 2 then u.2 ≠ v.2 else u.2 = v.2)) :=
  Iff.rfl

instance instDecidableRelMoebiusLadder3Adj : DecidableRel moebiusLadder3.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Projection `moebiusLadder3Proj : WeakHom moebiusLadder3 (cycleGraph 3)` onto `Fin 3`. -/
def moebiusLadder3Proj : WeakHom moebiusLadder3 (cycleGraph 3) where
  toFun := Prod.fst
  map_adj_or_eq' {u v} h := (by decide : ∀ a b : Fin 3 × Fin 2, moebiusLadder3.Adj a b →
    a.1 = b.1 ∨ (cycleGraph 3).Adj a.1 b.1) u v h

/-- Definitional expansion of `moebiusLadder3Proj`. -/
theorem moebiusLadder3Proj_def (x : Fin 3 × Fin 2) : moebiusLadder3Proj x = x.1 :=
  rfl

@[simp, grind =]
theorem moebiusLadder3Proj_apply (x : Fin 3 × Fin 2) : moebiusLadder3Proj x = x.1 :=
  rfl

/-- `(moebiusLadder3, moebiusLadder3Proj, cycleGraph 3)` is a `K₂`-graph bundle. -/
theorem isGraphBundle_moebiusLadder3 :
    IsGraphBundle (completeGraph (Fin 2)) moebiusLadder3 (cycleGraph 3) moebiusLadder3Proj := by
  have hsurj : Function.Surjective moebiusLadder3Proj := fun v ↦ ⟨(v, 0), rfl⟩
  have hfib : ∀ v : Fin 3, Nonempty (moebiusLadder3Proj.fiberGraph v ≃g completeGraph (Fin 2)) :=
    fun v ↦ ⟨{
      toFun := fun x ↦ x.1.2, invFun := fun b ↦ ⟨(v, b), rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext x.2.symm rfl), right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ by
        have hx : x.1.1 = v := x.2; have hy : y.1.1 = v := y.2
        have hne : ∀ a : Fin 3, a + 1 ≠ a := by decide
        simp [WeakHom.fiberGraph_adj, moebiusLadder3_adj, hx, hy, hne] }⟩
  have hcov : IsCovering (baseLiftGraph moebiusLadder3 moebiusLadder3Proj)
      (cycleGraph 3) moebiusLadder3Proj.toBaseLift := by
    rw [isCovering_iff]
    refine ⟨hsurj, moebiusLadder3Proj.preservesEdges_toBaseLift, fun x u hxu ↦ ?_⟩
    have hlift : ∀ (a : Fin 3 × Fin 2) (w : Fin 3), (cycleGraph 3).Adj a.1 w →
        ∃ y : Fin 3 × Fin 2, ((moebiusLadder3.Adj a y ∧ a.1 ≠ y.1) ∧ y.1 = w) ∧
          ∀ z, (moebiusLadder3.Adj a z ∧ a.1 ≠ z.1) ∧ z.1 = w → z = y := by decide
    obtain ⟨y, hy, hyu⟩ := hlift x u hxu
    exact ⟨y, ⟨by simpa [baseLiftGraph_adj] using hy.1, hy.2⟩,
      fun z ⟨hz1, hz2⟩ ↦ hyu z ⟨by simpa [baseLiftGraph_adj] using hz1, hz2⟩⟩
  exact isGraphBundle_completeGraph_of_isCovering moebiusLadder3Proj hsurj hfib hcov

/-- Bundled `K₂`-graph bundle `(moebiusLadder3, moebiusLadder3Proj, cycleGraph 3)`. -/
def moebiusLadder3Bundle : GraphBundle (cycleGraph 3) (completeGraph (Fin 2)) :=
  ⟨moebiusLadder3, moebiusLadder3Proj, isGraphBundle_moebiusLadder3⟩

/-- The Möbius ladder `moebiusLadder3` is bipartite (2-colorable). -/
theorem isBipartite_moebiusLadder3 : moebiusLadder3.IsBipartite :=
  ⟨Coloring.mk (fun x ↦ ⟨(x.1.val + x.2.val) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) fun {_ _} h ↦
    (by decide : ∀ u v : Fin 3 × Fin 2, moebiusLadder3.Adj u v →
      (⟨(u.1.val + u.2.val) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2) ≠
        ⟨(v.1.val + v.2.val) % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) _ _ h⟩

/-- The Möbius ladder bundle `moebiusLadder3` over `cycleGraph 3` is **not** trivial. -/
theorem not_isTrivialBundle_moebiusLadder3 :
    ¬ IsTrivialBundle (completeGraph (Fin 2)) moebiusLadder3 (cycleGraph 3) moebiusLadder3Proj := by
  rintro ⟨Φ, _⟩
  have hcf : moebiusLadder3.CliqueFree 3 := cliqueFree_of_chromaticNumber_lt
    (isBipartite_moebiusLadder3.chromaticNumber_le.trans_lt (by norm_num))
  exact hcf {Φ.symm (0, 0), Φ.symm (1, 0), Φ.symm (2, 0)} (is3Clique_triple_iff.mpr
    ⟨Φ.symm.map_adj_iff.mpr (by decide), Φ.symm.map_adj_iff.mpr (by decide),
      Φ.symm.map_adj_iff.mpr (by decide)⟩)

/-- The `12`-vertex graph `M_{6,2}` on `Fin 6 × Fin 2` with twists across `1 ↔ 2` and `4 ↔ 5`. -/
def moebiusLadder62 : SimpleGraph (Fin 6 × Fin 2) where
  Adj u v := (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.1 + 1 = v.1 ∧ (if u.1 = 1 ∨ u.1 = 4 then u.2 ≠ v.2 else u.2 = v.2)) ∨
    (v.1 + 1 = u.1 ∧ (if v.1 = 1 ∨ v.1 = 4 then u.2 ≠ v.2 else u.2 = v.2))
  symm.symm _ _ := by
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> first
      | exact Or.inl ⟨h1.symm, h2.symm⟩
      | (refine Or.inr (Or.inr ⟨h1, ?_⟩); split_ifs at h2 ⊢ <;> exact h2.symm)
      | (refine Or.inr (Or.inl ⟨h1, ?_⟩); split_ifs at h2 ⊢ <;> exact h2.symm)
  loopless.irrefl u := by
    rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;>
      first | exact h rfl | exact (by decide : ∀ x : Fin 6, x + 1 ≠ x) u.1 h

/-- Definitional expansion of `moebiusLadder62`. -/
theorem moebiusLadder62_def :
    moebiusLadder62.Adj = fun u v ↦ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.1 + 1 = v.1 ∧ (if u.1 = 1 ∨ u.1 = 4 then u.2 ≠ v.2 else u.2 = v.2)) ∨
      (v.1 + 1 = u.1 ∧ (if v.1 = 1 ∨ v.1 = 4 then u.2 ≠ v.2 else u.2 = v.2)) :=
  rfl

@[simp, grind =]
theorem moebiusLadder62_adj (u v : Fin 6 × Fin 2) :
    moebiusLadder62.Adj u v ↔ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.1 + 1 = v.1 ∧ (if u.1 = 1 ∨ u.1 = 4 then u.2 ≠ v.2 else u.2 = v.2)) ∨
      (v.1 + 1 = u.1 ∧ (if v.1 = 1 ∨ v.1 = 4 then u.2 ≠ v.2 else u.2 = v.2)) :=
  Iff.rfl

instance instDecidableRelMoebiusLadder62Adj : DecidableRel moebiusLadder62.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Projection `moebiusLadder62Proj : WeakHom moebiusLadder62 (cycleGraph 6)` onto `Fin 6`. -/
def moebiusLadder62Proj : WeakHom moebiusLadder62 (cycleGraph 6) where
  toFun := Prod.fst
  map_adj_or_eq' {u v} h := (by decide : ∀ a b : Fin 6 × Fin 2, moebiusLadder62.Adj a b →
    a.1 = b.1 ∨ (cycleGraph 6).Adj a.1 b.1) u v h

/-- Definitional expansion of `moebiusLadder62Proj`. -/
theorem moebiusLadder62Proj_def (x : Fin 6 × Fin 2) : moebiusLadder62Proj x = x.1 :=
  rfl

@[simp, grind =]
theorem moebiusLadder62Proj_apply (x : Fin 6 × Fin 2) : moebiusLadder62Proj x = x.1 :=
  rfl

/-- Explicit bundle isomorphism `(cycleGraph 6 □ completeGraph (Fin 2)) ≃ moebiusLadder62`. -/
def bundleIsoCycle6BoxProdMoebiusLadder62 :
    BundleIso (cycleGraph 6 □ completeGraph (Fin 2))
      (trivProj (cycleGraph 6) (completeGraph (Fin 2))) moebiusLadder62 moebiusLadder62Proj :=
  let e : (Fin 6 × Fin 2) ≃ (Fin 6 × Fin 2) :=
    { toFun := fun x ↦ (x.1, if x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 then x.2 + 1 else x.2)
      invFun := fun x ↦ (x.1, if x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 then x.2 + 1 else x.2)
      left_inv := by decide, right_inv := by decide }
  have hrel : ∀ u v : Fin 6 × Fin 2,
      moebiusLadder62.Adj (e u) (e v) ↔ (cycleGraph 6 □ completeGraph (Fin 2)).Adj u v := by decide
  { toIso := ⟨e, hrel _ _⟩, proj_comp := fun _ ↦ rfl }

/-- `(cycleGraph 6 □ K₂)` and `(moebiusLadder62, moebiusLadder62Proj)` are equivalent over `C₆`. -/
theorem bundleEquiv_cycle6_boxProd_moebiusLadder62 :
    BundleEquiv (cycleGraph 6 □ completeGraph (Fin 2))
      (trivProj (cycleGraph 6) (completeGraph (Fin 2)))
      moebiusLadder62 moebiusLadder62Proj :=
  bundleIsoCycle6BoxProdMoebiusLadder62.toBundleEquiv

/-- `(moebiusLadder62, moebiusLadder62Proj, cycleGraph 6)` is a `K₂`-graph bundle. -/
theorem isGraphBundle_moebiusLadder62 :
    IsGraphBundle (completeGraph (Fin 2)) moebiusLadder62 (cycleGraph 6) moebiusLadder62Proj :=
  (isGraphBundle_trivProj (cycleGraph 6) (completeGraph (Fin 2))).of_bundleEquiv
    bundleEquiv_cycle6_boxProd_moebiusLadder62.symm

/-- Bundled `K₂`-graph bundle `(moebiusLadder62, moebiusLadder62Proj, cycleGraph 6)`. -/
def moebiusLadder62Bundle : GraphBundle (cycleGraph 6) (completeGraph (Fin 2)) :=
  ⟨moebiusLadder62, moebiusLadder62Proj, isGraphBundle_moebiusLadder62⟩

/-- Hence `(moebiusLadder62, moebiusLadder62Proj)` is a trivial `K₂`-bundle over `C₆`. -/
theorem isTrivialBundle_moebiusLadder62 :
    IsTrivialBundle (completeGraph (Fin 2)) moebiusLadder62 (cycleGraph 6)
      moebiusLadder62Proj :=
  bundleEquiv_cycle6_boxProd_moebiusLadder62.symm

private def sumWeakHom {V_X₁ V_X₂ V_Γ₁ V_Γ₂ : Type*} {X₁ : SimpleGraph V_X₁}
    {X₂ : SimpleGraph V_X₂} {Γ₁ : SimpleGraph V_Γ₁} {Γ₂ : SimpleGraph V_Γ₂}
    (p₁ : WeakHom X₁ Γ₁) (p₂ : WeakHom X₂ Γ₂) : WeakHom (X₁ ⊕g X₂) (Γ₁ ⊕g Γ₂) where
  toFun := Sum.map p₁ p₂
  map_adj_or_eq' := by
    rintro (a | a) (b | b) hab
    · exact (p₁.map_adj_or_eq hab).imp (congrArg Sum.inl) sum_adj_inl.mpr
    · simp at hab
    · simp at hab
    · exact (p₂.map_adj_or_eq hab).imp (congrArg Sum.inr) sum_adj_inr.mpr

@[simp]
private theorem sumWeakHom_apply {V_X₁ V_X₂ V_Γ₁ V_Γ₂ : Type*}
    {X₁ : SimpleGraph V_X₁} {X₂ : SimpleGraph V_X₂} {Γ₁ : SimpleGraph V_Γ₁} {Γ₂ : SimpleGraph V_Γ₂}
    (p₁ : WeakHom X₁ Γ₁) (p₂ : WeakHom X₂ Γ₂) (x : V_X₁ ⊕ V_X₂) :
    sumWeakHom p₁ p₂ x = Sum.map p₁ p₂ x :=
  rfl

private theorem isGraphBundle_sum_completeGraph {V_F V_X₁ V_X₂ V_Γ₁ V_Γ₂ : Type*}
    {X₁ : SimpleGraph V_X₁} {X₂ : SimpleGraph V_X₂} {Γ₁ : SimpleGraph V_Γ₁} {Γ₂ : SimpleGraph V_Γ₂}
    (p₁ : WeakHom X₁ Γ₁) (p₂ : WeakHom X₂ Γ₂)
    (h₁ : IsGraphBundle (completeGraph V_F) X₁ Γ₁ p₁)
    (h₂ : IsGraphBundle (completeGraph V_F) X₂ Γ₂ p₂) :
    IsGraphBundle (completeGraph V_F) (X₁ ⊕g X₂) (Γ₁ ⊕g Γ₂) (sumWeakHom p₁ p₂) := by
  let p := sumWeakHom p₁ p₂
  have hsurj : Function.Surjective p := by
    rintro (v | v)
    · obtain ⟨x, hx⟩ := h₁.surjective v; exact ⟨Sum.inl x, by simp [p, hx]⟩
    · obtain ⟨x, hx⟩ := h₂.surjective v; exact ⟨Sum.inr x, by simp [p, hx]⟩
  have hfib : ∀ v : V_Γ₁ ⊕ V_Γ₂, Nonempty (p.fiberGraph v ≃g completeGraph V_F) := by
    rintro (v | v)
    · obtain ⟨e⟩ := h₁.nonempty_fiberIso v
      let iso : p.fiberGraph (Sum.inl v) ≃g p₁.fiberGraph v :=
        { toFun := fun x ↦ match hx : x.1 with
            | Sum.inl a => ⟨a, by have hm := x.2; rw [hx] at hm; simpa [p] using hm⟩
            | Sum.inr _ => False.elim (by have hm := x.2; rw [hx] at hm; simp [p] at hm)
          invFun := fun a ↦ ⟨Sum.inl a.1, by simp [p, show p₁ a.1 = v from a.2]⟩
          left_inv := by rintro ⟨a | a, ha⟩ <;> [rfl; (exfalso; simp [p] at ha)]
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := by rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;>
            simp [p, WeakHom.fiberGraph_adj] at ha hb ⊢ }
      exact ⟨iso.trans e⟩
    · obtain ⟨e⟩ := h₂.nonempty_fiberIso v
      let iso : p.fiberGraph (Sum.inr v) ≃g p₂.fiberGraph v :=
        { toFun := fun x ↦ match hx : x.1 with
            | Sum.inr a => ⟨a, by have hm := x.2; rw [hx] at hm; simpa [p] using hm⟩
            | Sum.inl _ => False.elim (by have hm := x.2; rw [hx] at hm; simp [p] at hm)
          invFun := fun a ↦ ⟨Sum.inr a.1, by simp [p, show p₂ a.1 = v from a.2]⟩
          left_inv := by rintro ⟨a | a, ha⟩ <;> [(exfalso; simp [p] at ha); rfl]
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := by rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;>
            simp [p, WeakHom.fiberGraph_adj] at ha hb ⊢ }
      exact ⟨iso.trans e⟩
  have hcov : IsCovering (baseLiftGraph (X₁ ⊕g X₂) p) (Γ₁ ⊕g Γ₂) p.toBaseLift := by
    rw [isCovering_iff]; refine ⟨hsurj, p.preservesEdges_toBaseLift, fun x u hxu ↦ ?_⟩
    rcases x with a | a <;> rcases u with u | u
    · obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ :=
        h₁.isCovering.existsUnique_adj_lift a u (by simpa [p] using hxu)
      exact ⟨Sum.inl y, ⟨⟨hy1.1, by simp [p, hy1.2]⟩,
        by simpa [p, WeakHom.toBaseLift_apply] using hy2⟩, fun z ⟨hz1, hz2⟩ ↦ by
          rcases z with z | z <;> [exact congrArg Sum.inl (hyu z ⟨⟨hz1.1, by simpa [p] using hz1.2⟩,
            by simpa [p, WeakHom.toBaseLift_apply] using hz2⟩); simp [baseLiftGraph_adj] at hz1]⟩
    · simp [p] at hxu
    · simp [p] at hxu
    · obtain ⟨y, ⟨hy1, hy2⟩, hyu⟩ :=
        h₂.isCovering.existsUnique_adj_lift a u (by simpa [p] using hxu)
      exact ⟨Sum.inr y, ⟨⟨hy1.1, by simp [p, hy1.2]⟩,
        by simpa [p, WeakHom.toBaseLift_apply] using hy2⟩, fun z ⟨hz1, hz2⟩ ↦ by
          rcases z with z | z <;> [simp [baseLiftGraph_adj] at hz1; exact congrArg Sum.inr (hyu z
            ⟨⟨hz1.1, by simpa [p] using hz1.2⟩,
              by simpa [p, WeakHom.toBaseLift_apply] using hz2⟩)]⟩
  exact isGraphBundle_completeGraph_of_isCovering p hsurj hfib hcov

/-- Witness that `IsBundleIsomorphic` does not imply `BundleEquiv`. -/
theorem exists_not_bundleEquiv_of_isBundleIsomorphic :
    ∃ (Γ : SimpleGraph (Fin 3 ⊕ Fin 3))
      (X : SimpleGraph ((Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2))) (p : WeakHom X Γ)
      (Y : SimpleGraph ((Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2))) (q : WeakHom Y Γ),
      IsGraphBundle (completeGraph (Fin 2)) X Γ p ∧ IsGraphBundle (completeGraph (Fin 2)) Y Γ q ∧
      IsBundleIsomorphic X p Y q ∧ ¬ BundleEquiv X p Y q := by
  let Γ := cycleGraph 3 ⊕g cycleGraph 3; let T := cycleGraph 3 □ completeGraph (Fin 2)
  let p₁ := trivProj (cycleGraph 3) (completeGraph (Fin 2))
  let X := T ⊕g moebiusLadder3; let Y := moebiusLadder3 ⊕g T
  let p := sumWeakHom p₁ moebiusLadder3Proj; let q := sumWeakHom moebiusLadder3Proj p₁
  have hX := isGraphBundle_sum_completeGraph p₁ moebiusLadder3Proj
    (isGraphBundle_trivProj (cycleGraph 3) (completeGraph (Fin 2))) isGraphBundle_moebiusLadder3
  have hY : IsGraphBundle (completeGraph (Fin 2)) Y Γ q :=
    isGraphBundle_of_isBundleIsomorphic SimpleGraph.Iso.sumComm SimpleGraph.Iso.sumComm
      (by rintro (u | u) <;> rfl) hX
  refine ⟨Γ, X, p, Y, q, hX, hY,
    ⟨SimpleGraph.Iso.sumComm, SimpleGraph.Iso.sumComm, by rintro (u | u) <;> rfl⟩, ?_⟩
  rintro ⟨Φ, hΦ⟩
  have hcf : moebiusLadder3.CliqueFree 3 := cliqueFree_of_chromaticNumber_lt
    (isBipartite_moebiusLadder3.chromaticNumber_le.trans_lt (by norm_num))
  have hadj01 : Y.Adj (Φ (Sum.inl (0, 0))) (Φ (Sum.inl (1, 0))) := Φ.map_adj_iff.mpr (by decide)
  have hadj12 : Y.Adj (Φ (Sum.inl (1, 0))) (Φ (Sum.inl (2, 0))) := Φ.map_adj_iff.mpr (by decide)
  have hadj02 : Y.Adj (Φ (Sum.inl (0, 0))) (Φ (Sum.inl (2, 0))) := Φ.map_adj_iff.mpr (by decide)
  have hproj : ∀ i, q (Φ (Sum.inl (i, 0))) = Sum.inl i := fun i ↦ hΦ _
  have hq_inr : ∀ a : Fin 3 × Fin 2, q (Sum.inr a) = Sum.inr a.1 := fun _ ↦ rfl
  rcases h0 : Φ (Sum.inl (0, 0)) with a0 | a0 <;> rcases h1 : Φ (Sum.inl (1, 0)) with a1 | a1 <;>
    rcases h2 : Φ (Sum.inl (2, 0)) with a2 | a2
  · rw [h0, h1] at hadj01; rw [h1, h2] at hadj12; rw [h0, h2] at hadj02
    exact hcf {a0, a1, a2} (is3Clique_triple_iff.mpr ⟨hadj01, hadj02, hadj12⟩)
  all_goals first
    | (have hp := hproj 0; rw [h0, hq_inr] at hp; cases hp)
    | (have hp := hproj 1; rw [h1, hq_inr] at hp; cases hp)
    | (have hp := hproj 2; rw [h2, hq_inr] at hp; cases hp)

end Examples

end Papers.arxiv_2507_14530
