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

public import PaperLib.Combinatorics.SpectralGraph.BoxProduct
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Papers.arxiv_2507_14530.SubdirectBundles
public import Papers.arxiv_2507_14530.VoltageBundles

/-!
# Monoidal Structure and Network $K$-Theory from Graph Bundles

Formalization of the monoidal structure of the subdirect product, iterated box powers, the bundle
monoid, the network $K$-theory group $K_0(\Gamma, F)$, and contravariant functoriality from
Section 4.2 (*K-theory from graph bundles*, lines 1152–1238) of Yanga Bavuma, Francesco G. Russo,
and Stefano Spessato, *On the subdirect product of graph bundles* (`arXiv:2507.14530`), inside
`namespace Papers.arxiv_2507_14530`.

## Main declarations

- **Monoidal laws**: `subdirectCommBundleIso`, `subdirect_comm_bundleEquiv`,
  `subdirectAssocBundleIso`, `subdirect_assoc_bundleEquiv`, `isGraphBundle_id`,
  `isGraphBundle_boxPower_zero_id`, `subdirectIdRightBundleIso`, `subdirect_id_right_bundleEquiv`,
  `subdirectIdLeftBundleIso`, `subdirect_id_left_bundleEquiv`, `trivBoxPowerZeroBundleIso`,
  `triv_boxPower_zero_bundleEquiv`.
- **Iterated box powers**: `boxPowerZeroIso`, `boxPowerAddIso`.
- **Bundle monoid & $K$-theory**: `PowerBundle`, `PowerBundle.ofGraphBundle`, `PowerBundle.Equiv`,
  `PowerBundle.bundleSetoid`, `BundleMonoid`, `BundleMonoid.mk`, `BundleMonoid.ofBundle`,
  `instAddCommMonoidBundleMonoid`, `NetworkK0`, `instAddCommGroupNetworkK0`,
  `NetworkK0.ofMonoid`, `NetworkK0.mk`, `NetworkK0.ofBundle`, `NetworkK0.exists_mk_sub_mk`.
- **Contravariant functoriality**: `PowerBundle.pullback`, `BundleMonoid.pullbackHom`,
  `networkK0Map`, `networkK0Map_mk`, `networkK0Map_id`, `networkK0Map_comp`,
  `networkK0Map_mk_sub_mk`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.14530`), Section 4.2:
-  (1155–1194; line 1168 writes `=` for the canonical bundle isomorphism
  constructed on line 1193): `subdirectCommBundleIso`, `subdirect_comm_bundleEquiv`,
  `subdirectAssocBundleIso`, `subdirect_assoc_bundleEquiv`, `isGraphBundle_id`,
  `isGraphBundle_boxPower_zero_id`, `subdirectIdRightBundleIso`, `subdirect_id_right_bundleEquiv`,
  `subdirectIdLeftBundleIso`, `subdirect_id_left_bundleEquiv`.
- Equation (4.25) (1195–1198): `boxPowerZeroIso`, `boxPowerAddIso`.
- Equation (4.26), Definition 4.10 (, 1201–1218; line 1205 swaps indices in
  `a + c + r = b + d + r`): `PowerBundle`, `BundleMonoid`, `instAddCommMonoidBundleMonoid`,
  `NetworkK0`, `instAddCommGroupNetworkK0`.
-  (1227–1237): `BundleMonoid.pullbackHom`, `networkK0Map`, `networkK0Map_mk`,
  `networkK0Map_id`, `networkK0Map_comp`, `networkK0Map_mk_sub_mk`.

## Formalization notes

See `TreeNetworkKTheory.lean` for the Section 4.2 tree $K$-theory classification and subsingleton
fiber collapse counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2507_14530

open SimpleGraph

universe u u₁ u₂ u₃ v w w₁ w₂

/-! ### 1. Monoidal Structure of the Subdirect Product -/

section SubdirectMonoidal

variable {V_X V_X₁ V_X₂ V_X₃ V_Γ : Type*} {Γ : SimpleGraph V_Γ}

/-- Explicit bundle isomorphism witnessing commutativity of `X₁ ⊞ X₂` and `X₂ ⊞ X₁` over `Γ`. -/
def subdirectCommBundleIso (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
    (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ) :
    BundleIso (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂)
      (subdirectGraph X₂ p₂ X₁ p₁) (subdirectProj p₂ p₁) where
  toIso :=
    { toFun := fun u ↦ ⟨(u.1.2, u.1.1), u.2.symm⟩, invFun := fun v ↦ ⟨(v.1.2, v.1.1), v.2.symm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have ha : p₁ a.1.1 = p₂ a.1.2 := a.2; have hb : p₁ b.1.1 = p₂ b.1.2 := b.2
        simp only [Equiv.coe_fn_mk, subdirectGraph_adj_iff_cases, ← ha, ← hb]; tauto }
  proj_comp := fun u ↦ (subdirectProj_apply p₂ p₁ _).trans
    (u.2.symm.trans (subdirectProj_apply p₁ p₂ u).symm)

@[simp] theorem subdirectCommBundleIso_apply (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
    (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ) (u : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2}) :
    (subdirectCommBundleIso X₁ p₁ X₂ p₂ u).1 = (u.1.2, u.1.1) := rfl

@[simp] theorem subdirectCommBundleIso_symm_apply (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
    (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ) (v : {yx : V_X₂ × V_X₁ // p₂ yx.1 = p₁ yx.2}) :
    ((subdirectCommBundleIso X₁ p₁ X₂ p₂).symm v).1 = (v.1.2, v.1.1) := rfl

/-- Commutativity of the subdirect product of graph bundles up to bundle equivalence over `Γ`. -/
theorem subdirect_comm_bundleEquiv (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
    (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ) :
    BundleEquiv (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂)
      (subdirectGraph X₂ p₂ X₁ p₁) (subdirectProj p₂ p₁) :=
  (subdirectCommBundleIso X₁ p₁ X₂ p₂).toBundleEquiv

/-- Explicit bundle isomorphism witnessing `(X₁ ⊞ X₂) ⊞ X₃ ≃ X₁ ⊞ (X₂ ⊞ X₃)` over `Γ`. -/
def subdirectAssocBundleIso (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
    (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ) (X₃ : SimpleGraph V_X₃) (p₃ : WeakHom X₃ Γ) :
    BundleIso
      (subdirectGraph (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂) X₃ p₃)
      (subdirectProj (subdirectProj p₁ p₂) p₃)
      (subdirectGraph X₁ p₁ (subdirectGraph X₂ p₂ X₃ p₃) (subdirectProj p₂ p₃))
      (subdirectProj p₁ (subdirectProj p₂ p₃)) :=
  let toF : {xyz : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2} × V_X₃ //
      subdirectProj p₁ p₂ xyz.1 = p₃ xyz.2} →
      {xyz : V_X₁ × {yz : V_X₂ × V_X₃ // p₂ yz.1 = p₃ yz.2} //
        p₁ xyz.1 = subdirectProj p₂ p₃ xyz.2} := fun u ↦
    let yz : {yz : V_X₂ × V_X₃ // p₂ yz.1 = p₃ yz.2} :=
      ⟨(u.1.1.1.2, u.1.2), u.1.1.2.symm.trans ((subdirectProj_apply p₁ p₂ u.1.1).symm.trans u.2)⟩
    ⟨(u.1.1.1.1, yz), u.1.1.2.trans (subdirectProj_apply p₂ p₃ yz).symm⟩
  let invF : {xyz : V_X₁ × {yz : V_X₂ × V_X₃ // p₂ yz.1 = p₃ yz.2} //
      p₁ xyz.1 = subdirectProj p₂ p₃ xyz.2} →
      {xyz : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2} × V_X₃ //
        subdirectProj p₁ p₂ xyz.1 = p₃ xyz.2} := fun w ↦
    let xy : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2} :=
      ⟨(w.1.1, w.1.2.1.1), w.2.trans (subdirectProj_apply p₂ p₃ w.1.2)⟩
    ⟨(xy, w.1.2.1.2), (subdirectProj_apply p₁ p₂ xy).trans
      ((w.2.trans (subdirectProj_apply p₂ p₃ w.1.2)).trans w.1.2.2)⟩
  have hleft : Function.LeftInverse invF toF := fun _ ↦
    Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl)
  have hright : Function.RightInverse invF toF := fun _ ↦
    Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl rfl)))
  have hrel : ∀ a b,
      (subdirectGraph X₁ p₁ (subdirectGraph X₂ p₂ X₃ p₃) (subdirectProj p₂ p₃)).Adj
        (toF a) (toF b) ↔
      (subdirectGraph (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂) X₃ p₃).Adj a b :=
    fun a b ↦ by
      have ha₁₂ : p₁ a.1.1.1.1 = p₂ a.1.1.1.2 := a.1.1.2
      have hb₁₂ : p₁ b.1.1.1.1 = p₂ b.1.1.1.2 := b.1.1.2
      have ha₁₃ : p₁ a.1.1.1.1 = p₃ a.1.2 := (subdirectProj_apply p₁ p₂ a.1.1).symm.trans a.2
      have hb₁₃ : p₁ b.1.1.1.1 = p₃ b.1.2 := (subdirectProj_apply p₁ p₂ b.1.1).symm.trans b.2
      rw [subdirectGraph_adj_iff_cases, subdirectGraph_adj_iff_cases]
      dsimp only [toF]; rw [subdirectGraph_adj_iff_cases, subdirectGraph_adj_iff_cases]
      simp only [subdirectProj_apply, Subtype.ext_iff, Prod.ext_iff, ← ha₁₂, ← hb₁₂]
      by_cases hp : p₁ a.1.1.1.1 = p₁ b.1.1.1.1
      · have hirr : ¬ Γ.Adj (p₁ a.1.1.1.1) (p₁ b.1.1.1.1) := hp ▸ Γ.loopless.irrefl _
        simp only [hirr, and_false, or_false]; tauto
      · have hx₁ : a.1.1.1.1 ≠ b.1.1.1.1 := fun h ↦ hp (congrArg p₁ h)
        have hx₂ : a.1.1.1.2 ≠ b.1.1.1.2 := fun h ↦
          hp (ha₁₂.trans ((congrArg p₂ h).trans hb₁₂.symm))
        have hx₃ : a.1.2 ≠ b.1.2 := fun h ↦ hp (ha₁₃.trans ((congrArg p₃ h).trans hb₁₃.symm))
        simp only [hx₁, hx₂, hx₃, false_and, and_false, false_or]; tauto
  { toIso := ⟨⟨toF, invF, hleft, hright⟩, hrel _ _⟩
    proj_comp := fun u ↦ (subdirectProj_apply p₁ _ (toF u)).trans
      ((subdirectProj_apply p₁ p₂ u.1.1).symm.trans
        (subdirectProj_apply (subdirectProj p₁ p₂) p₃ u).symm) }

/-- Forward coordinate evaluation of `subdirectAssocBundleIso`. -/
theorem subdirectAssocBundleIso_apply (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
    (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ) (X₃ : SimpleGraph V_X₃) (p₃ : WeakHom X₃ Γ)
    (u : {xyz : {xy : V_X₁ × V_X₂ // p₁ xy.1 = p₂ xy.2} × V_X₃ //
      subdirectProj p₁ p₂ xyz.1 = p₃ xyz.2}) :
    (subdirectAssocBundleIso X₁ p₁ X₂ p₂ X₃ p₃ u).1.1 = u.1.1.1.1 ∧
      (subdirectAssocBundleIso X₁ p₁ X₂ p₂ X₃ p₃ u).1.2.1 = (u.1.1.1.2, u.1.2) := ⟨rfl, rfl⟩

/-- Inverse coordinate evaluation of `subdirectAssocBundleIso`. -/
theorem subdirectAssocBundleIso_symm_apply (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
    (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ) (X₃ : SimpleGraph V_X₃) (p₃ : WeakHom X₃ Γ)
    (w : {xyz : V_X₁ × {yz : V_X₂ × V_X₃ // p₂ yz.1 = p₃ yz.2} //
      p₁ xyz.1 = subdirectProj p₂ p₃ xyz.2}) :
    ((subdirectAssocBundleIso X₁ p₁ X₂ p₂ X₃ p₃).symm w).1.1.1 = (w.1.1, w.1.2.1.1) ∧
      ((subdirectAssocBundleIso X₁ p₁ X₂ p₂ X₃ p₃).symm w).1.2 = w.1.2.1.2 := ⟨rfl, rfl⟩

/-- Associativity of the subdirect product of graph bundles up to bundle equivalence over `Γ`. -/
theorem subdirect_assoc_bundleEquiv (X₁ : SimpleGraph V_X₁) (p₁ : WeakHom X₁ Γ)
    (X₂ : SimpleGraph V_X₂) (p₂ : WeakHom X₂ Γ) (X₃ : SimpleGraph V_X₃) (p₃ : WeakHom X₃ Γ) :
    BundleEquiv
      (subdirectGraph (subdirectGraph X₁ p₁ X₂ p₂) (subdirectProj p₁ p₂) X₃ p₃)
      (subdirectProj (subdirectProj p₁ p₂) p₃)
      (subdirectGraph X₁ p₁ (subdirectGraph X₂ p₂ X₃ p₃) (subdirectProj p₂ p₃))
      (subdirectProj p₁ (subdirectProj p₂ p₃)) :=
  (subdirectAssocBundleIso X₁ p₁ X₂ p₂ X₃ p₃).toBundleEquiv

/-- Every simple graph `Γ` forms a `completeGraph (Fin 1)`-graph bundle `(Γ, WeakHom.id Γ, Γ)`. -/
theorem isGraphBundle_id (Γ : SimpleGraph V_Γ) :
    IsGraphBundle (completeGraph (Fin 1)) Γ Γ (WeakHom.id Γ) := by
  have hsurj : Function.Surjective (WeakHom.id Γ) := fun v ↦ ⟨v, WeakHom.id_apply Γ v⟩
  have hfib : ∀ v : V_Γ, Nonempty ((WeakHom.id Γ).fiberGraph v ≃g completeGraph (Fin 1)) :=
    fun v ↦ ⟨{
      toFun := fun _ ↦ 0, invFun := fun _ ↦ ⟨v, WeakHom.id_apply Γ v⟩
      left_inv := fun x ↦ Subtype.ext (((WeakHom.id_apply Γ x.1).symm.trans x.2).symm)
      right_inv := fun i ↦ Subsingleton.elim _ i
      map_rel_iff' := fun {a b} ↦ by
        have ha : a.1 = v := (WeakHom.id_apply Γ a.1).symm.trans a.2
        have hb : b.1 = v := (WeakHom.id_apply Γ b.1).symm.trans b.2
        dsimp only [Equiv.coe_fn_mk]; simp [WeakHom.fiberGraph_adj, ha, hb] }⟩
  have hcov : IsCovering (baseLiftGraph Γ (WeakHom.id Γ)) Γ (WeakHom.id Γ).toBaseLift := by
    rw [isCovering_iff]; refine ⟨hsurj, (WeakHom.id Γ).preservesEdges_toBaseLift, fun x w hxw ↦ ?_⟩
    rw [WeakHom.toBaseLift_apply, WeakHom.id_apply] at hxw
    exact ⟨w, ⟨⟨hxw, fun h ↦ Γ.ne_of_adj hxw ((WeakHom.id_apply Γ x).symm.trans
      (h.trans (WeakHom.id_apply Γ w)))⟩, (WeakHom.toBaseLift_apply _ w).trans
      (WeakHom.id_apply Γ w)⟩, fun z ⟨_, hzw⟩ ↦ ((WeakHom.id_apply Γ z).symm.trans
        ((WeakHom.toBaseLift_apply _ z).symm.trans hzw))⟩
  refine ⟨hsurj, hfib, hcov, fun {v w} hvw x y ↦ ?_⟩
  have hx : x.1 = v := (WeakHom.id_apply Γ _).symm.trans
    ((WeakHom.toBaseLift_apply _ _).symm.trans x.2)
  have hy : y.1 = v := (WeakHom.id_apply Γ _).symm.trans
    ((WeakHom.toBaseLift_apply _ _).symm.trans y.2)
  have hxw : (hcov.fiberEquivOfAdj hvw x).1 = w := (WeakHom.id_apply Γ _).symm.trans
    ((WeakHom.toBaseLift_apply _ _).symm.trans (hcov.fiberEquivOfAdj hvw x).2)
  have hyw : (hcov.fiberEquivOfAdj hvw y).1 = w := (WeakHom.id_apply Γ _).symm.trans
    ((WeakHom.toBaseLift_apply _ _).symm.trans (hcov.fiberEquivOfAdj hvw y).2)
  simp [hx, hy, hxw, hyw]

/-- Explicit right-unit bundle isomorphism identifying `(X, p, Γ) ⊞ (Γ, WeakHom.id Γ, Γ)` with
`(X, p, Γ)` via `(x, v) ↦ x`. -/
def subdirectIdRightBundleIso (X : SimpleGraph V_X) (p : WeakHom X Γ) :
    BundleIso (subdirectGraph X p Γ (WeakHom.id Γ)) (subdirectProj p (WeakHom.id Γ)) X p where
  toIso :=
    { toFun := fun u ↦ u.1.1, invFun := fun x ↦ ⟨(x, p x), (WeakHom.id_apply Γ (p x)).symm⟩
      left_inv := fun u ↦ Subtype.ext (Prod.ext rfl (u.2.trans (WeakHom.id_apply Γ u.1.2)))
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have ha : a.1.2 = p a.1.1 := (WeakHom.id_apply Γ a.1.2).symm.trans a.2.symm
        have hb : b.1.2 = p b.1.1 := (WeakHom.id_apply Γ b.1.2).symm.trans b.2.symm
        simp only [Equiv.coe_fn_mk, subdirectGraph_adj_iff_cases, ha, hb]
        refine ⟨fun h ↦ (p.map_adj_or_eq h).elim (fun heq ↦ Or.inr (Or.inl ⟨h, heq⟩))
          (fun hadj ↦ Or.inr (Or.inr ⟨h, hadj, hadj⟩)), ?_⟩
        rintro (⟨heq, hadj⟩ | ⟨h, _⟩ | ⟨h, _, _⟩)
        · rw [heq] at hadj; exact absurd hadj (Γ.loopless.irrefl _)
        · exact h
        · exact h }
  proj_comp := fun u ↦ (subdirectProj_apply p (WeakHom.id Γ) u).symm

/-- Forward evaluation of `subdirectIdRightBundleIso`. -/
theorem subdirectIdRightBundleIso_apply (X : SimpleGraph V_X) (p : WeakHom X Γ)
    (u : {xv : V_X × V_Γ // p xv.1 = WeakHom.id Γ xv.2}) :
    subdirectIdRightBundleIso X p u = u.1.1 := rfl

/-- Inverse evaluation of `subdirectIdRightBundleIso`. -/
theorem subdirectIdRightBundleIso_symm_apply (X : SimpleGraph V_X) (p : WeakHom X Γ) (x : V_X) :
    ((subdirectIdRightBundleIso X p).symm x).1 = (x, p x) := rfl

/-- Right-unit law `(X, p, Γ) ⊞ (Γ, WeakHom.id Γ, Γ) ≃ (X, p, Γ)` over `Γ`. -/
theorem subdirect_id_right_bundleEquiv (X : SimpleGraph V_X) (p : WeakHom X Γ) :
    BundleEquiv (subdirectGraph X p Γ (WeakHom.id Γ)) (subdirectProj p (WeakHom.id Γ)) X p :=
  (subdirectIdRightBundleIso X p).toBundleEquiv

/-- Explicit left-unit bundle isomorphism identifying `(Γ, WeakHom.id Γ, Γ) ⊞ (X, p, Γ)` with
`(X, p, Γ)` via `(v, x) ↦ x`. -/
def subdirectIdLeftBundleIso (X : SimpleGraph V_X) (p : WeakHom X Γ) :
    BundleIso (subdirectGraph Γ (WeakHom.id Γ) X p) (subdirectProj (WeakHom.id Γ) p) X p :=
  (subdirectCommBundleIso Γ (WeakHom.id Γ) X p).trans (subdirectIdRightBundleIso X p)

/-- Forward evaluation of `subdirectIdLeftBundleIso`. -/
theorem subdirectIdLeftBundleIso_apply (X : SimpleGraph V_X) (p : WeakHom X Γ)
    (u : {vx : V_Γ × V_X // WeakHom.id Γ vx.1 = p vx.2}) :
    subdirectIdLeftBundleIso X p u = u.1.2 := rfl

/-- Inverse evaluation of `subdirectIdLeftBundleIso`. -/
theorem subdirectIdLeftBundleIso_symm_apply (X : SimpleGraph V_X) (p : WeakHom X Γ) (x : V_X) :
    ((subdirectIdLeftBundleIso X p).symm x).1 = (p x, x) := rfl

/-- Left-unit law `(Γ, WeakHom.id Γ, Γ) ⊞ (X, p, Γ) ≃ (X, p, Γ)` over `Γ`. -/
theorem subdirect_id_left_bundleEquiv (X : SimpleGraph V_X) (p : WeakHom X Γ) :
    BundleEquiv (subdirectGraph Γ (WeakHom.id Γ) X p) (subdirectProj (WeakHom.id Γ) p) X p :=
  (subdirectIdLeftBundleIso X p).toBundleEquiv

end SubdirectMonoidal

/-! ### 2. Iterated Box Power Isomorphisms -/

section BoxPowerPure

variable {V_F : Type*}

/-- Canonical graph isomorphism between `boxPower 0 F` and `completeGraph (Fin 1)`. -/
def boxPowerZeroIso (F : SimpleGraph V_F) : boxPower 0 F ≃g completeGraph (Fin 1) where
  toFun _ := 0
  invFun _ := Fin.elim0
  left_inv _ := funext fun i ↦ Fin.elim0 i
  right_inv u := (Fin.eq_zero u).symm
  map_rel_iff' := by intro x y; dsimp only [Equiv.coe_fn_mk]; simp [boxPower_adj]

/-- Definitional expansion of `boxPowerZeroIso`. -/
theorem boxPowerZeroIso_def (F : SimpleGraph V_F) (x : Fin 0 → V_F) : boxPowerZeroIso F x = 0 :=
  rfl
@[simp, grind =] theorem boxPowerZeroIso_apply (F : SimpleGraph V_F) (x : Fin 0 → V_F) :
    boxPowerZeroIso F x = 0 := rfl
@[simp] theorem boxPowerZeroIso_symm_apply (F : SimpleGraph V_F) (u : Fin 1) :
    (boxPowerZeroIso F).symm u = Fin.elim0 := rfl

/-- Canonical graph isomorphism `(boxPower m F □ boxPower n F) ≃g boxPower (m + n) F` concatenating
coordinates via `Fin.appendEquiv`. -/
def boxPowerAddIso (F : SimpleGraph V_F) (m n : ℕ) :
    (boxPower m F □ boxPower n F) ≃g boxPower (m + n) F where
  toEquiv := Fin.appendEquiv m n
  map_rel_iff' {x y} := by
    simp only [Fin.appendEquiv_apply, boxProd_adj, boxPower_adj]
    constructor
    · rintro ⟨k, hk, hall⟩; rw [Fin.forall_fin_add] at hall
      refine k.addCases (fun i hi hall ↦ ?_) (fun j hj hall ↦ ?_) hk hall
      · simp only [Fin.append_left] at hi
        refine Or.inl ⟨⟨i, hi, fun i' hi' ↦ ?_⟩, funext fun j' ↦ ?_⟩
        · simpa [Fin.append_left] using hall.1 i' (fun h ↦ hi' (Fin.castAdd_injective m n h))
        · simpa [Fin.append_right] using hall.2 j' (fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; omega)
      · simp only [Fin.append_right] at hj
        refine Or.inr ⟨⟨j, hj, fun j' hj' ↦ ?_⟩, funext fun i' ↦ ?_⟩
        · simpa [Fin.append_right] using hall.2 j' (fun h ↦ hj' (Fin.natAdd_injective n m h))
        · simpa [Fin.append_left] using hall.1 i' (fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; omega)
    · rintro (⟨⟨i, hi, hall⟩, heq⟩ | ⟨⟨j, hj, hall⟩, heq⟩)
      · refine ⟨Fin.castAdd n i, by simpa [Fin.append_left] using hi, ?_⟩
        rw [Fin.forall_fin_add]
        exact ⟨fun i' hi' ↦ by
            simpa [Fin.append_left] using hall i' (fun h ↦ hi' (congrArg _ h)),
          fun j' _ ↦ by simp [Fin.append_right, heq]⟩
      · refine ⟨Fin.natAdd m j, by simpa [Fin.append_right] using hj, ?_⟩
        rw [Fin.forall_fin_add]
        exact ⟨fun i' _ ↦ by simp [Fin.append_left, heq],
          fun j' hj' ↦ by simpa [Fin.append_right] using hall j' (fun h ↦ hj' (congrArg _ h))⟩

/-- Definitional expansion of `boxPowerAddIso`. -/
theorem boxPowerAddIso_def (F : SimpleGraph V_F) (m n : ℕ) (xy : (Fin m → V_F) × (Fin n → V_F)) :
    boxPowerAddIso F m n xy = Fin.append xy.1 xy.2 := rfl

@[simp, grind =] theorem boxPowerAddIso_apply_castAdd (F : SimpleGraph V_F) (m n : ℕ)
    (xy : (Fin m → V_F) × (Fin n → V_F)) (i : Fin m) :
    boxPowerAddIso F m n xy (Fin.castAdd n i) = xy.1 i := Fin.append_left xy.1 xy.2 i

@[simp, grind =] theorem boxPowerAddIso_apply_natAdd (F : SimpleGraph V_F) (m n : ℕ)
    (xy : (Fin m → V_F) × (Fin n → V_F)) (j : Fin n) :
    boxPowerAddIso F m n xy (Fin.natAdd m j) = xy.2 j := Fin.append_right xy.1 xy.2 j

@[simp, grind =] theorem boxPowerAddIso_symm_apply (F : SimpleGraph V_F) (m n : ℕ)
    (z : Fin (m + n) → V_F) : (boxPowerAddIso F m n).symm z =
      (fun i ↦ z (Fin.castAdd n i), fun j ↦ z (Fin.natAdd m j)) := rfl

end BoxPowerPure

section BoxPowerZeroBundles

variable {V_Γ V_F : Type*}

/-- `(Γ, WeakHom.id Γ, Γ)` is a `(boxPower 0 F)`-graph bundle for any `Γ` and `F`. -/
theorem isGraphBundle_boxPower_zero_id (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    IsGraphBundle (boxPower 0 F) Γ Γ (WeakHom.id Γ) :=
  (isGraphBundle_id Γ).congr_fiber (boxPowerZeroIso F).symm

/-- Explicit bundle isomorphism between `(Γ □ boxPower 0 F, trivProj Γ (boxPower 0 F))` and
`(Γ, WeakHom.id Γ)`. -/
def trivBoxPowerZeroBundleIso (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    BundleIso (Γ □ boxPower 0 F) (trivProj Γ (boxPower 0 F)) Γ (WeakHom.id Γ) where
  toIso :=
    { toFun := Prod.fst, invFun := fun v ↦ (v, Fin.elim0)
      left_inv := fun _ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i), right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        have hfib : a.2 = b.2 := funext fun i ↦ Fin.elim0 i
        dsimp only [Equiv.coe_fn_mk]; simp [boxProd_adj, hfib] }
  proj_comp := fun vf ↦ (WeakHom.id_apply Γ vf.1).trans (trivProj_apply Γ (boxPower 0 F) vf).symm

@[simp] theorem trivBoxPowerZeroBundleIso_apply (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F)
    (vf : V_Γ × (Fin 0 → V_F)) : trivBoxPowerZeroBundleIso Γ F vf = vf.1 := rfl
@[simp] theorem trivBoxPowerZeroBundleIso_symm_apply (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F)
    (v : V_Γ) : (trivBoxPowerZeroBundleIso Γ F).symm v = (v, Fin.elim0) := rfl

/-- `(Γ □ boxPower 0 F, trivProj)` is bundle-equivalent to `(Γ, WeakHom.id Γ)`. -/
theorem triv_boxPower_zero_bundleEquiv (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    BundleEquiv (Γ □ boxPower 0 F) (trivProj Γ (boxPower 0 F)) Γ (WeakHom.id Γ) :=
  (trivBoxPowerZeroBundleIso Γ F).toBundleEquiv

end BoxPowerZeroBundles

/-! ### 3. Bundle Monoid and Network $K$-Theory Group -/

section BundleMonoidAndK0

/-- A bundled `(boxPower rank F)`-graph bundle over `Γ` with total vertices in `Type (max u v)`. -/
structure PowerBundle {V_Γ : Type u} (Γ : SimpleGraph V_Γ)
    {V_F : Type v} (F : SimpleGraph V_F) where
  /-- Nonnegative box-power exponent `n` such that `(total, proj, Γ)` is an `F^n`-graph bundle. -/
  rank : ℕ
  /-- Vertex type of the total space graph, living in `Type (max u v)`. -/
  {Vertex : Type (max u v)}
  /-- Total space graph of the bundle. -/
  total : SimpleGraph Vertex
  /-- Weak-morphism bundle projection onto `Γ`. -/
  proj : WeakHom total Γ
  /-- Proof that `(total, proj, Γ)` is a `(boxPower rank F)`-graph bundle. -/
  isGraphBundle : IsGraphBundle (boxPower rank F) total Γ proj

namespace PowerBundle
section Core
variable {V_Γ : Type u} {Γ : SimpleGraph V_Γ} {V_F : Type v} {F : SimpleGraph V_F}

/-- View `B : PowerBundle Γ F` as a `GraphBundle Γ (boxPower B.rank F)`. -/
def toGraphBundle (B : PowerBundle Γ F) : GraphBundle Γ (boxPower B.rank F) :=
  ⟨B.total, B.proj, B.isGraphBundle⟩
@[simp] theorem toGraphBundle_total (B : PowerBundle Γ F) : B.toGraphBundle.total = B.total := rfl
@[simp] theorem toGraphBundle_proj (B : PowerBundle Γ F) : B.toGraphBundle.proj = B.proj := rfl

/-- Reindex `B : GraphBundle.{u, v, w} Γ (boxPower n F)` onto `V_Γ × (Fin n → V_F)` via fibers. -/
noncomputable def ofGraphBundle (n : ℕ) (B : GraphBundle.{u, v, w} Γ (boxPower n F)) :
    PowerBundle Γ F :=
  let σ : ∀ v : V_Γ, B.proj.fiberGraph v ≃g boxPower n F :=
    fun v ↦ Classical.choice (B.isGraphBundle.nonempty_fiberIso v)
  let φ := voltageFnOfBundle B.isGraphBundle σ
  { rank := n, total := voltageProd Γ (boxPower n F) φ, proj := voltageProj Γ (boxPower n F) φ
    isGraphBundle := B.isGraphBundle.of_bundleEquiv
      (bundleIsoVoltageProd B.isGraphBundle σ).symm.toBundleEquiv }

@[simp, grind =] theorem ofGraphBundle_rank (n : ℕ) (B : GraphBundle.{u, v, w} Γ (boxPower n F)) :
    (ofGraphBundle n B).rank = n := rfl

/-- `B : GraphBundle.{u, v, w} Γ (boxPower n F)` is equivalent to `PowerBundle.ofGraphBundle n B`.
-/
theorem bundleEquiv_ofGraphBundle (n : ℕ) (B : GraphBundle.{u, v, w} Γ (boxPower n F)) :
    BundleEquiv (ofGraphBundle n B).total (ofGraphBundle n B).proj B.total B.proj :=
  (bundleIsoVoltageProd B.isGraphBundle _).symm.toBundleEquiv

/-- Trivial rank-`n` power bundle `(Γ □ boxPower n F, trivProj Γ (boxPower n F))`. -/
def triv (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (n : ℕ) [Nonempty (Fin n → V_F)] :
    PowerBundle Γ F where
  rank := n; total := Γ □ boxPower n F; proj := trivProj Γ (boxPower n F)
  isGraphBundle := isGraphBundle_trivProj Γ (boxPower n F)

@[simp, grind =] theorem triv_rank (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (n : ℕ)
    [Nonempty (Fin n → V_F)] : (triv Γ F n).rank = n := rfl
@[simp] theorem triv_total (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (n : ℕ)
    [Nonempty (Fin n → V_F)] : (triv Γ F n).total = (Γ □ boxPower n F) := rfl
@[simp] theorem triv_proj (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) (n : ℕ)
    [Nonempty (Fin n → V_F)] : (triv Γ F n).proj = trivProj Γ (boxPower n F) := rfl

/-- Canonical rank-`0` trivial power bundle `(Γ □ boxPower 0 F, trivProj Γ (boxPower 0 F))`. -/
def trivZero (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) : PowerBundle Γ F :=
  have : Nonempty (Fin 0 → V_F) := ⟨Fin.elim0⟩; triv Γ F 0
@[simp, grind =] theorem trivZero_rank (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) :
    (trivZero Γ F).rank = 0 := rfl

/-- Subdirect sum of two `PowerBundle`s over `Γ`, with rank `B₁.rank + B₂.rank`. -/
def add (B₁ B₂ : PowerBundle Γ F) : PowerBundle Γ F where
  rank := B₁.rank + B₂.rank
  total := subdirectGraph B₁.total B₁.proj B₂.total B₂.proj
  proj := subdirectProj B₁.proj B₂.proj
  isGraphBundle := (isGraphBundle_subdirectGraph B₁.isGraphBundle B₂.isGraphBundle).congr_fiber
    (boxPowerAddIso F B₁.rank B₂.rank)

@[simp, grind =] theorem add_rank (B₁ B₂ : PowerBundle Γ F) :
    (B₁.add B₂).rank = B₁.rank + B₂.rank := rfl
@[simp] theorem add_total (B₁ B₂ : PowerBundle Γ F) :
    (B₁.add B₂).total = subdirectGraph B₁.total B₁.proj B₂.total B₂.proj := rfl
@[simp] theorem add_proj (B₁ B₂ : PowerBundle Γ F) :
    (B₁.add B₂).proj = subdirectProj B₁.proj B₂.proj := rfl

/-- Equivalence of `PowerBundle`s over `Γ`, given by `BundleEquiv` of total spaces/projections. -/
def Equiv (B₁ B₂ : PowerBundle Γ F) : Prop := BundleEquiv B₁.total B₁.proj B₂.total B₂.proj
/-- Definitional expansion of `PowerBundle.Equiv`. -/
theorem equiv_def (B₁ B₂ : PowerBundle Γ F) :
    B₁.Equiv B₂ = BundleEquiv B₁.total B₁.proj B₂.total B₂.proj := rfl
@[simp, grind =] theorem equiv_iff (B₁ B₂ : PowerBundle Γ F) :
    B₁.Equiv B₂ ↔ BundleEquiv B₁.total B₁.proj B₂.total B₂.proj := Iff.rfl
/-- Reflexivity of `PowerBundle.Equiv`. -/
theorem Equiv.refl (B : PowerBundle Γ F) : B.Equiv B := BundleEquiv.refl B.total B.proj
/-- Symmetry of `PowerBundle.Equiv`. -/
theorem Equiv.symm {B₁ B₂ : PowerBundle Γ F} (h : B₁.Equiv B₂) : B₂.Equiv B₁ := BundleEquiv.symm h
/-- Transitivity of `PowerBundle.Equiv`. -/
theorem Equiv.trans {B₁ B₂ B₃ : PowerBundle Γ F} (h₁ : B₁.Equiv B₂) (h₂ : B₂.Equiv B₃) :
    B₁.Equiv B₃ := BundleEquiv.trans h₁ h₂

/-- `Setoid` of bundle-equivalence on `PowerBundle Γ F`. -/
instance bundleSetoid (Γ : SimpleGraph V_Γ) (F : SimpleGraph V_F) : Setoid (PowerBundle Γ F) where
  r := PowerBundle.Equiv; iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

end Core
end PowerBundle

/-- The **monoid of `F^n`-graph bundle equivalence classes** over `Γ`, defined as the quotient of
`PowerBundle Γ F` by `PowerBundle.bundleSetoid Γ F` with subdirect sum as addition. -/
def BundleMonoid {V_Γ : Type u} (Γ : SimpleGraph V_Γ) {V_F : Type v} (F : SimpleGraph V_F) :
    Type (max u v + 1) := Quotient (PowerBundle.bundleSetoid Γ F)

namespace BundleMonoid
section Core
variable {V_Γ : Type u} {Γ : SimpleGraph V_Γ} {V_F : Type v} {F : SimpleGraph V_F}

/-- Equivalence class `[B]` in `BundleMonoid Γ F` of a `PowerBundle Γ F`. -/
def mk (B : PowerBundle Γ F) : BundleMonoid Γ F := Quotient.mk (PowerBundle.bundleSetoid Γ F) B
/-- Definitional expansion of `BundleMonoid.mk`. -/
theorem mk_def (B : PowerBundle Γ F) : mk B = Quotient.mk (PowerBundle.bundleSetoid Γ F) B := rfl
@[simp, grind =] theorem mk_eq_mk_iff {B₁ B₂ : PowerBundle Γ F} :
    mk B₁ = mk B₂ ↔ BundleEquiv B₁.total B₁.proj B₂.total B₂.proj := Quotient.eq

/-- Induction principle on `BundleMonoid Γ F` reducing to `BundleMonoid.mk B`. -/
theorem ind {motive : BundleMonoid Γ F → Prop} (h : ∀ B : PowerBundle Γ F, motive (mk B))
    (x : BundleMonoid Γ F) : motive x := Quotient.ind h x
/-- Binary induction principle on `BundleMonoid Γ F` reducing to `BundleMonoid.mk`. -/
theorem ind₂ {motive : BundleMonoid Γ F → BundleMonoid Γ F → Prop}
    (h : ∀ B₁ B₂ : PowerBundle Γ F, motive (mk B₁) (mk B₂))
    (x y : BundleMonoid Γ F) : motive x y := Quotient.inductionOn₂ x y h
/-- Ternary induction principle on `BundleMonoid Γ F` reducing to `BundleMonoid.mk`. -/
theorem ind₃ {motive : BundleMonoid Γ F → BundleMonoid Γ F → BundleMonoid Γ F → Prop}
    (h : ∀ B₁ B₂ B₃ : PowerBundle Γ F, motive (mk B₁) (mk B₂) (mk B₃))
    (x y z : BundleMonoid Γ F) : motive x y z := Quotient.inductionOn₃ x y z h

/-- Equivalence class in `BundleMonoid Γ F` of `B : GraphBundle.{u, v, w} Γ (boxPower n F)`. -/
noncomputable def ofBundle (n : ℕ) (B : GraphBundle.{u, v, w} Γ (boxPower n F)) :
    BundleMonoid Γ F := mk (PowerBundle.ofGraphBundle n B)
/-- Definitional expansion of `BundleMonoid.ofBundle`. -/
theorem ofBundle_def (n : ℕ) (B : GraphBundle.{u, v, w} Γ (boxPower n F)) :
    ofBundle n B = mk (PowerBundle.ofGraphBundle n B) := rfl

@[simp, grind =] theorem ofBundle_eq_iff {n₁ n₂ : ℕ}
    (B₁ : GraphBundle.{u, v, w₁} Γ (boxPower n₁ F))
    (B₂ : GraphBundle.{u, v, w₂} Γ (boxPower n₂ F)) :
    ofBundle n₁ B₁ = ofBundle n₂ B₂ ↔ BundleEquiv B₁.total B₁.proj B₂.total B₂.proj := by
  rw [ofBundle_def, ofBundle_def, mk_eq_mk_iff]
  exact ⟨fun h ↦ (PowerBundle.bundleEquiv_ofGraphBundle n₁ B₁).symm.trans
      (h.trans (PowerBundle.bundleEquiv_ofGraphBundle n₂ B₂)),
    fun h ↦ (PowerBundle.bundleEquiv_ofGraphBundle n₁ B₁).trans
      (h.trans (PowerBundle.bundleEquiv_ofGraphBundle n₂ B₂).symm)⟩

@[simp] theorem ofBundle_toGraphBundle (B : PowerBundle Γ F) :
    ofBundle B.rank B.toGraphBundle = mk B := by
  rw [ofBundle_def, mk_eq_mk_iff]
  exact PowerBundle.bundleEquiv_ofGraphBundle B.rank B.toGraphBundle

end Core
end BundleMonoid

/-- Additive commutative monoid structure on `BundleMonoid Γ F`, with zero `[trivZero Γ F]`
(bundle-equivalent to `(Γ, WeakHom.id Γ)`) and addition induced by `subdirectGraph`. -/
instance instAddCommMonoidBundleMonoid {V_Γ : Type u} (Γ : SimpleGraph V_Γ)
    {V_F : Type v} (F : SimpleGraph V_F) : AddCommMonoid (BundleMonoid Γ F) :=
  let zInst : Zero (BundleMonoid Γ F) := ⟨BundleMonoid.mk (PowerBundle.trivZero Γ F)⟩
  let aInst : Add (BundleMonoid Γ F) :=
    ⟨Quotient.lift₂ (fun B₁ B₂ ↦ BundleMonoid.mk (B₁.add B₂))
      fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (BundleEquiv.subdirectProd h₁ h₂)⟩
  { zero := zInst.zero, add := aInst.add
    add_assoc := BundleMonoid.ind₃ fun B₁ B₂ B₃ ↦ BundleMonoid.mk_eq_mk_iff.mpr
      (subdirect_assoc_bundleEquiv B₁.total B₁.proj B₂.total B₂.proj B₃.total B₃.proj)
    zero_add := BundleMonoid.ind fun B ↦ BundleMonoid.mk_eq_mk_iff.mpr
      ((BundleEquiv.subdirectProd (triv_boxPower_zero_bundleEquiv Γ F)
        (BundleEquiv.refl B.total B.proj)).trans (subdirect_id_left_bundleEquiv B.total B.proj))
    add_zero := BundleMonoid.ind fun B ↦ BundleMonoid.mk_eq_mk_iff.mpr
      ((BundleEquiv.subdirectProd (BundleEquiv.refl B.total B.proj)
        (triv_boxPower_zero_bundleEquiv Γ F)).trans (subdirect_id_right_bundleEquiv B.total B.proj))
    nsmul := @nsmulRec _ zInst aInst
    add_comm := BundleMonoid.ind₂ fun B₁ B₂ ↦ BundleMonoid.mk_eq_mk_iff.mpr
      (subdirect_comm_bundleEquiv B₁.total B₁.proj B₂.total B₂.proj) }

namespace BundleMonoid
section AlgebraicAPI
variable {V_Γ : Type u} {Γ : SimpleGraph V_Γ} {V_F : Type v} {F : SimpleGraph V_F}

@[simp] theorem mk_trivZero : mk (PowerBundle.trivZero Γ F) = (0 : BundleMonoid Γ F) := rfl
@[simp, grind =] theorem mk_add (B₁ B₂ : PowerBundle Γ F) : mk (B₁.add B₂) = mk B₁ + mk B₂ := rfl

/-- The identity graph bundle `(Γ, WeakHom.id Γ, Γ)` represents `0` in `BundleMonoid Γ F`. -/
theorem ofBundle_id_eq_zero :
    ofBundle 0 ⟨Γ, WeakHom.id Γ, isGraphBundle_boxPower_zero_id Γ F⟩ = (0 : BundleMonoid Γ F) := by
  rw [ofBundle_def, ← mk_trivZero, mk_eq_mk_iff]
  exact (PowerBundle.bundleEquiv_ofGraphBundle 0 _).trans (triv_boxPower_zero_bundleEquiv Γ F).symm

/-- Addition of `ofBundle` classes in `BundleMonoid Γ F` corresponds to `subdirectGraph`. -/
theorem ofBundle_add (m n : ℕ)
    (B₁ : GraphBundle.{u, v, w₁} Γ (boxPower m F))
    (B₂ : GraphBundle.{u, v, w₂} Γ (boxPower n F)) :
    ofBundle m B₁ + ofBundle n B₂ =
      ofBundle (m + n) ⟨subdirectGraph B₁.total B₁.proj B₂.total B₂.proj,
        subdirectProj B₁.proj B₂.proj,
        (isGraphBundle_subdirectGraph B₁.isGraphBundle B₂.isGraphBundle).congr_fiber
          (boxPowerAddIso F m n)⟩ := by
  let B₁₂ : GraphBundle Γ (boxPower (m + n) F) :=
    ⟨subdirectGraph B₁.total B₁.proj B₂.total B₂.proj, subdirectProj B₁.proj B₂.proj,
      (isGraphBundle_subdirectGraph B₁.isGraphBundle B₂.isGraphBundle).congr_fiber
        (boxPowerAddIso F m n)⟩
  change ofBundle m B₁ + ofBundle n B₂ = ofBundle (m + n) B₁₂
  rw [ofBundle_def, ofBundle_def, ← mk_add, ofBundle_def, mk_eq_mk_iff]
  exact (BundleEquiv.subdirectProd (PowerBundle.bundleEquiv_ofGraphBundle m B₁)
    (PowerBundle.bundleEquiv_ofGraphBundle n B₂)).trans
      (PowerBundle.bundleEquiv_ofGraphBundle (m + n) B₁₂).symm

end AlgebraicAPI
end BundleMonoid

/-- The **network $K$-theory group** $K_0(\Gamma, F)$ of a base graph `Γ` with respect to a fiber
graph `F`, defined as the Grothendieck group `Algebra.GrothendieckAddGroup (BundleMonoid Γ F)`. -/
def NetworkK0 {V_Γ : Type u} (Γ : SimpleGraph V_Γ) {V_F : Type v} (F : SimpleGraph V_F) :
    Type (max u v + 1) := Algebra.GrothendieckAddGroup (BundleMonoid Γ F)

/-- Definitional expansion of `NetworkK0`. -/
theorem NetworkK0_def {V_Γ : Type u} (Γ : SimpleGraph V_Γ) {V_F : Type v} (F : SimpleGraph V_F) :
    NetworkK0 Γ F = Algebra.GrothendieckAddGroup (BundleMonoid Γ F) := rfl

/-- Additive commutative group structure on `NetworkK0 Γ F` from `Algebra.GrothendieckAddGroup`. -/
instance instAddCommGroupNetworkK0 {V_Γ : Type u} (Γ : SimpleGraph V_Γ)
    {V_F : Type v} (F : SimpleGraph V_F) : AddCommGroup (NetworkK0 Γ F) :=
  inferInstanceAs (AddCommGroup (Algebra.GrothendieckAddGroup (BundleMonoid Γ F)))

namespace NetworkK0
section Core
variable {V_Γ : Type u} {Γ : SimpleGraph V_Γ} {V_F : Type v} {F : SimpleGraph V_F}

/-- Canonical additive monoid homomorphism from `BundleMonoid Γ F` into `NetworkK0 Γ F`. -/
def ofMonoid : BundleMonoid Γ F →+ NetworkK0 Γ F := Algebra.GrothendieckAddGroup.of
/-- Definitional expansion of `NetworkK0.ofMonoid`. -/
theorem ofMonoid_def :
    (ofMonoid : BundleMonoid Γ F →+ NetworkK0 Γ F) = Algebra.GrothendieckAddGroup.of := rfl

/-- Universal lift `(BundleMonoid Γ F →+ G) ≃ (NetworkK0 Γ F →+ G)` across `NetworkK0.ofMonoid`. -/
noncomputable def lift {G : Type*} [AddCommGroup G] :
    (BundleMonoid Γ F →+ G) ≃ (NetworkK0 Γ F →+ G) := Algebra.GrothendieckAddGroup.lift

@[simp] theorem lift_ofMonoid {G : Type*} [AddCommGroup G] (φ : BundleMonoid Γ F →+ G)
    (x : BundleMonoid Γ F) : lift φ (ofMonoid x) = φ x :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.left_inv φ) x

@[simp] theorem lift_comp_ofMonoid {G : Type*} [AddCommGroup G] (φ : BundleMonoid Γ F →+ G) :
    (lift φ).comp ofMonoid = φ := Algebra.GrothendieckAddGroup.lift.left_inv φ

/-- Two group homomorphisms out of `NetworkK0 Γ F` agree iff they agree on `NetworkK0.ofMonoid`. -/
theorem hom_ext {G : Type*} [AddCommGroup G] {ψ₁ ψ₂ : NetworkK0 Γ F →+ G}
    (h : ψ₁.comp ofMonoid = ψ₂.comp ofMonoid) : ψ₁ = ψ₂ :=
  Algebra.GrothendieckAddGroup.lift.symm.injective h

/-- Class `[B]` in `NetworkK0 Γ F` of a `PowerBundle Γ F`. -/
def mk (B : PowerBundle Γ F) : NetworkK0 Γ F := ofMonoid (BundleMonoid.mk B)
/-- Definitional expansion of `NetworkK0.mk`. -/
theorem mk_def (B : PowerBundle Γ F) : mk B = ofMonoid (BundleMonoid.mk B) := rfl
@[simp] theorem mk_trivZero : mk (PowerBundle.trivZero Γ F) = (0 : NetworkK0 Γ F) :=
  map_zero ofMonoid
@[simp, grind =] theorem mk_add (B₁ B₂ : PowerBundle Γ F) :
    mk (B₁.add B₂) = mk B₁ + mk B₂ := map_add ofMonoid (BundleMonoid.mk B₁) (BundleMonoid.mk B₂)

/-- Bundle-equivalent `PowerBundle`s have equal classes in `NetworkK0 Γ F`. -/
theorem mk_eq_of_bundleEquiv {B₁ B₂ : PowerBundle Γ F}
    (h : BundleEquiv B₁.total B₁.proj B₂.total B₂.proj) : mk B₁ = mk B₂ :=
  congrArg ofMonoid (BundleMonoid.mk_eq_mk_iff.mpr h)

/-- Class in `NetworkK0 Γ F` of an arbitrary-universe `GraphBundle.{u, v, w} Γ (boxPower n F)`. -/
noncomputable def ofBundle (n : ℕ) (B : GraphBundle.{u, v, w} Γ (boxPower n F)) :
    NetworkK0 Γ F := ofMonoid (BundleMonoid.ofBundle n B)
/-- Definitional expansion of `NetworkK0.ofBundle`. -/
theorem ofBundle_def (n : ℕ) (B : GraphBundle.{u, v, w} Γ (boxPower n F)) :
    ofBundle n B = ofMonoid (BundleMonoid.ofBundle n B) := rfl

/-- Bundle-equivalent `GraphBundle`s across universes have equal classes in `NetworkK0`. -/
theorem ofBundle_eq_of_bundleEquiv {n₁ n₂ : ℕ}
    {B₁ : GraphBundle.{u, v, w₁} Γ (boxPower n₁ F)}
    {B₂ : GraphBundle.{u, v, w₂} Γ (boxPower n₂ F)}
    (h : BundleEquiv B₁.total B₁.proj B₂.total B₂.proj) : ofBundle n₁ B₁ = ofBundle n₂ B₂ :=
  congrArg ofMonoid ((BundleMonoid.ofBundle_eq_iff B₁ B₂).mpr h)

/-- Every element of `NetworkK0 Γ F` can be written as a formal difference `mk B₁ - mk B₂`. -/
theorem exists_mk_sub_mk (z : NetworkK0 Γ F) :
    ∃ B₁ B₂ : PowerBundle Γ F, z = mk B₁ - mk B₂ := by
  change ∃ B₁ B₂ : PowerBundle Γ F,
    (z : Algebra.GrothendieckAddGroup (BundleMonoid Γ F)) =
      Algebra.GrothendieckAddGroup.of (BundleMonoid.mk B₁) -
        Algebra.GrothendieckAddGroup.of (BundleMonoid.mk B₂)
  refine AddLocalization.ind (fun p ↦ ?_) z
  obtain ⟨B₁, hB₁⟩ := Quotient.exists_rep p.1; obtain ⟨B₂, hB₂⟩ := Quotient.exists_rep p.2.1
  refine ⟨B₁, B₂, ?_⟩
  change AddLocalization.mk p.1 p.2 =
    Algebra.GrothendieckAddGroup.of (BundleMonoid.mk B₁) -
      Algebra.GrothendieckAddGroup.of (BundleMonoid.mk B₂)
  have h1 : BundleMonoid.mk B₁ = p.1 := hB₁; have h2 : BundleMonoid.mk B₂ = p.2.1 := hB₂
  rw [h1, h2]; simp [Algebra.GrothendieckAddGroup.of, ← AddLocalization.mk_zero_eq_addMonoidOf_mk]

end Core
end NetworkK0
end BundleMonoidAndK0

/-! ### 4. Contravariant Functoriality under Weak Graph Morphisms -/

section Functoriality

variable {V_Γ₁ : Type u₁} {V_Γ₂ : Type u₂} {V_Γ₃ : Type u₃} {V_F : Type v}
  {Γ₁ : SimpleGraph V_Γ₁} {Γ₂ : SimpleGraph V_Γ₂} {Γ₃ : SimpleGraph V_Γ₃}

/-- Pullback of `B : PowerBundle Γ₂ F` along `f : WeakHom Γ₁ Γ₂`, reindexed into `PowerBundle Γ₁ F`.
-/
noncomputable def PowerBundle.pullback {F : SimpleGraph V_F} (f : WeakHom Γ₁ Γ₂)
    (B : PowerBundle Γ₂ F) : PowerBundle Γ₁ F :=
  PowerBundle.ofGraphBundle B.rank (B.toGraphBundle.pullback f)

@[simp, grind =] theorem PowerBundle.pullback_rank {F : SimpleGraph V_F} (f : WeakHom Γ₁ Γ₂)
    (B : PowerBundle Γ₂ F) : (B.pullback f).rank = B.rank := rfl

/-- `B.pullback f` is bundle-equivalent to `(pullbackGraph f B.total B.proj, pullbackProj ...)`. -/
theorem PowerBundle.bundleEquiv_pullback {F : SimpleGraph V_F} (f : WeakHom Γ₁ Γ₂)
    (B : PowerBundle Γ₂ F) :
    BundleEquiv (B.pullback f).total (B.pullback f).proj
      (pullbackGraph f B.total B.proj) (pullbackProj f B.total B.proj) :=
  PowerBundle.bundleEquiv_ofGraphBundle B.rank (B.toGraphBundle.pullback f)

/-- Contravariant pullback additive monoid homomorphism on `BundleMonoid` along `f`. -/
noncomputable def BundleMonoid.pullbackHom (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂) :
    BundleMonoid Γ₂ F →+ BundleMonoid Γ₁ F where
  toFun := Quotient.lift (fun B ↦ BundleMonoid.mk (B.pullback f)) fun B₁ B₂ h ↦
    BundleMonoid.mk_eq_mk_iff.mpr ((B₁.bundleEquiv_pullback f).trans
      ((BundleEquiv.pullback h f).trans (B₂.bundleEquiv_pullback f).symm))
  map_zero' := BundleMonoid.mk_eq_mk_iff.mpr
    (((PowerBundle.trivZero Γ₂ F).bundleEquiv_pullback f).trans
      (isTrivialBundle_pullback_triv f (boxPower 0 F)))
  map_add' := BundleMonoid.ind₂ fun B₁ B₂ ↦ BundleMonoid.mk_eq_mk_iff.mpr
    ((((B₁.add B₂).bundleEquiv_pullback f).trans
      (pullback_subdirect_bundleEquiv f B₁.total B₁.proj B₂.total B₂.proj)).trans
      (BundleEquiv.subdirectProd (B₁.bundleEquiv_pullback f).symm
        (B₂.bundleEquiv_pullback f).symm))

@[simp, grind =] theorem BundleMonoid.pullbackHom_mk (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂)
    (B : PowerBundle Γ₂ F) :
    BundleMonoid.pullbackHom F f (BundleMonoid.mk B) = BundleMonoid.mk (B.pullback f) := rfl

@[simp, grind =] theorem BundleMonoid.pullbackHom_ofBundle (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂)
    (n : ℕ) (B : GraphBundle.{u₂, v, w} Γ₂ (boxPower n F)) :
    BundleMonoid.pullbackHom F f (BundleMonoid.ofBundle n B) =
      BundleMonoid.ofBundle n (B.pullback f) := by
  rw [BundleMonoid.ofBundle_def, BundleMonoid.pullbackHom_mk, BundleMonoid.ofBundle_def,
    BundleMonoid.mk_eq_mk_iff]
  exact (((PowerBundle.ofGraphBundle n B).bundleEquiv_pullback f).trans
    (BundleEquiv.pullback (PowerBundle.bundleEquiv_ofGraphBundle n B) f)).trans
    (PowerBundle.bundleEquiv_ofGraphBundle n (B.pullback f)).symm

@[simp] theorem BundleMonoid.pullbackHom_id {V_Γ : Type u} {Γ : SimpleGraph V_Γ}
    (F : SimpleGraph V_F) :
    BundleMonoid.pullbackHom F (WeakHom.id Γ) = AddMonoidHom.id (BundleMonoid Γ F) := by
  ext x; apply BundleMonoid.ind (motive := fun x ↦ _) _ x; intro B
  rw [BundleMonoid.pullbackHom_mk, AddMonoidHom.id_apply, BundleMonoid.mk_eq_mk_iff]
  exact (B.bundleEquiv_pullback (WeakHom.id Γ)).trans (pullback_id_bundleEquiv B.total B.proj)

/-- Contravariant composition law for `BundleMonoid.pullbackHom`. -/
theorem BundleMonoid.pullbackHom_comp (F : SimpleGraph V_F)
    (f : WeakHom Γ₁ Γ₂) (g : WeakHom Γ₂ Γ₃) :
    BundleMonoid.pullbackHom F (g.comp f) =
      (BundleMonoid.pullbackHom F f).comp (BundleMonoid.pullbackHom F g) := by
  ext x; apply BundleMonoid.ind (motive := fun x ↦ _) _ x; intro B
  rw [AddMonoidHom.comp_apply, BundleMonoid.pullbackHom_mk, BundleMonoid.pullbackHom_mk,
    BundleMonoid.pullbackHom_mk, BundleMonoid.mk_eq_mk_iff]
  exact (B.bundleEquiv_pullback (g.comp f)).trans
    ((pullback_comp_bundleEquiv f g B.total B.proj).symm.trans
      ((BundleEquiv.pullback (B.bundleEquiv_pullback g).symm f).trans
        ((B.pullback g).bundleEquiv_pullback f).symm))

/-- Contravariant group homomorphism `K_0(f) : NetworkK0 Γ₂ F →+ NetworkK0 Γ₁ F` induced on
network $K$-theory by a weak graph morphism `f : WeakHom Γ₁ Γ₂`. -/
noncomputable def networkK0Map (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂) :
    NetworkK0 Γ₂ F →+ NetworkK0 Γ₁ F :=
  NetworkK0.lift (NetworkK0.ofMonoid.comp (BundleMonoid.pullbackHom F f))

/-- Definitional expansion of `networkK0Map`. -/
theorem networkK0Map_def (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂) :
    networkK0Map F f = NetworkK0.lift (NetworkK0.ofMonoid.comp (BundleMonoid.pullbackHom F f)) :=
  rfl

@[simp, grind =] theorem networkK0Map_ofMonoid (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂)
    (x : BundleMonoid Γ₂ F) : networkK0Map F f (NetworkK0.ofMonoid x) =
      NetworkK0.ofMonoid (BundleMonoid.pullbackHom F f x) := NetworkK0.lift_ofMonoid _ x

@[simp, grind =] theorem networkK0Map_mk (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂)
    (B : PowerBundle Γ₂ F) : networkK0Map F f (NetworkK0.mk B) = NetworkK0.mk (B.pullback f) :=
  networkK0Map_ofMonoid F f (BundleMonoid.mk B)

@[simp, grind =] theorem networkK0Map_ofBundle (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂) (n : ℕ)
    (B : GraphBundle.{u₂, v, w} Γ₂ (boxPower n F)) :
    networkK0Map F f (NetworkK0.ofBundle n B) = NetworkK0.ofBundle n (B.pullback f) := by
  rw [NetworkK0.ofBundle_def, networkK0Map_ofMonoid, BundleMonoid.pullbackHom_ofBundle,
    NetworkK0.ofBundle_def]

/-- Explicit difference evaluation `K_0(f)([X] - [Y]) = [f^* X] - [f^* Y]` on `NetworkK0`. -/
theorem networkK0Map_mk_sub_mk (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂)
    (B₁ B₂ : PowerBundle Γ₂ F) :
    networkK0Map F f (NetworkK0.mk B₁ - NetworkK0.mk B₂) =
      NetworkK0.mk (B₁.pullback f) - NetworkK0.mk (B₂.pullback f) := by
  rw [map_sub, networkK0Map_mk, networkK0Map_mk]

/-- Identity functoriality of network $K$-theory: `K_0(id_Γ) = id_{K_0(Γ, F)}`. -/
@[simp] theorem networkK0Map_id {V_Γ : Type u} {Γ : SimpleGraph V_Γ} (F : SimpleGraph V_F) :
    networkK0Map F (WeakHom.id Γ) = AddMonoidHom.id (NetworkK0 Γ F) := by
  apply NetworkK0.hom_ext; ext x; simp

/-- Composition contravariance of network $K$-theory: `K_0(g ∘ f) = K_0(f) ∘ K_0(g)`. -/
theorem networkK0Map_comp (F : SimpleGraph V_F) (f : WeakHom Γ₁ Γ₂) (g : WeakHom Γ₂ Γ₃) :
    networkK0Map F (g.comp f) = (networkK0Map F f).comp (networkK0Map F g) := by
  apply NetworkK0.hom_ext; ext x; simp [BundleMonoid.pullbackHom_comp]

end Functoriality

end Papers.arxiv_2507_14530
