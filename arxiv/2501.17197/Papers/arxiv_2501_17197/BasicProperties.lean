module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morton E. Harris, "A Classification of the
   Isomorphism Types of Indecomposable and Simple Modules that Refines the Green Theory in
   Finite Group Modular Representation Theory", arXiv:2501.17197 (v5),
   https://arxiv.org/abs/2501.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17197.Defs
public import Papers.arxiv_2501_17197.Descent
public import Papers.arxiv_2501_17197.GaloisDecomp

/-!
# Basic Properties (2)–(8), Proposition 1, and Proposition 3

This module formalizes Properties (2)–(8), Proposition 1, and Proposition 3 of Morton E. Harris,
*A Classification of the Isomorphism Types of Indecomposable and Simple Modules that Refines the
Green Theory in Finite Group Modular Representation Theory* (`arXiv:2501.17197v5`):

- **Property (2)** (`uparrow_iff_retract_res`): for `(K, V), (L, U) ∈ FI(Ω(G))` with `K ≤ L`,
  `(K, V) ↑ (L, U)` if and only if `V ∣ Res_K^L(U)`.
- **Property (3)** (`eSet_nonempty`): `ℰ(W)` is nonempty.
- **Property (4)** (`exists_iso_biproduct_res_of_mem_eSet`): for `(K, V) ∈ ℰ(W)`, `Res_F^K(V) ≅ sW`
  for some positive integer `s`.
- **Property (5)** (`autTwist_mem_eSet`, `exists_autTwist_eq_of_mem_eSet`,
  `property5_eSet_fiber_eq_autOrbit`): for `(K, V) ∈ ℰ(W)`, the `K`-fiber of `ℰ(W)` is precisely the
  `Aut(K)`-orbit `{(K, V^σ) | σ ∈ Aut(K)}`.
- **Property (6)** (`mem_eSet_iff_of_uparrow`): if `(K, V) ↑ (L, U)` in `FI(Ω(G))`, then
  `(K, V) ∈ ℰ(W) ↔ (L, U) ∈ ℰ(W)`.
- **Property (7)** (`vertex_of_mem_eSet`, `exists_source_retract_baseChange_of_mem_eSet`,
  `greenCorrespondent_retract_baseChange_of_mem_eSet`, `property7_of_mem_eSet`): preservation of
  Green vertex, source divisibility under base change, and Green correspondent divisibility under
  base change for `(K, V) ∈ ℰ(W)`.
- **Property (8)** (`tfae_simple_eSet`): equivalence of simplicity of `W`, existence of a simple
  element of `ℰ(W)`, and simplicity of every element of `ℰ(W)`.
- **Proposition 1** (`proposition1_greenCorrespondent_source`, `greenCorrOfESet`,
  `proposition1_greenCorrespondence_bijective`): `Gr_G^H(W)` has vertex-source `(Q, 𝒲)` and
  `Gr_G^H` induces a bijection `ℰ(W) → ℰ(Gr_G^H(W))`.
- **Proposition 3** (`retract_of_retract_baseChange_of_isAlgebraic`,
  `proposition3_component_descent_rep`, `proposition3_component_descent`): algebraic Noether–Deuring
  and descent of components of `W ⊗_F J` to `(K, V) ∈ ℰ(W)` with `K ≤ J` and `V ⊗_K J ≅ X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct Pointwise

namespace Papers.arxiv_2501_17197

universe u

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-! ### Auxiliary lemmas on scalar restriction, base change, and prime-subfield automorphisms -/

section Aux

/-- Iterated scalar restriction `Res_K^L (Res_L^M U) ≅ Res_K^M U` for a tower of fields. -/
def repRestrictScalarsCompIso {K L M G : Type u} [Field K] [Field L] [Field M] [Group G]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M] (U : Rep.{u} M G) :
    (repRestrictScalars K).obj ((repRestrictScalars L).obj U) ≅ (repRestrictScalars K).obj U :=
  Rep.mkIso
    { toFun := fun x ↦ ⟨x.val.val⟩
      invFun := fun x ↦ ⟨⟨x.val⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun k x ↦ ResCarrier.ext (by
        change algebraMap L M (algebraMap K L k) • x.val.val = algebraMap K M k • x.val.val
        rw [← IsScalarTower.algebraMap_apply K L M])
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }

/-- Scalar restriction reflects `IsZero`. -/
theorem not_isZero_repRestrictScalars {K L G : Type u} [Field K] [Field L] [Group G]
    [Algebra K L] {U : Rep.{u} L G} (hU : ¬ IsZero U) :
    ¬ IsZero ((repRestrictScalars K).obj U) := by
  intro hZ
  apply hU
  rw [Rep.isZero_iff] at hZ ⊢
  obtain ⟨hSub⟩ := hZ
  exact ⟨fun x y ↦ congrArg ResCarrier.val (hSub ⟨x⟩ ⟨y⟩)⟩

/-- Base change over a field extension reflects `IsZero`. -/
theorem not_isZero_repBaseChange {K L G : Type u} [Field K] [Field L] [Group G]
    [Algebra K L] {V : Rep.{u} K G} (hV : ¬ IsZero V) :
    ¬ IsZero ((repBaseChange L).obj V) := by
  intro hZ
  apply hV
  have h10 : (repBaseChange L).map (𝟙 V) = (repBaseChange L).map (0 : V ⟶ V) :=
    hZ.eq_of_src _ _
  have hId0 : (𝟙 V : V ⟶ V) = 0 := repBaseChange_map_injective h10
  exact ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ by rw [← Category.id_comp f, hId0, zero_comp]; rfl⟩⟩,
    fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ by rw [← Category.comp_id f, hId0, comp_zero]; rfl⟩⟩⟩

/-- Every ring automorphism of a subfield `K ≤ Φ` fixes the prime subfield `primeSubfield Φ`
pointwise, giving a canonical equivalence `(K ≃+* K) ≃ (K ≃ₐ[primeSubfield Φ] K)`. -/
def ringEquivToPrimeSubfieldAlgEquiv {Φ : Type u} [Field Φ] (K : Subfield Φ) :
    let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
    (K ≃+* K) ≃ (K ≃ₐ[primeSubfield Φ] K) := by
  let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
  have hfix (σ : K ≃+* K) (a : primeSubfield Φ) :
      σ (algebraMap (primeSubfield Φ) K a) = algebraMap (primeSubfield Φ) K a := by
    let S : Subfield Φ :=
      { carrier := { x : Φ | ∃ hx : x ∈ K, (σ ⟨x, hx⟩ : Φ) = x }
        zero_mem' := ⟨K.zero_mem, by simp [show (⟨0, K.zero_mem⟩ : K) = 0 from rfl]⟩
        one_mem' := ⟨K.one_mem, by simp [show (⟨1, K.one_mem⟩ : K) = 1 from rfl]⟩
        add_mem' := by
          rintro a b ⟨ha, hσa⟩ ⟨hb, hσb⟩
          refine ⟨K.add_mem ha hb, ?_⟩
          have h := congrArg Subtype.val (map_add σ ⟨a, ha⟩ ⟨b, hb⟩)
          simpa [hσa, hσb] using h
        neg_mem' := by
          rintro a ⟨ha, hσa⟩
          refine ⟨K.neg_mem ha, ?_⟩
          have hneg : (⟨-a, K.neg_mem ha⟩ : K) = -⟨a, ha⟩ := rfl
          rw [hneg, map_neg]
          exact congrArg Neg.neg hσa
        mul_mem' := by
          rintro a b ⟨ha, hσa⟩ ⟨hb, hσb⟩
          refine ⟨K.mul_mem ha hb, ?_⟩
          have h := congrArg Subtype.val (map_mul σ ⟨a, ha⟩ ⟨b, hb⟩)
          simpa [hσa, hσb] using h
        inv_mem' := by
          rintro a ⟨ha, hσa⟩
          refine ⟨K.inv_mem ha, ?_⟩
          have hinv : (⟨a⁻¹, K.inv_mem ha⟩ : K) = (⟨a, ha⟩ : K)⁻¹ := rfl
          rw [hinv, map_inv₀]
          exact congrArg Inv.inv hσa }
    obtain ⟨hx, hσx⟩ := (bot_le : primeSubfield Φ ≤ S) a.2
    exact Subtype.ext hσx
  exact
    { toFun := fun σ ↦
        { σ with commutes' := fun a ↦ hfix σ a }
      invFun := fun σ ↦ σ.toRingEquiv
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma retract_or_retract_of_retract_biprod_aux {k H : Type u} [Field k] [Group H]
    {X A B : Rep.{u} k H} [IsLocalRing (End X)] (r : Retract X (A ⊞ B)) :
    Nonempty (Retract X A) ∨ Nonempty (Retract X B) := by
  let fam : Bool → Rep.{u} k H := fun b ↦ if b then A else B
  let e : A ⊞ B ≅ biproduct fam :=
    { hom := biproduct.lift fun | true => biprod.fst | false => biprod.snd
      inv := biproduct.desc fun | true => biprod.inl | false => biprod.inr
      hom_inv_id := by
        refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_ <;>
          simp [fam, biproduct.lift_desc]
      inv_hom_id := by
        refine biproduct.hom_ext' _ _ fun b₁ ↦ biproduct.hom_ext _ _ fun b₂ ↦ ?_
        cases b₁ <;> cases b₂ <;> simp [fam] }
  obtain ⟨b, hb⟩ := Rep.exists_retract_of_retract_biproduct (r.trans (Retract.ofIso e))
  cases b with
  | true => exact Or.inl hb
  | false => exact Or.inr hb

/-- Dual of `retract_baseChange_greenCorrespondent`: if `Y_H ∣ L ⊗[K] V_H` and `(V, V_H)`,
`(Y, Y_H)` are Green correspondents at `H = N_G(Q)`, then `Y ∣ L ⊗[K] V`. -/
theorem retract_baseChange_greenCorrespondent_inv {K L G : Type u} [Field K] [Field L]
    [Group G] [Finite G] [Algebra K L] {Q : Subgroup G}
    {V : Rep.{u} K G} [Module.Finite K V]
    {V_H : Rep.{u} K (Subgroup.normalizer (Q : Set G))} [Module.Finite K V_H]
    {Y : Rep.{u} L G} [Module.Finite L Y]
    {Y_H : Rep.{u} L (Subgroup.normalizer (Q : Set G))}
    (hV : Rep.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) V V_H)
    (hY : Rep.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) Y Y_H)
    (hRet : Nonempty (Retract Y_H ((repBaseChange L).obj V_H))) :
    Nonempty (Retract Y ((repBaseChange L).obj V)) := by
  let H := Subgroup.normalizer (Q : Set G)
  have hHN : Subgroup.normalizer (Q : Set G) ≤ H := le_rfl
  obtain ⟨rYHVH⟩ := hRet
  obtain ⟨V₀, X₀, _, hX₀_fin, ⟨eIndV⟩, hCorr₀, hX₀_vtx⟩ :=
    Rep.exists_greenCorrespondent_ind hHN hV.isGreenVertex_right
  obtain ⟨eV⟩ := hV.nonempty_iso_left hHN hCorr₀
  let eIndVH : Rep.ind H.subtype V_H ≅ V ⊞ X₀ :=
    eIndV ≪≫ biprod.mapIso eV.symm (Iso.refl X₀)
  have _ : PreservesBinaryBiproducts (repBaseChange (K := K) (G := G) L) :=
    preservesBinaryBiproducts_of_preservesBiproducts (repBaseChange L)
  let eIndBC : Rep.ind H.subtype ((repBaseChange L).obj V_H) ≅
      (repBaseChange L).obj V ⊞ (repBaseChange L).obj X₀ :=
    repBaseChangeIndIso H.subtype V_H ≪≫
      (repBaseChange L).mapIso eIndVH ≪≫
      (repBaseChange L).mapBiprod V X₀
  obtain ⟨rY_indYH⟩ := hY.nonempty_retract_ind hHN
  have _ : IsLocalRing (End Y) := (Rep.indecomposable_iff_isLocalRing_end_of_field Y).mp
    hY.isGreenVertex_left.indecomposable
  let rSplit : Retract Y ((repBaseChange L).obj V ⊞ (repBaseChange L).obj X₀) :=
    (rY_indYH.trans (rYHVH.map (Rep.indFunctor L H.subtype))).trans (Retract.ofIso eIndBC)
  rcases retract_or_retract_of_retract_biprod_aux rSplit with hRetV | hRetX₀
  · exact hRetV
  · exfalso
    obtain ⟨rRetX₀⟩ := hRetX₀
    obtain ⟨m, B, hB_ind, _, _, ⟨eX₀⟩⟩ := Rep.exists_indecomposable_iso_biproduct_of_field X₀
    have _ : PreservesBiproductsOfShape (Fin m) (repBaseChange (K := K) (G := G) L) :=
      inferInstance
    let eBCX₀ : (repBaseChange L).obj X₀ ≅
        biproduct (fun i : Fin m ↦ (repBaseChange L).obj (B i)) :=
      (repBaseChange L).mapIso eX₀ ≪≫ (repBaseChange L).mapBiproduct B
    obtain ⟨i, ⟨rY_Bi⟩⟩ := Rep.exists_retract_of_retract_biproduct
      (rRetX₀.trans (Retract.ofIso eBCX₀))
    obtain ⟨P_i, hPi_vtx, _, hcard_lt⟩ := hX₀_vtx (B i) (hB_ind i)
      ⟨⟨biproduct.ι B i ≫ eX₀.inv, eX₀.hom ≫ biproduct.π B i, by simp⟩⟩
    have hBCBi_rel : ((repBaseChange L).obj (B i)).IsRelProjective P_i :=
      isRelProjective_repBaseChange hPi_vtx.isRelProjective
    have hY_rel : Y.IsRelProjective P_i :=
      hBCBi_rel.of_retract rY_Bi.i rY_Bi.r rY_Bi.retract
    have hQsubPi := hY.isGreenVertex_left.isSubconjugate_of_isRelProjective_of_field hY_rel
    exact (Nat.not_lt_of_ge hQsubPi.card_le) hcard_lt

end Aux

/-! ### Properties (2)–(8) -/

section Properties2To8

variable {Φ G : Type u} [Field Φ] [Group G]

/-- General form of Property (4): if `(K, V) ↑ (L, U)` in `FI(Ω(G))`, then `Res_K^L(U) ≅ sV`
for some positive integer `s`. -/
theorem exists_iso_biproduct_res_of_uparrow {x y : IΩ Φ G} (hy : y ∈ FIΩ Φ G)
    (hxy : Uparrow x y) :
    ∃ (hKL : x.1 ≤ y.1) (s : ℕ), 0 < s ∧
      let _ : Algebra x.1 y.1 := (Subfield.inclusion hKL).toAlgebra
      Nonempty ((repRestrictScalars x.1).obj y.2.rep ≅ biproduct (fun _ : Fin s ↦ x.2.rep)) := by
  obtain ⟨hKL, ⟨r⟩⟩ := hxy
  have _ : Finite y.1 := hy
  let _ : Algebra x.1 y.1 := (Subfield.inclusion hKL).toAlgebra
  have _ : FiniteDimensional x.1 y.1 := finiteDimensional_of_finite_subfields hKL
  have hResRet : Retract ((repRestrictScalars x.1).obj y.2.rep)
      (biproduct (fun _ : Fin (Module.finrank x.1 y.1) ↦ x.2.rep)) :=
    (retract_repRestrictScalars r).trans (Retract.ofIso (repRestrictScalarsBaseChangeIso x.2.rep))
  have hy0 : ¬ IsZero ((repRestrictScalars x.1).obj y.2.rep) :=
    not_isZero_repRestrictScalars y.2.indecomposable_rep.1
  obtain ⟨s, hs, hIso⟩ :=
    exists_iso_biproduct_const_of_retract x.2.indecomposable_rep hy0 hResRet
  exact ⟨hKL, s, hs, hIso⟩

/-- **Property (2)** of Harris (`arXiv:2501.17197v5`): if `(K, V), (L, U) ∈ FI(Ω(G))` with
`K ≤ L`, then `(K, V) ↑ (L, U)` if and only if `V ∣ Res_K^L(U)` in `Rep K G`. -/
theorem uparrow_iff_retract_res {x y : IΩ Φ G} (hx : x ∈ FIΩ Φ G) (hy : y ∈ FIΩ Φ G)
    (hKL : x.1 ≤ y.1) :
    Uparrow x y ↔
      let _ : Algebra x.1 y.1 := (Subfield.inclusion hKL).toAlgebra
      Nonempty (Retract x.2.rep ((repRestrictScalars x.1).obj y.2.rep)) := by
  have _ : Finite x.1 := hx
  have _ : Finite y.1 := hy
  let _ : Algebra x.1 y.1 := (Subfield.inclusion hKL).toAlgebra
  have _ : FiniteDimensional x.1 y.1 := finiteDimensional_of_finite_subfields hKL
  have _ : IsGalois x.1 y.1 := isGalois_of_finite_subfields hKL
  constructor
  · intro hxy
    obtain ⟨_, s, hs, ⟨e⟩⟩ := exists_iso_biproduct_res_of_uparrow hy hxy
    let i0 : Fin s := ⟨0, hs⟩
    exact ⟨⟨biproduct.ι (fun _ : Fin s ↦ x.2.rep) i0 ≫ e.inv,
      e.hom ≫ biproduct.π (fun _ : Fin s ↦ x.2.rep) i0, by simp⟩⟩
  · intro ⟨r⟩
    refine ⟨hKL, ?_⟩
    let rBC : Retract ((repBaseChange y.1).obj x.2.rep)
        (biproduct (fun σ : y.1 ≃ₐ[x.1] y.1 ↦ (repAutTwist σ.toRingEquiv).obj y.2.rep)) :=
      (retract_repBaseChange r).trans (Retract.ofIso (repBaseChangeRestrictScalarsIso y.2.rep))
    have hBC0 : ¬ IsZero ((repBaseChange y.1).obj x.2.rep) :=
      not_isZero_repBaseChange x.2.indecomposable_rep.1
    obtain ⟨X, hX_fin, hX_ind, ⟨rX_BC⟩⟩ := exists_indecomposable_retract_of_not_isZero hBC0
    have _ : IsLocalRing (End X) := (Rep.indecomposable_iff_isLocalRing_end_of_field X).mp hX_ind
    obtain ⟨σ, ⟨rX_Uσ⟩⟩ := Rep.exists_retract_of_retract_biproduct (rX_BC.trans rBC)
    have hUσ_ind : Indecomposable ((repAutTwist σ.toRingEquiv).obj y.2.rep) :=
      (indecomposable_repAutTwist_iff σ.toRingEquiv y.2.rep).mpr y.2.indecomposable_rep
    obtain ⟨eX_Uσ⟩ := Rep.nonempty_iso_of_retract_indecomposable hX_ind hUσ_ind rX_Uσ
    let rUσ_BC : Retract ((repAutTwist σ.toRingEquiv).obj y.2.rep)
        ((repBaseChange y.1).obj x.2.rep) :=
      (Retract.ofIso eX_Uσ.symm).trans rX_BC
    let eTwistBack : (repAutTwist σ.symm.toRingEquiv).obj
        ((repAutTwist σ.toRingEquiv).obj y.2.rep) ≅ y.2.rep :=
      ((repAutTwistEquiv σ.toRingEquiv).unitIso.app y.2.rep).symm
    let eBCBack : (repAutTwist σ.symm.toRingEquiv).obj ((repBaseChange y.1).obj x.2.rep) ≅
        (repBaseChange y.1).obj x.2.rep :=
      repAutTwistBaseChangeIso σ.symm x.2.rep
    exact ⟨(Retract.ofIso eTwistBack.symm).trans
      ((rUσ_BC.map (repAutTwist σ.symm.toRingEquiv)).trans (Retract.ofIso eBCBack))⟩

/-- **Property (3)** of Harris (`arXiv:2501.17197v5`): `ℰ(W) ≠ ∅` for every `W ∈ ITI(FG)`. -/
theorem eSet_nonempty (p : ℕ) [Fact p.Prime] [CharP Φ p] (W : ITI (primeSubfield Φ) G) :
    (ESet W).Nonempty :=
  ⟨⟨primeSubfield Φ, W⟩, primeSubfield_mem_delta p, uparrow_refl _⟩

/-- **Property (4)** of Harris (`arXiv:2501.17197v5`): if `(K, V) ∈ ℰ(W)`, then `Res_F^K(V) ≅ sW`
in `Rep F G` for some positive integer `s`. -/
theorem exists_iso_biproduct_res_of_mem_eSet {W : ITI (primeSubfield Φ) G}
    {K : Subfield Φ} {V : ITI K G} (hmem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W) :
    let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
    ∃ s : ℕ, 0 < s ∧
      Nonempty ((repRestrictScalars (primeSubfield Φ)).obj V.rep ≅
        biproduct (fun _ : Fin s ↦ W.rep)) := by
  obtain ⟨_, s, hs, hIso⟩ := exists_iso_biproduct_res_of_uparrow hmem.1 hmem.2
  exact ⟨s, hs, hIso⟩

/-- **Property (5), inclusion**: if `(K, V) ∈ ℰ(W)` and `σ ∈ Aut(K)`, then `(K, V^σ) ∈ ℰ(W)`. -/
theorem autTwist_mem_eSet {W : ITI (primeSubfield Φ) G} {K : Subfield Φ} {V : ITI K G}
    (hmem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W) (σ : K ≃+* K) :
    (⟨K, V.autTwist σ⟩ : IΩ Φ G) ∈ ESet W := by
  refine ⟨hmem.1, bot_le, ?_⟩
  let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
  obtain ⟨_, ⟨r⟩⟩ := hmem.2
  let σAlg : K ≃ₐ[primeSubfield Φ] K := ringEquivToPrimeSubfieldAlgEquiv K σ
  obtain ⟨eTwist⟩ := ITI.rep_iso_of_mk ((indecomposable_repAutTwist_iff σ V.rep).mpr
    V.indecomposable_rep)
  exact ⟨(Retract.ofIso eTwist).trans
    ((r.map (repAutTwist σ)).trans (Retract.ofIso (repAutTwistBaseChangeIso σAlg W.rep)))⟩

/-- **Property (5), transitivity**: if `(K, V), (K, U) ∈ ℰ(W)` share the same finite subfield `K`,
then `U = V^σ` for some `σ ∈ Aut(K)`. -/
theorem exists_autTwist_eq_of_mem_eSet (p : ℕ) [Fact p.Prime] [CharP Φ p]
    {W : ITI (primeSubfield Φ) G} {K : Subfield Φ} {V U : ITI K G}
    (hV : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W) (hU : (⟨K, U⟩ : IΩ Φ G) ∈ ESet W) :
    ∃ σ : K ≃+* K, U = V.autTwist σ := by
  have _ : Finite (primeSubfield Φ) := finite_primeSubfield p
  have _ : Finite K := hV.1
  let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
  have _ : FiniteDimensional (primeSubfield Φ) K := finiteDimensional_of_finite_subfields bot_le
  have _ : IsGalois (primeSubfield Φ) K := isGalois_of_finite_subfields bot_le
  obtain ⟨rW_resV⟩ := (uparrow_iff_retract_res (primeSubfield_mem_delta p) hV.1 bot_le).mp hV.2
  obtain ⟨_, ⟨rU_BCW⟩⟩ := hU.2
  let rU_Gal : Retract U.rep
      (biproduct (fun σ : K ≃ₐ[primeSubfield Φ] K ↦ (repAutTwist σ.toRingEquiv).obj V.rep)) :=
    rU_BCW.trans ((retract_repBaseChange rW_resV).trans
      (Retract.ofIso (repBaseChangeRestrictScalarsIso V.rep)))
  have _ : IsLocalRing (End U.rep) :=
    (Rep.indecomposable_iff_isLocalRing_end_of_field U.rep).mp U.indecomposable_rep
  obtain ⟨σ, ⟨rU_Vσ⟩⟩ := Rep.exists_retract_of_retract_biproduct rU_Gal
  have hVσ_ind : Indecomposable ((repAutTwist σ.toRingEquiv).obj V.rep) :=
    (indecomposable_repAutTwist_iff σ.toRingEquiv V.rep).mpr V.indecomposable_rep
  obtain ⟨e⟩ := Rep.nonempty_iso_of_retract_indecomposable U.indecomposable_rep hVσ_ind rU_Vσ
  refine ⟨σ.toRingEquiv, ?_⟩
  rw [← ITI.mk_rep U, ← ITI.mk_rep V, ITI.autTwist_mk, ITI.mk_eq_mk_iff]
  exact ⟨e⟩

/-- **Property (5)** combined: if `(K, V) ∈ ℰ(W)`, the fiber of `ℰ(W)` over `K` is precisely the
`Aut(K)`-orbit `{(K, V^σ) | σ ∈ Aut(K)}`. -/
theorem property5_eSet_fiber_eq_autOrbit (p : ℕ) [Fact p.Prime] [CharP Φ p]
    {W : ITI (primeSubfield Φ) G} {K : Subfield Φ} {V : ITI K G}
    (hV : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W) :
    { x : IΩ Φ G | x ∈ ESet W ∧ x.1 = K } =
      Set.range (fun σ : K ≃+* K ↦ (⟨K, V.autTwist σ⟩ : IΩ Φ G)) := by
  ext ⟨L, U⟩
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨hmem, rfl⟩
    obtain ⟨σ, rfl⟩ := exists_autTwist_eq_of_mem_eSet p hV hmem
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, hEq⟩
    cases hEq
    exact ⟨autTwist_mem_eSet hV σ, rfl⟩

/-- **Property (6)** of Harris (`arXiv:2501.17197v5`): if `(K, V) ↑ (L, U)` in `FI(Ω(G))`, then
`(K, V) ∈ ℰ(W)` if and only if `(L, U) ∈ ℰ(W)`. -/
theorem mem_eSet_iff_of_uparrow (p : ℕ) [Fact p.Prime] [CharP Φ p]
    {W : ITI (primeSubfield Φ) G} {x y : IΩ Φ G}
    (hx : x ∈ FIΩ Φ G) (hy : y ∈ FIΩ Φ G) (hxy : Uparrow x y) :
    x ∈ ESet W ↔ y ∈ ESet W := by
  constructor
  · intro hxW
    exact ⟨hy, uparrow_trans hxW.2 hxy⟩
  · intro hyW
    have hKL : x.1 ≤ y.1 := hxy.1
    have _ : Finite (primeSubfield Φ) := finite_primeSubfield p
    have _ : Finite x.1 := hx
    have _ : Finite y.1 := hy
    let _ : Algebra (primeSubfield Φ) x.1 := (Subfield.inclusion bot_le).toAlgebra
    let _ : Algebra x.1 y.1 := (Subfield.inclusion hKL).toAlgebra
    let _ : Algebra (primeSubfield Φ) y.1 := (Subfield.inclusion bot_le).toAlgebra
    have _ : IsScalarTower (primeSubfield Φ) x.1 y.1 :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    obtain ⟨rV_resU⟩ := (uparrow_iff_retract_res hx hy hKL).mp hxy
    obtain ⟨s, hs, ⟨eResU⟩⟩ := exists_iso_biproduct_res_of_mem_eSet hyW
    let rResV : Retract ((repRestrictScalars (primeSubfield Φ)).obj x.2.rep)
        (biproduct (fun _ : Fin s ↦ W.rep)) :=
      ((retract_repRestrictScalars rV_resU).trans
        (Retract.ofIso (repRestrictScalarsCompIso y.2.rep))).trans (Retract.ofIso eResU)
    have hx0 : ¬ IsZero ((repRestrictScalars (primeSubfield Φ)).obj x.2.rep) :=
      not_isZero_repRestrictScalars x.2.indecomposable_rep.1
    obtain ⟨t, ht, ⟨eResV⟩⟩ :=
      exists_iso_biproduct_const_of_retract W.indecomposable_rep hx0 rResV
    have hW_ret : Nonempty (Retract W.rep ((repRestrictScalars (primeSubfield Φ)).obj x.2.rep)) :=
      ⟨⟨biproduct.ι (fun _ : Fin t ↦ W.rep) ⟨0, ht⟩ ≫ eResV.inv,
        eResV.hom ≫ biproduct.π (fun _ : Fin t ↦ W.rep) ⟨0, ht⟩, by simp⟩⟩
    exact ⟨hx, (uparrow_iff_retract_res (primeSubfield_mem_delta p) hx bot_le).mpr hW_ret⟩

/-- **Property (7), Green vertex**: if `W` has Green vertex `Q` and `(K, V) ∈ ℰ(W)`, then `Q` is
also a Green vertex of `V`. -/
theorem vertex_of_mem_eSet [Finite G] {W : ITI (primeSubfield Φ) G} {Q : Subgroup G}
    (hQ : W.IsGreenVertex Q) {K : Subfield Φ} {V : ITI K G}
    (hmem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W) :
    V.IsGreenVertex Q := by
  let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
  obtain ⟨_, ⟨rV_BCW⟩⟩ := hmem.2
  have hV_relQ : V.rep.IsRelProjective Q :=
    (isRelProjective_repBaseChange hQ.isRelProjective).of_retract rV_BCW.i rV_BCW.r rV_BCW.retract
  obtain ⟨P, hPQ, hP_vtx⟩ := Rep.exists_isGreenVertex_le Q V.indecomposable_rep hV_relQ
  have hResV_relP : ((repRestrictScalars (primeSubfield Φ)).obj V.rep).IsRelProjective P :=
    isRelProjective_repRestrictScalars hP_vtx.isRelProjective
  obtain ⟨s, hs, ⟨eResV⟩⟩ := exists_iso_biproduct_res_of_mem_eSet hmem
  let rW_resV : Retract W.rep ((repRestrictScalars (primeSubfield Φ)).obj V.rep) :=
    ⟨biproduct.ι (fun _ : Fin s ↦ W.rep) ⟨0, hs⟩ ≫ eResV.inv,
     eResV.hom ≫ biproduct.π (fun _ : Fin s ↦ W.rep) ⟨0, hs⟩, by simp⟩
  have hW_relP : W.rep.IsRelProjective P :=
    hResV_relP.of_retract rW_resV.i rW_resV.r rW_resV.retract
  have hPeqQ : P = Q := hQ.eq_of_le_of_isRelProjective hPQ hW_relP
  exact hPeqQ ▸ hP_vtx

/-- **Property (7), Green source**: if `(Q, 𝒲)` is a vertex-source pair of `W` and `(K, V) ∈ ℰ(W)`,
then there is a `Q`-source `U ∈ ITI(KQ)` of `V` such that `U ∣ 𝒲 ⊗_F K`. -/
theorem exists_source_retract_baseChange_of_mem_eSet [Finite G]
    {W : ITI (primeSubfield Φ) G} {Q : Subgroup G} {𝒲 : ITI (primeSubfield Φ) Q}
    (hSrc : W.IsGreenSource Q 𝒲) {K : Subfield Φ} {V : ITI K G}
    (hmem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W) :
    let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
    ∃ U : ITI K Q, V.IsGreenSource Q U ∧
      Nonempty (Retract U.rep ((repBaseChange K).obj 𝒲.rep)) := by
  let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
  have hV_vtx : V.IsGreenVertex Q := vertex_of_mem_eSet hSrc.isGreenVertex hmem
  obtain ⟨U₀, hU₀_fin, _, hU₀_src⟩ := Rep.exists_isGreenSource hV_vtx
  obtain ⟨_, hRet⟩ := hmem.2
  obtain ⟨h, hh, ⟨rConj⟩⟩ :=
    exists_normalizerConj_retract_baseChange_source hSrc hU₀_src hRet
  have hConj_src : Rep.IsGreenSource Q V.rep (Rep.normalizerConj Q hh U₀) :=
    hU₀_src.normalizerConj hh
  have _ : Module.Finite K (Rep.normalizerConj Q hh U₀) :=
    inferInstanceAs (Module.Finite K U₀.V)
  let U : ITI K Q := ITI.mk (Rep.normalizerConj Q hh U₀) hConj_src.indecomposable_source
  obtain ⟨eU⟩ := ITI.rep_iso_of_mk hConj_src.indecomposable_source
  refine ⟨U, ?_, ⟨(Retract.ofIso eU).trans rConj⟩⟩
  exact (Rep.isGreenSource_congr (Iso.refl V.rep) eU).mpr hConj_src

/-- **Property (7), Green correspondent**: if `W` has Green vertex `Q`, `H = N_G(Q)`,
`(K, V) ∈ ℰ(W)`, and `W_H`, `V_H` are Green correspondents of `W`, `V` at `(Q, H)`, then
`V_H ∣ W_H ⊗_F K` (equivalently `(K, V_H) ∈ ℰ(W_H)`). -/
theorem greenCorrespondent_retract_baseChange_of_mem_eSet [Finite G]
    {W : ITI (primeSubfield Φ) G} {Q : Subgroup G}
    {W_H : ITI (primeSubfield Φ) (Subgroup.normalizer (Q : Set G))}
    (hW : W.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) W_H)
    {K : Subfield Φ} {V : ITI K G} {V_H : ITI K (Subgroup.normalizer (Q : Set G))}
    (hV : V.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) V_H)
    (hmem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W) :
    let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
    Nonempty (Retract V_H.rep ((repBaseChange K).obj W_H.rep)) := by
  let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
  obtain ⟨_, hRet⟩ := hmem.2
  exact retract_baseChange_greenCorrespondent hW hV hRet

/-- **Property (7)** of Harris (`arXiv:2501.17197v5`) combined: for `(K, V) ∈ ℰ(W)` where
`(Q, 𝒲)` is a vertex-source pair of `W`, `H = N_G(Q)`, and `W_H` is a Green correspondent of `W`
at `(Q, H)`, `Q` is a vertex of `V`, there is a `Q`-source `U` of `V` with `U ∣ 𝒲 ⊗_F K`, and
every Green correspondent `V_H` of `V` at `(Q, H)` satisfies `V_H ∣ W_H ⊗_F K`. -/
theorem property7_of_mem_eSet [Finite G]
    {W : ITI (primeSubfield Φ) G} {Q : Subgroup G} {𝒲 : ITI (primeSubfield Φ) Q}
    {W_H : ITI (primeSubfield Φ) (Subgroup.normalizer (Q : Set G))}
    (hSrc : W.IsGreenSource Q 𝒲)
    (hW : W.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) W_H)
    {K : Subfield Φ} {V : ITI K G} (hmem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W) :
    let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
    V.IsGreenVertex Q ∧
      (∃ U : ITI K Q, V.IsGreenSource Q U ∧
        Nonempty (Retract U.rep ((repBaseChange K).obj 𝒲.rep))) ∧
      (∀ V_H : ITI K (Subgroup.normalizer (Q : Set G)),
        V.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) V_H →
          Nonempty (Retract V_H.rep ((repBaseChange K).obj W_H.rep))) :=
  ⟨vertex_of_mem_eSet hSrc.isGreenVertex hmem,
   exists_source_retract_baseChange_of_mem_eSet hSrc hmem,
   fun _ hV ↦ greenCorrespondent_retract_baseChange_of_mem_eSet hW hV hmem⟩

/-- **Property (8)** of Harris (`arXiv:2501.17197v5`): the following three conditions are
equivalent:
(i) `W` is a simple `FG`-module;
(ii) there exists `(K, V) ∈ ℰ(W)` with `V` simple;
(iii) every `(K, V) ∈ ℰ(W)` has `V` simple. -/
theorem tfae_simple_eSet (p : ℕ) [Fact p.Prime] [CharP Φ p] (W : ITI (primeSubfield Φ) G) :
    List.TFAE
      [ W.IsSimple,
        ∃ x ∈ ESet W, x.2.IsSimple,
        ∀ x ∈ ESet W, x.2.IsSimple ] := by
  have _ : Finite (primeSubfield Φ) := finite_primeSubfield p
  tfae_have 1 → 3 := by
    intro hW x hx
    have _ : Finite x.1 := hx.1
    let _ : Algebra (primeSubfield Φ) x.1 := (Subfield.inclusion bot_le).toAlgebra
    have _ : IsGalois (primeSubfield Φ) x.1 := isGalois_of_finite_subfields bot_le
    obtain ⟨_, ⟨r⟩⟩ := hx.2
    exact @simple_of_retract_repBaseChange_of_simple _ _ _ _ _ _ _ _ _ _ hW _
      x.2.indecomposable_rep r
  tfae_have 3 → 2 := by
    intro hall
    obtain ⟨x, hx⟩ := eSet_nonempty p W
    exact ⟨x, hx, hall x hx⟩
  tfae_have 2 → 1 := by
    rintro ⟨⟨K, V⟩, hmem, hV⟩
    have _ : Finite K := hmem.1
    let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
    have _ : FiniteDimensional (primeSubfield Φ) K := finiteDimensional_of_finite_subfields bot_le
    obtain ⟨rW_resV⟩ :=
      (uparrow_iff_retract_res (primeSubfield_mem_delta p) hmem.1 bot_le).mp hmem.2
    exact @simple_of_retract_repRestrictScalars_of_simple _ _ _ _ _ _ _ _ _ _ hV _
      W.indecomposable_rep rW_resV
  tfae_finish

end Properties2To8

/-! ### Proposition 1: Green correspondence bijection `ℰ(W) → ℰ(Gr_G^H(W))` -/

section Proposition1

variable {Φ G : Type u} [Field Φ] [Group G] [Finite G]

/-- **Proposition 1, Part 1** of Harris (`arXiv:2501.17197v5`): if `(Q, 𝒲)` is a vertex-source
pair of `W ∈ ITI(FG)` and `W_H ∈ ITI(FH)` is its Green correspondent at `H = N_G(Q)`, then `W_H`
has vertex-source pair `(Q.subgroupOf H, 𝒲)` (with `𝒲` transported along `Q.subgroupOf H ≃* Q`).
-/
theorem proposition1_greenCorrespondent_source
    {W : ITI (primeSubfield Φ) G} {Q : Subgroup G} {𝒲 : ITI (primeSubfield Φ) Q}
    {W_H : ITI (primeSubfield Φ) (Subgroup.normalizer (Q : Set G))}
    (hSrc : W.IsGreenSource Q 𝒲)
    (hW : W.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) W_H) :
    let H := Subgroup.normalizer (Q : Set G)
    let eQH : Q.subgroupOf H ≃* Q := Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer
    let 𝒲_H_rep : Rep.{u} (primeSubfield Φ) (Q.subgroupOf H) := Rep.res eQH.toMonoidHom 𝒲.rep
    have hSrcH : Rep.IsGreenSource (Q.subgroupOf H) W_H.rep 𝒲_H_rep :=
      greenCorrespondent_isGreenSource hSrc hW
    have _ : Module.Finite (primeSubfield Φ) 𝒲_H_rep :=
      inferInstanceAs (Module.Finite (primeSubfield Φ) 𝒲.rep.V)
    W_H.IsGreenSource (Q.subgroupOf H) (ITI.mk 𝒲_H_rep hSrcH.indecomposable_source) := by
  let H := Subgroup.normalizer (Q : Set G)
  let eQH : Q.subgroupOf H ≃* Q := Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer
  let 𝒲_H_rep : Rep.{u} (primeSubfield Φ) (Q.subgroupOf H) := Rep.res eQH.toMonoidHom 𝒲.rep
  have hSrcH : Rep.IsGreenSource (Q.subgroupOf H) W_H.rep 𝒲_H_rep :=
    greenCorrespondent_isGreenSource hSrc hW
  have _ : Module.Finite (primeSubfield Φ) 𝒲_H_rep :=
    inferInstanceAs (Module.Finite (primeSubfield Φ) 𝒲.rep.V)
  obtain ⟨e⟩ := ITI.rep_iso_of_mk hSrcH.indecomposable_source
  exact (Rep.isGreenSource_congr (Iso.refl W_H.rep) e).mpr hSrcH

/-- The Green correspondence map `Gr_G^H : ℰ(W) → ℰ(W_H)` sending `(K, V)` to `(K, V_H)` where
`V_H` is the unique Green correspondent of `V` at `(Q, H = N_G(Q))`. -/
def greenCorrOfESet {W : ITI (primeSubfield Φ) G} {Q : Subgroup G}
    {W_H : ITI (primeSubfield Φ) (Subgroup.normalizer (Q : Set G))}
    (hW : W.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) W_H) :
    ESet W → ESet W_H := fun ⟨⟨K, V⟩, hmem⟩ ↦
  let H := Subgroup.normalizer (Q : Set G)
  have hV_vtx : V.IsGreenVertex Q := vertex_of_mem_eSet hW.isGreenVertex_left hmem
  let hex := Rep.exists_greenCorrespondent_res (le_rfl : Subgroup.normalizer (Q : Set G) ≤ H) hV_vtx
  let V_H_rep : Rep.{u} K H := Classical.choose hex
  have hspec := Classical.choose_spec hex
  let _ : Module.Finite K V_H_rep := (Classical.choose_spec hspec).1
  have hCorr_rep : Rep.IsGreenCorrespondent Q H V.rep V_H_rep :=
    (Classical.choose_spec hspec).2.2.2.1
  let V_H : ITI K H := ITI.mk V_H_rep hCorr_rep.isGreenVertex_right.indecomposable
  have hCorr : V.IsGreenCorrespondent Q H V_H := by
    obtain ⟨e⟩ := ITI.rep_iso_of_mk hCorr_rep.isGreenVertex_right.indecomposable
    exact (Rep.isGreenCorrespondent_congr (Iso.refl V.rep) e).mpr hCorr_rep
  have hRet : let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
      Nonempty (Retract V_H.rep ((repBaseChange K).obj W_H.rep)) :=
    greenCorrespondent_retract_baseChange_of_mem_eSet hW hCorr hmem
  ⟨⟨K, V_H⟩, hmem.1, bot_le, hRet⟩

/-- `greenCorrOfESet` preserves the subfield component. -/
@[simp]
theorem greenCorrOfESet_fst {W : ITI (primeSubfield Φ) G} {Q : Subgroup G}
    {W_H : ITI (primeSubfield Φ) (Subgroup.normalizer (Q : Set G))}
    (hW : W.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) W_H) (x : ESet W) :
    (greenCorrOfESet hW x).1.1 = x.1.1 := rfl

/-- For every `x = (K, V) ∈ ℰ(W)`, `greenCorrOfESet hW x` is the Green correspondent of `V` at
`(Q, N_G(Q))`. -/
theorem greenCorrOfESet_isGreenCorrespondent {W : ITI (primeSubfield Φ) G} {Q : Subgroup G}
    {W_H : ITI (primeSubfield Φ) (Subgroup.normalizer (Q : Set G))}
    (hW : W.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) W_H) (x : ESet W) :
    x.1.2.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G))
      (greenCorrOfESet hW x).1.2 := by
  rcases x with ⟨⟨K, V⟩, hmem⟩
  dsimp only [greenCorrOfESet]
  let H := Subgroup.normalizer (Q : Set G)
  have hV_vtx : V.IsGreenVertex Q := vertex_of_mem_eSet hW.isGreenVertex_left hmem
  let hex := Rep.exists_greenCorrespondent_res (le_rfl : Subgroup.normalizer (Q : Set G) ≤ H) hV_vtx
  let V_H_rep : Rep.{u} K H := Classical.choose hex
  have hspec := Classical.choose_spec hex
  let _ : Module.Finite K V_H_rep := (Classical.choose_spec hspec).1
  have hCorr_rep : Rep.IsGreenCorrespondent Q H V.rep V_H_rep :=
    (Classical.choose_spec hspec).2.2.2.1
  obtain ⟨e⟩ := ITI.rep_iso_of_mk hCorr_rep.isGreenVertex_right.indecomposable
  exact (Rep.isGreenCorrespondent_congr (Iso.refl V.rep) e).mpr hCorr_rep

/-- **Proposition 1, Part 2** of Harris (`arXiv:2501.17197v5`): the Green correspondence map
`Gr_G^H : ℰ(W) → ℰ(Gr_G^H(W))` is bijective. -/
theorem proposition1_greenCorrespondence_bijective {W : ITI (primeSubfield Φ) G} {Q : Subgroup G}
    {W_H : ITI (primeSubfield Φ) (Subgroup.normalizer (Q : Set G))}
    (hW : W.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) W_H) :
    Function.Bijective (greenCorrOfESet hW) := by
  let H := Subgroup.normalizer (Q : Set G)
  have hHN : Subgroup.normalizer (Q : Set G) ≤ H := le_rfl
  constructor
  · rintro ⟨⟨K₁, V₁⟩, h₁⟩ ⟨⟨K₂, V₂⟩, h₂⟩ hEq
    have hK : K₁ = K₂ := congrArg (fun z : ESet W_H ↦ z.1.1) hEq
    subst hK
    have hCorr₁ := greenCorrOfESet_isGreenCorrespondent hW ⟨⟨K₁, V₁⟩, h₁⟩
    have hCorr₂ := greenCorrOfESet_isGreenCorrespondent hW ⟨⟨K₁, V₂⟩, h₂⟩
    have hVH_eq : (greenCorrOfESet hW ⟨⟨K₁, V₁⟩, h₁⟩).1.2 =
        (greenCorrOfESet hW ⟨⟨K₁, V₂⟩, h₂⟩).1.2 := by
      have hSigma : (greenCorrOfESet hW ⟨⟨K₁, V₁⟩, h₁⟩).1 =
          (greenCorrOfESet hW ⟨⟨K₁, V₂⟩, h₂⟩).1 := congrArg Subtype.val hEq
      exact eq_of_heq (Sigma.ext_iff.mp hSigma).2
    rw [hVH_eq] at hCorr₁
    obtain ⟨eV⟩ := hCorr₁.nonempty_iso_left hHN hCorr₂
    have hV_eq : V₁ = V₂ := by
      rw [← ITI.mk_rep V₁, ← ITI.mk_rep V₂, ITI.mk_eq_mk_iff]
      exact ⟨eV⟩
    subst hV_eq
    rfl
  · rintro ⟨⟨K, U⟩, hmemU⟩
    have hU_vtx : U.IsGreenVertex (Q.subgroupOf H) :=
      vertex_of_mem_eSet hW.isGreenVertex_right hmemU
    obtain ⟨V_rep, _, hV_fin, _, _, hCorr_rep, _⟩ := Rep.exists_greenCorrespondent_ind hHN hU_vtx
    let V : ITI K G := ITI.mk V_rep hCorr_rep.isGreenVertex_left.indecomposable
    obtain ⟨eV⟩ := ITI.rep_iso_of_mk hCorr_rep.isGreenVertex_left.indecomposable
    have hCorr : V.IsGreenCorrespondent Q H U :=
      (Rep.isGreenCorrespondent_congr eV (Iso.refl U.rep)).mpr hCorr_rep
    have hRetV : let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
        Nonempty (Retract V.rep ((repBaseChange K).obj W.rep)) := by
      let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
      obtain ⟨_, hRetU⟩ := hmemU.2
      exact retract_baseChange_greenCorrespondent_inv hW hCorr hRetU
    have hmemV : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W := ⟨hmemU.1, bot_le, hRetV⟩
    have hCorr' := greenCorrOfESet_isGreenCorrespondent hW ⟨⟨K, V⟩, hmemV⟩
    obtain ⟨eU⟩ := hCorr'.nonempty_iso_right hHN hCorr
    let U' : ITI K H := (greenCorrOfESet hW ⟨⟨K, V⟩, hmemV⟩).1.2
    have hU_eq : U' = U := by
      rw [← ITI.mk_rep U', ← ITI.mk_rep U, ITI.mk_eq_mk_iff]
      exact ⟨eU⟩
    exact ⟨⟨⟨K, V⟩, hmemV⟩, Subtype.ext (Sigma.ext rfl (heq_of_eq hU_eq))⟩

end Proposition1

/-! ### Algebraic Noether–Deuring and Proposition 3 -/

section Proposition3

variable {Φ G : Type u} [Field Φ] [Group G]

/-- **Algebraic Noether–Deuring theorem** for subfields of an algebraic extension `Φ / F`: if
`K ≤ J ≤ Φ` with `K` finite, `V, W : Rep K G` are finite-dimensional with `V` indecomposable, and
`J ⊗[K] V ∣ J ⊗[K] W`, then `V ∣ W`. -/
theorem retract_of_retract_baseChange_of_isAlgebraic (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    {K J : Subfield Φ} [Finite K] (hKJ : K ≤ J)
    {V W : Rep.{u} K G} [Module.Finite K V] [Module.Finite K W] (hV : Indecomposable V)
    (hRet : let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
      Nonempty (Retract ((repBaseChange J).obj V) ((repBaseChange J).obj W))) :
    Nonempty (Retract V W) := by
  obtain ⟨L, hKL, _, hL_fin, ⟨rL⟩⟩ :=
    exists_finite_subfield_retract_descent p K J hKJ V W hRet
  let _ : Algebra K L := (Subfield.inclusion hKL).toAlgebra
  have _ : FiniteDimensional K L := finiteDimensional_of_finite_subfields hKL
  let rRes : Retract (biproduct (fun _ : Fin (Module.finrank K L) ↦ V))
      (biproduct (fun _ : Fin (Module.finrank K L) ↦ W)) :=
    ((Retract.ofIso (repRestrictScalarsBaseChangeIso V).symm).trans
      (retract_repRestrictScalars rL)).trans
      (Retract.ofIso (repRestrictScalarsBaseChangeIso W))
  have hd : 0 < Module.finrank K L := Module.finrank_pos
  let rV_bd : Retract V (biproduct (fun _ : Fin (Module.finrank K L) ↦ V)) :=
    ⟨biproduct.ι (fun _ : Fin (Module.finrank K L) ↦ V) ⟨0, hd⟩,
     biproduct.π (fun _ : Fin (Module.finrank K L) ↦ V) ⟨0, hd⟩, by simp⟩
  exact retract_of_retract_const_biproduct hV (rV_bd.trans rRes)

/-- **Proposition 3** of Harris (`arXiv:2501.17197v5`), representation form: if `J ≤ Φ` and `X`
is a component (finite-dimensional indecomposable retract) of `W ⊗_F J` in `Rep J G`, then there
exists `(K, V) ∈ ℰ(W)` with `K ≤ J` and `V ⊗_K J ≅ X`. -/
theorem proposition3_component_descent_rep [Finite G] (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    {W : ITI (primeSubfield Φ) G} (J : Subfield Φ) (X : Rep.{u} J G) [Module.Finite J X]
    (hX_ind : Indecomposable X)
    (hRet : let _ : Algebra (primeSubfield Φ) J := (Subfield.inclusion bot_le).toAlgebra
      Nonempty (Retract X ((repBaseChange J).obj W.rep))) :
    ∃ (K : Subfield Φ) (hKJ : K ≤ J) (V : ITI K G),
      (⟨K, V⟩ : IΩ Φ G) ∈ ESet W ∧
        let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
        Nonempty ((repBaseChange J).obj V.rep ≅ X) := by
  obtain ⟨Q, hQ⟩ := Rep.exists_isGreenVertex hX_ind
  obtain ⟨K, hKJ, hK_fin, V_rep, hV_fin, hV_vtx, ⟨eIso⟩⟩ :=
    theorem2_finite_field_descent_rep p J X Q hQ
  let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
  let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
  let _ : Algebra (primeSubfield Φ) J := (Subfield.inclusion bot_le).toAlgebra
  have _ : IsScalarTower (primeSubfield Φ) K J := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨rXW⟩ := hRet
  have hRet_J : Nonempty (Retract ((repBaseChange J).obj V_rep)
      ((repBaseChange J).obj ((repBaseChange K).obj W.rep))) :=
    ⟨((Retract.ofIso eIso).trans rXW).trans (Retract.ofIso (repBaseChangeCompIso W.rep).symm)⟩
  have hRet_K : Nonempty (Retract V_rep ((repBaseChange K).obj W.rep)) :=
    retract_of_retract_baseChange_of_isAlgebraic p hKJ hV_vtx.indecomposable hRet_J
  let V : ITI K G := ITI.mk V_rep hV_vtx.indecomposable
  obtain ⟨eV⟩ := ITI.rep_iso_of_mk hV_vtx.indecomposable
  refine ⟨K, hKJ, V, ⟨hK_fin, bot_le, ?_⟩, ⟨(repBaseChange J).mapIso eV ≪≫ eIso⟩⟩
  obtain ⟨rV⟩ := hRet_K
  exact ⟨(Retract.ofIso eV).trans rV⟩

/-- **Proposition 3** of Harris (`arXiv:2501.17197v5`), `ITI` form: if `J ≤ Φ` and `X ∈ ITI(JG)`
is a component of `W ⊗_F J`, then there exists `(K, V) ∈ ℰ(W)` with `K ≤ J` and `V ⊗_K J ≅ X`. -/
theorem proposition3_component_descent [Finite G] (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    {W : ITI (primeSubfield Φ) G} (J : Subfield Φ) (X : ITI J G)
    (hRet : let _ : Algebra (primeSubfield Φ) J := (Subfield.inclusion bot_le).toAlgebra
      Nonempty (Retract X.rep ((repBaseChange J).obj W.rep))) :
    ∃ (K : Subfield Φ) (hKJ : K ≤ J) (V : ITI K G),
      (⟨K, V⟩ : IΩ Φ G) ∈ ESet W ∧
        let _ : Algebra K J := (Subfield.inclusion hKJ).toAlgebra
        Nonempty ((repBaseChange J).obj V.rep ≅ X.rep) :=
  proposition3_component_descent_rep p J X.rep X.indecomposable_rep hRet

end Proposition3

end

end Papers.arxiv_2501_17197
