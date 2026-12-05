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

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Order.JordanHolder
public import Mathlib.RingTheory.FiniteLength
public import Papers.arxiv_2501_17197.AbsoluteIndec
import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Remark 5, Theorems 6 and 7, Remark 8, and Non-Vacuity

This module formalizes the culminating results of Morton E. Harris, *A Classification of the
Isomorphism Types of Indecomposable and Simple Modules that Refines the Green Theory in Finite
Group Modular Representation Theory* (`arXiv:2501.17197v5`):

- **Remark 5** (`remark5_simple_eSet`): for `W ∈ ITS(FG)` and `(K, V) ∈ ℰ(W)`, `V ∈ ITS(KG)`,
  any `Y ∈ ITI(ΦG)` with `Y ≅ V ⊗_K Φ` lies in `ITS(ΦG)`, and `W` is simple.
- **Theorem 6** (`theorem6_existsUnique`, `gammaMap`, `gammaMap_eq_iff`,
  `theorem6_gamma_vertex_source_greenCorr`, `theorem6_gamma_fiber_nonempty`,
  `theorem6_gamma_partition`): the canonical surjection `Γ : ITI(ΦG) → ITI(FG)` partitioning
  `ITI(ΦG)` into disjoint nonempty fibers sharing Green theory invariants.
- **Theorem 7** (`isSimple_gammaMap_of_simple`, `sigmaMap`, `sigmaMap_toITI`, `sigmaMap_eq_iff`,
  `theorem7_sigma_existsUnique`, `theorem7_sigma_vertex_source_greenCorr`,
  `theorem7_sigma_fiber_nonempty`, `theorem7_sigma_partition`): the restricted surjection
  `Σ : ITS(ΦG) → ITS(FG)` partitioning `ITS(ΦG)` into disjoint nonempty fibers sharing Green
  theory invariants.
- **Remark 8** (`finite_ITS`, `remark8_card_ITS_formula`, `remark8_card_ITS_pos_fibers`):
  finiteness of `ITS(KG)` and the cardinality formula
  `Nat.card (ITS Φ G) = ∑ W : ITS F G, Nat.card (Σ ⁻¹' {W})`, together with a concrete
  non-vacuity verification on `G = Equiv.Perm (Fin 3)` and `Φ = AlgebraicClosure (ZMod 2)`
  (`nonvacuity_S3_char2`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct MonoidAlgebra Pointwise

namespace Papers.arxiv_2501_17197

universe u

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-! ### Remark 5: Simple modules in `ℰ(W)` and base change to `Φ = F̄` -/

section Remark5

variable {Φ G : Type u} [Field Φ] [Group G]

/-- **Remark 5** of Harris (`arXiv:2501.17197v5`): if `W ∈ ITS(FG)` and `(K, V) ∈ ℰ(W)`, then:
(a) `V ∈ ITS(KG)`;
(b) if `Y ∈ ITI(ΦG)` satisfies `Y ≅ V ⊗_K Φ`, then `Y ∈ ITS(ΦG)`;
(c) `W` is a simple `FG`-module. -/
theorem remark5_simple_eSet (p : ℕ) [Fact p.Prime] [CharP Φ p] [IsAlgClosure (primeSubfield Φ) Φ]
    (W : ITS (primeSubfield Φ) G) {K : Subfield Φ} {V : ITI K G}
    (hmem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W.toITI) :
    V.IsSimple ∧
      (∀ Y : ITI Φ G, Nonempty ((repBaseChange Φ).obj V.rep ≅ Y.rep) → Y.IsSimple) ∧
      W.toITI.IsSimple := by
  have hW_sim : W.toITI.IsSimple := W.isSimple_toITI
  have hiff := (tfae_simple_eSet p W.toITI).out 1 3
  have hV_sim : V.IsSimple := hiff.mp hW_sim ⟨K, V⟩ hmem
  refine ⟨hV_sim, ?_, hW_sim⟩
  intro Y ⟨eIso⟩
  have _ : Finite K := hmem.1
  have _ : IsGalois K Φ := isGalois_of_finite_subfield_algClosure K
  exact @simple_of_retract_repBaseChange_of_simple _ _ _ _ _ _ _ _ _ _ hV_sim _
    Y.indecomposable_rep (Retract.ofIso eIso.symm)

end Remark5

/-! ### Theorem 6: The map `Γ : ITI(ΦG) → ITI(FG)` and partition of `ITI(ΦG)` -/

section Theorem6

variable {Φ G : Type u} [Field Φ] [Group G] [Finite G]

/-- Existence and uniqueness of `W ∈ ITI(FG)` associated to `Y ∈ ITI(ΦG)` in Theorem 6. -/
theorem theorem6_existsUnique (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] (Y : ITI Φ G) :
    ∃! W : ITI (primeSubfield Φ) G,
      ∃ (K : Subfield Φ) (V : ITI K G),
        (⟨K, V⟩ : IΩ Φ G) ∈ ESet W ∧ Nonempty ((repBaseChange Φ).obj V.rep ≅ Y.rep) := by
  have _ : Finite (primeSubfield Φ) := finite_primeSubfield p
  obtain ⟨Q, hQ⟩ := Rep.exists_isGreenVertex Y.indecomposable_rep
  obtain ⟨K, V, hK_fin, _, ⟨eIso⟩⟩ := exists_finite_subfield_descent_full p Y hQ
  let _ : Algebra (primeSubfield Φ) K := (Subfield.inclusion bot_le).toAlgebra
  have _ : FiniteDimensional (primeSubfield Φ) K := finiteDimensional_of_finite_subfields bot_le
  have hRes0 : ¬ IsZero ((repRestrictScalars (primeSubfield Φ)).obj V.rep) :=
    not_isZero_repRestrictScalars V.indecomposable_rep.1
  obtain ⟨W_rep, hW_fin, hW_ind, hW_ret⟩ := exists_indecomposable_retract_of_not_isZero hRes0
  let W : ITI (primeSubfield Φ) G := ITI.mk W_rep hW_ind
  obtain ⟨eW⟩ := ITI.rep_iso_of_mk hW_ind
  have hW_mem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W := by
    refine ⟨hK_fin, (uparrow_iff_retract_res (primeSubfield_mem_delta p) hK_fin bot_le).mpr ?_⟩
    obtain ⟨rW⟩ := hW_ret
    exact ⟨(Retract.ofIso eW).trans rW⟩
  refine ⟨W, ⟨K, V, hW_mem, ⟨eIso⟩⟩, ?_⟩
  rintro W' ⟨K', V', hW'_mem, ⟨eIso'⟩⟩
  have _ : Finite K' := hW'_mem.1
  obtain ⟨M, hKM, hK'M, hM_fin, ⟨eM⟩⟩ :=
    exists_finite_subfield_iso_descent_full p K K' V.rep V'.rep ⟨eIso ≪≫ eIso'.symm⟩
  let _ : Algebra K M := (Subfield.inclusion hKM).toAlgebra
  let _ : Algebra K' M := (Subfield.inclusion hK'M).toAlgebra
  have hBC0 : ¬ IsZero ((repBaseChange M).obj V.rep) :=
    not_isZero_repBaseChange V.indecomposable_rep.1
  obtain ⟨U_rep, hU_fin, hU_ind, ⟨rU⟩⟩ := exists_indecomposable_retract_of_not_isZero hBC0
  let U : ITI M G := ITI.mk U_rep hU_ind
  obtain ⟨eU⟩ := ITI.rep_iso_of_mk hU_ind
  have hUp1 : Uparrow (⟨K, V⟩ : IΩ Φ G) ⟨M, U⟩ :=
    ⟨hKM, ⟨(Retract.ofIso eU).trans rU⟩⟩
  have hUp2 : Uparrow (⟨K', V'⟩ : IΩ Φ G) ⟨M, U⟩ :=
    ⟨hK'M, ⟨((Retract.ofIso eU).trans rU).trans (Retract.ofIso eM)⟩⟩
  have hUM_W : (⟨M, U⟩ : IΩ Φ G) ∈ ESet W :=
    (mem_eSet_iff_of_uparrow p hW_mem.1 hM_fin hUp1).mp hW_mem
  have hUM_W' : (⟨M, U⟩ : IΩ Φ G) ∈ ESet W' :=
    (mem_eSet_iff_of_uparrow p hW'_mem.1 hM_fin hUp2).mp hW'_mem
  obtain ⟨s₁, hs₁, ⟨e₁⟩⟩ := exists_iso_biproduct_res_of_mem_eSet hUM_W
  obtain ⟨s₂, hs₂, ⟨e₂⟩⟩ := exists_iso_biproduct_res_of_mem_eSet hUM_W'
  let rW'_W : Retract W'.rep (biproduct (fun _ : Fin s₁ ↦ W.rep)) :=
    ⟨biproduct.ι (fun _ : Fin s₂ ↦ W'.rep) ⟨0, hs₂⟩ ≫ e₂.inv ≫ e₁.hom,
     e₁.inv ≫ e₂.hom ≫ biproduct.π (fun _ : Fin s₂ ↦ W'.rep) ⟨0, hs₂⟩, by simp⟩
  obtain ⟨rW'_W1⟩ := retract_of_retract_const_biproduct W'.indecomposable_rep rW'_W
  obtain ⟨eWW'⟩ := Rep.nonempty_iso_of_retract_indecomposable W'.indecomposable_rep
    W.indecomposable_rep rW'_W1
  rw [← ITI.mk_rep W', ← ITI.mk_rep W, ITI.mk_eq_mk_iff]
  exact ⟨eWW'⟩

/-- **Theorem 6**: the canonical map `Γ : ITI(ΦG) → ITI(FG)` sending `Y` to the unique
`W ∈ ITI(FG)` such that `Y ≅ V ⊗_K Φ` for some `(K, V) ∈ ℰ(W)`. -/
def gammaMap (p : ℕ) [Fact p.Prime] [CharP Φ p] [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    (Y : ITI Φ G) : ITI (primeSubfield Φ) G :=
  Classical.choose (theorem6_existsUnique p Y).exists

/-- Characterization of `Γ(Y) = W` in Theorem 6(a). -/
theorem gammaMap_eq_iff (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] {Y : ITI Φ G} {W : ITI (primeSubfield Φ) G} :
    gammaMap p Y = W ↔
      ∃ (K : Subfield Φ) (V : ITI K G),
        (⟨K, V⟩ : IΩ Φ G) ∈ ESet W ∧ Nonempty ((repBaseChange Φ).obj V.rep ≅ Y.rep) := by
  constructor
  · rintro rfl
    exact Classical.choose_spec (theorem6_existsUnique p Y).exists
  · intro h
    exact (theorem6_existsUnique p Y).unique
      (Classical.choose_spec (theorem6_existsUnique p Y).exists) h

/-- **Theorem 6(a), Green theory invariants**: if `Γ(Y) = W` via `(K, V) ∈ ℰ(W)` with
`V ⊗_K Φ ≅ Y` and `Q` is a Green vertex of `W`, `H = N_G(Q)`, then:
1. `Q` is a Green vertex of both `V` and `Y`;
2. for any vertex-source pairs `(Q, 𝒱)` of `V` and `(Q, 𝒴)` of `Y`, there exists `h ∈ H` with
   `𝒴^h ∣ 𝒱 ⊗_K Φ`;
3. for any Green correspondents `V_H` of `V` and `Y_H` of `Y` at `(Q, H)`,
   `Y_H ∣ V_H ⊗_K Φ`. -/
theorem theorem6_gamma_vertex_source_greenCorr (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    {W : ITI (primeSubfield Φ) G} {Q : Subgroup G} (hQ : W.IsGreenVertex Q)
    {Y : ITI Φ G} {K : Subfield Φ} {V : ITI K G}
    (hmem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W) (hIso : Nonempty ((repBaseChange Φ).obj V.rep ≅ Y.rep)) :
    V.IsGreenVertex Q ∧ Y.IsGreenVertex Q ∧
      (∀ (𝒱 : ITI K Q) (𝒴 : ITI Φ Q),
        V.IsGreenSource Q 𝒱 → Y.IsGreenSource Q 𝒴 →
          ∃ (h : G) (hh : h ∈ Subgroup.normalizer (Q : Set G)),
            Nonempty (Retract (Rep.normalizerConj Q hh 𝒴.rep)
              ((repBaseChange Φ).obj 𝒱.rep))) ∧
      (∀ (V_H : ITI K (Subgroup.normalizer (Q : Set G)))
         (Y_H : ITI Φ (Subgroup.normalizer (Q : Set G))),
        V.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) V_H →
        Y.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) Y_H →
          Nonempty (Retract Y_H.rep ((repBaseChange Φ).obj V_H.rep))) := by
  have hV_vtx : V.IsGreenVertex Q := vertex_of_mem_eSet hQ hmem
  obtain ⟨eIso⟩ := hIso
  have hY_relQ : Y.rep.IsRelProjective Q :=
    (isRelProjective_repBaseChange hV_vtx.isRelProjective).of_iso eIso
  obtain ⟨P, hPQ, hP_vtx⟩ := Rep.exists_isGreenVertex_le Q Y.indecomposable_rep hY_relQ
  have hPeqQ : P = Q := by
    obtain ⟨K', V', hK'_fin, hV'_vtx, ⟨eIso'⟩⟩ := exists_finite_subfield_descent_full p Y hP_vtx
    have _ : Finite K := hmem.1
    obtain ⟨M, hKM, hK'M, hM_fin, ⟨eM⟩⟩ :=
      exists_finite_subfield_iso_descent_full p K K' V.rep V'.rep ⟨eIso ≪≫ eIso'.symm⟩
    let _ : Algebra K M := (Subfield.inclusion hKM).toAlgebra
    let _ : Algebra K' M := (Subfield.inclusion hK'M).toAlgebra
    have hBC0 : ¬ IsZero ((repBaseChange M).obj V.rep) :=
      not_isZero_repBaseChange V.indecomposable_rep.1
    obtain ⟨U_rep, hU_fin, hU_ind, ⟨rU⟩⟩ := exists_indecomposable_retract_of_not_isZero hBC0
    let U : ITI M G := ITI.mk U_rep hU_ind
    obtain ⟨eU⟩ := ITI.rep_iso_of_mk hU_ind
    have hUM_W : (⟨M, U⟩ : IΩ Φ G) ∈ ESet W :=
      (mem_eSet_iff_of_uparrow p hmem.1 hM_fin ⟨hKM, ⟨(Retract.ofIso eU).trans rU⟩⟩).mp hmem
    have hU_vtxQ : U.IsGreenVertex Q := vertex_of_mem_eSet hQ hUM_W
    let rU_V' : Retract U.rep ((repBaseChange M).obj V'.rep) :=
      ((Retract.ofIso eU).trans rU).trans (Retract.ofIso eM)
    have hU_relP : U.rep.IsRelProjective P :=
      (isRelProjective_repBaseChange hV'_vtx.isRelProjective).of_retract
        rU_V'.i rU_V'.r rU_V'.retract
    have hQsubP := hU_vtxQ.isSubconjugate_of_isRelProjective_of_field hU_relP
    exact Subgroup.eq_of_le_of_card_ge hPQ hQsubP.card_le
  have hY_vtx : Y.IsGreenVertex Q := hPeqQ ▸ hP_vtx
  refine ⟨hV_vtx, hY_vtx, ?_, ?_⟩
  · intro 𝒱 𝒴 hV_src hY_src
    exact exists_normalizerConj_retract_baseChange_source hV_src hY_src ⟨Retract.ofIso eIso.symm⟩
  · intro V_H Y_H hV_corr hY_corr
    exact retract_baseChange_greenCorrespondent hV_corr hY_corr ⟨Retract.ofIso eIso.symm⟩

/-- **Theorem 6(b)** of Harris (`arXiv:2501.17197v5`): `Γ⁻¹(W) ≠ ∅` for every `W ∈ ITI(FG)`. -/
theorem theorem6_gamma_fiber_nonempty (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] (W : ITI (primeSubfield Φ) G) :
    (gammaMap (Φ := Φ) (G := G) p ⁻¹' {W}).Nonempty := by
  have _ : FiniteDimensional (⊤ : Subfield Φ) Φ := finiteDimensional_top_self
  let WΦ : Rep.{u} Φ G := (repBaseChange Φ).obj W.rep
  have hWΦ0 : ¬ IsZero WΦ := not_isZero_repBaseChange W.indecomposable_rep.1
  obtain ⟨Y_rep, hY_fin, hY_ind, ⟨rY⟩⟩ := exists_indecomposable_retract_of_not_isZero hWΦ0
  let Ytop : Rep.{u} (⊤ : Subfield Φ) G := (repRestrictScalars (⊤ : Subfield Φ)).obj Y_rep
  have hIndTop : Indecomposable Ytop :=
    indecomposable_of_indecomposable_repBaseChange
      (hY_ind.of_iso (repBaseChangeRestrictScalarsTopIso Y_rep).symm)
  let _ : Algebra (primeSubfield Φ) (⊤ : Subfield Φ) := (Subfield.inclusion bot_le).toAlgebra
  have hRetTop : Nonempty (Retract Ytop ((repBaseChange (⊤ : Subfield Φ)).obj W.rep)) :=
    ⟨(retract_repRestrictScalars rY).trans
      (Retract.ofIso (repRestrictScalarsBaseChangeTopIso (primeSubfield Φ) W.rep).symm)⟩
  obtain ⟨K, _, V, hmem, ⟨eTop⟩⟩ :=
    proposition3_component_descent_rep p (⊤ : Subfield Φ) Ytop hIndTop hRetTop
  let _ : Algebra K (⊤ : Subfield Φ) := (Subfield.inclusion le_top).toAlgebra
  have _ : IsScalarTower K (⊤ : Subfield Φ) Φ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let Y : ITI Φ G := ITI.mk Y_rep hY_ind
  obtain ⟨eY⟩ := ITI.rep_iso_of_mk hY_ind
  let eFull : (repBaseChange Φ).obj V.rep ≅ Y.rep :=
    (repBaseChangeCompIso V.rep).symm ≪≫
      (repBaseChange Φ).mapIso eTop ≪≫
      repBaseChangeRestrictScalarsTopIso Y_rep ≪≫ eY.symm
  refine ⟨Y, ?_⟩
  change gammaMap p Y = W
  exact (gammaMap_eq_iff p).mpr ⟨K, V, hmem, ⟨eFull⟩⟩

/-- **Theorem 6(c)** of Harris (`arXiv:2501.17197v5`): the fibers `{Γ⁻¹(W) | W ∈ ITI(FG)}` form a
partition of `ITI(ΦG)` into disjoint nonempty subsets. -/
theorem theorem6_gamma_partition (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] :
    (Set.univ : Set (ITI Φ G)) =
        ⋃ W : ITI (primeSubfield Φ) G, gammaMap (Φ := Φ) (G := G) p ⁻¹' {W} ∧
      Pairwise (fun W₁ W₂ : ITI (primeSubfield Φ) G ↦
        Disjoint (gammaMap (Φ := Φ) (G := G) p ⁻¹' {W₁})
          (gammaMap (Φ := Φ) (G := G) p ⁻¹' {W₂})) ∧
      ∀ W : ITI (primeSubfield Φ) G, (gammaMap (Φ := Φ) (G := G) p ⁻¹' {W}).Nonempty := by
  refine ⟨?_, ?_, theorem6_gamma_fiber_nonempty p⟩
  · ext Y
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, true_iff]
    exact ⟨gammaMap p Y, rfl⟩
  · intro W₁ W₂ hne
    refine Set.disjoint_left.mpr fun Y h₁ h₂ ↦ hne ?_
    exact (Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂)

end Theorem6

/-! ### Theorem 7: The map `Σ : ITS(ΦG) → ITS(FG)` and partition of `ITS(ΦG)` -/

section Theorem7

variable {Φ G : Type u} [Field Φ] [Group G] [Finite G]

/-- If `X ∈ ITS(ΦG)`, then `Γ(X) ∈ ITI(FG)` is simple. -/
theorem isSimple_gammaMap_of_simple (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] (X : ITS Φ G) :
    (gammaMap p X.toITI).IsSimple := by
  obtain ⟨K, V, hmem, ⟨eIso⟩⟩ :=
    (gammaMap_eq_iff p).mp (rfl : gammaMap p X.toITI = gammaMap p X.toITI)
  have hX_sim : Simple X.toITI.rep := X.isSimple_toITI
  have hBC_sim : Simple ((repBaseChange Φ).obj V.rep) :=
    @Simple.of_iso _ _ _ _ _ hX_sim eIso
  have hV_sim : V.IsSimple := @simple_of_simple_repBaseChange _ _ _ _ _ _ _ V.rep hBC_sim
  have hiff := (tfae_simple_eSet p (gammaMap p X.toITI)).out 2 1
  exact hiff.mp ⟨⟨K, V⟩, hmem, hV_sim⟩

/-- **Theorem 7**: the canonical map `Σ : ITS(ΦG) → ITS(FG)` obtained by restricting `Γ` to
simple isomorphism classes. -/
def sigmaMap (p : ℕ) [Fact p.Prime] [CharP Φ p] [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    (X : ITS Φ G) : ITS (primeSubfield Φ) G :=
  itsEquivSimpleITI.symm ⟨gammaMap p X.toITI, isSimple_gammaMap_of_simple p X⟩

/-- `Σ` agrees with `Γ` under the canonical inclusion `ITS ↪ ITI`. -/
@[simp]
theorem sigmaMap_toITI (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] (X : ITS Φ G) :
    (sigmaMap p X).toITI = gammaMap p X.toITI :=
  congrArg Subtype.val (itsEquivSimpleITI.apply_symm_apply
    ⟨gammaMap p X.toITI, isSimple_gammaMap_of_simple p X⟩)

/-- **Theorem 7(a), characterization**: `Σ(X) = W` if and only if there exists `(K, V) ∈ ℰ(W)`
such that `V ⊗_K Φ ≅ X`. -/
theorem sigmaMap_eq_iff (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] {X : ITS Φ G} {W : ITS (primeSubfield Φ) G} :
    sigmaMap p X = W ↔
      ∃ (K : Subfield Φ) (V : ITI K G),
        (⟨K, V⟩ : IΩ Φ G) ∈ ESet W.toITI ∧ Nonempty ((repBaseChange Φ).obj V.rep ≅ X.rep) := by
  have hIsoX : Nonempty (X.toITI.rep ≅ X.rep) := ITI.rep_iso_of_mk _
  obtain ⟨eX⟩ := hIsoX
  constructor
  · intro h
    have hΓ : gammaMap p X.toITI = W.toITI := by rw [← sigmaMap_toITI p X, h]
    obtain ⟨K, V, hmem, ⟨eIso⟩⟩ := (gammaMap_eq_iff p).mp hΓ
    exact ⟨K, V, hmem, ⟨eIso ≪≫ eX⟩⟩
  · rintro ⟨K, V, hmem, ⟨eIso⟩⟩
    apply ITS.toITI_injective
    rw [sigmaMap_toITI, gammaMap_eq_iff]
    exact ⟨K, V, hmem, ⟨eIso ≪≫ eX.symm⟩⟩

/-- **Theorem 7(a), uniqueness**: for every `X ∈ ITS(ΦG)`, there is a unique `W ∈ ITS(FG)` such
that `V ⊗_K Φ ≅ X` for some `(K, V) ∈ ℰ(W)`. -/
theorem theorem7_sigma_existsUnique (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ] (X : ITS Φ G) :
    ∃! W : ITS (primeSubfield Φ) G,
      ∃ (K : Subfield Φ) (V : ITI K G),
        (⟨K, V⟩ : IΩ Φ G) ∈ ESet W.toITI ∧ Nonempty ((repBaseChange Φ).obj V.rep ≅ X.rep) :=
  ⟨sigmaMap p X, (sigmaMap_eq_iff p).mp rfl, fun _ hW ↦ ((sigmaMap_eq_iff p).mpr hW).symm⟩

/-- **Theorem 7(a), Green theory invariants**: if `Σ(X) = W` via `(K, V) ∈ ℰ(W)` with
`V ⊗_K Φ ≅ X` and `Q` is a Green vertex of `W`, `H = N_G(Q)`, then `V ∈ ITS(KG)`, `Q` is a
Green vertex of `V` and `X`, `𝒴^h ∣ 𝒱 ⊗_K Φ` for some `h ∈ H`, and `Gr_G^H(X) ∣ Gr_G^H(V) ⊗_K Φ`. -/
theorem theorem7_sigma_vertex_source_greenCorr (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [Algebra.IsAlgebraic (primeSubfield Φ) Φ]
    {W : ITS (primeSubfield Φ) G} {Q : Subgroup G} (hQ : W.toITI.IsGreenVertex Q)
    {X : ITS Φ G} {K : Subfield Φ} {V : ITI K G}
    (hmem : (⟨K, V⟩ : IΩ Φ G) ∈ ESet W.toITI)
    (hIso : Nonempty ((repBaseChange Φ).obj V.rep ≅ X.rep)) :
    V.IsSimple ∧ V.IsGreenVertex Q ∧ X.toITI.IsGreenVertex Q ∧
      (∀ (𝒱 : ITI K Q) (𝒴 : ITI Φ Q),
        V.IsGreenSource Q 𝒱 → X.toITI.IsGreenSource Q 𝒴 →
          ∃ (h : G) (hh : h ∈ Subgroup.normalizer (Q : Set G)),
            Nonempty (Retract (Rep.normalizerConj Q hh 𝒴.rep)
              ((repBaseChange Φ).obj 𝒱.rep))) ∧
      (∀ (V_H : ITI K (Subgroup.normalizer (Q : Set G)))
         (X_H : ITI Φ (Subgroup.normalizer (Q : Set G))),
        V.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) V_H →
        X.toITI.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) X_H →
          Nonempty (Retract X_H.rep ((repBaseChange Φ).obj V_H.rep))) := by
  have hiff := (tfae_simple_eSet p W.toITI).out 1 3
  have hV_sim : V.IsSimple := hiff.mp W.isSimple_toITI ⟨K, V⟩ hmem
  obtain ⟨eX⟩ := ITI.rep_iso_of_mk (indecomposable_of_simple X.rep)
  obtain ⟨eIso⟩ := hIso
  exact ⟨hV_sim, theorem6_gamma_vertex_source_greenCorr p hQ hmem ⟨eIso ≪≫ eX.symm⟩⟩

/-- **Theorem 7(b)** of Harris (`arXiv:2501.17197v5`): `Σ⁻¹(W) ≠ ∅` for every `W ∈ ITS(FG)`. -/
theorem theorem7_sigma_fiber_nonempty (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [IsAlgClosure (primeSubfield Φ) Φ] (W : ITS (primeSubfield Φ) G) :
    (sigmaMap (Φ := Φ) (G := G) p ⁻¹' {W}).Nonempty := by
  have _ : Algebra.IsAlgebraic (primeSubfield Φ) Φ :=
    IsAlgClosure.isAlgebraic (R := primeSubfield Φ) (K := Φ)
  obtain ⟨Y, hY⟩ := theorem6_gamma_fiber_nonempty (Φ := Φ) (G := G) p W.toITI
  have hΓ : gammaMap p Y = W.toITI := Set.mem_singleton_iff.mp hY
  obtain ⟨K, V, hmem, hIso⟩ := (gammaMap_eq_iff p).mp hΓ
  have hY_sim : Y.IsSimple := (remark5_simple_eSet p W hmem).2.1 Y hIso
  let X : ITS Φ G := itsEquivSimpleITI.symm ⟨Y, hY_sim⟩
  have hX_toITI : X.toITI = Y :=
    congrArg Subtype.val (itsEquivSimpleITI.apply_symm_apply ⟨Y, hY_sim⟩)
  refine ⟨X, ?_⟩
  change sigmaMap p X = W
  apply ITS.toITI_injective
  rw [sigmaMap_toITI, hX_toITI, hΓ]

/-- **Theorem 7(c)** of Harris (`arXiv:2501.17197v5`): the fibers `{Σ⁻¹(W) | W ∈ ITS(FG)}` form a
partition of `ITS(ΦG)` into disjoint nonempty subsets. -/
theorem theorem7_sigma_partition (p : ℕ) [Fact p.Prime] [CharP Φ p]
    [IsAlgClosure (primeSubfield Φ) Φ] :
    (Set.univ : Set (ITS Φ G)) =
        ⋃ W : ITS (primeSubfield Φ) G, sigmaMap (Φ := Φ) (G := G) p ⁻¹' {W} ∧
      Pairwise (fun W₁ W₂ : ITS (primeSubfield Φ) G ↦
        Disjoint (sigmaMap (Φ := Φ) (G := G) p ⁻¹' {W₁})
          (sigmaMap (Φ := Φ) (G := G) p ⁻¹' {W₂})) ∧
      ∀ W : ITS (primeSubfield Φ) G, (sigmaMap (Φ := Φ) (G := G) p ⁻¹' {W}).Nonempty := by
  have _ : Algebra.IsAlgebraic (primeSubfield Φ) Φ :=
    IsAlgClosure.isAlgebraic (R := primeSubfield Φ) (K := Φ)
  refine ⟨?_, ?_, theorem7_sigma_fiber_nonempty p⟩
  · ext X
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, true_iff]
    exact ⟨sigmaMap p X, rfl⟩
  · intro W₁ W₂ hne
    refine Set.disjoint_left.mpr fun X h₁ h₂ ↦ hne ?_
    exact (Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂)

end Theorem7

/-! ### Remark 8: Finiteness of `ITS(KG)`, cardinality formula, and non-vacuity -/

section Remark8

/-- For any field `K` and finite group `G`, the set `ITS(KG)` of isomorphism classes of
finite-dimensional simple `KG`-modules is finite (every simple `KG`-module appears as a
composition factor of the regular module `K[G]`). -/
theorem finite_ITS (K G : Type u) [Field K] [Group G] [Finite G] : Finite (ITS K G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have _ : Module.Finite K K[G] := Module.Finite.of_basis (MonoidAlgebra.basis G K)
  have _ : IsNoetherian K[G] K[G] :=
    isNoetherian_of_tower K (inferInstance : IsNoetherian K K[G])
  have _ : IsArtinian K[G] K[G] :=
    isArtinian_of_tower K (inferInstance : IsArtinian K K[G])
  obtain ⟨s₀, hs₀_head, hs₀_last⟩ := exists_compositionSeries_of_isNoetherian_isArtinian K[G] K[G]
  have hfactor (S : ITS K G) : ∃ i : Fin s₀.length,
      Nonempty (S.rep.ρ.asModule ≃ₗ[K[G]]
        (↥(s₀ i.succ) ⧸ (s₀ i.castSucc).comap (s₀ i.succ).subtype)) := by
    have _ : S.rep.ρ.IsIrreducible := Rep.isIrreducible_of_simple S.rep
    have _ : IsSimpleModule K[G] S.rep.ρ.asModule := inferInstance
    have _ : Nontrivial S.rep.ρ.asModule := IsSimpleModule.nontrivial K[G] S.rep.ρ.asModule
    obtain ⟨v, hv0⟩ := exists_ne (0 : S.rep.ρ.asModule)
    let φ : K[G] →ₗ[K[G]] S.rep.ρ.asModule := LinearMap.toSpanSingleton K[G] S.rep.ρ.asModule v
    have hφ_ne : LinearMap.range φ ≠ ⊥ := fun hbot ↦ hv0 <| by
      have hmem : v ∈ LinearMap.range φ := ⟨1, by simp [φ]⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hmem
    have hφ_surj : Function.Surjective φ := by
      have htop : LinearMap.range φ = ⊤ :=
        (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range φ)).resolve_left hφ_ne
      exact LinearMap.range_eq_top.mp htop
    let eQuot : (K[G] ⧸ LinearMap.ker φ) ≃ₗ[K[G]] S.rep.ρ.asModule :=
      φ.quotKerEquivOfSurjective hφ_surj
    have _ : IsSimpleModule K[G] (K[G] ⧸ LinearMap.ker φ) := IsSimpleModule.congr eQuot
    have hcov : LinearMap.ker φ ⋖ (⊤ : Submodule K[G] K[G]) :=
      (covBy_iff_quot_is_simple le_top).mpr <|
        IsSimpleModule.congr
          (Submodule.Quotient.equiv
            ((LinearMap.ker φ).comap (⊤ : Submodule K[G] K[G]).subtype)
            (LinearMap.ker φ) Submodule.topEquiv (by
              ext ⟨x, _⟩; simp [Submodule.mem_comap]))
    have _ : IsNoetherian K[G] (LinearMap.ker φ) := inferInstance
    have _ : IsArtinian K[G] (LinearMap.ker φ) := inferInstance
    obtain ⟨sI, hsI_head, hsI_last⟩ :=
      exists_compositionSeries_of_isNoetherian_isArtinian K[G] (LinearMap.ker φ)
    let sI_amb : CompositionSeries (Submodule K[G] K[G]) :=
      sI.map
        { toFun := Submodule.map (LinearMap.ker φ).subtype
          map_rel' := fun {a b} hab ↦ by
            change a ⋖ b at hab
            change Submodule.map (LinearMap.ker φ).subtype a ⋖
              Submodule.map (LinearMap.ker φ).subtype b
            have hinj := Submodule.injective_subtype (LinearMap.ker φ)
            rw [covBy_iff_quot_is_simple (Submodule.map_mono hab.le)]
            have _ := (covBy_iff_quot_is_simple hab.le).mp hab
            exact IsSimpleModule.congr
              (Submodule.Quotient.equiv
                ((Submodule.map (LinearMap.ker φ).subtype a).comap
                  (Submodule.map (LinearMap.ker φ).subtype b).subtype)
                (a.comap b.subtype)
                (Submodule.equivMapOfInjective _ hinj b).symm (by
                  ext ⟨x, hx⟩
                  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
                  constructor
                  · rintro ⟨⟨y, hyb⟩, hya, hyx⟩
                    rcases hya with ⟨z, hza, rfl⟩
                    have hzx : z = x := by
                      have h1 := congrArg (Submodule.equivMapOfInjective _ hinj b) hyx
                      have h2 : (⟨(z : K[G]), hyb⟩ :
                          ↥(Submodule.map (LinearMap.ker φ).subtype b)) =
                          Submodule.equivMapOfInjective _ hinj b ⟨x, hx⟩ := by simpa using h1
                      exact hinj (congrArg (fun t :
                        ↥(Submodule.map (LinearMap.ker φ).subtype b) ↦ (t : K[G])) h2)
                    exact hzx ▸ hza
                  · intro hxa
                    refine ⟨Submodule.equivMapOfInjective _ hinj b ⟨x, hx⟩,
                      ⟨x, hxa, rfl⟩,
                      (Submodule.equivMapOfInjective _ hinj b).symm_apply_apply ⟨x, hx⟩⟩)) }
    have hsI_amb_head : sI_amb.head = ⊥ := by
      change Submodule.map (LinearMap.ker φ).subtype sI.head = ⊥
      rw [hsI_head, Submodule.map_bot]
    have hsI_amb_last : sI_amb.last = LinearMap.ker φ := by
      change Submodule.map (LinearMap.ker φ).subtype sI.last = LinearMap.ker φ
      rw [hsI_last, Submodule.map_top, Submodule.range_subtype]
    let sS : CompositionSeries (Submodule K[G] K[G]) :=
      sI_amb.snoc ⊤ (hsI_amb_last.symm ▸ hcov)
    have hsS_head : sS.head = ⊥ := by
      rw [RelSeries.head_snoc]
      exact hsI_amb_head
    have hsS_last : sS.last = ⊤ := RelSeries.last_snoc _ _ _
    obtain ⟨eJH, hJH⟩ :=
      CompositionSeries.jordan_holder sS s₀ (hsS_head.trans hs₀_head.symm)
        (hsS_last.trans hs₀_last.symm)
    let j : Fin sS.length := Fin.last sI_amb.length
    have hj_cast : sS j.castSucc = LinearMap.ker φ := by
      have h1 := RelSeries.snoc_castSucc sI_amb ⊤ (hsI_amb_last.symm ▸ hcov)
        (Fin.last sI_amb.length)
      exact h1.trans hsI_amb_last
    have hj_succ : sS j.succ = ⊤ := RelSeries.last_snoc _ _ _
    let eStep := (hJH j).linearEquiv
    let eTopQuot : (K[G] ⧸ LinearMap.ker φ) ≃ₗ[K[G]]
        (↥(sS j.succ) ⧸ (sS j.castSucc).comap (sS j.succ).subtype) :=
      Submodule.Quotient.equiv _ _
        (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hj_succ.symm))
        (by ext x; simp [Submodule.mem_comap, hj_cast])
    exact ⟨eJH j, ⟨eQuot.symm.trans (eTopQuot.trans eStep)⟩⟩
  let f : ITS K G → Fin s₀.length := fun S ↦ Classical.choose (hfactor S)
  refine Finite.of_injective f fun S₁ S₂ hEq ↦ ?_
  obtain ⟨e₁⟩ := Classical.choose_spec (hfactor S₁)
  obtain ⟨e₂⟩ := Classical.choose_spec (hfactor S₂)
  have hEq' : Classical.choose (hfactor S₁) = Classical.choose (hfactor S₂) := hEq
  have hMod : S₁.rep.ρ.asModule ≃ₗ[K[G]] S₂.rep.ρ.asModule := by
    rw [hEq'] at e₁
    exact e₁.trans e₂.symm
  let eModCat : (Rep.equivalenceModuleMonoidAlgebra (k := K) (G := G)).functor.obj S₁.rep ≅
      (Rep.equivalenceModuleMonoidAlgebra (k := K) (G := G)).functor.obj S₂.rep :=
    hMod.toModuleIso
  let eRep : S₁.rep ≅ S₂.rep :=
    (Rep.equivalenceModuleMonoidAlgebra (k := K) (G := G)).functor.preimageIso eModCat
  rw [← ITS.mk_rep S₁, ← ITS.mk_rep S₂, ITS.mk_eq_mk_iff]
  exact ⟨eRep⟩

/-- **Remark 8 (cardinality formula)** of Harris (`arXiv:2501.17197v5`): for any finite group `G`
and algebraic closure `Φ = F̄` of its prime subfield `F` of characteristic `p`,
`|ITS(ΦG)| = ∑_{W ∈ ITS(FG)} |Σ⁻¹(W)|`. -/
theorem remark8_card_ITS_formula {Φ G : Type u} [Field Φ] [Group G] [Finite G] (p : ℕ)
    [Fact p.Prime] [CharP Φ p] [IsAlgClosure (primeSubfield Φ) Φ] :
    let _ : Algebra.IsAlgebraic (primeSubfield Φ) Φ :=
      IsAlgClosure.isAlgebraic (R := primeSubfield Φ) (K := Φ)
    let _ : Fintype (ITS (primeSubfield Φ) G) :=
      @Fintype.ofFinite _ (finite_ITS (primeSubfield Φ) G)
    Nat.card (ITS Φ G) =
      ∑ W : ITS (primeSubfield Φ) G,
        Nat.card (sigmaMap (Φ := Φ) (G := G) p ⁻¹' {W}) := by
  have _ : Algebra.IsAlgebraic (primeSubfield Φ) Φ :=
    IsAlgClosure.isAlgebraic (R := primeSubfield Φ) (K := Φ)
  have _ : Finite (ITS (primeSubfield Φ) G) := finite_ITS (primeSubfield Φ) G
  have _ : Finite (ITS Φ G) := finite_ITS Φ G
  let _ : Fintype (ITS (primeSubfield Φ) G) := Fintype.ofFinite (ITS (primeSubfield Φ) G)
  have hfiber (W : ITS (primeSubfield Φ) G) :
      Finite (sigmaMap (Φ := Φ) (G := G) p ⁻¹' {W}) := inferInstance
  let e : (Σ W : ITS (primeSubfield Φ) G,
      { X : ITS Φ G // sigmaMap (Φ := Φ) (G := G) p X = W }) ≃ ITS Φ G :=
    Equiv.sigmaFiberEquiv (sigmaMap (Φ := Φ) (G := G) p)
  rw [← Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun W _ ↦ rfl

/-- Every fiber in the Remark 8 cardinality formula is finite and strictly positive. -/
theorem remark8_card_ITS_pos_fibers {Φ G : Type u} [Field Φ] [Group G] [Finite G] (p : ℕ)
    [Fact p.Prime] [CharP Φ p] [IsAlgClosure (primeSubfield Φ) Φ]
    (W : ITS (primeSubfield Φ) G) :
    let _ : Algebra.IsAlgebraic (primeSubfield Φ) Φ :=
      IsAlgClosure.isAlgebraic (R := primeSubfield Φ) (K := Φ)
    0 < Nat.card (sigmaMap (Φ := Φ) (G := G) p ⁻¹' {W}) := by
  have _ : Algebra.IsAlgebraic (primeSubfield Φ) Φ :=
    IsAlgClosure.isAlgebraic (R := primeSubfield Φ) (K := Φ)
  have _ : Finite (ITS Φ G) := finite_ITS Φ G
  have _ : Nonempty (sigmaMap (Φ := Φ) (G := G) p ⁻¹' {W}) :=
    (theorem7_sigma_fiber_nonempty p W).to_subtype
  exact Nat.card_pos

/-- Auxiliary `IsAlgClosure` instance showing `AlgebraicClosure (ZMod p)` is an algebraic closure
of its prime subfield `primeSubfield (AlgebraicClosure (ZMod p))`. -/
theorem isAlgClosure_primeSubfield_algebraicClosure_zmod (p : ℕ) [Fact p.Prime] :
    IsAlgClosure (primeSubfield (AlgebraicClosure (ZMod p))) (AlgebraicClosure (ZMod p)) := by
  let Φ := AlgebraicClosure (ZMod p)
  refine ⟨inferInstance, ⟨fun x ↦ ?_⟩⟩
  have hint : IsIntegral (ZMod p) x :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) x).isIntegral
  obtain ⟨q, hq_mon, hq_eval⟩ := hint
  let φ : ZMod p →+* primeSubfield Φ := (zmodEquivPrimeSubfield (Φ := Φ) p).toRingHom
  have hcomp : (algebraMap (primeSubfield Φ) Φ).comp φ = algebraMap (ZMod p) Φ := by
    ext n
    have hn : (n.val : ZMod p) = n := ZMod.natCast_zmod_val n
    rw [← hn, map_natCast, map_natCast]
  refine (IsIntegral.isAlgebraic (R := primeSubfield Φ) ⟨q.map φ, hq_mon.map φ, ?_⟩)
  rw [Polynomial.eval₂_map, hcomp]
  exact hq_eval

/-- **Non-vacuity verification on a genuine modular instance**: for the non-abelian group
`G = S_3 = Equiv.Perm (Fin 3)` (order 6, divisible by `p = 2`) and
`Φ = AlgebraicClosure (ZMod 2)`, all standing hypotheses of Harris's classification hold,
`ITS(FG)` and `ITS(ΦG)` are finite and nonempty, every fiber of `Σ` is nonempty, and the
Remark 8 cardinality formula holds. -/
theorem nonvacuity_S3_char2 :
    let Φ := AlgebraicClosure (ZMod 2)
    let G := Equiv.Perm (Fin 3)
    let _ : IsAlgClosure (primeSubfield Φ) Φ :=
      isAlgClosure_primeSubfield_algebraicClosure_zmod 2
    let _ : Algebra.IsAlgebraic (primeSubfield Φ) Φ :=
      IsAlgClosure.isAlgebraic (R := primeSubfield Φ) (K := Φ)
    let _ : Fintype (ITS (primeSubfield Φ) G) :=
      @Fintype.ofFinite _ (finite_ITS (primeSubfield Φ) G)
    0 < Nat.card (ITS (primeSubfield Φ) G) ∧
      0 < Nat.card (ITS Φ G) ∧
      Nat.card (ITS Φ G) =
        ∑ W : ITS (primeSubfield Φ) G,
          Nat.card (sigmaMap (Φ := Φ) (G := G) 2 ⁻¹' {W}) := by
  let Φ := AlgebraicClosure (ZMod 2)
  let G := Equiv.Perm (Fin 3)
  let _ : IsAlgClosure (primeSubfield Φ) Φ :=
    isAlgClosure_primeSubfield_algebraicClosure_zmod 2
  have _ : Algebra.IsAlgebraic (primeSubfield Φ) Φ :=
    IsAlgClosure.isAlgebraic (R := primeSubfield Φ) (K := Φ)
  have _ : Finite (ITS (primeSubfield Φ) G) := finite_ITS (primeSubfield Φ) G
  have _ : Finite (ITS Φ G) := finite_ITS Φ G
  let _ : Fintype (ITS (primeSubfield Φ) G) :=
    @Fintype.ofFinite _ (finite_ITS (primeSubfield Φ) G)
  let F := primeSubfield Φ
  let W_rep : Rep.{0} F G := Rep.trivial F G F
  have hW_irr : W_rep.ρ.IsIrreducible := by
    have _ : Nontrivial (Subrepresentation W_rep.ρ) := by
      refine ⟨⟨⊥, ⊤, fun h ↦ one_ne_zero (α := F) ?_⟩⟩
      exact (show (1 : F) ∈ (⊥ : Subrepresentation W_rep.ρ).toSubmodule from
        h ▸ Submodule.mem_top)
    refine ⟨fun P ↦ ?_⟩
    by_cases hP : P.toSubmodule = ⊥
    · exact Or.inl (Subrepresentation.ext hP)
    · right
      obtain ⟨c, hcP, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
      refine Subrepresentation.ext (eq_top_iff.mpr fun x _ ↦ ?_)
      have hx : (x * c⁻¹) • c = x := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc0]
      rw [← hx]
      exact P.toSubmodule.smul_mem (x * c⁻¹) hcP
  have _ : Simple W_rep := (Rep.simple_iff_isIrreducible W_rep).mpr hW_irr
  have _ : Module.Finite F W_rep := inferInstanceAs (Module.Finite F F)
  let W : ITS F G := ITS.mk W_rep
  have _ : Nonempty (ITS F G) := ⟨W⟩
  obtain ⟨X, _⟩ := theorem7_sigma_fiber_nonempty (Φ := Φ) (G := G) 2 W
  have _ : Nonempty (ITS Φ G) := ⟨X⟩
  exact ⟨Nat.card_pos, Nat.card_pos, remark8_card_ITS_formula (Φ := Φ) (G := G) 2⟩

end Remark8

end

end Papers.arxiv_2501_17197
