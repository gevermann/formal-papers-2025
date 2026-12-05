module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haran Mouli, "The Index Problem for
   Subgroup Intersections", arXiv:2511.22750, https://arxiv.org/abs/2511.22750. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2511_22750.Defs

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.Tower
import Mathlib.FieldTheory.Relrank
import Mathlib.Tactic.TFAE
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic
import TauCeti.FieldTheory.GaloisGroups.Symmetric.Realization

/-!
# Compositum-Feasible Triples and Index-Realizability

This module formalizes the connection between compositum-feasible triples over arbitrary fields
and index-realizable triples from Section 2 of `arXiv:2511.22750`.

## Main declarations

- `Papers.arxiv_2511_22750.indexRealizable_of_intermediateFields`: for any finite subextensions
  `E, F` of `L / k`, the degree triple `([E : k], [F : k], [EF : k])` is index-realizable.
- `Papers.arxiv_2511_22750.indexRealizable_of_compositumFeasibleOver`: every triple
  compositum-feasible over any field `k` is index-realizable.
- `Papers.arxiv_2511_22750.compositumFeasibleOver_numberField_of_indexRealizable`: every
  index-realizable triple is compositum-feasible over some number field `k`.
- `Papers.arxiv_2511_22750.indexRealizable_tfae_compositumFeasible`: equivalence of
  index-realizability, compositum-feasibility over a number field, and compositum-feasibility over
  an arbitrary field.
- `Papers.arxiv_2511_22750.indexRealizable_iff_exists_numberField_compositumFeasible`:
  characterization via existence of a number field.
- `Papers.arxiv_2511_22750.indexRealizable_iff_exists_field_compositumFeasible`:
  characterization via existence of an arbitrary field.

## Source correspondence

- `main.tex` (`arXiv:2511.22750`):
  - `\label{thm: Inseparable Extensions}`: `indexRealizable_of_intermediateFields`,
    `indexRealizable_of_compositumFeasibleOver`.
  - Section 2 (`Corollary`): `compositumFeasibleOver_numberField_of_indexRealizable`,
    `indexRealizable_tfae_compositumFeasible`,
    `indexRealizable_iff_exists_numberField_compositumFeasible`,
    `indexRealizable_iff_exists_field_compositumFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22750

open Module IntermediateField

private theorem relfinrank_sup_le_relfinrank {k M : Type*} [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] (K A B : IntermediateField k M) (hKA : K ≤ A) (hKB : K ≤ B) :
    B.relfinrank (A ⊔ B) ≤ K.relfinrank A := by
  let A₀ : IntermediateField K M := IntermediateField.extendScalars hKA
  let B₀ : IntermediateField K M := IntermediateField.extendScalars hKB
  have hsup : A₀ ⊔ B₀ = IntermediateField.extendScalars (le_sup_of_le_left hKA : K ≤ A ⊔ B) :=
    IntermediateField.extendScalars_sup hKA hKB
  have hle : finrank K ↥(A₀ ⊔ B₀) ≤ finrank K ↥A₀ * finrank K ↥B₀ :=
    IntermediateField.finrank_sup_le A₀ B₀
  have hmul : finrank K ↥B₀ * B₀.relfinrank (A₀ ⊔ B₀) = finrank K ↥(A₀ ⊔ B₀) :=
    IntermediateField.finrank_bot_mul_relfinrank (le_sup_right : B₀ ≤ A₀ ⊔ B₀)
  have hB0_pos : 0 < finrank K ↥B₀ := by
    have : FiniteDimensional k ↥K := FiniteDimensional.left k ↥K M
    have : FiniteDimensional (↥K) M := FiniteDimensional.right k (↥K) M
    have : FiniteDimensional (↥K) ↥B₀ := FiniteDimensional.left (↥K) ↥B₀ M
    exact Module.finrank_pos
  have hrel_le : B₀.relfinrank (A₀ ⊔ B₀) ≤ finrank K ↥A₀ := by
    rw [← hmul, mul_comm (finrank K ↥A₀)] at hle
    exact Nat.le_of_mul_le_mul_left hle hB0_pos
  have hB_eq : B₀.relfinrank (A₀ ⊔ B₀) = B.relfinrank (A ⊔ B) := by
    change B₀.toSubfield.relfinrank (A₀ ⊔ B₀).toSubfield =
      B.toSubfield.relfinrank (A ⊔ B).toSubfield
    rw [hsup]
    rfl
  rw [hB_eq, ← IntermediateField.relfinrank_eq_finrank_of_le hKA] at hrel_le
  exact hrel_le

private theorem lift_separableClosure_eq_inf {k M : Type*} [Field k] [Field M] [Algebra k M]
    (K : IntermediateField k M) :
    IntermediateField.lift (separableClosure k K) = K ⊓ separableClosure k M := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    exact (map_mem_separableClosure_iff K.val).mpr hy
  · rintro ⟨hxK, hxS⟩
    refine ⟨⟨x, hxK⟩, ?_, rfl⟩
    exact (map_mem_separableClosure_iff K.val).mp hxS

private theorem separableClosure_sup_eq_of_sup_eq_top {k M : Type*} [Field k] [Field M]
    [Algebra k M] [FiniteDimensional k M] {E F : IntermediateField k M} (hEF : E ⊔ F = ⊤) :
    (E ⊓ separableClosure k M) ⊔ (F ⊓ separableClosure k M) = separableClosure k M := by
  let S := separableClosure k M
  let Es := E ⊓ S
  let Fs := F ⊓ S
  have hle : Es ⊔ Fs ≤ S := sup_le inf_le_right inf_le_right
  refine le_antisymm hle ?_
  let K₀ := Es ⊔ Fs
  rw [separableClosure_le_iff k M K₀]
  let q := ringExpChar k
  have : ExpChar k q := ringExpChar.expChar k
  have : ExpChar K₀ q := expChar_of_injective_algebraMap (algebraMap k K₀).injective q
  let T : IntermediateField K₀ M := adjoin K₀ ((E : Set M) ∪ (F : Set M))
  have hT : T = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.restrictScalars_top]
    refine top_unique ?_
    rw [← hEF]
    refine sup_le ?_ ?_
    · intro x hx
      exact subset_adjoin K₀ ((E : Set M) ∪ (F : Set M)) (Or.inl hx)
    · intro x hx
      exact subset_adjoin K₀ ((E : Set M) ∪ (F : Set M)) (Or.inr hx)
  have hT_pi : IsPurelyInseparable K₀ T := by
    rw [isPurelyInseparable_adjoin_iff_pow_mem K₀ M q]
    rintro x (hxE | hxF)
    · have : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.of_finite k E
      obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (separableClosure k E) q (⟨x, hxE⟩ : E)
      have hzM : x ^ q ^ n ∈ K₀ := by
        have h1 : ((⟨x, hxE⟩ : E) ^ q ^ n : E) = (algebraMap (separableClosure k E) E z) :=
          hz.symm
        have h2 : x ^ q ^ n = (z : E) := congrArg Subtype.val h1
        have hz_lift : ((z : E) : M) ∈ IntermediateField.lift (separableClosure k E) :=
          ⟨z, z.2, rfl⟩
        rw [lift_separableClosure_eq_inf] at hz_lift
        rw [h2]
        exact (le_sup_left : Es ≤ K₀) hz_lift
      exact ⟨n, ⟨x ^ q ^ n, hzM⟩, rfl⟩
    · have : Algebra.IsAlgebraic k F := Algebra.IsAlgebraic.of_finite k F
      obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (separableClosure k F) q (⟨x, hxF⟩ : F)
      have hzM : x ^ q ^ n ∈ K₀ := by
        have h1 : ((⟨x, hxF⟩ : F) ^ q ^ n : F) = (algebraMap (separableClosure k F) F z) :=
          hz.symm
        have h2 : x ^ q ^ n = (z : F) := congrArg Subtype.val h1
        have hz_lift : ((z : F) : M) ∈ IntermediateField.lift (separableClosure k F) :=
          ⟨z, z.2, rfl⟩
        rw [lift_separableClosure_eq_inf] at hz_lift
        rw [h2]
        exact (le_sup_right : Fs ≤ K₀) hz_lift
      exact ⟨n, ⟨x ^ q ^ n, hzM⟩, rfl⟩
  let eT : T ≃ₐ[K₀] M := (IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv
  exact eT.isPurelyInseparable

private theorem finrank_inf_separableClosure_eq_finSepDegree {k M : Type*} [Field k] [Field M]
    [Algebra k M] (K : IntermediateField k M) [FiniteDimensional k K] :
    finrank k ↥(K ⊓ separableClosure k M) = Field.finSepDegree k K := by
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  let Ks := separableClosure k K
  have hlift : IntermediateField.lift Ks = K ⊓ separableClosure k M :=
    lift_separableClosure_eq_inf K
  let e : Ks ≃ₐ[k] ↥(K ⊓ separableClosure k M) :=
    (IntermediateField.liftAlgEquiv Ks).trans (IntermediateField.equivOfEq hlift)
  have h1 : Field.finSepDegree k Ks * Field.finSepDegree Ks K = Field.finSepDegree k K :=
    Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k Ks K
  rw [Field.finSepDegree_eq_finrank_of_isSeparable k Ks,
    IsPurelyInseparable.finSepDegree_eq_one Ks K, mul_one] at h1
  rw [← e.toLinearEquiv.finrank_eq, h1]

private theorem indexRealizable_finSepDegree {k M : Type*} [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] {E F : IntermediateField k M} (hEF : E ⊔ F = ⊤) :
    IndexRealizable (Field.finSepDegree k E) (Field.finSepDegree k F) (Field.finSepDegree k M) := by
  let S := separableClosure k M
  let Es := E ⊓ S
  let Fs := F ⊓ S
  have hsup : Es ⊔ Fs = S := separableClosure_sup_eq_of_sup_eq_top hEF
  have : Algebra.IsAlgebraic k M := Algebra.IsAlgebraic.of_finite k M
  have hfinS : FiniteDimensional k ↥S := FiniteDimensional.left k ↥S M
  have hfinE : FiniteDimensional k E := FiniteDimensional.left k E M
  have hfinF : FiniteDimensional k F := FiniteDimensional.left k F M
  have hdegE : finrank k ↥Es = Field.finSepDegree k E :=
    finrank_inf_separableClosure_eq_finSepDegree E
  have hdegF : finrank k ↥Fs = Field.finSepDegree k F :=
    finrank_inf_separableClosure_eq_finSepDegree F
  have hdegS : finrank k ↥S = Field.finSepDegree k M := by
    have h1 := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k S M
    rw [Field.finSepDegree_eq_finrank_of_isSeparable k S,
      IsPurelyInseparable.finSepDegree_eq_one S M, mul_one] at h1
    exact h1
  let Ω := AlgebraicClosure k
  let ι : S →ₐ[k] Ω := IsAlgClosed.lift
  let S₀ : IntermediateField k Ω := ι.fieldRange
  have : Algebra.IsSeparable k S₀ := Algebra.IsSeparable.of_algHom k ↥S ι.equivFieldRange.symm
  have : FiniteDimensional k ↥S₀ := ι.equivFieldRange.toLinearEquiv.finiteDimensional
  let N : IntermediateField k Ω := normalClosure k S₀ Ω
  have : IsGalois k N := IsGalois.normalClosure_of_isSeparable k S₀ Ω
  have : FiniteDimensional k N := normalClosure.is_finiteDimensional k S₀ Ω
  let ι' : S →ₐ[k] N := ι.codRestrict N.toSubalgebra fun x ↦ S₀.le_normalClosure ⟨x, rfl⟩
  let E₁ : IntermediateField k S := Es.restrict (inf_le_right : Es ≤ S)
  let F₁ : IntermediateField k S := Fs.restrict (inf_le_right : Fs ≤ S)
  have hEF₁ : E₁ ⊔ F₁ = ⊤ := by
    apply IntermediateField.lift_injective S
    rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
      IntermediateField.lift_restrict, IntermediateField.lift_top, hsup]
  let EN : IntermediateField k N := E₁.map ι'
  let FN : IntermediateField k N := F₁.map ι'
  have hEFN : EN ⊔ FN = ι'.fieldRange := by
    rw [← IntermediateField.map_sup, hEF₁]
    ext x
    simp [ι']
  have hfinEN : finrank k ↥EN = Field.finSepDegree k E := by
    let e : Es ≃ₐ[k] EN := (IntermediateField.restrictAlgEquiv _).trans (E₁.equivMap ι')
    rw [← e.toLinearEquiv.finrank_eq, hdegE]
  have hfinFN : finrank k ↥FN = Field.finSepDegree k F := by
    let e : Fs ≃ₐ[k] FN := (IntermediateField.restrictAlgEquiv _).trans (F₁.equivMap ι')
    rw [← e.toLinearEquiv.finrank_eq, hdegF]
  have hfinEFN : finrank k ↥(EN ⊔ FN) = Field.finSepDegree k M := by
    rw [hEFN, ← ι'.equivFieldRange.toLinearEquiv.finrank_eq, hdegS]
  let H := EN.fixingSubgroup
  let K := FN.fixingSubgroup
  have hH_idx : H.index = Field.finSepDegree k E := by
    dsimp only [H]
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index ↥N EN, hfinEN]
  have hK_idx : K.index = Field.finSepDegree k F := by
    dsimp only [K]
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index ↥N FN, hfinFN]
  have hHK_idx : (H ⊓ K).index = Field.finSepDegree k M := by
    dsimp only [H, K]
    rw [← IntermediateField.fixingSubgroup_sup,
      ← IntermediateField.finrank_eq_fixingSubgroup_index ↥N (EN ⊔ FN), hfinEFN]
  have : Finite (N ≃ₐ[k] N) := inferInstance
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite
  exact indexRealizable_of_group (G := N ≃ₐ[k] N) (H := H) (K := K) hH_idx hK_idx hHK_idx

private theorem relfinrank_inf_separableClosure_eq_finInsepDegree {k M : Type*} [Field k] [Field M]
    [Algebra k M] (K : IntermediateField k M) [FiniteDimensional k K] :
    (K ⊓ separableClosure k M).relfinrank K = Field.finInsepDegree k K := by
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  let Ks := separableClosure k K
  have hmap : Ks.relfinrank (⊤ : IntermediateField k K) = Field.finInsepDegree k K := by
    have hmul : finrank k ↥Ks * Ks.relfinrank (⊤ : IntermediateField k K) = finrank k K := by
      rw [IntermediateField.finrank_bot_mul_relfinrank (le_top : Ks ≤ ⊤),
        IntermediateField.finrank_top']
    have hdeg := Field.finSepDegree_mul_finInsepDegree k K
    have hsep := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k Ks K
    rw [Field.finSepDegree_eq_finrank_of_isSeparable k Ks,
      IsPurelyInseparable.finSepDegree_eq_one Ks K, mul_one] at hsep
    rw [← hsep, ← hmul] at hdeg
    exact Nat.mul_left_cancel (Module.finrank_pos (R := k) (M := ↥Ks)) hdeg.symm
  have h1 := IntermediateField.relfinrank_map_map Ks (⊤ : IntermediateField k K) K.val
  have htop : (⊤ : IntermediateField k K).map K.val = K := by
    change IntermediateField.lift (⊤ : IntermediateField k ↥K) = K
    exact IntermediateField.lift_top (F := k) K
  have hKs : Ks.map K.val = K ⊓ separableClosure k M := lift_separableClosure_eq_inf K
  rw [hKs, htop] at h1
  exact h1.trans hmap

private theorem indexRealizable_finInsepDegree {k M : Type*} [Field k] [Field M] [Algebra k M]
    [FiniteDimensional k M] {E F : IntermediateField k M} (hEF : E ⊔ F = ⊤) :
    IndexRealizable (Field.finInsepDegree k E) (Field.finInsepDegree k F)
      (Field.finInsepDegree k M) := by
  have hfinE : FiniteDimensional k E := FiniteDimensional.left k E M
  have hfinF : FiniteDimensional k F := FiniteDimensional.left k F M
  have : Algebra.IsAlgebraic k E := Algebra.IsAlgebraic.of_finite k E
  have : Algebra.IsAlgebraic k F := Algebra.IsAlgebraic.of_finite k F
  let ai := Field.finInsepDegree k E
  let bi := Field.finInsepDegree k F
  let ci := Field.finInsepDegree k M
  have hai_pos : 0 < ai := NeZero.pos ai
  have hbi_pos : 0 < bi := NeZero.pos bi
  have hci_pos : 0 < ci := NeZero.pos ci
  have hdvd_a : ai ∣ ci :=
    ⟨Field.finInsepDegree E M, (Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic k E M).symm⟩
  have hdvd_b : bi ∣ ci :=
    ⟨Field.finInsepDegree F M, (Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic k F M).symm⟩
  have hlcm : Nat.lcm ai bi ∣ ci := Nat.lcm_dvd hdvd_a hdvd_b
  let q := ringExpChar k
  have : ExpChar k q := ringExpChar.expChar k
  obtain ⟨α, hα⟩ := _root_.finInsepDegree_eq_pow k E q
  obtain ⟨β, hβ⟩ := _root_.finInsepDegree_eq_pow k F q
  obtain ⟨γ, hγ⟩ := _root_.finInsepDegree_eq_pow k M q
  have hdvd_mul : ci ∣ ai * bi := by
    rcases expChar_is_prime_or_one k q with hq | hq1
    · have hq1 : 1 < q := hq.one_lt
      let S := separableClosure k M
      let Es := E ⊓ S
      let Fs := F ⊓ S
      have hS_sup : Es ⊔ Fs = S := separableClosure_sup_eq_of_sup_eq_top hEF
      have hci_eq : ci = S.relfinrank ⊤ := by
        rw [IntermediateField.relfinrank_top_right]
        rfl
      have htower : S.relfinrank (E ⊔ S) * (E ⊔ S).relfinrank ⊤ = S.relfinrank ⊤ :=
        IntermediateField.relfinrank_mul_relfinrank (le_sup_right : S ≤ E ⊔ S) le_top
      have h1 : S.relfinrank (E ⊔ S) ≤ Es.relfinrank E :=
        relfinrank_sup_le_relfinrank Es E S inf_le_left (hS_sup ▸ le_sup_left)
      have h2 : (E ⊔ S).relfinrank ⊤ ≤ Fs.relfinrank F := by
        have hF_sup : F ⊔ (E ⊔ S) = ⊤ := by
          rw [← sup_assoc, sup_comm F E, hEF, top_sup_eq]
        have hFs_le : Fs ≤ E ⊔ S := le_sup_of_le_right (hS_sup ▸ le_sup_right)
        simpa only [hF_sup] using relfinrank_sup_le_relfinrank Fs F (E ⊔ S) inf_le_left hFs_le
      have hle_mul : ci ≤ ai * bi := by
        rw [hci_eq, ← htower]
        dsimp only [ai, bi]
        rw [← relfinrank_inf_separableClosure_eq_finInsepDegree E,
          ← relfinrank_inf_separableClosure_eq_finInsepDegree F]
        exact Nat.mul_le_mul h1 h2
      dsimp only [ci, ai, bi] at hle_mul ⊢
      rw [hα, hβ, hγ, ← pow_add] at hle_mul ⊢
      exact Nat.pow_dvd_pow q ((Nat.pow_le_pow_iff_right hq1).mp hle_mul)
    · dsimp only [ci, ai, bi]
      rw [hα, hβ, hγ, hq1, one_pow, one_pow, one_pow, mul_one]
  exact indexRealizable_of_lcm_dvd_of_dvd_mul hai_pos hbi_pos hci_pos hlcm hdvd_mul

/-- For any field `k` (not necessarily perfect) and finite intermediate extensions `E` and `F` of
`L / k`, the triple `([E : k], [F : k], [EF : k])` is index-realizable. -/
theorem indexRealizable_of_intermediateFields {k L : Type*} [Field k] [Field L] [Algebra k L]
    (E F : IntermediateField k L) [FiniteDimensional k E] [FiniteDimensional k F] :
    IndexRealizable (Module.finrank k E) (Module.finrank k F)
      (Module.finrank k ↥(E ⊔ F)) := by
  let M := ↥(E ⊔ F)
  have : FiniteDimensional k M := IntermediateField.finiteDimensional_sup E F
  let E' : IntermediateField k M := E.restrict (le_sup_left : E ≤ E ⊔ F)
  let F' : IntermediateField k M := F.restrict (le_sup_right : F ≤ E ⊔ F)
  have hEF' : E' ⊔ F' = ⊤ := by
    apply IntermediateField.lift_injective (E ⊔ F)
    rw [IntermediateField.lift_sup, IntermediateField.lift_restrict,
      IntermediateField.lift_restrict, IntermediateField.lift_top]
  have hsep := indexRealizable_finSepDegree hEF'
  have hinsep := indexRealizable_finInsepDegree hEF'
  have hmul := indexRealizable_mul hsep hinsep
  have eE : ↥E ≃ₐ[k] ↥E' := IntermediateField.restrictAlgEquiv (le_sup_left : E ≤ E ⊔ F)
  have eF : ↥F ≃ₐ[k] ↥F' := IntermediateField.restrictAlgEquiv (le_sup_right : F ≤ E ⊔ F)
  rw [Field.finSepDegree_mul_finInsepDegree, Field.finSepDegree_mul_finInsepDegree,
    Field.finSepDegree_mul_finInsepDegree, ← eE.toLinearEquiv.finrank_eq,
    ← eF.toLinearEquiv.finrank_eq] at hmul
  exact hmul

/-- Every triple that is compositum-feasible over some field `k` is index-realizable. -/
theorem indexRealizable_of_compositumFeasibleOver {k : Type*} [Field k] {a b c : ℕ}
    (h : CompositumFeasibleOver k a b c) : IndexRealizable a b c := by
  rw [compositumFeasibleOver_iff] at h
  obtain ⟨_, _, _, L, _, _, E, F, hfinE, hfinF, rfl, rfl, rfl⟩ := h
  exact indexRealizable_of_intermediateFields E F

/-- Every index-realizable triple is compositum-feasible over some number field `k`. -/
theorem compositumFeasibleOver_numberField_of_indexRealizable {a b c : ℕ}
    (h : IndexRealizable a b c) :
    ∃ (k : Type) (_ : Field k), NumberField k ∧ CompositumFeasibleOver k a b c := by
  obtain ⟨ha, hb, hc, G, _, hfinG, H, K, hHi, hKi, hHKi⟩ :=
    (indexRealizable_iff_exists_finite_group a b c).mp h
  have : Fintype G := Fintype.ofFinite G
  let n := Fintype.card G
  have hn : 1 ≤ n := Fintype.card_pos
  let eG : G ≃ Fin n := Fintype.equivFin G
  let φ₁ : G →* Equiv.Perm G := MulAction.toPermHom G G
  have hφ₁_inj : Function.Injective φ₁ := by
    intro g₁ g₂ heq
    have := Equiv.Perm.ext_iff.mp heq 1
    simpa [φ₁] using this
  let φ : G →* Equiv.Perm (Fin n) := (Equiv.permCongrHom eG).toMonoidHom.comp φ₁
  have hφ_inj : Function.Injective φ := (Equiv.permCongrHom eG).injective.comp hφ₁_inj
  obtain ⟨f, hf_monic, hf_deg, _, hf_gal⟩ :=
    TauCeti.exists_monic_int_polynomial_hasFullSymmetricGaloisGroup n hn
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = n := by
    rw [hf_monic.natDegree_map, hf_deg]
  let L := fQ.SplittingField
  have : FiniteDimensional ℚ L := inferInstance
  have : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨eGal⟩ := hf_gal.nonempty_mulEquiv
  let eFin : Equiv.Perm (Fin fQ.natDegree) ≃* Equiv.Perm (Fin n) :=
    Equiv.permCongrHom (finCongr hfQ_deg)
  let eAut : fQ.Gal ≃* (L ≃ₐ[ℚ] L) :=
    { toFun := fun σ ↦ (σ : L ≃ₐ[ℚ] L)
      invFun := fun σ ↦ σ
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let ψ : G →* (L ≃ₐ[ℚ] L) :=
    eAut.toMonoidHom.comp (eGal.symm.toMonoidHom.comp (eFin.symm.toMonoidHom.comp φ))
  have hψ_inj : Function.Injective ψ :=
    eAut.injective.comp (eGal.symm.injective.comp (eFin.symm.injective.comp hφ_inj))
  let G' : Subgroup (L ≃ₐ[ℚ] L) := ψ.range
  let H₁ : Subgroup (L ≃ₐ[ℚ] L) := H.map ψ
  let K₁ : Subgroup (L ≃ₐ[ℚ] L) := K.map ψ
  have hG'_map : G' = (⊤ : Subgroup G).map ψ := MonoidHom.range_eq_map ψ
  have hH₁_rel : H₁.relIndex G' = a := by
    rw [hG'_map, Subgroup.relIndex_map_map_of_injective _ _ hψ_inj,
      Subgroup.relIndex_top_right, hHi]
  have hK₁_rel : K₁.relIndex G' = b := by
    rw [hG'_map, Subgroup.relIndex_map_map_of_injective _ _ hψ_inj,
      Subgroup.relIndex_top_right, hKi]
  have hHK₁_rel : (H₁ ⊓ K₁).relIndex G' = c := by
    rw [← Subgroup.map_inf H K ψ hψ_inj, hG'_map,
      Subgroup.relIndex_map_map_of_injective _ _ hψ_inj, Subgroup.relIndex_top_right, hHKi]
  let k₀ : IntermediateField ℚ L := IntermediateField.fixedField G'
  let k : Type := ↥k₀
  have : NumberField k := NumberField.of_intermediateField k₀
  have : FiniteDimensional k L := IntermediateField.finiteDimensional_fixedField G'
  have : IsGalois k L := IntermediateField.isGalois_fixedField G'
  let eSub : G' ≃* (L ≃ₐ[k] L) := IntermediateField.subgroupEquivAlgEquiv G'
  let H₀ : Subgroup G' := H₁.subgroupOf G'
  let K₀ : Subgroup G' := K₁.subgroupOf G'
  let H'' : Subgroup (L ≃ₐ[k] L) := H₀.map (eSub : ↥G' →* (L ≃ₐ[k] L))
  let K'' : Subgroup (L ≃ₐ[k] L) := K₀.map (eSub : ↥G' →* (L ≃ₐ[k] L))
  have hH''_idx : H''.index = a := by
    dsimp only [H'']
    rw [Subgroup.index_map_equiv]
    exact hH₁_rel
  have hK''_idx : K''.index = b := by
    dsimp only [K'']
    rw [Subgroup.index_map_equiv]
    exact hK₁_rel
  have hHK''_idx : (H'' ⊓ K'').index = c := by
    dsimp only [H'', K'']
    rw [← Subgroup.map_inf H₀ K₀ (eSub : ↥G' →* (L ≃ₐ[k] L)) eSub.injective,
      Subgroup.index_map_equiv]
    change (H₁.comap G'.subtype ⊓ K₁.comap G'.subtype).index = c
    rw [← Subgroup.comap_inf]
    exact hHK₁_rel
  let E : IntermediateField k L := IntermediateField.fixedField H''
  let F : IntermediateField k L := IntermediateField.fixedField K''
  have hfinE : FiniteDimensional k E := FiniteDimensional.left k E L
  have hfinF : FiniteDimensional k F := FiniteDimensional.left k F L
  have hrankE : finrank k ↥E = a := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index L E,
      IntermediateField.fixingSubgroup_fixedField, hH''_idx]
  have hrankF : finrank k ↥F = b := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index L F,
      IntermediateField.fixingSubgroup_fixedField, hK''_idx]
  have hrankEF : finrank k ↥(E ⊔ F) = c := by
    have : Finite (L ≃ₐ[k] L) := inferInstance
    have : Finite H'' := Subtype.finite
    have : Finite K'' := Subtype.finite
    rw [← Subgroup.fixedField_inf, IntermediateField.finrank_eq_fixingSubgroup_index L _,
      IntermediateField.fixingSubgroup_fixedField, hHK''_idx]
  refine ⟨k, inferInstance, inferInstance, ?_⟩
  rw [compositumFeasibleOver_iff]
  exact ⟨ha, hb, hc, L, inferInstance, inferInstance, E, F, hfinE, hfinF, hrankE, hrankF, hrankEF⟩

/-- For any triple `(a, b, c)`, index-realizability, compositum-feasibility over some number
field, and compositum-feasibility over some field are all equivalent. -/
theorem indexRealizable_tfae_compositumFeasible (a b c : ℕ) :
    List.TFAE
      [ IndexRealizable a b c,
        ∃ (k : Type) (_ : Field k), NumberField k ∧ CompositumFeasibleOver k a b c,
        ∃ (k : Type) (_ : Field k), CompositumFeasibleOver k a b c ] := by
  tfae_have 1 → 2 := compositumFeasibleOver_numberField_of_indexRealizable
  tfae_have 2 → 3 := by
    rintro ⟨k, hk, _, hcomp⟩
    exact ⟨k, hk, hcomp⟩
  tfae_have 3 → 1 := by
    rintro ⟨k, _, hcomp⟩
    exact indexRealizable_of_compositumFeasibleOver hcomp
  tfae_finish

/-- A triple `(a, b, c)` is index-realizable if and only if it is compositum-feasible over some
number field `k`. -/
theorem indexRealizable_iff_exists_numberField_compositumFeasible (a b c : ℕ) :
    IndexRealizable a b c ↔
      ∃ (k : Type) (_ : Field k), NumberField k ∧ CompositumFeasibleOver k a b c :=
  (indexRealizable_tfae_compositumFeasible a b c).out 1 2

/-- A triple `(a, b, c)` is index-realizable if and only if it is compositum-feasible over some
field `k`. -/
theorem indexRealizable_iff_exists_field_compositumFeasible (a b c : ℕ) :
    IndexRealizable a b c ↔
      ∃ (k : Type) (_ : Field k), CompositumFeasibleOver k a b c :=
  (indexRealizable_tfae_compositumFeasible a b c).out 1 3

end Papers.arxiv_2511_22750
