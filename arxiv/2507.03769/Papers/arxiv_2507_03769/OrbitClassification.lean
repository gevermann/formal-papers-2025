module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RepresentationTheory.Character
public import Papers.arxiv_2507_03769.AdjointClasses
public import Papers.arxiv_2507_03769.CoadjointOrbits
public import Papers.arxiv_2507_03769.OrbitRepresentations
public import Papers.arxiv_2507_03769.TwoDiagonalGroup
public import TauCeti.RepresentationTheory.CharacterTable.Completeness

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.StdBasis
import Papers.arxiv_2507_03769.BasicRepresentations
import Papers.arxiv_2507_03769.PolarizationSetup
import TauCeti.RepresentationTheory.CharacterTable.IrreducibleClassification
import TauCeti.RepresentationTheory.Irreducible

/-!
# Irreducibility, Completeness, and Kirillov Classification of Orbit Representations

For a finite field `Fq` and a nontrivial complex additive character `e : AddChar Fq ℂ`, this
module establishes character injectivity and pairwise inequivalence of the coadjoint-orbit
representations `orbitRep e Ω` and `orbitPiTensorRep e Ω` of `TwoDiagonalGroup n Fq = TD_n(Fq)`,
proves that all coadjoint-orbit representations are irreducible, establishes the Plancherel
sum-of-squares identity and equality between the numbers of coadjoint orbits, conjugacy classes,
and adjoint classes, and proves Kirillov's orbit-method classification of all irreducible complex
representations of `TwoDiagonalGroup n Fq` in Lean with standard Lean axioms.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `orbitRep_character_injective`, `orbitPiTensorRep_character_injective`,
  `pairwise_isEmpty_equiv_orbitRep`, `pairwise_isEmpty_equiv_orbitPiTensorRep`
- `isIrreducible_orbitRep`, `isIrreducible_orbitPiTensorRep`
- `sum_finrank_sq_orbitRep`, `sum_finrank_sq_orbitRep_eq_pow`, `sum_finrank_sq_orbitPiTensorRep`
- `card_coadjointOrbit_eq_card_conjClasses`, `fintypeCard_coadjointOrbit_eq_card_conjClasses`,
  `card_coadjointOrbit_eq_card_adjointClass`, `fintypeCard_coadjointOrbit_eq_natCard_adjointClass`
- `basisOfOrbitRepCharacters`, `coe_basisOfOrbitRepCharacters`, `basisOfOrbitRepCharacters_apply`,
  `existsUnique_coadjointOrbit_of_isIrreducible`,
  `existsUnique_coadjointOrbit_piTensor_of_isIrreducible`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`):
  - Section 4.3, lines 1121–1125 & Section 5.4, lines 1817–1893:
    `orbitRep_character_injective`, `orbitPiTensorRep_character_injective`,
    `pairwise_isEmpty_equiv_orbitRep`, `pairwise_isEmpty_equiv_orbitPiTensorRep`.
  - Section 4.3.1, lines 1135–1138: `isIrreducible_orbitRep`, `isIrreducible_orbitPiTensorRep`.
  - Section 4.3.2, lines 1139–1144, equation (8): `sum_finrank_sq_orbitRep`,
    `sum_finrank_sq_orbitRep_eq_pow`, `card_coadjointOrbit_eq_card_conjClasses`,
    `card_coadjointOrbit_eq_card_adjointClass`, `basisOfOrbitRepCharacters`,
    `existsUnique_coadjointOrbit_of_isIrreducible`,
    `existsUnique_coadjointOrbit_piTensor_of_isIrreducible`.

## Formalization Notes

None in the material formalized in this module. (On line 1141, the prose casually writes
`q^{2n-3}` in a sentence immediately preceding the displayed equations `= q^{2n-1}` (8), which use
the true group order `q^{2n-1}` throughout.)
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2507_03769

/-! ### 1. Character Injectivity and Pairwise Inequivalence -/

section CharacterInjectivity

/-- Distinct coadjoint orbits induce distinct characters: if `e ≠ 1` and
`(orbitRep e Ω₁).character = (orbitRep e Ω₂).character`, then `Ω₁ = Ω₂`. -/
theorem orbitRep_character_injective {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) {Ω₁ Ω₂ : CoadjointOrbit n Fq}
    (hchar : (orbitRep e Ω₁).character = (orbitRep e Ω₂).character) :
    Ω₁ = Ω₂ := by
  classical
  let _ := Fintype.ofFinite Fq
  have hinj := AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one he)
  have hdim_eq : ((Fintype.card Fq : ℂ) ^ orbitHalfDim (orbitComposition Ω₁)) =
      (Fintype.card Fq : ℂ) ^ orbitHalfDim (orbitComposition Ω₂) := by
    have hc1 := congrFun hchar 1
    rw [Representation.char_one, Representation.char_one, orbitRep_finrank,
      orbitRep_finrank] at hc1
    simpa only [Nat.cast_pow] using hc1
  have hpow_nz : ((Fintype.card Fq : ℂ) ^ orbitHalfDim (orbitComposition Ω₁)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hy : orbitYCoord Ω₁ = orbitYCoord Ω₂ := by
    ext j₀; apply hinj; ext ξ
    have hc := congrFun hchar (elem 0 (Pi.single j₀ ξ))
    rw [orbitRep_character_elem_zero he Ω₁, orbitRep_character_elem_zero he Ω₂, ← hdim_eq] at hc
    have hprod_single : ∀ y : Fin (n - 1) → Fq,
        (∏ j : Fin (n - 1), e (y j * (Pi.single j₀ ξ : Fin (n - 1) → Fq) j)) = e (y j₀ * ξ) :=
      fun y ↦ by
        rw [Finset.prod_eq_single j₀]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hprod_single, hprod_single] at hc
    exact mul_left_cancel₀ hpow_nz hc
  apply coadjointOrbitEquivYAndOddFirstX.injective
  rcases p₁_eq : coadjointOrbitEquivYAndOddFirstX Ω₁ with ⟨y₁, xs₁⟩
  rcases p₂_eq : coadjointOrbitEquivYAndOddFirstX Ω₂ with ⟨y₂, xs₂⟩
  have hy₁ : y₁ = orbitYCoord Ω₁ :=
    (congrArg Sigma.fst p₁_eq).symm.trans (coadjointOrbitEquivYAndOddFirstX_fst Ω₁)
  have hy₂ : y₂ = orbitYCoord Ω₂ :=
    (congrArg Sigma.fst p₂_eq).symm.trans (coadjointOrbitEquivYAndOddFirstX_fst Ω₂)
  have hy12 : y₁ = y₂ := hy₁.trans (hy.trans hy₂.symm)
  subst hy12
  refine Sigma.ext rfl (heq_of_eq (funext fun r₀ ↦ ?_))
  have hΩ₁ : Ω₁ = coadjointOrbitEquivYAndOddFirstX.symm ⟨y₁, xs₁⟩ :=
    coadjointOrbitEquivYAndOddFirstX.eq_symm_apply.mpr p₁_eq
  have hΩ₂ : Ω₂ = coadjointOrbitEquivYAndOddFirstX.symm ⟨y₁, xs₂⟩ :=
    coadjointOrbitEquivYAndOddFirstX.eq_symm_apply.mpr p₂_eq
  let y_r₀ : Fin ((yZeroComposition y₁).blocksFun r₀.1 - 1) → Fq :=
    fun j ↦ y₁ (blockBetaIndex (yZeroComposition y₁) r₀.1 j)
  have hy_r₀ : ∀ j, y_r₀ j ≠ 0 := apply_blockBetaIndex_ne_zero y₁ r₀.1
  have hprod_nz :
      (∏ t : Fin (((yZeroComposition y₁).blocksFun r₀.1 - 1) / 2),
        y_r₀ ⟨2 * t.1 + 1, by omega⟩) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hy_r₀ _
  apply hinj; ext ξ
  let κ := ξ / ∏ t : Fin (((yZeroComposition y₁).blocksFun r₀.1 - 1) / 2),
    y_r₀ ⟨2 * t.1 + 1, by omega⟩
  let α : Fin n → Fq := fun k ↦
    let p := (yZeroComposition y₁).blocksFinEquiv.symm k
    if h : p.1 = r₀.1 then
      oddStabilizerAlpha y_r₀ κ (Fin.cast (by rw [h]) p.2)
    else 0
  have hα_emb : ∀ (r : Fin (yZeroComposition y₁).length)
      (i : Fin ((yZeroComposition y₁).blocksFun r)),
      α ((yZeroComposition y₁).embedding r i) = if h : r = r₀.1 then
        oddStabilizerAlpha y_r₀ κ (Fin.cast (by rw [h]) i) else 0 := fun r i ↦ by
    dsimp only [α]
    rw [show (yZeroComposition y₁).blocksFinEquiv.symm ((yZeroComposition y₁).embedding r i) =
      ⟨r, i⟩ from (yZeroComposition y₁).blocksFinEquiv.symm_apply_apply ⟨r, i⟩]
  have hcond : ∀ r : Fin (yZeroComposition y₁).length,
      blockOrbitAlphaCondition (yZeroComposition y₁) y₁ α r := fun r ↦ by
    by_cases hr : r = r₀.1
    · subst hr
      have hr₀_odd : Odd ((yZeroComposition y₁).blocksFun r₀.1) := r₀.2
      rw [blockOrbitAlphaCondition_of_odd hr₀_odd]
      have hstab := (oddStabilizerAlpha_adj_iff hr₀_odd hy_r₀
        (oddStabilizerAlpha y_r₀ κ)).mpr ⟨κ, rfl⟩
      have hα_same : ∀ i : Fin ((yZeroComposition y₁).blocksFun r₀.1),
          α ((yZeroComposition y₁).embedding r₀.1 i) = oddStabilizerAlpha y_r₀ κ i :=
        fun i ↦ by simp [hα_emb]
      refine ⟨fun i hi ↦ by rw [hα_same]; exact hstab.1 i hi, fun s ↦ ?_⟩
      rw [hα_same, hα_same]; exact hstab.2 s
    · rcases Nat.even_or_odd ((yZeroComposition y₁).blocksFun r) with hev | hod
      · rw [blockOrbitAlphaCondition_of_even hev]
        intro i; simp [hα_emb, hr]
      · rw [blockOrbitAlphaCondition_of_odd hod]
        exact ⟨fun i _ ↦ by simp [hα_emb, hr], fun s ↦ by simp [hα_emb, hr]⟩
  have hc := congrFun hchar (elem α 0)
  rw [hΩ₁, hΩ₂, orbitRep_character_elem_symm he y₁ xs₁ α 0,
    orbitRep_character_elem_symm he y₁ xs₂ α 0,
    ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
    ite_eq_left_iff.mpr fun h ↦ absurd hcond h] at hc
  simp only [Pi.zero_apply, mul_zero, AddChar.map_zero_eq_one, Finset.prod_const_one,
    mul_one] at hc
  have hprod_eval : ∀ xs :
      {r : Fin (yZeroComposition y₁).length // Odd ((yZeroComposition y₁).blocksFun r)} → Fq,
      (∏ r : {r : Fin (yZeroComposition y₁).length // Odd ((yZeroComposition y₁).blocksFun r)},
        e (xs r * α ((yZeroComposition y₁).embedding r.1
          ⟨0, (yZeroComposition y₁).one_le_blocksFun r.1⟩))) = e (xs r₀ * ξ) := fun xs ↦ by
    rw [Finset.prod_eq_single r₀]
    · have h0 : α ((yZeroComposition y₁).embedding r₀.1
          ⟨0, (yZeroComposition y₁).one_le_blocksFun r₀.1⟩) = ξ := by
        rw [hα_emb]
        simp only [↓reduceDIte]
        change oddStabilizerAlpha y_r₀ κ ⟨0, r₀.2.pos⟩ = ξ
        rw [oddStabilizerAlpha_zero r₀.2.pos]
        exact div_mul_cancel₀ ξ hprod_nz
      rw [h0]
    · intro r _ hne
      have hr_ne : r.1 ≠ r₀.1 := fun heq ↦ hne (Subtype.ext heq)
      simp [hα_emb, hr_ne]
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm
  rw [hprod_eval xs₁, hprod_eval xs₂] at hc
  have hpow_P_nz : ((Fintype.card Fq : ℂ) ^ orbitHalfDim (yZeroComposition y₁)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa [AddChar.mulShift_apply] using mul_left_cancel₀ hpow_P_nz hc

/-- Character injectivity for `orbitPiTensorRep e`. -/
theorem orbitPiTensorRep_character_injective {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) {Ω₁ Ω₂ : CoadjointOrbit n Fq}
    (hchar : (orbitPiTensorRep e Ω₁).character = (orbitPiTensorRep e Ω₂).character) :
    Ω₁ = Ω₂ := by
  apply orbitRep_character_injective he
  rw [← Representation.char_iso (orbitPiTensorRepEquivOrbitRep e Ω₁),
    ← Representation.char_iso (orbitPiTensorRepEquivOrbitRep e Ω₂), hchar]

/-- Distinct coadjoint orbits yield inequivalent representations `orbitRep e Ω₁` and
`orbitRep e Ω₂` (`e ≠ 1`). -/
theorem pairwise_isEmpty_equiv_orbitRep {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) :
    Pairwise fun Ω₁ Ω₂ : CoadjointOrbit n Fq ↦ IsEmpty ((orbitRep e Ω₁).Equiv (orbitRep e Ω₂)) :=
  fun _ _ hne ↦ ⟨fun φ ↦ hne (orbitRep_character_injective he (Representation.char_iso φ))⟩

/-- Distinct coadjoint orbits yield inequivalent indexed tensor-product representations
`orbitPiTensorRep e Ω₁` and `orbitPiTensorRep e Ω₂` (`e ≠ 1`). -/
theorem pairwise_isEmpty_equiv_orbitPiTensorRep {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) :
    Pairwise fun Ω₁ Ω₂ : CoadjointOrbit n Fq ↦
      IsEmpty ((orbitPiTensorRep e Ω₁).Equiv (orbitPiTensorRep e Ω₂)) :=
  fun Ω₁ Ω₂ hne ↦ ⟨fun φ ↦
    let ψ := (orbitPiTensorRepEquivOrbitRep e Ω₁).symm.trans
      (φ.trans (orbitPiTensorRepEquivOrbitRep e Ω₂))
    (pairwise_isEmpty_equiv_orbitRep he hne).elim ψ⟩

end CharacterInjectivity

/-! ### 2. Irreducibility of All Orbit Representations -/

section Irreducibility

open scoped MonoidAlgebra

private theorem basicMasterWeight_one' {m : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (Ω_r : CoadjointOrbit m Fq) (t : BasicCosetSpace m Fq) :
    e (basicPolarizationPairing (basicCanonicalDual Ω_r) (basicMasterCocycle t 1)) = 1 := by
  have h := congrFun (DFunLike.congr_fun ((basicOrbitRep e Ω_r).map_one) (fun _ ↦ 1)) t
  rw [basicOrbitRep_apply, mul_one, one_apply_eq_self] at h
  exact h

private theorem exists_block_coord_proj {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq] {e : AddChar Fq ℂ} (he : e ≠ 1) (Ω : CoadjointOrbit n Fq)
    (W : Subrepresentation (orbitRep e Ω)) (r₀ : Fin (orbitComposition Ω).length)
    (t₀ : BasicCosetSpace ((orbitComposition Ω).blocksFun r₀) Fq) :
    ∃ L : (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ) →ₗ[ℂ]
        (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ),
      (∀ h ∈ W, L h ∈ W) ∧
      ∀ (h : OrbitCosetSpace (orbitComposition Ω) Fq → ℂ)
        (ts : OrbitCosetSpace (orbitComposition Ω) Fq),
        L h ts = if ts r₀ = t₀ then h ts else 0 := by
  classical
  let _ := Fintype.ofFinite Fq
  let P := orbitComposition Ω
  let π_b := basicOrbitRep e (orbitBlockOrbits Ω r₀).1
  have hsurj := Representation.asAlgebraHom_surjective_of_isIrreducible π_b
    (isIrreducible_basicOrbitRep he (orbitBlockOrbits Ω r₀).2)
  let T : (BasicCosetSpace (P.blocksFun r₀) Fq → ℂ) →ₗ[ℂ]
      (BasicCosetSpace (P.blocksFun r₀) Fq → ℂ) :=
    { toFun := fun φ t ↦ if t = t₀ then φ t else 0
      map_add' := fun φ₁ φ₂ ↦ funext fun t ↦ by by_cases ht : t = t₀ <;> simp [ht]
      map_smul' := fun c φ ↦ funext fun t ↦ by by_cases ht : t = t₀ <;> simp [ht] }
  obtain ⟨x, hx⟩ := hsurj T
  choose ι hι using fun g_b : TwoDiagonalGroup (P.blocksFun r₀) Fq ↦
    blockProjHom_surjective (K := Fq) P (Pi.mulSingle r₀ g_b)
  have hgrp : ∀ (g_b : TwoDiagonalGroup (P.blocksFun r₀) Fq)
      (h : OrbitCosetSpace P Fq → ℂ) (ts : OrbitCosetSpace P Fq),
      orbitRep e Ω (ι g_b) h ts =
        π_b g_b (fun t ↦ h (Function.update ts r₀ t)) (ts r₀) := fun g_b h ts ↦ by
    rw [orbitRep_apply, basicOrbitRep_apply]
    congr 1
    · rw [Finset.prod_eq_single r₀]
      · rw [congrFun (hι g_b) r₀, Pi.mulSingle_eq_same]
      · intro r _ hr
        rw [congrFun (hι g_b) r, Pi.mulSingle_eq_of_ne hr, basicMasterWeight_one']
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · congr 1; ext r s
      by_cases hr : r = r₀
      · subst hr
        rw [congrFun (hι g_b) r, Pi.mulSingle_eq_same, Function.update_self]
      · rw [congrFun (hι g_b) r, Pi.mulSingle_eq_of_ne hr, Function.update_of_ne hr]
        simp
  let liftOp : ℂ[TwoDiagonalGroup (P.blocksFun r₀) Fq] →ₗ[ℂ]
      ((OrbitCosetSpace P Fq → ℂ) →ₗ[ℂ] (OrbitCosetSpace P Fq → ℂ)) :=
    (Finsupp.lsum ℂ fun g_b ↦
      LinearMap.smulRight (1 : ℂ →ₗ[ℂ] ℂ) (orbitRep e Ω (ι g_b))).comp
        (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap
  have hsingle : ∀ (g_b : TwoDiagonalGroup (P.blocksFun r₀) Fq) (c : ℂ),
      liftOp (MonoidAlgebra.single g_b c) = c • orbitRep e Ω (ι g_b) := fun g_b c ↦ by
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lsum_single,
      LinearMap.smulRight_apply, one_apply_eq_self]
  have hmem : ∀ (z : ℂ[TwoDiagonalGroup (P.blocksFun r₀) Fq]) (h : OrbitCosetSpace P Fq → ℂ),
      h ∈ W → liftOp z h ∈ W := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero =>
      intro h _
      rw [map_zero, LinearMap.zero_apply]
      exact W.toSubmodule.zero_mem
    | add z₁ z₂ ih₁ ih₂ =>
      intro h hh
      rw [map_add, LinearMap.add_apply]
      exact W.toSubmodule.add_mem (ih₁ h hh) (ih₂ h hh)
    | single g_b c =>
      intro h hh
      rw [hsingle, LinearMap.smul_apply]
      exact W.toSubmodule.smul_mem c (W.apply_mem_toSubmodule (ι g_b) hh)
  have heval : ∀ (z : ℂ[TwoDiagonalGroup (P.blocksFun r₀) Fq])
      (h : OrbitCosetSpace P Fq → ℂ) (ts : OrbitCosetSpace P Fq),
      liftOp z h ts = (π_b.asAlgebraHom z (fun t ↦ h (Function.update ts r₀ t))) (ts r₀) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => intro h ts; simp
    | add z₁ z₂ ih₁ ih₂ =>
      intro h ts
      simp [ih₁ h ts, ih₂ h ts]
    | single g_b c =>
      intro h ts
      have hs : liftOp (MonoidAlgebra.single g_b c) h ts = c * orbitRep e Ω (ι g_b) h ts := by
        rw [hsingle, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      have hr : (π_b.asAlgebraHom (MonoidAlgebra.single g_b c)
          (fun t ↦ h (Function.update ts r₀ t))) (ts r₀) =
          c * π_b g_b (fun t ↦ h (Function.update ts r₀ t)) (ts r₀) := by
        have hof : MonoidAlgebra.single g_b c = c • MonoidAlgebra.of ℂ _ g_b := by
          rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]
        rw [hof, map_smul, Representation.asAlgebraHom_of]
        rfl
      rw [hs, hr, hgrp]
  refine ⟨liftOp x, fun h hh ↦ hmem x h hh, fun h ts ↦ ?_⟩
  rw [heval x h ts, hx]
  change (if ts r₀ = t₀ then h (Function.update ts r₀ (ts r₀)) else 0) = _
  rw [Function.update_eq_self]

/-- Every general coadjoint-orbit representation `orbitRep e Ω` (`e ≠ 1`) of
`TwoDiagonalGroup n Fq` is irreducible. -/
theorem isIrreducible_orbitRep {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq] {e : AddChar Fq ℂ}
    (he : e ≠ 1) (Ω : CoadjointOrbit n Fq) :
    (orbitRep e Ω).IsIrreducible := by
  classical
  let _ := Fintype.ofFinite Fq
  let P := orbitComposition Ω
  let π := orbitRep e Ω
  have hbot_ne_top : (⊥ : Subrepresentation π) ≠ ⊤ := fun h ↦ by
    have h1 : (fun _ : OrbitCosetSpace P Fq ↦ (1 : ℂ)) ∈ (⊤ : Subrepresentation π) := trivial
    rw [← h] at h1
    have h0 : (fun _ : OrbitCosetSpace P Fq ↦ (1 : ℂ)) = 0 := h1
    exact one_ne_zero (congrFun h0 0)
  have _ : Nontrivial (Subrepresentation π) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine IsSimpleOrder.mk fun W ↦ ?_
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · refine Or.inr ?_
    have hex_nz : ∃ f ∈ W, f ≠ 0 := by
      by_contra hall; push Not at hall; apply hW; ext f
      exact ⟨fun hf ↦ hall f hf, fun hf ↦ hf.symm ▸ W.toSubmodule.zero_mem⟩
    rcases hex_nz with ⟨f₀, hf₀W, hf₀nz⟩
    rcases Function.ne_iff.mp hf₀nz with ⟨ts₀, hfts₀⟩
    choose L hLW hLeval using fun r : Fin P.length ↦ exists_block_coord_proj he Ω W r (ts₀ r)
    have hfold : ∀ rs : List (Fin P.length),
        ∃ f_rs ∈ W, ∀ ts : OrbitCosetSpace P Fq,
          f_rs ts = if (∀ r ∈ rs, ts r = ts₀ r) then f₀ ts else 0 := by
      intro rs
      induction rs with
      | nil => exact ⟨f₀, hf₀W, fun ts ↦ by simp⟩
      | cons r rs ih =>
        obtain ⟨f_rs, hf_rs_W, hf_rs_eval⟩ := ih
        refine ⟨L r f_rs, hLW r f_rs hf_rs_W, fun ts ↦ ?_⟩
        rw [hLeval r f_rs ts, hf_rs_eval ts]
        by_cases h1 : ts r = ts₀ r <;> by_cases h2 : ∀ s ∈ rs, ts s = ts₀ s <;>
          simp [h1, h2]
    obtain ⟨f₁, hf₁W, hf₁_eval⟩ := hfold (List.finRange P.length)
    have hf₁_eq : (f₀ ts₀)⁻¹ • f₁ = Pi.single ts₀ (1 : ℂ) := by
      ext ts
      rw [Pi.smul_apply, smul_eq_mul, hf₁_eval ts]
      by_cases hts : ts = ts₀
      · subst hts
        simp [inv_mul_cancel₀ hfts₀]
      · have hnot : ¬ ∀ r ∈ List.finRange P.length, ts r = ts₀ r := fun hall ↦
          hts (funext fun r ↦ hall r (List.mem_finRange r))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero, Pi.single_eq_of_ne hts]
    have hts₀W : Pi.single ts₀ (1 : ℂ) ∈ W := hf₁_eq ▸ W.toSubmodule.smul_mem (f₀ ts₀)⁻¹ hf₁W
    have hall_delta : ∀ ts₁ : OrbitCosetSpace P Fq, Pi.single ts₁ (1 : ℂ) ∈ W := fun ts₁ ↦ by
      obtain ⟨g, hg⟩ := blockProjHom_surjective (K := Fq) P
        (fun r ↦ basicCosetSection (ts₀ r - ts₁ r))
      let c : ℂ := ∏ r : Fin P.length,
        e (basicPolarizationPairing (basicCanonicalDual (orbitBlockOrbits Ω r).1)
          (basicMasterCocycle (ts₁ r) (blockProjHom P g r)))
      have hc_nz : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ addChar_apply_ne_zero e _
      have hshift_delta : π g (Pi.single ts₀ (1 : ℂ)) = c • Pi.single ts₁ (1 : ℂ) := by
        ext ts
        rw [orbitRep_apply, Pi.smul_apply, smul_eq_mul]
        have hnext : (fun r : Fin P.length ↦
            basicMasterNextCoset (ts r) (alphaCoord (blockProjHom P g r))) =
            fun r ↦ ts r + (ts₀ r - ts₁ r) := by
          ext r s; rw [congrFun hg r]; simp
        rw [hnext]
        by_cases hts : ts = ts₁
        · subst hts
          have hcancel : (fun r : Fin P.length ↦ ts r + (ts₀ r - ts r)) = ts₀ := by
            ext r s; simp
          rw [hcancel, Pi.single_eq_same, Pi.single_eq_same]
        · have hne : (fun r : Fin P.length ↦ ts r + (ts₀ r - ts₁ r)) ≠ ts₀ := fun heq ↦ hts <| by
            ext r s; have hs := congrFun (congrFun heq r) s; dsimp at hs; linear_combination hs
          rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hts, mul_zero, mul_zero]
      have hmem : π g (Pi.single ts₀ (1 : ℂ)) ∈ W := W.apply_mem_toSubmodule g hts₀W
      rw [hshift_delta] at hmem
      have heq : c⁻¹ • (c • Pi.single ts₁ (1 : ℂ)) =
          (Pi.single ts₁ (1 : ℂ) : OrbitCosetSpace P Fq → ℂ) :=
        inv_smul_smul₀ hc_nz (Pi.single ts₁ (1 : ℂ) : OrbitCosetSpace P Fq → ℂ)
      exact heq ▸ W.toSubmodule.smul_mem c⁻¹ hmem
    ext f; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hdecomp : f = ∑ ts : OrbitCosetSpace P Fq, f ts • Pi.single ts (1 : ℂ) := by
      ext ts; rw [Finset.sum_apply, Finset.sum_eq_single ts]
      · simp
      · intro us _ hus; simp [Pi.single_eq_of_ne (Ne.symm hus)]
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    rw [hdecomp]
    exact W.toSubmodule.sum_mem fun ts _ ↦ W.toSubmodule.smul_mem (f ts) (hall_delta ts)

/-- Every indexed tensor-product orbit representation `orbitPiTensorRep e Ω` (`e ≠ 1`) of
`TwoDiagonalGroup n Fq` is irreducible. -/
theorem isIrreducible_orbitPiTensorRep {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) (Ω : CoadjointOrbit n Fq) :
    (orbitPiTensorRep e Ω).IsIrreducible :=
  let φ := (orbitPiTensorRepEquivOrbitRep e Ω).symm
  Representation.isIrreducible_of_linearEquiv φ.toLinearEquiv
    (fun g v ↦ Representation.IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v)
    (isIrreducible_orbitRep he Ω)

end Irreducibility

/-! ### 3. Completeness and Kirillov's Orbit-Method Classification -/

section CompletenessAndKirillov

/-- Plancherel sum-of-squares identity: the sum of the squared complex dimensions of
`orbitRep e Ω` over all coadjoint orbits `Ω : CoadjointOrbit n Fq` equals
`Fintype.card (TwoDiagonalGroup n Fq)`. -/
theorem sum_finrank_sq_orbitRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] :
    (∑ Ω : CoadjointOrbit n Fq,
      Module.finrank ℂ (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ) ^ 2) =
      Fintype.card (TwoDiagonalGroup n Fq) := by
  have hterm : ∀ Ω : CoadjointOrbit n Fq,
      Module.finrank ℂ (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ) ^ 2 =
        Fintype.card Fq ^ coadjointOrbitDim Ω := fun Ω ↦ by
    rw [orbitRep_finrank, ← pow_mul, mul_comm, ← coadjointOrbitDim_eq_two_mul_orbitHalfDim]
  simp_rw [hterm]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub_orb : Subsingleton (CoadjointOrbit 0 Fq) :=
      ⟨fun Ω₁ Ω₂ ↦ by
        rcases mkCoadjointOrbit_surjective 0 Fq Ω₁ with ⟨F₁, rfl⟩
        rcases mkCoadjointOrbit_surjective 0 Fq Ω₂ with ⟨F₂, rfl⟩
        rw [mkCoadjointOrbit_eq_iff_blockOddInvariant]
        refine ⟨funext fun j ↦ absurd j.2 (by omega), fun r ↦ ?_⟩
        exact absurd r.2 (by have := (yZeroComposition (yCoord F₁)).length_le; omega)⟩
    have hcard_orb : Fintype.card (CoadjointOrbit 0 Fq) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨mkCoadjointOrbit 0, fun _ ↦ Subsingleton.elim _ _⟩
    have hcard_grp : Fintype.card (TwoDiagonalGroup 0 Fq) = 1 := by
      rw [Fintype.card_congr (elemEquiv 0 Fq).symm]; simp
    have hdim0 : ∀ Ω : CoadjointOrbit 0 Fq, coadjointOrbitDim Ω = 0 := fun Ω ↦ by
      rw [coadjointOrbitDim_eq_sub_oddPartCount]; omega
    simp_rw [hdim0, pow_zero, Finset.sum_const, Finset.card_univ, hcard_orb, smul_eq_mul, mul_one,
      hcard_grp]
  · exact sum_pow_coadjointOrbitDim_eq_card_group Fq hn

/-- Explicit `q ^ (2 * n - 1)` formulation of the sum of squared dimensions for `1 ≤ n`. -/
theorem sum_finrank_sq_orbitRep_eq_pow {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] (hn : 1 ≤ n) :
    (∑ Ω : CoadjointOrbit n Fq,
      Module.finrank ℂ (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ) ^ 2) =
      Fintype.card Fq ^ (2 * n - 1) := by
  rw [sum_finrank_sq_orbitRep, card_twoDiagonalGroup Fq hn]

/-- Sum-of-squares identity for the indexed tensor-product representations `orbitPiTensorRep e Ω`.
-/
theorem sum_finrank_sq_orbitPiTensorRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] :
    (∑ Ω : CoadjointOrbit n Fq,
      Module.finrank ℂ
        (⨂[ℂ] r : Fin (orbitComposition Ω).length,
          (BasicCosetSpace ((orbitComposition Ω).blocksFun r) Fq → ℂ)) ^ 2) =
      Fintype.card (TwoDiagonalGroup n Fq) := by
  simp_rw [(orbitPiTensorRepEquivOrbitRep (1 : AddChar Fq ℂ) _).toLinearEquiv.finrank_eq]
  exact sum_finrank_sq_orbitRep

/-- Over any finite field `Fq`, the number of coadjoint orbits of `TwoDiagonalGroup n Fq` equals
the number of conjugacy classes of `TwoDiagonalGroup n Fq`. -/
theorem card_coadjointOrbit_eq_card_conjClasses {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq] :
    Nat.card (CoadjointOrbit n Fq) = Nat.card (ConjClasses (TwoDiagonalGroup n Fq)) := by
  classical
  let _ := Fintype.ofFinite Fq
  let G := TwoDiagonalGroup n Fq
  let _ := Fintype.ofFinite (ConjClasses G)
  have hG_nz : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have _ : NeZero (Nat.card G : ℂ) := ⟨hG_nz⟩
  have _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG_nz
  let e := canonicalAddChar Fq
  have he := canonicalAddChar_ne_one Fq
  have _ : ∀ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).IsIrreducible := isIrreducible_orbitRep he
  obtain ⟨d, hd, hsum, ⟨algE⟩⟩ := TauCeti.exists_algEquiv_pi_matrix_conjClasses ℂ G
  have _ := hd
  choose f hf using fun Ω : CoadjointOrbit n Fq ↦
    TauCeti.exists_nonempty_equiv_blockRepresentation algE (orbitRep e Ω)
  have hinj : Function.Injective f := fun Ω₁ Ω₂ hfeq ↦ by
    obtain ⟨φ₁⟩ := hf Ω₁
    obtain ⟨φ₂⟩ := hf Ω₂
    rw [hfeq] at φ₁
    by_contra hne
    exact (pairwise_isEmpty_equiv_orbitRep he hne).elim (φ₁.trans φ₂.symm)
  have hdeg : ∀ Ω : CoadjointOrbit n Fq,
      Module.finrank ℂ (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ) = d (f Ω) := fun Ω ↦ by
    obtain ⟨φ⟩ := hf Ω
    simpa using φ.toLinearEquiv.finrank_eq
  have himg_sum : (∑ C ∈ Finset.univ.image f, d C ^ 2) =
      ∑ C : ConjClasses G, d C ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    simp_rw [← hdeg]
    rw [sum_finrank_sq_orbitRep, ← Nat.card_eq_fintype_card, ← hsum, finsum_eq_sum_of_fintype]
  have himg_univ : Finset.univ.image f = Finset.univ := by
    by_contra hne
    have hssub : Finset.univ.image f ⊂ Finset.univ :=
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)
    rcases Finset.exists_of_ssubset hssub with ⟨C₀, hC₀_mem, hC₀_not⟩
    have hpos : 0 < d C₀ ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne (d C₀))) 2
    have hlt := Finset.sum_lt_sum_of_subset (f := fun C ↦ d C ^ 2) (Finset.subset_univ _)
      hC₀_mem hC₀_not hpos (fun _ _ _ ↦ Nat.zero_le _)
    exact hlt.ne himg_sum
  have hcard : Fintype.card (CoadjointOrbit n Fq) = Fintype.card (ConjClasses G) := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj, himg_univ,
      Finset.card_univ]
  simpa only [Nat.card_eq_fintype_card] using hcard

/-- `Fintype.card` version of `card_coadjointOrbit_eq_card_conjClasses`. -/
theorem fintypeCard_coadjointOrbit_eq_card_conjClasses {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] [Fintype (ConjClasses (TwoDiagonalGroup n Fq))] :
    Fintype.card (CoadjointOrbit n Fq) = Fintype.card (ConjClasses (TwoDiagonalGroup n Fq)) := by
  simpa only [Nat.card_eq_fintype_card] using
    card_coadjointOrbit_eq_card_conjClasses (n := n) (Fq := Fq)

/-- Over any finite field `Fq`, the number of coadjoint orbits of `TwoDiagonalGroup n Fq` equals
the number of adjoint classes `AdjointClass n Fq` in its Lie algebra. -/
theorem card_coadjointOrbit_eq_card_adjointClass {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq] :
    Nat.card (CoadjointOrbit n Fq) = Nat.card (AdjointClass n Fq) := by
  rw [card_coadjointOrbit_eq_card_conjClasses,
    ← Nat.card_congr (adjointClassEquivConjClasses n Fq)]

/-- `Fintype.card` formulation of `card_coadjointOrbit_eq_card_adjointClass`. -/
theorem fintypeCard_coadjointOrbit_eq_natCard_adjointClass {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] :
    Fintype.card (CoadjointOrbit n Fq) = Nat.card (AdjointClass n Fq) := by
  rw [← Nat.card_eq_fintype_card, card_coadjointOrbit_eq_card_adjointClass]

/-- The characters of `orbitRep e Ω` (`e ≠ 1`) form a complex vector-space basis of
`TauCeti.ClassFunction ℂ (TwoDiagonalGroup n Fq)`. -/
noncomputable def basisOfOrbitRepCharacters {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) :
    Module.Basis (CoadjointOrbit n Fq) ℂ (TauCeti.ClassFunction ℂ (TwoDiagonalGroup n Fq)) :=
  have _ : Finite (TwoDiagonalGroup n Fq) := Finite.of_equiv _ (elemEquiv n Fq)
  have _ : Finite (CoadjointOrbit n Fq) := by
    have _ : Finite (TwoDiagonalDual n Fq) := Finite.of_equiv _ (dualElemEquiv n Fq).toEquiv
    exact Finite.of_surjective _ (mkCoadjointOrbit_surjective n Fq)
  have _ : Invertible (Nat.card (TwoDiagonalGroup n Fq) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have _ : ∀ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).IsIrreducible := isIrreducible_orbitRep he
  TauCeti.ClassFunction.basisOfIrreducibleCharacters (orbitRep e)
    (pairwise_isEmpty_equiv_orbitRep he) card_coadjointOrbit_eq_card_conjClasses

/-- Function coercion of `basisOfOrbitRepCharacters`. -/
@[simp] theorem coe_basisOfOrbitRepCharacters {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) :
    ⇑(basisOfOrbitRepCharacters (n := n) he) =
      fun Ω : CoadjointOrbit n Fq ↦ TauCeti.ClassFunction.ofCharacter (orbitRep e Ω) :=
  let _ : Finite (TwoDiagonalGroup n Fq) := Finite.of_equiv _ (elemEquiv n Fq)
  let _ : Finite (CoadjointOrbit n Fq) :=
    have _ : Finite (TwoDiagonalDual n Fq) := Finite.of_equiv _ (dualElemEquiv n Fq).toEquiv
    Finite.of_surjective _ (mkCoadjointOrbit_surjective n Fq)
  let _ : Invertible (Nat.card (TwoDiagonalGroup n Fq) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : ∀ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).IsIrreducible := isIrreducible_orbitRep he
  TauCeti.ClassFunction.coe_basisOfIrreducibleCharacters (orbitRep e)
    (pairwise_isEmpty_equiv_orbitRep he) card_coadjointOrbit_eq_card_conjClasses

/-- Evaluation of `basisOfOrbitRepCharacters` at a coadjoint orbit `Ω`. -/
theorem basisOfOrbitRepCharacters_apply {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) (Ω : CoadjointOrbit n Fq) :
    basisOfOrbitRepCharacters he Ω = TauCeti.ClassFunction.ofCharacter (orbitRep e Ω) :=
  congrFun (coe_basisOfOrbitRepCharacters he) Ω

/-- **Kirillov's Orbit-Method Classification for `TwoDiagonalGroup n Fq`**: for any nontrivial
additive character `e ≠ 1` and any irreducible complex representation `σ` of
`TwoDiagonalGroup n Fq` (on any complex vector space `W` in any universe), there exists a unique
coadjoint orbit `Ω : CoadjointOrbit n Fq` such that `σ` is equivalent to `orbitRep e Ω`. -/
theorem existsUnique_coadjointOrbit_of_isIrreducible {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (TwoDiagonalGroup n Fq) W) [σ.IsIrreducible] :
    ∃! Ω : CoadjointOrbit n Fq, Nonempty (σ.Equiv (orbitRep e Ω)) := by
  have _ : Finite (TwoDiagonalGroup n Fq) := Finite.of_equiv _ (elemEquiv n Fq)
  have _ : Invertible (Nat.card (TwoDiagonalGroup n Fq) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have _ : ∀ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).IsIrreducible := isIrreducible_orbitRep he
  obtain ⟨Ω, hΩ⟩ := TauCeti.ClassFunction.exists_nonempty_equiv (orbitRep e)
    (pairwise_isEmpty_equiv_orbitRep he) card_coadjointOrbit_eq_card_conjClasses σ
  refine ⟨Ω, hΩ, fun Ω' hΩ' ↦ ?_⟩
  obtain ⟨φ⟩ := hΩ
  obtain ⟨φ'⟩ := hΩ'
  by_contra hne
  exact (pairwise_isEmpty_equiv_orbitRep he hne).elim (φ'.symm.trans φ)

/-- Indexed tensor-product form of Kirillov's Orbit-Method Classification: every irreducible
complex representation `σ` of `TwoDiagonalGroup n Fq` is equivalent to `orbitPiTensorRep e Ω` for
a unique coadjoint orbit `Ω : CoadjointOrbit n Fq`. -/
theorem existsUnique_coadjointOrbit_piTensor_of_isIrreducible {n : ℕ} {Fq : Type*} [Field Fq]
    [Finite Fq] {e : AddChar Fq ℂ} (he : e ≠ 1) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (TwoDiagonalGroup n Fq) W) [σ.IsIrreducible] :
    ∃! Ω : CoadjointOrbit n Fq, Nonempty (σ.Equiv (orbitPiTensorRep e Ω)) := by
  obtain ⟨Ω, ⟨φ⟩, huniq⟩ := existsUnique_coadjointOrbit_of_isIrreducible he σ
  refine ⟨Ω, ⟨φ.trans (orbitPiTensorRepEquivOrbitRep e Ω).symm⟩, fun Ω' ⟨ψ⟩ ↦
    huniq Ω' ⟨ψ.trans (orbitPiTensorRepEquivOrbitRep e Ω')⟩⟩

end CompletenessAndKirillov

end Papers.arxiv_2507_03769
