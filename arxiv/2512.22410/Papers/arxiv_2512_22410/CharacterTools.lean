module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangyang Meng, Yuting Yang, "Connectivity
   of $p$-subgroup posets with irreducible characters", arXiv:2512.22410,
   https://arxiv.org/abs/2512.22410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22410.Defs
public import Mathlib.GroupTheory.Complement
public import TauCeti.RepresentationTheory.Induction.ClassFunction

import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.Degree
import TauCeti.RepresentationTheory.LinearCharacter.Basic
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Tensor.External

/-!
# Irreducible Character Tools for $\Gamma_{p,e}(G)$

This module develops representation-theoretic tools used throughout the formalization of
Hangyang Meng and Yuting Yang, *Connectivity of $p$-subgroup posets with irreducible characters*
(`arXiv:2512.22410`): degree and orthonormality identities for irreducible characters, restriction
to central subgroups, abelian/linear character properties, right conjugation on $\Gamma_{p,e}(G)$,
external and internal direct products of irreducible characters, and lifts along semidirect
products.

## Main declarations

* `irredChar_one_eq_nat`, `charInnerProd_self`, `charInnerProd_irred_eq_ite`,
  `charInnerProd_smul_right`, `charInnerProd_restrict_eq_iff_of_eq_smul`
* `restrictIrredChar_eq_smul_of_le_center`, `existsUnique_irredChar_of_le_center`,
  `centralConstituent`, `centralConstituent_spec`, `centralConstituent_eq_iff`,
  `centralConstituent_restrict_eq`
* `irredChar_one_eq_one_of_isMulCommutative`, `irredChar_mul_of_isMulCommutative`,
  `card_irreducibleCharacters_of_isMulCommutative`, `restrictLinearIrredChar`,
  `restrictLinearIrredChar_apply`, `charInnerProd_restrictLinearIrredChar_ne_zero_iff`
* `gammaConjOrderIso`, `gammaConjOrderIso_subgroup`
* `externalProdIrredChar`, `externalProdIrredChar_apply`, `exists_externalProdIrredChar_eq`
* `internalProdMulEquiv`, `internalProdIrredChar`, `internalProdIrredChar_apply_mul`,
  `charInnerProd_internalProdIrredChar_left_ne_zero`,
  `charInnerProd_internalProdIrredChar_right_ne_zero`, `exists_internalProdIrredChar_eq`
* `semidirectLiftIrredChar`, `semidirectLiftIrredChar_apply_mul`,
  `semidirectLiftIrredChar_restrict_right`, `semidirectLiftIrredChar_restrict_left`
* `semidirectSubgroupLiftIrredChar`, `semidirectSubgroupLiftIrredChar_apply_mul`,
  `semidirectSubgroupLiftIrredChar_restrict_right`,
  `semidirectSubgroupLiftIrredChar_restrict_left`

## Source correspondence

* Section 2 & Section 4: background character theory (central restriction, abelian linear
  characters, direct-product characters, and semidirect-product inflation) and right conjugation
  automorphisms on `\Gamma_{p,e}(G)`.
-/

public section

namespace Papers.arxiv_2512_22410

/-! ### 1. Degree and Orthonormality of Irreducible Characters -/

section DegreeAndOrthogonality

private theorem irredCharToClassFun_eq_ofCharacter {G : Type*} [Group G] {H : Subgroup G}
    {φ : TauCeti.irreducibleCharacters ℂ H} {n : ℕ}
    {ρ : Representation ℂ H (Fin n → ℂ)} (hρ : ρ.character = φ.1) :
    irredCharToClassFun φ = TauCeti.ClassFunction.ofCharacter ρ := by
  ext h
  rw [irredCharToClassFun_apply, TauCeti.ClassFunction.ofCharacter_apply]
  exact (congrFun hρ h).symm

/-- Every irreducible character `φ ∈ Irr(H)` has degree `φ(1)` a positive natural number dividing
`|H|`. -/
theorem irredChar_one_eq_nat {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (φ : TauCeti.irreducibleCharacters ℂ H) :
    ∃ d : ℕ, 0 < d ∧ d ∣ Nat.card ↥H ∧ φ.1 1 = (d : ℂ) := by
  have : Invertible (Nat.card ↥H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ φ.2
  refine ⟨TauCeti.characterDegree ℂ i, TauCeti.characterDegree_pos ℂ i,
    TauCeti.characterDegree_dvd_card ℂ i, ?_⟩
  rw [← hi, TauCeti.irreducibleCharacter_one]

/-- Every irreducible character `φ ∈ Irr(H)` has `[φ, φ] = 1`. -/
theorem charInnerProd_self {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (φ : TauCeti.irreducibleCharacters ℂ H) :
    charInnerProd φ (irredCharToClassFun φ) = 1 := by
  let _ := Fintype.ofFinite H
  have : Invertible (Nat.card ↥H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨n, ρ, hirr, hρ⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ.2
  rw [charInnerProd_eq_characterPairing, irredCharToClassFun_eq_ofCharacter hρ,
    TauCeti.ClassFunction.characterPairing_ofCharacter_self]

/-- First orthogonality relation: `[φ, ψ] = 1` if `φ = ψ` and `0` otherwise. -/
theorem charInnerProd_irred_eq_ite {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (φ ψ : TauCeti.irreducibleCharacters ℂ H) [Decidable (φ = ψ)] :
    charInnerProd φ (irredCharToClassFun ψ) = if φ = ψ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact charInnerProd_self φ
  · let _ := Fintype.ofFinite H
    obtain ⟨n₁, ρ₁, hirr₁, hρ₁⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ.2
    obtain ⟨n₂, ρ₂, hirr₂, hρ₂⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ψ.2
    have hempty : IsEmpty (ρ₂.Equiv ρ₁) :=
      ⟨fun eqv => h (Subtype.ext (by
        rw [← hρ₁, ← hρ₂]; exact (_root_.Representation.char_iso eqv).symm))⟩
    rw [charInnerProd_eq_characterPairing, irredCharToClassFun_eq_ofCharacter hρ₁,
      irredCharToClassFun_eq_ofCharacter hρ₂]
    exact TauCeti.ClassFunction.characterPairing_ofCharacter_eq_zero ρ₁ ρ₂ hempty

/-- Scalar linearity in the second argument of `charInnerProd`. -/
theorem charInnerProd_smul_right {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (φ : TauCeti.irreducibleCharacters ℂ H) (c : ℂ) (η : TauCeti.ClassFunction ℂ H) :
    charInnerProd φ (c • η) = c * charInnerProd φ η := by
  let _ := Fintype.ofFinite H
  rw [charInnerProd_eq_characterPairing, charInnerProd_eq_characterPairing,
    map_smul, smul_eq_mul]

/-- If `ψ|_H = c • θ` for a nonzero scalar `c` and `θ ∈ Irr(H)`, then `θ` is the unique
irreducible constituent of `ψ|_H`. -/
theorem charInnerProd_restrict_eq_iff_of_eq_smul {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) {ψ : TauCeti.irreducibleCharacters ℂ K}
    {θ : TauCeti.irreducibleCharacters ℂ H} {c : ℂ} (hc : c ≠ 0)
    (heq : restrictIrredChar hle ψ = c • irredCharToClassFun θ)
    (θ' : TauCeti.irreducibleCharacters ℂ H) :
    charInnerProd θ' (restrictIrredChar hle ψ) ≠ 0 ↔ θ' = θ := by
  classical
  rw [heq, charInnerProd_smul_right, charInnerProd_irred_eq_ite]
  split_ifs with h
  · simp [h, hc]
  · simp [h]

end DegreeAndOrthogonality

/-! ### 2. Restriction to Central Subgroups -/

section CentralRestriction

/-- If `Z ≤ H` lies in the centralizer of `H` and `φ ∈ Irr(H)`, then `φ|_Z = φ(1) • θ` for a
linear irreducible character `θ ∈ Irr(Z)`. -/
theorem restrictIrredChar_eq_smul_of_le_center {G : Type*} [Group G]
    {Z H : Subgroup G} (hZH : Z ≤ H) (hZ : ∀ z ∈ Z, ∀ h ∈ H, Commute z h)
    (φ : TauCeti.irreducibleCharacters ℂ H) :
    ∃ θ : TauCeti.irreducibleCharacters ℂ Z,
      θ.1 1 = 1 ∧
      (∀ a b : Z, θ.1 (a * b) = θ.1 a * θ.1 b) ∧
      restrictIrredChar hZH φ = φ.1 1 • irredCharToClassFun θ := by
  obtain ⟨n, ρ, hirr, hρ⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ.2
  have : ρ.IsIrreducible := hirr
  have hsingle_mem : ∀ z : Z,
      MonoidAlgebra.single (⟨z.1, hZH z.2⟩ : H) (1 : ℂ) ∈
        Subalgebra.center ℂ (MonoidAlgebra ℂ H) := by
    intro z
    rw [Subalgebra.mem_center_iff]
    intro x
    rw [← MonoidAlgebra.ofCoeff_coeff x]
    refine Finsupp.induction_linear x.coeff ?_ ?_ ?_
    · simp
    · intro a b ha hb
      rw [MonoidAlgebra.ofCoeff_add, mul_add, add_mul, ha, hb]
    · intro h c
      rw [MonoidAlgebra.ofCoeff_single, MonoidAlgebra.single_mul_single,
        MonoidAlgebra.single_mul_single, one_mul, mul_one]
      have hcomm : h * (⟨z.1, hZH z.2⟩ : H) = (⟨z.1, hZH z.2⟩ : H) * h :=
        Subtype.ext (hZ z.1 z.2 h.1 h.2).symm
      rw [hcomm]
  let ω := TauCeti.Representation.centralCharacter ρ
  let cVal : Z → ℂ := fun z =>
    ω ⟨MonoidAlgebra.single (⟨z.1, hZH z.2⟩ : H) (1 : ℂ), hsingle_mem z⟩
  have hmul : ∀ z₁ z₂ : Z, cVal (z₁ * z₂) = cVal z₁ * cVal z₂ := by
    intro z₁ z₂
    dsimp only [cVal]
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    change MonoidAlgebra.single (⟨(z₁ * z₂).1, hZH (z₁ * z₂).2⟩ : H) (1 : ℂ) =
      MonoidAlgebra.single (⟨z₁.1, hZH z₁.2⟩ : H) (1 : ℂ) *
      MonoidAlgebra.single (⟨z₂.1, hZH z₂.2⟩ : H) (1 : ℂ)
    rw [MonoidAlgebra.single_mul_single, mul_one]
    congr 1
  have hone : cVal 1 = 1 := by
    dsimp only [cVal]
    have h1 : (⟨MonoidAlgebra.single (⟨(1 : Z).1, hZH (1 : Z).2⟩ : H) (1 : ℂ), hsingle_mem 1⟩ :
        Subalgebra.center ℂ (MonoidAlgebra ℂ H)) = 1 := by
      apply Subtype.ext
      rfl
    rw [h1, map_one]
  have hne0 : ∀ z : Z, cVal z ≠ 0 := by
    intro z h0
    have h1 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = cVal 1 := hone.symm
        _ = cVal (z * z⁻¹) := by rw [mul_inv_cancel]
        _ = cVal z * cVal z⁻¹ := hmul z z⁻¹
        _ = 0 := by rw [h0, zero_mul]
    exact one_ne_zero h1
  let cHom : Z →* ℂˣ :=
    { toFun := fun z => Units.mk0 (cVal z) (hne0 z)
      map_one' := Units.ext hone
      map_mul' := fun z₁ z₂ => Units.ext (hmul z₁ z₂) }
  let θ : TauCeti.irreducibleCharacters ℂ Z :=
    ⟨(Representation.ofLinearCharacter cHom).character,
      TauCeti.character_mem_irreducibleCharacters (Representation.ofLinearCharacter cHom)⟩
  have hθ_apply : ∀ z : Z, θ.1 z = cVal z := fun z =>
    Representation.char_ofLinearCharacter cHom z
  refine ⟨θ, ?_, ?_, ?_⟩
  · rw [hθ_apply, hone]
  · intro a b
    rw [hθ_apply, hθ_apply, hθ_apply, hmul]
  · ext z
    rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      irredCharToClassFun_apply, hθ_apply]
    have htr := TauCeti.Representation.trace_asAlgebraHom_center ρ
      ⟨MonoidAlgebra.single (⟨z.1, hZH z.2⟩ : H) (1 : ℂ), hsingle_mem z⟩
    have has : ρ.asAlgebraHom (MonoidAlgebra.single (⟨z.1, hZH z.2⟩ : H) (1 : ℂ)) =
        ρ ⟨z.1, hZH z.2⟩ := by
      simp [Representation.asAlgebraHom_single]
    rw [has] at htr
    have hφz : φ.1 ⟨z.1, hZH z.2⟩ = LinearMap.trace ℂ (Fin n → ℂ) (ρ ⟨z.1, hZH z.2⟩) := by
      rw [← hρ]; rfl
    have hφ1 : φ.1 1 = (Module.finrank ℂ (Fin n → ℂ) : ℂ) := by
      rw [← hρ, Representation.char_one]
    rw [hφz, htr, hφ1, mul_comm]

/-- If `Z ≤ H` lies in the centralizer of `H`, every `φ ∈ Irr(H)` lies over a unique irreducible
character `θ ∈ Irr(Z)` (Isaacs Lemma 2.27). -/
theorem existsUnique_irredChar_of_le_center {G : Type*} [Group G] [Finite G]
    {Z H : Subgroup G} (hZH : Z ≤ H) (hZ : ∀ z ∈ Z, ∀ h ∈ H, Commute z h)
    (φ : TauCeti.irreducibleCharacters ℂ H) :
    ∃! θ : TauCeti.irreducibleCharacters ℂ Z,
      charInnerProd θ (restrictIrredChar hZH φ) ≠ 0 := by
  obtain ⟨θ, _, _, hres⟩ := restrictIrredChar_eq_smul_of_le_center hZH hZ φ
  obtain ⟨d, hdpos, -, hd⟩ := irredChar_one_eq_nat φ
  have hdeg : φ.1 1 ≠ 0 := hd ▸ Nat.cast_ne_zero.mpr hdpos.ne'
  refine ⟨θ, (charInnerProd_restrict_eq_iff_of_eq_smul hZH hdeg hres θ).mpr rfl, fun θ' hθ' => ?_⟩
  exact (charInnerProd_restrict_eq_iff_of_eq_smul hZH hdeg hres θ').mp hθ'

/-- The unique irreducible constituent of `φ|_Z` when `Z ≤ H` commutes elementwise with `H`. -/
noncomputable def centralConstituent {G : Type*} [Group G] [Finite G]
    {Z H : Subgroup G} (hZH : Z ≤ H) (hZ : ∀ z ∈ Z, ∀ h ∈ H, Commute z h)
    (φ : TauCeti.irreducibleCharacters ℂ H) : TauCeti.irreducibleCharacters ℂ Z :=
  (existsUnique_irredChar_of_le_center hZH hZ φ).choose

theorem centralConstituent_spec {G : Type*} [Group G] [Finite G]
    {Z H : Subgroup G} (hZH : Z ≤ H) (hZ : ∀ z ∈ Z, ∀ h ∈ H, Commute z h)
    (φ : TauCeti.irreducibleCharacters ℂ H) :
    charInnerProd (centralConstituent hZH hZ φ) (restrictIrredChar hZH φ) ≠ 0 :=
  (existsUnique_irredChar_of_le_center hZH hZ φ).choose_spec.1

theorem centralConstituent_eq_iff {G : Type*} [Group G] [Finite G]
    {Z H : Subgroup G} (hZH : Z ≤ H) (hZ : ∀ z ∈ Z, ∀ h ∈ H, Commute z h)
    (φ : TauCeti.irreducibleCharacters ℂ H) (θ : TauCeti.irreducibleCharacters ℂ Z) :
    θ = centralConstituent hZH hZ φ ↔
      charInnerProd θ (restrictIrredChar hZH φ) ≠ 0 := by
  constructor
  · rintro rfl
    exact centralConstituent_spec hZH hZ φ
  · intro h
    exact (existsUnique_irredChar_of_le_center hZH hZ φ).choose_spec.2 θ h

/-- Explicit scalar-multiple formula and linearity of `centralConstituent`:
`centralConstituent(1) = 1`, `centralConstituent(a * b) =
centralConstituent(a) * centralConstituent(b)`, and `φ|_Z = φ(1) • centralConstituent`. -/
theorem restrictIrredChar_eq_smul_centralConstituent {G : Type*} [Group G] [Finite G]
    {Z H : Subgroup G} (hZH : Z ≤ H) (hZ : ∀ z ∈ Z, ∀ h ∈ H, Commute z h)
    (φ : TauCeti.irreducibleCharacters ℂ H) :
    (centralConstituent hZH hZ φ).1 1 = 1 ∧
    (∀ a b : Z, (centralConstituent hZH hZ φ).1 (a * b) =
      (centralConstituent hZH hZ φ).1 a * (centralConstituent hZH hZ φ).1 b) ∧
    restrictIrredChar hZH φ = φ.1 1 • irredCharToClassFun (centralConstituent hZH hZ φ) := by
  obtain ⟨θ, h1, hmul, hres⟩ := restrictIrredChar_eq_smul_of_le_center hZH hZ φ
  obtain ⟨d, hdpos, -, hd⟩ := irredChar_one_eq_nat φ
  have hdeg : φ.1 1 ≠ 0 := hd ▸ Nat.cast_ne_zero.mpr hdpos.ne'
  have hθ : θ = centralConstituent hZH hZ φ :=
    (centralConstituent_eq_iff hZH hZ φ θ).mpr
      ((charInnerProd_restrict_eq_iff_of_eq_smul hZH hdeg hres θ).mpr rfl)
  subst hθ
  exact ⟨h1, hmul, hres⟩

/-- Compatibility of `centralConstituent` with intermediate restriction: if `Z ≤ K ≤ H` with `Z`
central in `H` and `ψ ∈ Irr(K)` is a constituent of `φ|_K`, then `ψ` and `φ` have the same
central constituent on `Z`. -/
theorem centralConstituent_restrict_eq {G : Type*} [Group G] [Finite G]
    {Z K H : Subgroup G} (hZK : Z ≤ K) (hKH : K ≤ H)
    (hZ : ∀ z ∈ Z, ∀ h ∈ H, Commute z h)
    {ψ : TauCeti.irreducibleCharacters ℂ K} {φ : TauCeti.irreducibleCharacters ℂ H}
    (hψφ : charInnerProd ψ (restrictIrredChar hKH φ) ≠ 0) :
    centralConstituent hZK (fun z hz k hk => hZ z hz k (hKH hk)) ψ =
      centralConstituent (hZK.trans hKH) hZ φ := by
  rw [centralConstituent_eq_iff]
  exact charInnerProd_restrict_trans_ne_zero hZK hKH
    (centralConstituent_spec hZK (fun z hz k hk => hZ z hz k (hKH hk)) ψ) hψφ

end CentralRestriction

/-! ### 3. Abelian and Linear Irreducible Characters -/

section AbelianCharacters

/-- Every irreducible character of a finite abelian subgroup has degree `1`. -/
theorem irredChar_one_eq_one_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [IsMulCommutative H] (φ : TauCeti.irreducibleCharacters ℂ H) :
    φ.1 1 = 1 := by
  have : Invertible (Nat.card ↥H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ φ.2
  rw [← hi, TauCeti.irreducibleCharacter_one,
    TauCeti.characterDegree_eq_one_of_isMulCommutative (k := ℂ) i, Nat.cast_one]

/-- Every irreducible character of a finite abelian subgroup is multiplicative. -/
theorem irredChar_mul_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [IsMulCommutative H] (φ : TauCeti.irreducibleCharacters ℂ H)
    (a b : H) : φ.1 (a * b) = φ.1 a * φ.1 b := by
  have : Invertible (Nat.card ↥H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ φ.2
  have hlin : i ∈ TauCeti.linearDegreeRows ℂ H := by
    rw [(TauCeti.isMulCommutative_iff_linearDegreeRows_eq_univ (k := ℂ) (G := H)).mp inferInstance]
    exact Finset.mem_univ i
  rw [← hi]
  exact TauCeti.irreducibleCharacter_mul_of_mem_linearDegreeRows hlin a b

/-- A finite abelian subgroup `H` has `|Irr(H)| = |H|`. -/
theorem card_irreducibleCharacters_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [IsMulCommutative H] :
    Nat.card (TauCeti.irreducibleCharacters ℂ H) = Nat.card ↥H := by
  have : Invertible (Nat.card ↥H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [TauCeti.card_irreducibleCharacters ℂ (G := H),
    (TauCeti.isMulCommutative_iff_card_conjClasses_eq_card (k := ℂ) (G := H)).mp inferInstance]

/-- Restriction of an irreducible character of a finite abelian subgroup `K` to `H ≤ K` is an
irreducible character of `H`. -/
noncomputable def restrictLinearIrredChar {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) [IsMulCommutative K]
    (ψ : TauCeti.irreducibleCharacters ℂ K) : TauCeti.irreducibleCharacters ℂ H :=
  ⟨fun h => ψ.1 ⟨h.1, hle h.2⟩, by
    have h1 : ψ.1 1 = 1 := irredChar_one_eq_one_of_isMulCommutative ψ
    have hmul : ∀ a b : K, ψ.1 (a * b) = ψ.1 a * ψ.1 b :=
      irredChar_mul_of_isMulCommutative ψ
    have hne : ∀ h : H, ψ.1 ⟨h.1, hle h.2⟩ ≠ 0 := by
      intro h h0
      have h10 : (1 : ℂ) = 0 := by
        calc (1 : ℂ) = ψ.1 1 := h1.symm
          _ = ψ.1 (⟨h.1, hle h.2⟩ * (⟨h.1, hle h.2⟩ : K)⁻¹) := by rw [mul_inv_cancel]
          _ = ψ.1 ⟨h.1, hle h.2⟩ * ψ.1 (⟨h.1, hle h.2⟩ : K)⁻¹ := hmul _ _
          _ = 0 := by rw [h0, zero_mul]
      exact one_ne_zero h10
    let χ : H →* ℂˣ :=
      { toFun := fun h => Units.mk0 (ψ.1 ⟨h.1, hle h.2⟩) (hne h)
        map_one' := Units.ext h1
        map_mul' := fun a b => Units.ext (hmul ⟨a.1, hle a.2⟩ ⟨b.1, hle b.2⟩) }
    have hchar : (Representation.ofLinearCharacter χ).character =
        fun h : H => ψ.1 ⟨h.1, hle h.2⟩ := by
      ext h
      exact Representation.char_ofLinearCharacter χ h
    rw [← hchar]
    exact TauCeti.character_mem_irreducibleCharacters (Representation.ofLinearCharacter χ)⟩

@[simp]
theorem restrictLinearIrredChar_apply {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) [IsMulCommutative K]
    (ψ : TauCeti.irreducibleCharacters ℂ K) (h : H) :
    (restrictLinearIrredChar hle ψ).1 h = ψ.1 ⟨h.1, hle h.2⟩ := by
  rfl

/-- For an abelian subgroup `K` and `H ≤ K`, `φ ∈ Irr(H)` is a constituent of `ψ|_H` if and only
if `φ = restrictLinearIrredChar hle ψ`. -/
theorem charInnerProd_restrictLinearIrredChar_ne_zero_iff {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) [IsMulCommutative K]
    (φ : TauCeti.irreducibleCharacters ℂ H) (ψ : TauCeti.irreducibleCharacters ℂ K) :
    charInnerProd φ (restrictIrredChar hle ψ) ≠ 0 ↔ φ = restrictLinearIrredChar hle ψ := by
  have heq : restrictIrredChar hle ψ =
      (1 : ℂ) • irredCharToClassFun (restrictLinearIrredChar hle ψ) := by
    ext h
    simp
  exact charInnerProd_restrict_eq_iff_of_eq_smul hle one_ne_zero heq φ

end AbelianCharacters

/-! ### 4. Right Conjugation Order Isomorphism on `Γ_{p,e}(G)` -/

section ConjugationOrderIso

/-- Right conjugation `(H, φ) ↦ (H^g, φ^g)` as an order automorphism of `Γ_{p,e}(G)`. -/
noncomputable def gammaConjOrderIso {G : Type*} [Group G] [Finite G] {p e : ℕ} (g : G) :
    Gamma_pe G p e ≃o Gamma_pe G p e :=
  gammaOrderIsoOfMulEquiv (MulAut.conj g⁻¹)

@[simp]
theorem gammaConjOrderIso_subgroup {G : Type*} [Group G] [Finite G] {p e : ℕ} (g : G)
    (x : Gamma_pe G p e) :
    (gammaConjOrderIso g x).subgroup = x.subgroup.conj g := by
  apply Subtype.ext
  ext z
  rw [S_pe.conj_val, mem_conjSubgroup, gammaConjOrderIso, gammaOrderIsoOfMulEquiv_subgroup_val,
    Subgroup.mem_map]
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  exact ⟨fun ⟨h, hh, hhz⟩ => by subst hhz; simpa [mul_assoc] using hh,
    fun hz => ⟨g * z * g⁻¹, hz, by group⟩⟩

end ConjugationOrderIso

/-! ### 5. External and Internal Direct Products of Irreducible Characters -/

section DirectProducts

/-- External direct product `φ × ψ ∈ Irr(A × B)` of irreducible characters `φ ∈ Irr(A)` and
`ψ ∈ Irr(B)`. -/
noncomputable def externalProdIrredChar {A B : Type*} [Group A] [Group B]
    (φ : TauCeti.irreducibleCharacters ℂ A) (ψ : TauCeti.irreducibleCharacters ℂ B) :
    TauCeti.irreducibleCharacters ℂ (A × B) :=
  ⟨fun p => φ.1 p.1 * ψ.1 p.2, by
    obtain ⟨n₁, ρ₁, hirr₁, hρ₁⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ.2
    obtain ⟨n₂, ρ₂, hirr₂, hρ₂⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ψ.2
    have : (ρ₁.externalTensor ρ₂).IsIrreducible :=
      Representation.isIrreducible_externalTensor ρ₁ ρ₂ hirr₁ hirr₂
    have hchar : (ρ₁.externalTensor ρ₂).character = fun p : A × B => φ.1 p.1 * ψ.1 p.2 := by
      ext p
      rw [Representation.char_externalTensor, hρ₁, hρ₂]
    rw [← hchar]
    exact TauCeti.character_mem_irreducibleCharacters (ρ₁.externalTensor ρ₂)⟩

@[simp]
theorem externalProdIrredChar_apply {A B : Type*} [Group A] [Group B]
    (φ : TauCeti.irreducibleCharacters ℂ A) (ψ : TauCeti.irreducibleCharacters ℂ B)
    (a : A) (b : B) :
    (externalProdIrredChar φ ψ).1 (a, b) = φ.1 a * ψ.1 b := by
  rfl

private def conjClassesProdEquiv (A B : Type*) [Group A] [Group B] :
    ConjClasses (A × B) ≃ ConjClasses A × ConjClasses B where
  toFun := Quotient.lift (fun p : A × B => (ConjClasses.mk p.1, ConjClasses.mk p.2))
    (fun _ _ (h : IsConj _ _) => by
      rcases h with ⟨u, hu⟩
      exact Prod.ext
        (Quotient.sound ⟨⟨u.val.1, u.inv.1, congrArg Prod.fst u.val_inv,
          congrArg Prod.fst u.inv_val⟩, congrArg Prod.fst hu⟩)
        (Quotient.sound ⟨⟨u.val.2, u.inv.2, congrArg Prod.snd u.val_inv,
          congrArg Prod.snd u.inv_val⟩, congrArg Prod.snd hu⟩))
  invFun p := Quotient.liftOn₂ p.1 p.2 (fun a b => ConjClasses.mk (a, b))
    (fun _ _ _ _ (ha : IsConj _ _) (hb : IsConj _ _) => Quotient.sound <| by
      rcases ha with ⟨u, hu⟩
      rcases hb with ⟨v, hv⟩
      exact ⟨⟨(u.val, v.val), (u.inv, v.inv), Prod.ext u.val_inv v.val_inv,
        Prod.ext u.inv_val v.inv_val⟩, Prod.ext hu hv⟩)
  left_inv c := Quotient.inductionOn c fun _ => rfl
  right_inv p := by
    rcases p with ⟨c₁, c₂⟩
    exact Quotient.inductionOn₂ c₁ c₂ fun _ _ => rfl

private theorem irredChar_one_ne_zero {H : Type*} [Group H] [Finite H]
    (θ : TauCeti.irreducibleCharacters ℂ H) : θ.1 1 ≠ 0 := by
  have : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ θ.2
  rw [← hi, TauCeti.irreducibleCharacter_one]
  exact Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne'

private theorem irredChar_eq_of_smul {H : Type*} [Group H] [Finite H]
    {θ₁ θ₂ : TauCeti.irreducibleCharacters ℂ H} {c : ℂ}
    (h : ∀ x : H, θ₁.1 x = c * θ₂.1 x) : θ₁ = θ₂ := by
  by_contra hne
  let _ := Fintype.ofFinite H
  have : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨n₁, ρ₁, hirr₁, hρ₁⟩ := TauCeti.mem_irreducibleCharacters_iff.mp θ₁.2
  obtain ⟨n₂, ρ₂, hirr₂, hρ₂⟩ := TauCeti.mem_irreducibleCharacters_iff.mp θ₂.2
  have hempty : IsEmpty (ρ₂.Equiv ρ₁) :=
    ⟨fun eqv => hne (Subtype.ext (by
      rw [← hρ₁, ← hρ₂]; exact (_root_.Representation.char_iso eqv).symm))⟩
  have hzero : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofCharacter ρ₁) (TauCeti.ClassFunction.ofCharacter ρ₂) = 0 :=
    TauCeti.ClassFunction.characterPairing_ofCharacter_eq_zero ρ₁ ρ₂ hempty
  have hcf : TauCeti.ClassFunction.ofCharacter ρ₁ = c • TauCeti.ClassFunction.ofCharacter ρ₂ := by
    ext x
    rw [TauCeti.ClassFunction.ofCharacter_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      TauCeti.ClassFunction.ofCharacter_apply, hρ₁, hρ₂, h x]
  have h1 : (1 : ℂ) = 0 := by
    calc (1 : ℂ)
        = TauCeti.ClassFunction.characterPairing
            (TauCeti.ClassFunction.ofCharacter ρ₁) (TauCeti.ClassFunction.ofCharacter ρ₁) :=
          (TauCeti.ClassFunction.characterPairing_ofCharacter_self ρ₁).symm
      _ = TauCeti.ClassFunction.characterPairing
            (TauCeti.ClassFunction.ofCharacter ρ₁) (c • TauCeti.ClassFunction.ofCharacter ρ₂) := by
          rw [← hcf]
      _ = c * TauCeti.ClassFunction.characterPairing
            (TauCeti.ClassFunction.ofCharacter ρ₁) (TauCeti.ClassFunction.ofCharacter ρ₂) := by
          rw [map_smul, smul_eq_mul]
      _ = 0 := by rw [hzero, mul_zero]
  exact one_ne_zero h1

/-- Every irreducible character of `A × B` is the external direct product of irreducible characters
of `A` and `B`. -/
theorem exists_externalProdIrredChar_eq {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (χ : TauCeti.irreducibleCharacters ℂ (A × B)) :
    ∃ (φ : TauCeti.irreducibleCharacters ℂ A) (ψ : TauCeti.irreducibleCharacters ℂ B),
      χ = externalProdIrredChar φ ψ := by
  have : Invertible (Nat.card A : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : Invertible (Nat.card B : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : Invertible (Nat.card (A × B) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let f : TauCeti.irreducibleCharacters ℂ A × TauCeti.irreducibleCharacters ℂ B →
      TauCeti.irreducibleCharacters ℂ (A × B) := fun p => externalProdIrredChar p.1 p.2
  have hf_inj : Function.Injective f := by
    rintro ⟨φ₁, ψ₁⟩ ⟨φ₂, ψ₂⟩ heq
    have hφ : φ₁ = φ₂ := by
      have hψ₁ : ψ₁.1 1 ≠ 0 := irredChar_one_ne_zero ψ₁
      refine irredChar_eq_of_smul (c := ψ₂.1 1 * (ψ₁.1 1)⁻¹) fun a => ?_
      have ha := congrFun (congrArg Subtype.val heq) (a, 1)
      simp only [f, externalProdIrredChar_apply] at ha
      calc φ₁.1 a = φ₁.1 a * ψ₁.1 1 * (ψ₁.1 1)⁻¹ := (mul_inv_cancel_right₀ hψ₁ _).symm
        _ = φ₂.1 a * ψ₂.1 1 * (ψ₁.1 1)⁻¹ := by rw [ha]
        _ = ψ₂.1 1 * (ψ₁.1 1)⁻¹ * φ₂.1 a := by ring
    subst hφ
    have hψ : ψ₁ = ψ₂ := by
      apply Subtype.ext
      ext b
      have hb := congrFun (congrArg Subtype.val heq) (1, b)
      simp only [f, externalProdIrredChar_apply] at hb
      exact mul_left_cancel₀ (irredChar_one_ne_zero φ₁) hb
    subst hψ
    rfl
  have hcard : Nat.card (TauCeti.irreducibleCharacters ℂ A × TauCeti.irreducibleCharacters ℂ B) =
      Nat.card (TauCeti.irreducibleCharacters ℂ (A × B)) := by
    rw [Nat.card_prod, TauCeti.card_irreducibleCharacters ℂ (G := A),
      TauCeti.card_irreducibleCharacters ℂ (G := B),
      TauCeti.card_irreducibleCharacters ℂ (G := A × B),
      ← Nat.card_prod, Nat.card_congr (conjClassesProdEquiv A B).symm]
  let _ := Fintype.ofFinite (TauCeti.irreducibleCharacters ℂ A × TauCeti.irreducibleCharacters ℂ B)
  let _ := Fintype.ofFinite (TauCeti.irreducibleCharacters ℂ (A × B))
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simpa only [← Nat.card_eq_fintype_card] using hcard⟩).2
  obtain ⟨⟨φ, ψ⟩, hφψ⟩ := hsurj χ
  exact ⟨φ, ψ, hφψ.symm⟩

private theorem exists_mul_of_mem_sup_of_normalizes {G : Type*} [Group G] {H K : Subgroup G}
    (hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H) {x : G} (hx : x ∈ H ⊔ K) :
    ∃ a ∈ H, ∃ b ∈ K, a * b = x := by
  let S : Subgroup G :=
    { carrier := {y : G | ∃ a ∈ H, ∃ b ∈ K, a * b = y}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
        refine ⟨h₁ * (k₁ * h₂ * k₁⁻¹), H.mul_mem hh₁ (hnorm k₁ hk₁ h₂ hh₂),
          k₁ * k₂, K.mul_mem hk₁ hk₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        refine ⟨k⁻¹ * h⁻¹ * k,
          by simpa [inv_inv] using hnorm k⁻¹ (K.inv_mem hk) h⁻¹ (H.inv_mem hh),
          k⁻¹, K.inv_mem hk, ?_⟩
        group }
  have hle : H ⊔ K ≤ S := sup_le
    (fun h hh => ⟨h, hh, 1, K.one_mem, mul_one h⟩)
    (fun k hk => ⟨1, H.one_mem, k, hk, one_mul k⟩)
  exact hle hx

/-- Canonical group isomorphism `H × K ≃* H ⊔ K` when `H ⊓ K = ⊥` and `H` commutes elementwise
with `K`. -/
noncomputable def internalProdMulEquiv {G : Type*} [Group G] {H K : Subgroup G}
    (hdisj : H ⊓ K = ⊥) (hcomm : ∀ a ∈ H, ∀ b ∈ K, Commute a b) :
    H × K ≃* ↥(H ⊔ K) :=
  MulEquiv.ofBijective
    ({ toFun := fun p => ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
       map_one' := Subtype.ext (mul_one 1)
       map_mul' := fun p q => Subtype.ext <| by
         change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
         calc (p.1.1 * q.1.1) * (p.2.1 * q.2.1)
             = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
           _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [(hcomm q.1.1 q.1.2 p.2.1 p.2.2).eq]
           _ = (p.1.1 * p.2.1) * (q.1.1 * q.2.1) := by group } : H × K →* ↥(H ⊔ K))
    ⟨by
      intro p q hpq
      have hval : p.1.1 * p.2.1 = q.1.1 * q.2.1 := congrArg Subtype.val hpq
      have heq : q.1.1⁻¹ * p.1.1 = q.2.1 * p.2.1⁻¹ := by
        calc q.1.1⁻¹ * p.1.1
            = q.1.1⁻¹ * (p.1.1 * p.2.1) * p.2.1⁻¹ := by group
          _ = q.1.1⁻¹ * (q.1.1 * q.2.1) * p.2.1⁻¹ := by rw [hval]
          _ = q.2.1 * p.2.1⁻¹ := by group
      have hmem : q.1.1⁻¹ * p.1.1 ∈ H ⊓ K :=
        ⟨H.mul_mem (H.inv_mem q.1.2) p.1.2, heq ▸ K.mul_mem q.2.2 (K.inv_mem p.2.2)⟩
      rw [hdisj, Subgroup.mem_bot] at hmem
      have h1 : p.1 = q.1 := Subtype.ext (inv_mul_eq_one.mp hmem).symm
      have h2 : p.2 = q.2 := Subtype.ext (mul_inv_eq_one.mp (heq.symm.trans hmem)).symm
      exact Prod.ext h1 h2, by
      intro ⟨x, hx⟩
      have hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H := fun k hk h hh => by
        rw [← (hcomm h hh k hk).eq, mul_inv_cancel_right]
        exact hh
      obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_of_mem_sup_of_normalizes hnorm hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩⟩

@[simp]
theorem internalProdMulEquiv_apply {G : Type*} [Group G] {H K : Subgroup G}
    (hdisj : H ⊓ K = ⊥) (hcomm : ∀ a ∈ H, ∀ b ∈ K, Commute a b) (a : H) (b : K) :
    (internalProdMulEquiv hdisj hcomm (a, b) : G) = a.1 * b.1 := by
  rfl

/-- Internal direct product character `φ × ψ ∈ Irr(H ⊔ K)` when `H ⊓ K = ⊥` and `H` commutes
elementwise with `K`. -/
noncomputable def internalProdIrredChar {G : Type*} [Group G] {H K : Subgroup G}
    (hdisj : H ⊓ K = ⊥) (hcomm : ∀ a ∈ H, ∀ b ∈ K, Commute a b)
    (φ : TauCeti.irreducibleCharacters ℂ H) (ψ : TauCeti.irreducibleCharacters ℂ K) :
    TauCeti.irreducibleCharacters ℂ ↥(H ⊔ K) :=
  transportIrredChar (internalProdMulEquiv hdisj hcomm) (externalProdIrredChar φ ψ)

theorem internalProdIrredChar_apply_mul {G : Type*} [Group G] {H K : Subgroup G}
    (hdisj : H ⊓ K = ⊥) (hcomm : ∀ a ∈ H, ∀ b ∈ K, Commute a b)
    (φ : TauCeti.irreducibleCharacters ℂ H) (ψ : TauCeti.irreducibleCharacters ℂ K)
    (a : H) (b : K) :
    (internalProdIrredChar hdisj hcomm φ ψ).1 ⟨a.1 * b.1, Subgroup.mul_mem_sup a.2 b.2⟩ =
      φ.1 a * ψ.1 b := by
  have heq : (⟨a.1 * b.1, Subgroup.mul_mem_sup a.2 b.2⟩ : ↥(H ⊔ K)) =
      internalProdMulEquiv hdisj hcomm (a, b) := Subtype.ext rfl
  rw [heq, internalProdIrredChar, transportIrredChar_apply, MulEquiv.symm_apply_apply,
    externalProdIrredChar_apply]

/-- `φ ∈ Irr(H)` is an irreducible constituent of `(φ × ψ)|_H`. -/
theorem charInnerProd_internalProdIrredChar_left_ne_zero {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hdisj : H ⊓ K = ⊥) (hcomm : ∀ a ∈ H, ∀ b ∈ K, Commute a b)
    (φ : TauCeti.irreducibleCharacters ℂ H) (ψ : TauCeti.irreducibleCharacters ℂ K) :
    charInnerProd φ
      (restrictIrredChar le_sup_left (internalProdIrredChar hdisj hcomm φ ψ)) ≠ 0 := by
  obtain ⟨d, hdpos, -, hd⟩ := irredChar_one_eq_nat ψ
  have hdeg : ψ.1 1 ≠ 0 := hd ▸ Nat.cast_ne_zero.mpr hdpos.ne'
  have hres : restrictIrredChar le_sup_left (internalProdIrredChar hdisj hcomm φ ψ) =
      ψ.1 1 • irredCharToClassFun φ := by
    ext a
    rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      irredCharToClassFun_apply]
    have ha : (⟨a.1, (le_sup_left : H ≤ H ⊔ K) a.2⟩ : ↥(H ⊔ K)) =
        ⟨a.1 * (1 : K).1, Subgroup.mul_mem_sup a.2 (1 : K).2⟩ := Subtype.ext (mul_one a.1).symm
    rw [ha, internalProdIrredChar_apply_mul, mul_comm]
  exact (charInnerProd_restrict_eq_iff_of_eq_smul le_sup_left hdeg hres φ).mpr rfl

/-- `ψ ∈ Irr(K)` is an irreducible constituent of `(φ × ψ)|_K`. -/
theorem charInnerProd_internalProdIrredChar_right_ne_zero {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hdisj : H ⊓ K = ⊥) (hcomm : ∀ a ∈ H, ∀ b ∈ K, Commute a b)
    (φ : TauCeti.irreducibleCharacters ℂ H) (ψ : TauCeti.irreducibleCharacters ℂ K) :
    charInnerProd ψ
      (restrictIrredChar le_sup_right (internalProdIrredChar hdisj hcomm φ ψ)) ≠ 0 := by
  obtain ⟨d, hdpos, -, hd⟩ := irredChar_one_eq_nat φ
  have hdeg : φ.1 1 ≠ 0 := hd ▸ Nat.cast_ne_zero.mpr hdpos.ne'
  have hres : restrictIrredChar le_sup_right (internalProdIrredChar hdisj hcomm φ ψ) =
      φ.1 1 • irredCharToClassFun ψ := by
    ext b
    rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      irredCharToClassFun_apply]
    have hb : (⟨b.1, (le_sup_right : K ≤ H ⊔ K) b.2⟩ : ↥(H ⊔ K)) =
        ⟨(1 : H).1 * b.1, Subgroup.mul_mem_sup (1 : H).2 b.2⟩ := Subtype.ext (one_mul b.1).symm
    rw [hb, internalProdIrredChar_apply_mul]
  exact (charInnerProd_restrict_eq_iff_of_eq_smul le_sup_right hdeg hres ψ).mpr rfl

/-- Every irreducible character of an internal direct product `H ⊔ K` is `φ × ψ` for some
`φ ∈ Irr(H)` and `ψ ∈ Irr(K)`. -/
theorem exists_internalProdIrredChar_eq {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hdisj : H ⊓ K = ⊥) (hcomm : ∀ a ∈ H, ∀ b ∈ K, Commute a b)
    (χ : TauCeti.irreducibleCharacters ℂ ↥(H ⊔ K)) :
    ∃ (φ : TauCeti.irreducibleCharacters ℂ H) (ψ : TauCeti.irreducibleCharacters ℂ K),
      χ = internalProdIrredChar hdisj hcomm φ ψ := by
  let eqv := internalProdMulEquiv hdisj hcomm
  obtain ⟨φ, ψ, hχ⟩ := exists_externalProdIrredChar_eq (transportIrredChar eqv.symm χ)
  refine ⟨φ, ψ, ?_⟩
  apply Subtype.ext
  ext x
  have hx := congrFun (congrArg Subtype.val hχ) (eqv.symm x)
  simpa [internalProdIrredChar, eqv] using hx

end DirectProducts

/-! ### 6. Semidirect Product Inflation -/

section SemidirectLift

private noncomputable def semidirectProj {G : Type*} [Group G] {H K : Subgroup G}
    [H.Normal] (hHK : H.IsComplement' K) : G →* K :=
  (Subgroup.IsComplement'.QuotientMulEquiv hHK.symm).toMonoidHom.comp (QuotientGroup.mk' H)

private theorem semidirectProj_surjective {G : Type*} [Group G] {H K : Subgroup G}
    [H.Normal] (hHK : H.IsComplement' K) :
    Function.Surjective (semidirectProj hHK) :=
  (Subgroup.IsComplement'.QuotientMulEquiv hHK.symm).surjective.comp
    (QuotientGroup.mk'_surjective H)

private theorem semidirectProj_apply_mul {G : Type*} [Group G] {H K : Subgroup G}
    [H.Normal] (hHK : H.IsComplement' K) (h : H) (k : K) :
    semidirectProj hHK (h.1 * k.1) = k := by
  dsimp only [semidirectProj, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hmk : QuotientGroup.mk' H (h.1 * k.1) = QuotientGroup.mk' H k.1 := by
    change (QuotientGroup.mk (h.1 * k.1) : G ⧸ H) = QuotientGroup.mk k.1
    rw [QuotientGroup.eq]
    have hconj : k.1⁻¹ * h.1⁻¹ * k.1 ∈ H := by
      have := Subgroup.Normal.conj_mem' (‹H.Normal›) h.1⁻¹ (H.inv_mem h.2) k.1
      simpa [mul_assoc] using this
    simpa [mul_assoc] using hconj
  rw [hmk]
  have heq : (Subgroup.IsComplement'.QuotientMulEquiv hHK.symm).symm k =
      QuotientGroup.mk' H k.1 := rfl
  rw [← heq, MulEquiv.apply_symm_apply]

/-- Inflation of `φ ∈ Irr(K)` to `G` along a semidirect product decomposition `G = H ⋊ K`
(with `H ⊴ G` and `H.IsComplement' K`). -/
noncomputable def semidirectLiftIrredChar {G : Type*} [Group G] {H K : Subgroup G}
    (hH : H.Normal) (hHK : H.IsComplement' K) (φ : TauCeti.irreducibleCharacters ℂ K) :
    TauCeti.irreducibleCharacters ℂ G :=
  let _ := hH
  ⟨fun g => φ.1 (semidirectProj hHK g), by
    obtain ⟨n, ρ, hirr, hρ⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ.2
    refine TauCeti.mem_irreducibleCharacters_iff.mpr
      ⟨n, ρ.comp (semidirectProj hHK),
        (MonoidHom.isIrreducible_comp_surjective_iff (semidirectProj hHK)
          (semidirectProj_surjective hHK) ρ).mpr hirr, ?_⟩
    ext g
    exact congrFun hρ (semidirectProj hHK g)⟩

theorem semidirectLiftIrredChar_apply_mul {G : Type*} [Group G] {H K : Subgroup G}
    (hH : H.Normal) (hHK : H.IsComplement' K) (φ : TauCeti.irreducibleCharacters ℂ K)
    (h : H) (k : K) :
    (semidirectLiftIrredChar hH hHK φ).1 (h.1 * k.1) = φ.1 k := by
  let _ := hH
  change φ.1 (semidirectProj hHK (h.1 * k.1)) = φ.1 k
  rw [semidirectProj_apply_mul]

/-- The lifted character `semidirectLiftIrredChar hH hHK φ` restricts to `φ` on `K`. -/
theorem semidirectLiftIrredChar_restrict_right {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hH : H.Normal) (hHK : H.IsComplement' K)
    (φ : TauCeti.irreducibleCharacters ℂ K) :
    charInnerProd φ (restrictIrredChar (le_top : K ≤ ⊤)
      (transportIrredChar Subgroup.topEquiv.symm (semidirectLiftIrredChar hH hHK φ))) ≠ 0 := by
  have hres : restrictIrredChar (le_top : K ≤ ⊤)
      (transportIrredChar Subgroup.topEquiv.symm (semidirectLiftIrredChar hH hHK φ)) =
      (1 : ℂ) • irredCharToClassFun φ := by
    ext k
    rw [restrictIrredChar_apply, transportIrredChar_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, one_mul, irredCharToClassFun_apply]
    have hk : (Subgroup.topEquiv ⟨k.1, trivial⟩ : G) = (1 : H).1 * k.1 := (one_mul k.1).symm
    change (semidirectLiftIrredChar hH hHK φ).1 (Subgroup.topEquiv ⟨k.1, trivial⟩) = φ.1 k
    rw [hk, semidirectLiftIrredChar_apply_mul]
  exact (charInnerProd_restrict_eq_iff_of_eq_smul le_top one_ne_zero hres φ).mpr rfl

/-- The trivial character `1_H` is a constituent of the restriction of
`semidirectLiftIrredChar hH hHK φ` to `H`. -/
theorem semidirectLiftIrredChar_restrict_left {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hH : H.Normal) (hHK : H.IsComplement' K)
    (φ : TauCeti.irreducibleCharacters ℂ K) :
    charInnerProd (trivialIrredChar H) (restrictIrredChar (le_top : H ≤ ⊤)
      (transportIrredChar Subgroup.topEquiv.symm (semidirectLiftIrredChar hH hHK φ))) ≠ 0 := by
  obtain ⟨d, hdpos, -, hd⟩ := irredChar_one_eq_nat φ
  have hdeg : φ.1 1 ≠ 0 := hd ▸ Nat.cast_ne_zero.mpr hdpos.ne'
  have hres : restrictIrredChar (le_top : H ≤ ⊤)
      (transportIrredChar Subgroup.topEquiv.symm (semidirectLiftIrredChar hH hHK φ)) =
      φ.1 1 • irredCharToClassFun (trivialIrredChar H) := by
    ext h
    rw [restrictIrredChar_apply, transportIrredChar_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, irredCharToClassFun_apply, trivialIrredChar_apply, mul_one]
    have hh : (Subgroup.topEquiv ⟨h.1, trivial⟩ : G) = h.1 * (1 : K).1 := (mul_one h.1).symm
    change (semidirectLiftIrredChar hH hHK φ).1 (Subgroup.topEquiv ⟨h.1, trivial⟩) = φ.1 1
    rw [hh, semidirectLiftIrredChar_apply_mul]
  exact (charInnerProd_restrict_eq_iff_of_eq_smul le_top hdeg hres (trivialIrredChar H)).mpr rfl

private theorem semidirectSubgroup_normal {G : Type*} [Group G] {H K : Subgroup G}
    (hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H) :
    (H.subgroupOf (H ⊔ K)).Normal := by
  constructor
  intro ⟨x, hxsup⟩ hx ⟨g, hgsup⟩
  change g * x * g⁻¹ ∈ H
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem_sup_of_normalizes hnorm hgsup
  have h1 : (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
  rw [h1]
  exact H.mul_mem (H.mul_mem ha (hnorm b hb x hx)) (H.inv_mem ha)

private theorem semidirectSubgroup_isComplement {G : Type*} [Group G] {H K : Subgroup G}
    (hdisj : H ⊓ K = ⊥) (hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H) :
    (H.subgroupOf (H ⊔ K)).IsComplement' (K.subgroupOf (H ⊔ K)) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique]
  intro ⟨g, hgsup⟩
  obtain ⟨a, ha, b, hb, hab⟩ := exists_mul_of_mem_sup_of_normalizes hnorm hgsup
  refine ⟨(⟨⟨a, (le_sup_left : H ≤ H ⊔ K) ha⟩, ha⟩, ⟨⟨b, (le_sup_right : K ≤ H ⊔ K) hb⟩, hb⟩),
    Subtype.ext hab, ?_⟩
  rintro ⟨⟨⟨a', _⟩, ha'⟩, ⟨⟨b', _⟩, hb'⟩⟩ hmul
  have hval : a' * b' = a * b := (congrArg Subtype.val hmul).trans hab.symm
  have heq : a⁻¹ * a' = b * b'⁻¹ := by
    calc a⁻¹ * a' = a⁻¹ * (a' * b') * b'⁻¹ := by group
      _ = a⁻¹ * (a * b) * b'⁻¹ := by rw [hval]
      _ = b * b'⁻¹ := by group
  have hmem : a⁻¹ * a' ∈ H ⊓ K :=
    ⟨H.mul_mem (H.inv_mem ha) ha', heq ▸ K.mul_mem hb (K.inv_mem hb')⟩
  rw [hdisj, Subgroup.mem_bot] at hmem
  have ha_eq : a' = a := (inv_mul_eq_one.mp hmem).symm
  have hb_eq : b' = b := (mul_inv_eq_one.mp (heq.symm.trans hmem)).symm
  exact Prod.ext (Subtype.ext (Subtype.ext ha_eq)) (Subtype.ext (Subtype.ext hb_eq))

/-- Subgroup-level semidirect product inflation: for `H, K ≤ G` with `H ⊓ K = ⊥` and `K` normalizing
`H`, inflate `φ ∈ Irr(K)` to `φ̄ ∈ Irr(H ⊔ K)` satisfying `φ̄(h * k) = φ(k)`. -/
noncomputable def semidirectSubgroupLiftIrredChar {G : Type*} [Group G] {H K : Subgroup G}
    (hdisj : H ⊓ K = ⊥) (hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
    (φ : TauCeti.irreducibleCharacters ℂ K) :
    TauCeti.irreducibleCharacters ℂ ↥(H ⊔ K) :=
  let eqvK : K ≃* ↥(K.subgroupOf (H ⊔ K)) := (Subgroup.subgroupOfEquivOfLe le_sup_right).symm
  semidirectLiftIrredChar (semidirectSubgroup_normal hnorm)
    (semidirectSubgroup_isComplement hdisj hnorm) (transportIrredChar eqvK φ)

theorem semidirectSubgroupLiftIrredChar_apply_mul {G : Type*} [Group G] {H K : Subgroup G}
    (hdisj : H ⊓ K = ⊥) (hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
    (φ : TauCeti.irreducibleCharacters ℂ K) (h : H) (k : K) :
    (semidirectSubgroupLiftIrredChar hdisj hnorm φ).1 ⟨h.1 * k.1, Subgroup.mul_mem_sup h.2 k.2⟩ =
      φ.1 k := by
  let h' : ↥(H.subgroupOf (H ⊔ K)) := ⟨⟨h.1, (le_sup_left : H ≤ H ⊔ K) h.2⟩, h.2⟩
  let k' : ↥(K.subgroupOf (H ⊔ K)) := ⟨⟨k.1, (le_sup_right : K ≤ H ⊔ K) k.2⟩, k.2⟩
  have hmul : (⟨h.1 * k.1, Subgroup.mul_mem_sup h.2 k.2⟩ : ↥(H ⊔ K)) = h'.1 * k'.1 := rfl
  rw [hmul, semidirectSubgroupLiftIrredChar, semidirectLiftIrredChar_apply_mul,
    transportIrredChar_apply]
  rfl

/-- `φ ∈ Irr(K)` is a constituent of the restriction of `semidirectSubgroupLiftIrredChar` to `K`.
-/
theorem semidirectSubgroupLiftIrredChar_restrict_right {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hdisj : H ⊓ K = ⊥) (hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
    (φ : TauCeti.irreducibleCharacters ℂ K) :
    charInnerProd φ
      (restrictIrredChar le_sup_right (semidirectSubgroupLiftIrredChar hdisj hnorm φ)) ≠ 0 := by
  have hres : restrictIrredChar le_sup_right (semidirectSubgroupLiftIrredChar hdisj hnorm φ) =
      (1 : ℂ) • irredCharToClassFun φ := by
    ext k
    rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul,
      irredCharToClassFun_apply]
    have hk : (⟨k.1, (le_sup_right : K ≤ H ⊔ K) k.2⟩ : ↥(H ⊔ K)) =
        ⟨(1 : H).1 * k.1, Subgroup.mul_mem_sup (1 : H).2 k.2⟩ := Subtype.ext (one_mul k.1).symm
    rw [hk, semidirectSubgroupLiftIrredChar_apply_mul]
  exact (charInnerProd_restrict_eq_iff_of_eq_smul le_sup_right one_ne_zero hres φ).mpr rfl

/-- The trivial character `1_H` is a constituent of the restriction of
`semidirectSubgroupLiftIrredChar` to `H`. -/
theorem semidirectSubgroupLiftIrredChar_restrict_left {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hdisj : H ⊓ K = ⊥) (hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
    (φ : TauCeti.irreducibleCharacters ℂ K) :
    charInnerProd (trivialIrredChar H)
      (restrictIrredChar le_sup_left (semidirectSubgroupLiftIrredChar hdisj hnorm φ)) ≠ 0 := by
  obtain ⟨d, hdpos, -, hd⟩ := irredChar_one_eq_nat φ
  have hdeg : φ.1 1 ≠ 0 := hd ▸ Nat.cast_ne_zero.mpr hdpos.ne'
  have hres : restrictIrredChar le_sup_left (semidirectSubgroupLiftIrredChar hdisj hnorm φ) =
      φ.1 1 • irredCharToClassFun (trivialIrredChar H) := by
    ext h
    rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      irredCharToClassFun_apply, trivialIrredChar_apply, mul_one]
    have hh : (⟨h.1, (le_sup_left : H ≤ H ⊔ K) h.2⟩ : ↥(H ⊔ K)) =
        ⟨h.1 * (1 : K).1, Subgroup.mul_mem_sup h.2 (1 : K).2⟩ := Subtype.ext (mul_one h.1).symm
    rw [hh, semidirectSubgroupLiftIrredChar_apply_mul]
  exact (charInnerProd_restrict_eq_iff_of_eq_smul le_sup_left hdeg hres
    (trivialIrredChar H)).mpr rfl

end SemidirectLift

end Papers.arxiv_2512_22410
