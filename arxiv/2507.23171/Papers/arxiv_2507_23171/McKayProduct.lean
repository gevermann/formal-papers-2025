module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Cisneros-Molina, Meral Tosun,
   "McKay quivers of small finite subgroups of $GL(2,\mathbb{C})$", arXiv:2507.23171,
   https://arxiv.org/abs/2507.23171v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.BinaryPolyhedral
public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import PaperLib.RepresentationTheory.Quiver.McKayQuiver
public import PaperLib.RepresentationTheory.SU2.McKayCorrespondence
public import Papers.arxiv_2507_23171.DihedralCharacters
public import TauCeti.Combinatorics.Quiver.Reachable
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Connected
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SU2.BinaryDihedral
public import TauCeti.RepresentationTheory.Tensor.External

import PaperLib.RepresentationTheory.SU2.UnitaryRigidity
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.SU2.TorusConjugacy

/-!
# General McKay Quivers, Product Quivers, and Finite Subgroups of `SU(2)`

Formalizes Sections 2 and 3 of José Luis Cisneros-Molina and Meral Tosun, *"McKay quivers of
small finite subgroups of $GL(2,\mathbb{C})$"*, `arXiv:2507.23171v1`, under standard Lean axioms.

## Source correspondence

* `sec:MQ`, `ssec:MQ.CT`: `card_irreducibleCharacters_eq_conjClasses`,
  `sum_characterDegree_sq_eq`, `sum_irrep_finrank_sq_eq_card`,
  `tprod_equiv_directSum_mckayMultiplicity`, `character_eq_character_iff_equiv`,
  `character_prod_apply`, `character_tprod_apply`, `charInner`,
  `charInner_character_eq_characterPairing`, `charInner_irreducible_eq_ite`,
  `isIrreducible_iff_charInner_self_eq_one`, `character_mul_irreducible_eq_sum`,
  `mckayMultiplicity_eq_charInner`.
* `prop:connect`, `thm:CT.prod`, `thm:MQ.prod`: `mcKayQuiver_connected_iff_injective`,
  `mcKayQuiver_isStronglyConnected_iff_injective`, `externalTensor_character_apply`,
  `prodIrreducibleCharactersEquiv`, `natCard_irreducibleCharacters_prod`,
  `mckayMultiplicity_externalTensor_eq`, `mckayMultiplicity_externalTensor_prodEquiv`,
  `mcKayQuiver_externalTensor_homEquiv`.
* `ssec:fsgSU2`, `tb:fin.subgr.SU2`, `sssec:Cn`, `tab:CT.Cq`: `su2NegOne`, `natCard_ker_toSO3`,
  `binaryPreimage`, `natCard_binaryPreimage`, `su2CyclicGen`, `su2CyclicSubgroup`,
  `natCard_su2CyclicSubgroup`, `su2CyclicSubgroupEquiv`, `binaryTetrahedralSU2`,
  `binaryOctahedralSU2`, `binaryIcosahedralSU2`, `table1_su2_subgroups_orders`,
  `cyclicIrrep_character_table`, `su2NatRep`, `su2NatRep_injective`,
  `su2NatRep_cyclic_equiv_prod`.
* `ssec:MQ.SU2`, `tab:MK.graph`: symmetry, connectivity, looplessness, irreducibility dichotomy,
  `C_2` double-edge counterexample (`su2Cyclic_two_mckayMultiplicity_eq_two`), sharp simplicity for
  `|Γ| ≥ 3`, and extended Dynkin correspondence (`Ã_{q-1}`, `D̃_{q+2}`, `Ẽ_6`, `Ẽ_7`, `Ẽ_8`),
  delegating the underlying SU(2) McKay correspondence to
  `PaperLib.RepresentationTheory.SU2.McKayCorrespondence`.

## Formalization notes

* In `ssec:MQ.CT` (`MQ-QuotSing.tex` line 190), `\chi_\rho \chi_i = \sum_{i=0}^r a_{ij}\chi_j`
  sums over `i` instead of `j`; formalized with summation over `j`.
* In `ssec:MQ.SU2` item 3, `a_{ij} \in \{0, 1\}` fails for `\mathbf{C}_2` (`q = 2`), where
  `a_{01} = a_{10} = 2`, and holds for all listed subgroups with `|\Gamma| \ge 3`.
-/

public section

namespace Papers.arxiv_2507_23171

open scoped Matrix Quaternion Real
open Finset Representation TauCeti

@[instance_reducible] private noncomputable def invCard (G : Type*) [Group G] [Finite G] :
    Invertible (Nat.card G : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne')

/-! ### General McKay Quivers, Character Theory, Connectivity, and Products -/

section McKayGeneral
/-- Character of a direct sum of representations is the pointwise sum of characters. -/
theorem character_prod_apply {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g := by simp [char_prod]
/-- Character of a tensor product of representations is the pointwise product of characters. -/
theorem character_tprod_apply {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) (g : G) :
    (ρ.tprod σ).character g = ρ.character g * σ.character g := by simp [char_tensor]
/-- Hermitian inner product of complex functions on a finite group `G`. -/
noncomputable def charInner (G : Type*) [Fintype G] (f₁ f₂ : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, f₁ g * starRingEnd ℂ (f₂ g)
/-- Definitional unfolding of `charInner`. -/
theorem charInner_def (G : Type*) [Fintype G] (f₁ f₂ : G → ℂ) :
    charInner G f₁ f₂ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, f₁ g * starRingEnd ℂ (f₂ g) := by rfl

section InnerProduct
variable {G : Type*} [Group G] [Fintype G]
/-- McKay multiplicity via the Hermitian inner product `⟨χ_ρ χ_i, χ_j⟩_G`. -/
theorem mckayMultiplicity_eq_charInner {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (χ ψ : irreducibleCharacters ℂ G) :
    (ρ.mckayMultiplicity χ ψ : ℂ) = charInner G (fun g ↦ ρ.character g * χ.1 g) ψ.1 := by
  rw [cast_mckayMultiplicity_complex_eq_sum, charInner_def]
/-- Agreement between `charInner` and `TauCeti.ClassFunction.characterPairing`. -/
theorem charInner_character_eq_characterPairing {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    charInner G ρ.character σ.character =
      ClassFunction.characterPairing (ClassFunction.ofCharacter ρ)
        (ClassFunction.ofCharacter σ) := by
  rw [charInner_def, ClassFunction.characterPairing_ofCharacter]
  exact congrArg _ <| Finset.sum_congr rfl fun g _ ↦ by rw [conj_char]
/-- Orthonormality of complex irreducible characters under `charInner`. -/
theorem charInner_irreducible_eq_ite (χ ψ : irreducibleCharacters ℂ G) :
    charInner G χ.1 ψ.1 = if χ = ψ then 1 else 0 := by
  let φ := finEquivIrreducibleCharacters ℂ G
  obtain ⟨i, rfl⟩ := φ.surjective χ; obtain ⟨j, rfl⟩ := φ.surjective ψ
  have h1 := card_inv_mul_sum_characterTable_mul_conj i j; simp only [characterTable_apply] at h1
  rw [charInner_def, coe_finEquivIrreducibleCharacters_apply,
    coe_finEquivIrreducibleCharacters_apply, h1]; by_cases hij : i = j <;> simp [hij]
/-- A finite-dimensional complex representation is irreducible iff `charInner G χ χ = 1`. -/
theorem isIrreducible_iff_charInner_self_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.IsIrreducible ↔ charInner G ρ.character ρ.character = 1 := by
  let _ : Invertible (Nat.card G : ℂ) := invCard G
  refine ⟨fun _ ↦ by rw [charInner_character_eq_characterPairing,
    ClassFunction.characterPairing_ofCharacter_self], fun h1 ↦ ?_⟩
  apply isIrreducible_of_finrank_intertwiningMap_self_eq_one
  have h2 := ClassFunction.characterPairing_ofCharacter_eq_finrank ρ ρ
  rw [← charInner_character_eq_characterPairing, h1] at h2
  exact_mod_cast h2.symm
end InnerProduct

section FiniteGroup
variable {G : Type*} [Group G] [Finite G]
/-- The number of complex irreducible characters equals the number of conjugacy classes. -/
theorem card_irreducibleCharacters_eq_conjClasses :
    Nat.card (irreducibleCharacters ℂ G) = Nat.card (ConjClasses G) := by
  let _ : Invertible (Nat.card G : ℂ) := invCard G; exact card_irreducibleCharacters ℂ G
/-- Sum of squares of the canonical irreducible character degrees equals `|G|`. -/
theorem sum_characterDegree_sq_eq :
    ∑ i : Fin (Nat.card (ConjClasses G)), characterDegree ℂ i ^ 2 = Nat.card G :=
  sum_characterDegree_sq_eq_card ℂ
/-- Sum of squares of dimensions of enumerated irreducible representations equals `|G|`. -/
theorem sum_irrep_finrank_sq_eq_card {ι : Type*} [Fintype ι]
    (e : ι ≃ irreducibleCharacters ℂ G) {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    (σ : ∀ i, Representation ℂ G (W i)) (hchar : ∀ i, (σ i).character = (e i).1) :
    ∑ i : ι, Module.finrank ℂ (W i) ^ 2 = Nat.card G := by
  let _ : Invertible (Nat.card G : ℂ) := invCard G; let φ := finEquivIrreducibleCharacters ℂ G
  have hdeg (i : ι) : Module.finrank ℂ (W i) = characterDegree ℂ (φ.symm (e i)) :=
    Nat.cast_injective (R := ℂ) <| by
      have h1 := irreducibleCharacter_one (k := ℂ) (G := G) (φ.symm (e i))
      rw [← coe_finEquivIrreducibleCharacters_apply, Equiv.apply_symm_apply] at h1
      rw [← (σ i).char_one, hchar i, h1]
  simp_rw [hdeg]
  exact (Fintype.sum_equiv (e.trans φ.symm) _ _ fun _ ↦ rfl).trans
    (sum_characterDegree_sq_eq_card ℂ)
/-- Two finite-dimensional complex representations are isomorphic iff their characters agree. -/
theorem character_eq_character_iff_equiv {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Nonempty (ρ.Equiv σ) ↔ ρ.character = σ.character := by
  refine ⟨fun ⟨e⟩ ↦ char_iso e, fun hchar ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_equiv_of_character_eq (FDRep.ofShrink ρ).ρ (FDRep.ofShrink σ).ρ
    (funext fun g ↦ by simp only [FDRep.character_ρ, FDRep.character_ofShrink]; rw [hchar])
  exact ⟨(FDRep.ofShrinkEquiv ρ).symm.trans (e.trans (FDRep.ofShrinkEquiv σ))⟩
/-- Character decomposition identity `χ_ρ χ_i = ∑_j a_{ij} χ_j` for enumerated irreducibles. -/
theorem character_mul_irreducible_eq_sum {ι : Type*} [Fintype ι] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (e : ι ≃ irreducibleCharacters ℂ G) (i : ι) (g : G) :
    ρ.character g * (e i).1 g =
      ∑ j : ι, (ρ.mckayMultiplicity (e i) (e j) : ℂ) * (e j).1 g := by
  let _ := Fintype.ofFinite G; let _ : Invertible (Nat.card G : ℂ) := invCard G
  let F := finEquivIrreducibleCharacters ℂ G; let k₀ := F.symm (e i)
  have hk₀ : (F k₀).1 = (e i).1 := congrArg Subtype.val (F.apply_symm_apply (e i))
  have hexp := ClassFunction.sum_characterPairing_smul_ofCharacter (irreducibleRepresentation ℂ)
    (pairwise_isEmpty_equiv_irreducibleRepresentation ℂ) (Nat.card_fin _)
    (ClassFunction.ofCharacter (ρ.tprod (irreducibleRepresentation ℂ k₀)))
  have heq (k) : ClassFunction.characterPairing (ClassFunction.ofCharacter
      (irreducibleRepresentation ℂ k)) (ClassFunction.ofCharacter (ρ.tprod
        (irreducibleRepresentation ℂ k₀))) = (ρ.mckayMultiplicity (e i) (F k) : ℂ) := by
    rw [ClassFunction.characterPairing_symm, ClassFunction.characterPairing_ofCharacter,
      cast_mckayMultiplicity_eq_sum]
    refine congrArg _ <| Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [char_tensor, Pi.mul_apply, character_irreducibleRepresentation,
      ← coe_finEquivIrreducibleCharacters_apply, mul_assoc]
    change _ * ((F k₀).1 x * (F k).1 x⁻¹) = _; rw [hk₀]
  have hpt := congrFun (congrArg Subtype.val hexp.symm) g
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    ClassFunction.ofCharacter_apply, char_tensor, Pi.mul_apply, character_irreducibleRepresentation,
    ← coe_finEquivIrreducibleCharacters_apply, heq] at hpt
  change ρ.character g * (F k₀).1 g = _ at hpt; rw [hk₀] at hpt
  rw [hpt]; exact Fintype.sum_equiv (e.trans F.symm).symm _ _ fun k ↦ by simp [F]
/-- Direct-sum decomposition `ρ ⊗ ρ_i ≅ ⨁_j a_{ij} ρ_j` of finite-dimensional complex
representations. -/
theorem tprod_equiv_directSum_mckayMultiplicity {ι : Type*} [Finite ι]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (e : ι ≃ irreducibleCharacters ℂ G)
    {W : ι → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, FiniteDimensional ℂ (W j)] (σ : ∀ j, Representation ℂ G (W j))
    (hchar : ∀ j, (σ j).character = (e j).1) (i : ι) :
    Nonempty ((ρ.tprod (σ i)).Equiv (Representation.directSum
      (fun p : Σ j : ι, Fin (ρ.mckayMultiplicity (e i) (e j)) ↦ σ p.1))) := by
  classical
  let _ := Fintype.ofFinite ι; refine (character_eq_character_iff_equiv _ _).mpr ?_; ext g
  rw [char_tensor, Pi.mul_apply, hchar i, character_mul_irreducible_eq_sum ρ e i g,
    char_directSum, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [hchar j]
/-- The underlying graph of `McKayQuiver ρ` is connected iff `ρ` is faithful. -/
theorem mcKayQuiver_connected_iff_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    (TauCeti.Quiver.underlyingGraph (McKayQuiver ρ)).Connected ↔ Function.Injective ρ :=
  connected_underlyingGraph_mcKayQuiver_iff ρ
/-- `McKayQuiver ρ` is strongly connected iff `ρ` is faithful. -/
theorem mcKayQuiver_isStronglyConnected_iff_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    Quiver.IsStronglyConnected (McKayQuiver ρ) ↔ Function.Injective ρ :=
  isStronglyConnected_mcKayQuiver_iff ρ

section Product
variable {H : Type*} [Group H]
omit [Finite G] in
/-- Character of the external tensor product `ρ ⊠ σ` on `G × H`. -/
theorem externalTensor_character_apply {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W) (g : G) (h : H) :
    (ρ.externalTensor σ).character (g, h) = ρ.character g * σ.character h := by
  simp [char_externalTensor]
variable [Finite H]
/-- Classification of irreducible characters of `G × H` from enumerations on `G` and `H`. -/
noncomputable def prodIrreducibleCharactersEquiv {ι₁ ι₂ : Type*}
    (eG : ι₁ ≃ irreducibleCharacters ℂ G) (eH : ι₂ ≃ irreducibleCharacters ℂ H) :
    ι₁ × ι₂ ≃ irreducibleCharacters ℂ (G × H) :=
  (Equiv.prodCongr eG eH).trans (externalTensorIrreducibleCharactersEquiv ℂ G H)
@[simp] theorem coe_prodIrreducibleCharactersEquiv_apply {ι₁ ι₂ : Type*}
    (eG : ι₁ ≃ irreducibleCharacters ℂ G) (eH : ι₂ ≃ irreducibleCharacters ℂ H)
    (p : ι₁ × ι₂) (gh : G × H) :
    (prodIrreducibleCharactersEquiv eG eH p).1 gh = (eG p.1).1 gh.1 * (eH p.2).1 gh.2 := by
  simp [prodIrreducibleCharactersEquiv]
/-- Number of irreducible characters of `G × H` is the product of the counts for `G` and `H`. -/
theorem natCard_irreducibleCharacters_prod :
    Nat.card (irreducibleCharacters ℂ (G × H)) =
      Nat.card (irreducibleCharacters ℂ G) * Nat.card (irreducibleCharacters ℂ H) := by
  rw [← Nat.card_prod]; exact Nat.card_congr (externalTensorIrreducibleCharactersEquiv ℂ G H).symm
/-- McKay multiplicity of `ρ ⊠ σ` on `G × H` is the product of McKay multiplicities. -/
theorem mckayMultiplicity_externalTensor_eq {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    (χ₁ χ₂ : irreducibleCharacters ℂ G) (ψ₁ ψ₂ : irreducibleCharacters ℂ H) :
    (ρ.externalTensor σ).mckayMultiplicity
        (externalTensorIrreducibleCharactersEquiv ℂ G H (χ₁, ψ₁))
        (externalTensorIrreducibleCharactersEquiv ℂ G H (χ₂, ψ₂)) =
      ρ.mckayMultiplicity χ₁ χ₂ * σ.mckayMultiplicity ψ₁ ψ₂ :=
  mckayMultiplicity_externalTensor ρ σ χ₁ χ₂ ψ₁ ψ₂
/-- Indexed product McKay multiplicity formula under `prodIrreducibleCharactersEquiv`. -/
theorem mckayMultiplicity_externalTensor_prodEquiv {ι₁ ι₂ : Type*}
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    (eG : ι₁ ≃ irreducibleCharacters ℂ G) (eH : ι₂ ≃ irreducibleCharacters ℂ H)
    (i j : ι₁) (k l : ι₂) :
    (ρ.externalTensor σ).mckayMultiplicity
        (prodIrreducibleCharactersEquiv eG eH (i, k))
        (prodIrreducibleCharactersEquiv eG eH (j, l)) =
      ρ.mckayMultiplicity (eG i) (eG j) * σ.mckayMultiplicity (eH k) (eH l) :=
  mckayMultiplicity_externalTensor ρ σ (eG i) (eG j) (eH k) (eH l)
/-- Explicit arrow bijection between `McKayQuiver (ρ ⊠ σ)` and the product of arrow spaces. -/
noncomputable def mcKayQuiver_externalTensor_homEquiv {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H W)
    (χ₁ χ₂ : irreducibleCharacters ℂ G) (ψ₁ ψ₂ : irreducibleCharacters ℂ H) :
    ((McKayQuiver.equivIrreducibleCharacters (ρ.externalTensor σ)).symm
        (externalTensorIrreducibleCharactersEquiv ℂ G H (χ₁, ψ₁)) ⟶
      (McKayQuiver.equivIrreducibleCharacters (ρ.externalTensor σ)).symm
        (externalTensorIrreducibleCharactersEquiv ℂ G H (χ₂, ψ₂))) ≃
    ((McKayQuiver.equivIrreducibleCharacters ρ).symm χ₁ ⟶
      (McKayQuiver.equivIrreducibleCharacters ρ).symm χ₂) ×
    ((McKayQuiver.equivIrreducibleCharacters σ).symm ψ₁ ⟶
      (McKayQuiver.equivIrreducibleCharacters σ).symm ψ₂) := by
  simp only [McKayQuiver.hom_def, McKayQuiver.equivIrreducibleCharacters_symm_apply]
  exact (finCongr (mckayMultiplicity_externalTensor ρ σ χ₁ χ₂ ψ₁ ψ₂)).trans finProdFinEquiv.symm
end Product
end FiniteGroup
end McKayGeneral

/-! ### Finite Subgroups of `SU(2)`, Binary Groups, and Cyclic `C_n` -/

section SU2Families
/-- The central element `-I` of `SU(2)`. -/
abbrev su2NegOne : SU2 := Matrix.su2NegOne
@[simp] theorem coe_su2NegOne : (su2NegOne : Matrix (Fin 2) (Fin 2) ℂ) = -1 :=
  Matrix.coe_su2NegOne
/-- The central element `-I` in `SU(2)` is distinct from the identity. -/
theorem su2NegOne_ne_one : su2NegOne ≠ 1 := Matrix.su2NegOne_ne_one
/-- The kernel of `TauCeti.SU2.toSO3 : SU(2) →* SO(3)` is `{1, -I}` and has cardinality `2`. -/
theorem natCard_ker_toSO3 : Nat.card SU2.toSO3.ker = 2 := by
  have hset : (SU2.toSO3.ker : Set SU2) = {1, su2NegOne} := by
    ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, SU2.toSO3_eq_one_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    simp only [Subtype.ext_iff, OneMemClass.coe_one, coe_su2NegOne]
  rw [show (SU2.toSO3.ker : Type) = ↥(SU2.toSO3.ker : Set SU2) from rfl,
    Nat.card_coe_set_eq, hset, Set.ncard_pair su2NegOne_ne_one.symm]
/-- The binary subgroup `BG = ρ⁻¹(G) ≤ SU(2)` associated to a subgroup `G ≤ SO(3)`. -/
noncomputable def binaryPreimage (G : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    Subgroup SU2 := G.comap SU2.toSO3
/-- Every finite subgroup `G ≤ SO(3)` has binary preimage `BG ≤ SU(2)` of order `2 * |G|`. -/
theorem natCard_binaryPreimage (G : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ))
    [Finite G] : Nat.card (binaryPreimage G) = 2 * Nat.card G := by
  let φ : binaryPreimage G →* G :=
    { toFun := fun x ↦ ⟨SU2.toSO3 x.1, x.2⟩, map_one' := Subtype.ext SU2.toSO3.map_one,
      map_mul' := fun x y ↦ Subtype.ext (SU2.toSO3.map_mul x.1 y.1) }
  have hsurj : Function.Surjective φ := fun ⟨y, hy⟩ ↦
    let ⟨x, hx⟩ := SU2.toSO3_surjective y
    ⟨⟨x, by simpa [binaryPreimage, hx] using hy⟩, Subtype.ext hx⟩
  have hker : φ.ker ≃* SU2.toSO3.ker :=
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨x.1, MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨⟨x, by simp [binaryPreimage, MonoidHom.mem_ker.mp hx]⟩,
          MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp hx))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  have _ : Finite SU2.toSO3.ker := Nat.finite_of_card_ne_zero (by rw [natCard_ker_toSO3]; decide)
  have _ : Finite φ.ker := Finite.of_equiv _ hker.symm.toEquiv
  have hq := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
  have _ : Finite (binaryPreimage G ⧸ φ.ker) := Finite.of_equiv _ hq.symm.toEquiv
  have hc := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rwa [Nat.card_congr hq.toEquiv, Nat.card_congr hker.toEquiv, natCard_ker_toSO3, mul_comm] at hc
/-- Standard generator `diag(ζ_q, ζ_q⁻¹)` of `C_q` in `SU(2)`. -/
noncomputable def su2CyclicGen (q : ℕ) : SU2 := SU2.torusExp (2 * Real.pi / q)
theorem su2CyclicGen_def (q : ℕ) : su2CyclicGen q = SU2.torusExp (2 * Real.pi / q) := by rfl
private lemma su2CyclicGen_pow (q m : ℕ) :
    su2CyclicGen q ^ m = SU2.torusExp ((m : ℝ) * (2 * Real.pi / q)) := by
  induction m with
  | zero => simp [su2CyclicGen]
  | succ m ih => rw [pow_succ, ih, su2CyclicGen, ← SU2.torusExp_add]; congr 1; push_cast; ring
/-- Standard cyclic subgroup `C_q` inside `SU(2)`, generated by `diag(ζ_q, ζ_q⁻¹)`. -/
noncomputable def su2CyclicSubgroup (q : ℕ) : Subgroup SU2 := Subgroup.zpowers (su2CyclicGen q)
theorem su2CyclicSubgroup_def (q : ℕ) :
    su2CyclicSubgroup q = Subgroup.zpowers (su2CyclicGen q) := by rfl
/-- `su2CyclicSubgroup q` is cyclic. -/
instance instIsCyclicSU2CyclicSubgroup (q : ℕ) : IsCyclic (su2CyclicSubgroup q) :=
  inferInstanceAs (IsCyclic (Subgroup.zpowers (su2CyclicGen q)))
private lemma orderOf_su2CyclicGen (q : ℕ) [NeZero q] : orderOf (su2CyclicGen q) = q := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  refine (orderOf_eq_iff (NeZero.pos q)).mpr ⟨?_, fun m hm hpos hm1 ↦ ?_⟩
  · rw [su2CyclicGen_pow, mul_div_cancel₀ _ hqR]; exact SU2.torusExp_eq_one_iff.mpr ⟨1, by ring⟩
  · rw [su2CyclicGen_pow] at hm1; obtain ⟨k, hk⟩ := SU2.torusExp_eq_one_iff.mp hm1
    have hmn : (m : ℝ) / q = k := mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      (by linarith [show (m : ℝ) / q * (2 * Real.pi) = m * (2 * Real.pi / q) by ring])
    have hmZ : (m : ℤ) = k * q := by exact_mod_cast (div_eq_iff hqR).mp hmn
    have : 0 < k := (by by_contra! hle; nlinarith); have : (q : ℤ) ≤ m := (by nlinarith); omega
/-- Order of `su2CyclicSubgroup q` is `q` (`[NeZero q]`). -/
theorem natCard_su2CyclicSubgroup (q : ℕ) [NeZero q] : Nat.card (su2CyclicSubgroup q) = q := by
  rw [su2CyclicSubgroup, Nat.card_zpowers, orderOf_su2CyclicGen q]
private lemma su2CyclicGen_mem_zpowers (q : ℕ) (x : su2CyclicSubgroup q) :
    x ∈ Subgroup.zpowers (⟨su2CyclicGen q, Subgroup.mem_zpowers _⟩ : su2CyclicSubgroup q) :=
  let ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2; ⟨k, Subtype.ext hk⟩
/-- Explicit isomorphism `su2CyclicSubgroup q ≃* Multiplicative (ZMod q)` (`[NeZero q]`). -/
noncomputable def su2CyclicSubgroupEquiv (q : ℕ) [NeZero q] :
    su2CyclicSubgroup q ≃* Multiplicative (ZMod q) :=
  (zmodMulEquivOfGenerator (su2CyclicGen_mem_zpowers q) (natCard_su2CyclicSubgroup q)).symm
/-- `su2CyclicSubgroup q` is finite for every `q`. -/
instance instFiniteSU2CyclicSubgroup (q : ℕ) : Finite (su2CyclicSubgroup q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [su2CyclicSubgroup, Subgroup.zpowers_eq_bot.mpr (by simp [su2CyclicGen])]; infer_instance
  · have : NeZero q := ⟨hq.ne'⟩; exact Finite.of_equiv _ (su2CyclicSubgroupEquiv q).symm.toEquiv
/-- Binary tetrahedral subgroup `BT` inside `SU(2)` (order `24`). -/
noncomputable def binaryTetrahedralSU2 : Subgroup SU2 :=
  Quaternion.binaryTetrahedralSubgroup.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
theorem binaryTetrahedralSU2_def :
    binaryTetrahedralSU2 = Quaternion.binaryTetrahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := by rfl
/-- Binary octahedral subgroup `BO` inside `SU(2)` (order `48`). -/
noncomputable def binaryOctahedralSU2 : Subgroup SU2 :=
  Quaternion.binaryOctahedralSubgroup.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
theorem binaryOctahedralSU2_def :
    binaryOctahedralSU2 = Quaternion.binaryOctahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := by rfl
/-- Binary icosahedral subgroup `BI` inside `SU(2)` (order `120`). -/
noncomputable def binaryIcosahedralSU2 : Subgroup SU2 :=
  Quaternion.binaryIcosahedralSubgroup.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom
theorem binaryIcosahedralSU2_def :
    binaryIcosahedralSU2 = Quaternion.binaryIcosahedralSubgroup.map
      Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom := by rfl
/-- Canonical isomorphism `binaryTetrahedralSubgroup ≃* binaryTetrahedralSU2`. -/
noncomputable def binaryTetrahedralSU2Equiv :
    Quaternion.binaryTetrahedralSubgroup ≃* binaryTetrahedralSU2 :=
  Subgroup.equivMapOfInjective _ _ Quaternion.unitaryEquivSpecialUnitaryGroup.injective
/-- Canonical isomorphism `binaryOctahedralSubgroup ≃* binaryOctahedralSU2`. -/
noncomputable def binaryOctahedralSU2Equiv :
    Quaternion.binaryOctahedralSubgroup ≃* binaryOctahedralSU2 :=
  Subgroup.equivMapOfInjective _ _ Quaternion.unitaryEquivSpecialUnitaryGroup.injective
/-- Canonical isomorphism `binaryIcosahedralSubgroup ≃* binaryIcosahedralSU2`. -/
noncomputable def binaryIcosahedralSU2Equiv :
    Quaternion.binaryIcosahedralSubgroup ≃* binaryIcosahedralSU2 :=
  Subgroup.equivMapOfInjective _ _ Quaternion.unitaryEquivSpecialUnitaryGroup.injective
/-- `binaryTetrahedralSU2` is finite. -/
instance instFiniteBinaryTetrahedralSU2 : Finite binaryTetrahedralSU2 :=
  Finite.of_equiv _ binaryTetrahedralSU2Equiv.toEquiv
/-- `binaryOctahedralSU2` is finite. -/
instance instFiniteBinaryOctahedralSU2 : Finite binaryOctahedralSU2 :=
  Finite.of_equiv _ binaryOctahedralSU2Equiv.toEquiv
/-- `binaryIcosahedralSU2` is finite. -/
instance instFiniteBinaryIcosahedralSU2 : Finite binaryIcosahedralSU2 :=
  Finite.of_equiv _ binaryIcosahedralSU2Equiv.toEquiv
/-- Orders of the five families of finite subgroups of `SU(2)`. -/
theorem table1_su2_subgroups_orders (q : ℕ) [NeZero q] :
    Nat.card (su2CyclicSubgroup q) = q ∧ Nat.card (SU2.binaryDihedralSubgroup q) = 4 * q ∧
      Nat.card binaryTetrahedralSU2 = 24 ∧ Nat.card binaryOctahedralSU2 = 48 ∧
      Nat.card binaryIcosahedralSU2 = 120 :=
  ⟨natCard_su2CyclicSubgroup q, SU2.natCard_binaryDihedralSubgroup q,
    (Nat.card_congr binaryTetrahedralSU2Equiv.toEquiv).symm.trans
      Quaternion.natCard_binaryTetrahedralSubgroup,
    (Nat.card_congr binaryOctahedralSU2Equiv.toEquiv).symm.trans
      Quaternion.natCard_binaryOctahedralSubgroup,
    (Nat.card_congr binaryIcosahedralSU2Equiv.toEquiv).symm.trans
      Quaternion.natCard_binaryIcosahedralSubgroup⟩
/-- Character values of the cyclic group `C_n`: `χ_j(ζ_n^l) = ζ_n^{l*j}`. -/
theorem cyclicIrrep_character_table (n : ℕ) [NeZero n] (j l : Fin n) :
    (cyclicIrrep n (j : ZMod n)).character (Multiplicative.ofAdd (l : ZMod n)) =
      zeta n ^ (l.val * j.val) := by
  have hn : 0 < n := NeZero.pos n
  rw [character_cyclicIrrep, ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt l.isLt]
/-- Natural 2-dimensional complex representation `ρ_Nat : Γ ↪ SU(2)` on `Fin 2 → ℂ`. -/
abbrev su2NatRep (Γ : Subgroup SU2) : Representation ℂ Γ (Fin 2 → ℂ) :=
  Matrix.su2SubgroupNatRep Γ
@[simp] theorem su2NatRep_apply (Γ : Subgroup SU2) (g : Γ) (v : Fin 2 → ℂ) :
    su2NatRep Γ g v = (g.1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := rfl
theorem character_su2NatRep (Γ : Subgroup SU2) (g : Γ) :
    (su2NatRep Γ).character g = (g.1 : Matrix (Fin 2) (Fin 2) ℂ).trace :=
  Matrix.character_su2SubgroupNatRep Γ g
/-- `su2NatRep Γ` is faithful for every subgroup `Γ ≤ SU(2)`. -/
theorem su2NatRep_injective (Γ : Subgroup SU2) : Function.Injective (su2NatRep Γ) :=
  Matrix.su2SubgroupNatRep_injective Γ
private lemma zeta_pow_zmod_add (n : ℕ) [NeZero n] (l a b : ZMod n) :
    zeta n ^ (l.val * (a + b).val) = zeta n ^ (l.val * a.val) * zeta n ^ (l.val * b.val) := by
  have hmod (m : ℕ) : zeta n ^ m = zeta n ^ (m % n) := by
    conv_lhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, zeta_pow_self, one_pow, mul_one]
  rw [← pow_add, ← mul_add, hmod (l.val * (a + b).val), ZMod.val_add, Nat.mul_mod_mod, ← hmod]
/-- For cyclic `C_n` (`2 ≤ n`), `ρ_Nat ≅ β_1 ⊕ β_{n-1}` where `β_1` is faithful and
`β_{n-1} ≅ β_1^*`. -/
theorem su2NatRep_cyclic_equiv_prod (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Nonempty (Representation.Equiv
        ((su2NatRep (su2CyclicSubgroup n)).comp (su2CyclicSubgroupEquiv n).symm.toMonoidHom)
        ((cyclicIrrep n 1).prod (cyclicIrrep n ((n - 1 : ℕ) : ZMod n)))) ∧
      Nonempty ((cyclicIrrep n ((n - 1 : ℕ) : ZMod n)).Equiv (cyclicIrrep n 1).dual) ∧
      Function.Injective (cyclicIrrep n 1) := by
  let ρc : Representation ℂ (Multiplicative (ZMod n)) (Fin 2 → ℂ) :=
    (su2NatRep (su2CyclicSubgroup n)).comp (su2CyclicSubgroupEquiv n).symm.toMonoidHom
  have hv1 : (1 : ZMod n).val = 1 := by rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  have hn1 : ((n - 1 : ℕ) : ZMod n) = -1 := eq_neg_of_add_eq_zero_left <| by
    norm_cast; rw [Nat.sub_add_cancel (by omega), ZMod.natCast_self]
  have hinv (k : ZMod n) : zeta n ^ (k.val * (-1 : ZMod n).val) = (zeta n ^ k.val)⁻¹ :=
    eq_inv_of_mul_eq_one_right <| (by
      have h := zeta_pow_zmod_add n k 1 (-1)
      rw [add_neg_cancel, ZMod.val_zero, mul_zero, pow_zero, hv1, mul_one] at h; exact h.symm)
  refine ⟨(character_eq_character_iff_equiv ρc _).mpr ?_,
      (character_eq_character_iff_equiv _ _).mpr ?_, fun g₁ g₂ hg ↦ ?_⟩
  · ext g; obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
    set θ : ℝ := (k.val : ℝ) * (2 * Real.pi / n)
    have hsym : (su2CyclicSubgroupEquiv n).symm (Multiplicative.ofAdd k) =
        (⟨su2CyclicGen n, Subgroup.mem_zpowers _⟩ : su2CyclicSubgroup n) ^ k.val := by
      dsimp only [su2CyclicSubgroupEquiv, MulEquiv.symm_symm]
      conv_lhs => rw [← ZMod.natCast_zmod_val k, ← Int.cast_natCast]
      rw [zmodMulEquivOfGenerator_apply_ofAdd_intCast (su2CyclicGen_mem_zpowers n)
        (natCard_su2CyclicSubgroup n) k.val, zpow_natCast]
    have htr : ρc.character (Multiplicative.ofAdd k) =
        Complex.exp ((θ : ℝ) * Complex.I) + Complex.exp (-((θ : ℝ) * Complex.I)) := by
      change (su2NatRep (su2CyclicSubgroup n)).character
          ((su2CyclicSubgroupEquiv n).symm (Multiplicative.ofAdd k)) = _
      rw [character_su2NatRep, hsym, Subgroup.coe_pow, su2CyclicGen_pow, SU2.coe_torusExp,
        Matrix.trace_fin_two]; simp [θ]
    have hexp : Complex.exp ((θ : ℝ) * Complex.I) = zeta n ^ k.val := by
      rw [zeta_def, ← Complex.exp_nat_mul]; congr 1; dsimp only [θ]; push_cast; ring
    rw [htr, Complex.exp_neg, hexp, char_prod, character_cyclicIrrep, character_cyclicIrrep,
      hv1, mul_one, hn1, hinv]
  · ext g; obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective g
    rw [char_dual, character_cyclicIrrep, show (Multiplicative.ofAdd k)⁻¹ =
      Multiplicative.ofAdd (-k) from rfl, character_cyclicIrrep, hv1, mul_one, hn1, hinv]
    symm; exact eq_inv_of_mul_eq_one_right <| (by
      have h := zeta_pow_zmod_add n 1 k (-k)
      rw [add_neg_cancel, ZMod.val_zero, mul_zero, pow_zero, hv1, one_mul, one_mul] at h
      exact h.symm)
  · have h1 := LinearMap.congr_fun hg (1 : ℂ)
    change cyclicIrrep n 1 (Multiplicative.ofAdd g₁.toAdd) 1 =
      cyclicIrrep n 1 (Multiplicative.ofAdd g₂.toAdd) 1 at h1
    simp only [cyclicIrrep_apply, hv1, mul_one] at h1
    exact Multiplicative.toAdd.injective (ZMod.val_injective n
      ((isPrimitiveRoot_zeta (by omega)).pow_inj g₁.toAdd.val_lt g₂.toAdd.val_lt h1))
end SU2Families

/-! ### McKay Quivers of Finite Subgroups of `SU(2)` and Extended Dynkin Types -/

section SU2McKay
/-- The character of `su2NatRep Γ` is real-valued on every subgroup `Γ ≤ SU(2)`. -/
theorem conj_character_su2NatRep (Γ : Subgroup SU2) (g : Γ) :
    starRingEnd ℂ ((su2NatRep Γ).character g) = (su2NatRep Γ).character g :=
  Matrix.conj_character_su2SubgroupNatRep Γ g
/-- The McKay matrix of `su2NatRep Γ` is symmetric (`a_{ij} = a_{ji}`). -/
theorem su2NatRep_mckayMatrix_isSymm (Γ : Subgroup SU2) [Finite Γ] :
    (su2NatRep Γ).mckayMatrix.IsSymm :=
  Matrix.isSymm_mckayMatrix_su2SubgroupNatRep Γ
/-- The McKay quiver of `su2NatRep Γ` is connected for every finite `Γ ≤ SU(2)`. -/
theorem su2NatRep_connected (Γ : Subgroup SU2) [Finite Γ] :
    (TauCeti.Quiver.underlyingGraph (McKayQuiver (su2NatRep Γ))).Connected :=
  Matrix.connected_underlyingGraph_mcKayQuiver_su2SubgroupNatRep Γ
/-- Whenever `-I ∈ Γ`, the McKay quiver of `su2NatRep Γ` has no self-loops (`a_{ii} = 0`). -/
theorem su2NatRep_mckayMultiplicity_self_of_neg_one_mem {Γ : Subgroup SU2}
    (hneg : su2NegOne ∈ Γ) (χ : irreducibleCharacters ℂ Γ) :
    (su2NatRep Γ).mckayMultiplicity χ χ = 0 :=
  Matrix.mckayMultiplicity_su2SubgroupNatRep_self_of_neg_one_mem hneg χ
/-- Every finite subgroup `Γ ≤ SU(2)` of even order contains `-I`. -/
theorem su2NegOne_mem_of_even_card {Γ : Subgroup SU2} [Finite Γ]
    (heven : Even (Nat.card Γ)) : su2NegOne ∈ Γ :=
  Matrix.su2NegOne_mem_of_even_card heven
/-- Every finite `Γ ≤ SU(2)` of even order has no self-loops (`a_{ii} = 0`). -/
theorem su2NatRep_mckayMultiplicity_self_of_even_card {Γ : Subgroup SU2} [Finite Γ]
    (heven : Even (Nat.card Γ)) (χ : irreducibleCharacters ℂ Γ) :
    (su2NatRep Γ).mckayMultiplicity χ χ = 0 :=
  Matrix.mckayMultiplicity_su2SubgroupNatRep_self_of_even_card heven χ

/-! #### Shared Quiver Transport and Irreducibility Helpers -/

private def quiverEquivTrans {A B C : Type*} [Quiver A] [Quiver B] [Quiver C]
    (e₁ : Quiver.Equiv A B) (e₂ : Quiver.Equiv B C) : Quiver.Equiv A C where
  objEquiv := e₁.objEquiv.trans e₂.objEquiv
  homEquiv {a b} := e₁.homEquiv.trans (e₂.homEquiv (a := e₁.objEquiv a) (b := e₁.objEquiv b))
private noncomputable def eqSubgroupQuiverEquiv {Γ₁ Γ₂ : Subgroup SU2} (h : Γ₁ = Γ₂) :
    Quiver.Equiv (McKayQuiver (su2NatRep Γ₁)) (McKayQuiver (su2NatRep Γ₂)) := by
  subst h; exact Quiver.Equiv.refl _
private def eqAffineDoubledQuiverEquiv {t₁ t₂ : AffineDynkinType} (ht : t₁ = t₂) :
    Quiver.Equiv (DoubledQuiver t₁.graph) (DoubledQuiver t₂.graph) := by
  subst ht; exact Quiver.Equiv.refl _
private lemma mckayMultiplicity_mem_zero_one_of_doubledQuiver {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {W : Type*} (S : SimpleGraph W)
    (e : Quiver.Equiv (McKayQuiver ρ) (DoubledQuiver S)) (χ ψ : irreducibleCharacters ℂ G) :
    ρ.mckayMultiplicity χ ψ ∈ ({0, 1} : Set ℕ) := by
  classical
  have hc := Nat.card_congr (e.homEquiv (a := ⟨χ⟩) (b := ⟨ψ⟩))
  rw [McKayQuiver.card_hom, ← DoubledQuiver.vertexEquiv_symm_apply S (e.objEquiv ⟨χ⟩),
    ← DoubledQuiver.vertexEquiv_symm_apply S (e.objEquiv ⟨ψ⟩), Nat.card_eq_fintype_card,
    DoubledQuiver.card_hom_eq_adjMatrix, SimpleGraph.adjMatrix_apply] at hc
  rw [hc]; split_ifs <;> simp

private lemma isIrreducible_su2NatRep_of_diag_and_weyl {Γ : Subgroup SU2} (r s : Γ)
    (hr : Matrix.IsDiag (r.1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hneq : (r.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ (r.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1)
    (hs : (s.1 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0]) :
    (su2NatRep Γ).IsIrreducible := by
  refine ⟨fun P ↦ or_iff_not_imp_left.mpr fun hbot ↦ ?_⟩
  obtain ⟨v, hvP, hv0⟩ : ∃ v ∈ P.toSubmodule, v ≠ 0 := by
    by_contra! hall; apply hbot; ext v
    exact ⟨fun h ↦ by simp [hall v h], fun h ↦ by simp_all⟩
  set R := (r.1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hrmv (w : Fin 2 → ℂ) : su2NatRep Γ r w = ![R 0 0 * w 0, R 1 1 * w 1] := by
    ext i; fin_cases i <;> simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hr (by decide : (0 : Fin 2) ≠ 1), hr (by decide : (1 : Fin 2) ≠ 0)]
  have hs0 : su2NatRep Γ s (Pi.single 0 1) = -Pi.single 1 1 := by
    ext i; fin_cases i <;> simp [hs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs1 : su2NatRep Γ s (Pi.single 1 1) = Pi.single 0 1 := by
    ext i; fin_cases i <;> simp [hs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsingle (k : Fin 2) (hk : Pi.single k (1 : ℂ) ∈ P.toSubmodule) :
      ∀ j : Fin 2, Pi.single j (1 : ℂ) ∈ P.toSubmodule := by
    intro j; fin_cases k <;> fin_cases j
    · exact hk
    · simpa [hs0] using P.toSubmodule.neg_mem (P.apply_mem_toSubmodule s hk)
    · simpa [hs1] using P.apply_mem_toSubmodule s hk
    · exact hk
  have hd : R 1 1 - R 0 0 ≠ 0 := sub_ne_zero.mpr hneq.symm
  have hall : ∀ j : Fin 2, Pi.single j (1 : ℂ) ∈ P.toSubmodule := by
    have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h; exact hv0 (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hv_or with h0 | h1
    · refine hsingle 0 ?_
      have hw : R 1 1 • v - su2NatRep Γ r v =
          ((R 1 1 - R 0 0) * v 0) • Pi.single 0 (1 : ℂ) := by
        ext i; fin_cases i <;> simp [hrmv]; ring
      have hmem := P.toSubmodule.sub_mem (P.toSubmodule.smul_mem (R 1 1) hvP)
        (P.apply_mem_toSubmodule r hvP)
      rw [hw] at hmem
      have hsmul := P.toSubmodule.smul_mem (((R 1 1 - R 0 0) * v 0)⁻¹) hmem
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hd h0), one_smul] at hsmul
    · refine hsingle 1 ?_
      have hw : su2NatRep Γ r v - R 0 0 • v =
          ((R 1 1 - R 0 0) * v 1) • Pi.single 1 (1 : ℂ) := by
        ext i; fin_cases i <;> simp [hrmv]; ring
      have hmem := P.toSubmodule.sub_mem (P.apply_mem_toSubmodule r hvP)
        (P.toSubmodule.smul_mem (R 0 0) hvP)
      rw [hw] at hmem
      have hsmul := P.toSubmodule.smul_mem (((R 1 1 - R 0 0) * v 1)⁻¹) hmem
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hd h1), one_smul] at hsmul
  ext w; simp only [Subrepresentation.toSubmodule_top, Submodule.mem_top, iff_true]
  have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hw]; exact P.toSubmodule.add_mem (P.toSubmodule.smul_mem _ (hall 0))
    (P.toSubmodule.smul_mem _ (hall 1))

private lemma binaryDihedral_isIrreducible_of_le {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {Γ : Subgroup SU2} (hle : SU2.binaryDihedralSubgroup q ≤ Γ) :
    (su2NatRep Γ).IsIrreducible := by
  let r : Γ :=
    ⟨SU2.binaryDihedralRotation q, hle (SU2.binaryDihedralRotation_mem_binaryDihedralSubgroup q)⟩
  let s : Γ := ⟨SU2.weylElement⁻¹, by
    simpa [SU2.binaryDihedralHom_xa] using
      hle (SU2.binaryDihedralHom_mem_binaryDihedralSubgroup q (.xa 0))⟩
  have hrT : (r.1 : Matrix (Fin 2) (Fin 2) ℂ) =
      SU2.torusMatrix (ZMod.toCircle (1 : ZMod (2 * q))) := by
    dsimp [r]; rw [SU2.binaryDihedralRotation_def, SU2.coe_torusHom]
  have hneq : (r.1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ (r.1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    intro heq
    rw [hrT, SU2.torusMatrix_apply_zero_zero, SU2.torusMatrix_apply_one_one] at heq
    have hsq : ZMod.toCircle (1 : ZMod (2 * q)) ^ 2 = 1 := Subtype.ext <| by
      simpa [sq] using (mul_eq_one_iff_eq_inv₀ (Circle.coe_ne_zero _)).mpr heq
    have hord := SU2.orderOf_binaryDihedralRotation q
    rw [SU2.binaryDihedralRotation_def, orderOf_injective SU2.torusHom SU2.torusHom_injective]
      at hord
    have hdvd := orderOf_dvd_of_pow_eq_one hsq
    rw [hord] at hdvd; exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)
  exact isIrreducible_su2NatRep_of_diag_and_weyl r s
    (SU2.mem_torus_iff.mp (by
      dsimp [r]; rw [SU2.binaryDihedralRotation_def]; exact SU2.torusHom_mem_torus _))
    hneq (by simp [s, SU2.coe_weylElement_inv])

/-! #### Type `Ã_{q-1}`: Cyclic Subgroups `C_q` (`q ≥ 2`) and `C_2` Counterexample -/

/-- The natural representation of `su2CyclicSubgroup q` is reducible. -/
theorem isNotIrreducible_su2NatRep_cyclic (q : ℕ) :
    ¬ (su2NatRep (su2CyclicSubgroup q)).IsIrreducible := by
  intro hirr
  let P : Subrepresentation (su2NatRep (su2CyclicSubgroup q)) :=
    { toSubmodule :=
        { carrier := {v : Fin 2 → ℂ | v 1 = 0}
          zero_mem' := rfl
          add_mem' ha hb := by
            simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; rw [ha, hb, add_zero]
          smul_mem' c v hv := by
            simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *; rw [hv, mul_zero] }
      apply_mem_toSubmodule g v hv := by
        have hgT : g.1 ∈ SU2.torus :=
          (Subgroup.zpowers_le.mpr (SU2.torusExp_mem_torus _)) g.2
        have hdiag := (SU2.mem_torus_iff.mp hgT) (by decide : (1 : Fin 2) ≠ 0)
        change v 1 = 0 at hv; change ((su2NatRep (su2CyclicSubgroup q)) g v) 1 = 0
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hdiag, hv] }
  rcases eq_bot_or_eq_top P with hbot | htop
  · have hmem : Pi.single 0 (1 : ℂ) ∈ P.toSubmodule := rfl
    rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  · have hmem : Pi.single 1 (1 : ℂ) ∈ P.toSubmodule := by
      rw [htop, Subrepresentation.toSubmodule_top]; trivial
    exact one_ne_zero hmem

/-- Explicit bijection `Fin (AffineDynkinType.A (q - 1)).nodes ≃
TauCeti.irreducibleCharacters ℂ (su2CyclicSubgroup q)` for `2 ≤ q`. -/
noncomputable def su2CyclicMcKayCharEquiv (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    Fin (AffineDynkinType.A (q - 1)).nodes ≃ irreducibleCharacters ℂ (su2CyclicSubgroup q) :=
  (finCongr (by rw [natCard_su2CyclicSubgroup q])).trans
    (Matrix.cyclicMcKayCharEquiv (su2CyclicSubgroup q)
      (by rw [natCard_su2CyclicSubgroup q]; exact hq))

private lemma submatrix_finCongr_cast {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {t₁ t₂ : AffineDynkinType} (ht : t₁ = t₂)
    (e : Fin t₂.nodes ≃ irreducibleCharacters ℂ G)
    (hC : (ρ.mckayMatrix.submatrix e e).map Int.ofNat = (2 : ℤ) • 1 - t₂.cartanMatrix) :
    (ρ.mckayMatrix.submatrix ((finCongr (by rw [ht])).trans e)
      ((finCongr (by rw [ht])).trans e)).map Int.ofNat = (2 : ℤ) • 1 - t₁.cartanMatrix := by
  subst ht; simpa using hC

/-- Type $\widetilde{A}_{q-1}$ McKay–Cartan matrix identity for `su2CyclicSubgroup q`
(`2 ≤ q`). -/
theorem mckayMatrix_su2CyclicSubgroup (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ((su2NatRep (su2CyclicSubgroup q)).mckayMatrix.submatrix
        (su2CyclicMcKayCharEquiv q hq) (su2CyclicMcKayCharEquiv q hq)).map Int.ofNat =
      (2 : ℤ) • 1 - (AffineDynkinType.A (q - 1)).cartanMatrix :=
  submatrix_finCongr_cast (by rw [natCard_su2CyclicSubgroup q])
    (Matrix.cyclicMcKayCharEquiv (su2CyclicSubgroup q)
      (by rw [natCard_su2CyclicSubgroup q]; exact hq))
    (Matrix.mckayMatrix_su2SubgroupNatRep_cyclic (su2CyclicSubgroup q)
      (by rw [natCard_su2CyclicSubgroup q]; exact hq))

/-- For cyclic subgroups `C_q` (`2 ≤ q`), the McKay quiver has no self-loops (`a_{ii} = 0`). -/
theorem su2NatRep_mckayMultiplicity_self_of_cyclic (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (χ : irreducibleCharacters ℂ (su2CyclicSubgroup q)) :
    (su2NatRep (su2CyclicSubgroup q)).mckayMultiplicity χ χ = 0 :=
  Matrix.mckayMultiplicity_su2SubgroupNatRep_self_of_isCyclic
    (by rw [natCard_su2CyclicSubgroup q]; exact hq) χ

/-- For `su2CyclicSubgroup 2`, the off-diagonal McKay multiplicity is `2 ∉ {0, 1}`. -/
theorem su2Cyclic_two_mckayMultiplicity_eq_two :
    ∃ χ ψ : irreducibleCharacters ℂ (su2CyclicSubgroup 2), χ ≠ ψ ∧
      (su2NatRep (su2CyclicSubgroup 2)).mckayMultiplicity χ ψ = 2 ∧
      (su2NatRep (su2CyclicSubgroup 2)).mckayMultiplicity χ ψ ∉ ({0, 1} : Set ℕ) := by
  let e := su2CyclicMcKayCharEquiv 2 (le_refl 2)
  let i0 : Fin (AffineDynkinType.A 1).nodes := ⟨0, by simp⟩
  let i1 : Fin (AffineDynkinType.A 1).nodes := ⟨1, by simp⟩
  have hne : e i0 ≠ e i1 := fun h ↦ absurd (congrArg Fin.val (e.injective h)) (by decide)
  have hm := Matrix.mckayMultiplicity_su2SubgroupNatRep_eq_two_of_card_eq_two
    (natCard_su2CyclicSubgroup 2) hne
  exact ⟨e i0, e i1, hne, hm, by rw [hm]; simp⟩

/-- For cyclic subgroups (`3 ≤ q`), all McKay multiplicities lie in `{0, 1}`. -/
theorem su2Cyclic_mckayMultiplicity_mem_zero_one (q : ℕ) [NeZero q] (hq : 3 ≤ q)
    (χ ψ : irreducibleCharacters ℂ (su2CyclicSubgroup q)) :
    (su2NatRep (su2CyclicSubgroup q)).mckayMultiplicity χ ψ ∈ ({0, 1} : Set ℕ) :=
  Matrix.mckayMultiplicity_su2SubgroupNatRep_mem_zero_one_of_three_le
    (by rw [natCard_su2CyclicSubgroup q]; exact hq) χ ψ

/-- Type $\widetilde{A}_{q-1}$ McKay quiver equivalence on `su2CyclicSubgroup q` (`3 ≤ q`). -/
noncomputable def su2CyclicMcKayQuiverEquiv (q : ℕ) [NeZero q] (hq : 3 ≤ q) :
    Quiver.Equiv (McKayQuiver (su2NatRep (su2CyclicSubgroup q)))
      (DoubledQuiver (AffineDynkinType.A (q - 1)).graph) :=
  quiverEquivTrans
    (Matrix.cyclicMcKayQuiverEquiv (su2CyclicSubgroup q)
      (by rw [natCard_su2CyclicSubgroup q]; exact hq))
    (eqAffineDoubledQuiverEquiv (by rw [natCard_su2CyclicSubgroup q]))

/-! #### Types `D̃_{q+2}` and `Ẽ_6, Ẽ_7, Ẽ_8`: Binary Dihedral and Polyhedral Subgroups -/

private noncomputable def su2QuatTransferCharEquiv
    {Γ₁ : Subgroup (unitary ℍ[ℝ])} {Γ₂ : Subgroup SU2}
    (heq : Γ₁.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom = Γ₂) {n : ℕ}
    (e : Fin n ≃ irreducibleCharacters ℂ Γ₁) : Fin n ≃ irreducibleCharacters ℂ Γ₂ := by
  subst heq
  exact e.trans
    (irreducibleCharactersCompMulEquiv ℂ (Quaternion.unitarySubgroupMapSU2Equiv Γ₁)).symm

private lemma su2QuatTransferCartan
    {Γ₁ : Subgroup (unitary ℍ[ℝ])} [Finite Γ₁] {Γ₂ : Subgroup SU2}
    (heq : Γ₁.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom = Γ₂)
    {t : AffineDynkinType} (e : Fin t.nodes ≃ irreducibleCharacters ℂ Γ₁)
    (hC : ((Quaternion.unitaryQuatNatRep Γ₁).mckayMatrix.submatrix e e).map Int.ofNat =
      (2 : ℤ) • 1 - t.cartanMatrix) :
    ((su2NatRep Γ₂).mckayMatrix.submatrix
        (su2QuatTransferCharEquiv heq e) (su2QuatTransferCharEquiv heq e)).map Int.ofNat =
      (2 : ℤ) • 1 - t.cartanMatrix := by
  subst heq
  let φ := Quaternion.unitarySubgroupMapSU2Equiv Γ₁
  have : Finite (Γ₁.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom) :=
    Finite.of_equiv Γ₁ φ.toEquiv
  have hrep : Quaternion.unitaryQuatNatRep Γ₁ =
      (su2NatRep (Γ₁.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom)).comp
        φ.toMonoidHom :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦
      congrArg (· *ᵥ v) (Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply g.1).symm
  have hsub :
      (su2NatRep
          (Γ₁.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom)).mckayMatrix.submatrix
          (su2QuatTransferCharEquiv rfl e) (su2QuatTransferCharEquiv rfl e) =
        (Quaternion.unitaryQuatNatRep Γ₁).mckayMatrix.submatrix e e := by
    ext i j
    simp only [Matrix.submatrix_apply, mckayMatrix_apply, su2QuatTransferCharEquiv,
      Equiv.trans_apply]
    have hcomp := mckayMultiplicity_comp_mulEquiv
      (su2NatRep (Γ₁.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom)) φ
      ((irreducibleCharactersCompMulEquiv ℂ φ).symm (e i))
      ((irreducibleCharactersCompMulEquiv ℂ φ).symm (e j))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hrep] at hcomp
    exact hcomp.symm
  rw [← hsub] at hC; exact hC

private noncomputable def su2QuatTransferQuiverEquiv
    {Γ₁ : Subgroup (unitary ℍ[ℝ])} [Finite Γ₁] {Γ₂ : Subgroup SU2}
    (heq : Γ₁.map Quaternion.unitaryEquivSpecialUnitaryGroup.toMonoidHom = Γ₂)
    {t : AffineDynkinType}
    (eQ : Quiver.Equiv (McKayQuiver (Quaternion.unitaryQuatNatRep Γ₁)) (DoubledQuiver t.graph)) :
    Quiver.Equiv (McKayQuiver (su2NatRep Γ₂)) (DoubledQuiver t.graph) :=
  quiverEquivTrans
    (eqSubgroupQuiverEquiv heq.symm)
    (quiverEquivTrans (Quaternion.unitaryQuatNatRepMcKayQuiverEquivSU2 Γ₁).symm eQ)

/-- Explicit bijection `Fin (AffineDynkinType.D (q + 2)).nodes ≃
TauCeti.irreducibleCharacters ℂ (SU2.binaryDihedralSubgroup q)` for `2 ≤ q`. -/
noncomputable def binaryDihedralMcKayCharEquiv (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    Fin (AffineDynkinType.D (q + 2)).nodes ≃
      irreducibleCharacters ℂ (SU2.binaryDihedralSubgroup q) :=
  su2QuatTransferCharEquiv
    (Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup q)
    (Quaternion.binaryDihedralMcKayCharEquiv q hq)

/-- For `2 ≤ q`, `su2NatRep (SU2.binaryDihedralSubgroup q)` is irreducible. -/
theorem isIrreducible_su2NatRep_binaryDihedral (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (su2NatRep (SU2.binaryDihedralSubgroup q)).IsIrreducible :=
  binaryDihedral_isIrreducible_of_le hq le_rfl

/-- Type $\widetilde{D}_{q+2}$ McKay–Cartan matrix identity on `SU2.binaryDihedralSubgroup q`
(`2 ≤ q`). -/
theorem mckayMatrix_binaryDihedralSU2 (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ((su2NatRep (SU2.binaryDihedralSubgroup q)).mckayMatrix.submatrix
        (binaryDihedralMcKayCharEquiv q hq) (binaryDihedralMcKayCharEquiv q hq)).map Int.ofNat =
      (2 : ℤ) • 1 - (AffineDynkinType.D (q + 2)).cartanMatrix :=
  su2QuatTransferCartan
    (Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup q)
    (Quaternion.binaryDihedralMcKayCharEquiv q hq)
    (Quaternion.mckayMatrix_binaryDihedralUnitarySubgroup q hq)

/-- Type $\widetilde{D}_{q+2}$ McKay quiver equivalence on `SU2.binaryDihedralSubgroup q`
(`2 ≤ q`). -/
noncomputable def binaryDihedralMcKayQuiverEquiv (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    Quiver.Equiv (McKayQuiver (su2NatRep (SU2.binaryDihedralSubgroup q)))
      (DoubledQuiver (AffineDynkinType.D (q + 2)).graph) :=
  su2QuatTransferQuiverEquiv
    (Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup q)
    (Quaternion.binaryDihedralMcKayQuiverEquiv q hq)

/-- Explicit bijection `Fin AffineDynkinType.E6.nodes ≃
TauCeti.irreducibleCharacters ℂ binaryTetrahedralSU2`. -/
noncomputable def binaryTetrahedralMcKayCharEquiv :
    Fin AffineDynkinType.E6.nodes ≃ irreducibleCharacters ℂ binaryTetrahedralSU2 :=
  su2QuatTransferCharEquiv rfl Quaternion.binaryTetrahedralMcKayCharEquiv

private lemma binaryDihedralTwo_le_binaryTetrahedralSU2 :
    SU2.binaryDihedralSubgroup 2 ≤ binaryTetrahedralSU2 := by
  rw [← Quaternion.map_unitaryEquivSpecialUnitaryGroup_binaryDihedralUnitarySubgroup 2]
  exact Subgroup.map_mono Quaternion.binaryDihedralUnitarySubgroup_two_le_binaryTetrahedralSubgroup

/-- `su2NatRep binaryTetrahedralSU2` is irreducible. -/
theorem isIrreducible_su2NatRep_binaryTetrahedral :
    (su2NatRep binaryTetrahedralSU2).IsIrreducible :=
  binaryDihedral_isIrreducible_of_le (le_refl 2) binaryDihedralTwo_le_binaryTetrahedralSU2

/-- Type $\widetilde{E}_6$ McKay–Cartan matrix identity on `binaryTetrahedralSU2`. -/
theorem mckayMatrix_binaryTetrahedralSU2 :
    ((su2NatRep binaryTetrahedralSU2).mckayMatrix.submatrix
        binaryTetrahedralMcKayCharEquiv binaryTetrahedralMcKayCharEquiv).map Int.ofNat =
      (2 : ℤ) • 1 - AffineDynkinType.E6.cartanMatrix :=
  su2QuatTransferCartan rfl Quaternion.binaryTetrahedralMcKayCharEquiv
    Quaternion.mckayMatrix_binaryTetrahedralSubgroup

/-- Type $\widetilde{E}_6$ McKay quiver equivalence on `binaryTetrahedralSU2`. -/
noncomputable def binaryTetrahedralMcKayQuiverEquiv :
    Quiver.Equiv (McKayQuiver (su2NatRep binaryTetrahedralSU2))
      (DoubledQuiver AffineDynkinType.E6.graph) :=
  su2QuatTransferQuiverEquiv rfl Quaternion.binaryTetrahedralMcKayQuiverEquiv

/-- Explicit bijection `Fin AffineDynkinType.E7.nodes ≃
TauCeti.irreducibleCharacters ℂ binaryOctahedralSU2`. -/
noncomputable def binaryOctahedralMcKayCharEquiv :
    Fin AffineDynkinType.E7.nodes ≃ irreducibleCharacters ℂ binaryOctahedralSU2 :=
  su2QuatTransferCharEquiv rfl Quaternion.binaryOctahedralMcKayCharEquiv

/-- `su2NatRep binaryOctahedralSU2` is irreducible. -/
theorem isIrreducible_su2NatRep_binaryOctahedral :
    (su2NatRep binaryOctahedralSU2).IsIrreducible :=
  binaryDihedral_isIrreducible_of_le (le_refl 2)
    (binaryDihedralTwo_le_binaryTetrahedralSU2.trans
      (Subgroup.map_mono Quaternion.binaryTetrahedralSubgroup_le_binaryOctahedralSubgroup))

/-- Type $\widetilde{E}_7$ McKay–Cartan matrix identity on `binaryOctahedralSU2`. -/
theorem mckayMatrix_binaryOctahedralSU2 :
    ((su2NatRep binaryOctahedralSU2).mckayMatrix.submatrix
        binaryOctahedralMcKayCharEquiv binaryOctahedralMcKayCharEquiv).map Int.ofNat =
      (2 : ℤ) • 1 - AffineDynkinType.E7.cartanMatrix :=
  su2QuatTransferCartan rfl Quaternion.binaryOctahedralMcKayCharEquiv
    Quaternion.mckayMatrix_binaryOctahedralSubgroup

/-- Type $\widetilde{E}_7$ McKay quiver equivalence on `binaryOctahedralSU2`. -/
noncomputable def binaryOctahedralMcKayQuiverEquiv :
    Quiver.Equiv (McKayQuiver (su2NatRep binaryOctahedralSU2))
      (DoubledQuiver AffineDynkinType.E7.graph) :=
  su2QuatTransferQuiverEquiv rfl Quaternion.binaryOctahedralMcKayQuiverEquiv

/-- Explicit bijection `Fin AffineDynkinType.E8.nodes ≃
TauCeti.irreducibleCharacters ℂ binaryIcosahedralSU2`. -/
noncomputable def binaryIcosahedralMcKayCharEquiv :
    Fin AffineDynkinType.E8.nodes ≃ irreducibleCharacters ℂ binaryIcosahedralSU2 :=
  su2QuatTransferCharEquiv rfl Quaternion.binaryIcosahedralMcKayCharEquiv

/-- `su2NatRep binaryIcosahedralSU2` is irreducible. -/
theorem isIrreducible_su2NatRep_binaryIcosahedral :
    (su2NatRep binaryIcosahedralSU2).IsIrreducible :=
  binaryDihedral_isIrreducible_of_le (le_refl 2)
    (binaryDihedralTwo_le_binaryTetrahedralSU2.trans
      (Subgroup.map_mono Quaternion.binaryTetrahedralSubgroup_le_binaryIcosahedralSubgroup))

/-- Type $\widetilde{E}_8$ McKay–Cartan matrix identity on `binaryIcosahedralSU2`. -/
theorem mckayMatrix_binaryIcosahedralSU2 :
    ((su2NatRep binaryIcosahedralSU2).mckayMatrix.submatrix
        binaryIcosahedralMcKayCharEquiv binaryIcosahedralMcKayCharEquiv).map Int.ofNat =
      (2 : ℤ) • 1 - AffineDynkinType.E8.cartanMatrix :=
  su2QuatTransferCartan rfl Quaternion.binaryIcosahedralMcKayCharEquiv
    Quaternion.mckayMatrix_binaryIcosahedralSubgroup

/-- Type $\widetilde{E}_8$ McKay quiver equivalence on `binaryIcosahedralSU2`. -/
noncomputable def binaryIcosahedralMcKayQuiverEquiv :
    Quiver.Equiv (McKayQuiver (su2NatRep binaryIcosahedralSU2))
      (DoubledQuiver AffineDynkinType.E8.graph) :=
  su2QuatTransferQuiverEquiv rfl Quaternion.binaryIcosahedralMcKayQuiverEquiv

/-! #### Graph Properties and Complete Extended Dynkin Classification -/

/-- For all five finite subgroup families of `SU(2)` with `|Γ| ≥ 3`, the McKay quiver of
`su2NatRep` is connected, symmetric (`a_{ij} = a_{ji}`), loopless (`a_{ii} = 0`), and simple
(`a_{ij} ∈ {0, 1}`), while `su2NatRep` is irreducible iff `Γ` is non-cyclic. -/
theorem su2NatRep_table1_properties (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) :
    (∀ Γ : Subgroup SU2, ∀ [Finite Γ],
      (TauCeti.Quiver.underlyingGraph (McKayQuiver (su2NatRep Γ))).Connected ∧
        (su2NatRep Γ).mckayMatrix.IsSymm) ∧
    (¬ (su2NatRep (su2CyclicSubgroup q)).IsIrreducible ∧
      (su2NatRep (SU2.binaryDihedralSubgroup q)).IsIrreducible ∧
      (su2NatRep binaryTetrahedralSU2).IsIrreducible ∧
      (su2NatRep binaryOctahedralSU2).IsIrreducible ∧
      (su2NatRep binaryIcosahedralSU2).IsIrreducible) ∧
    (∀ χ, (su2NatRep (su2CyclicSubgroup q)).mckayMultiplicity χ χ = 0) ∧
    (∀ χ ψ, 3 ≤ q →
      (su2NatRep (su2CyclicSubgroup q)).mckayMultiplicity χ ψ ∈ ({0, 1} : Set ℕ)) ∧
    (∀ χ ψ, (su2NatRep (SU2.binaryDihedralSubgroup q)).mckayMultiplicity χ ψ ∈
      ({0, 1} : Set ℕ)) ∧
    (∀ χ ψ, (su2NatRep binaryTetrahedralSU2).mckayMultiplicity χ ψ ∈ ({0, 1} : Set ℕ)) ∧
    (∀ χ ψ, (su2NatRep binaryOctahedralSU2).mckayMultiplicity χ ψ ∈ ({0, 1} : Set ℕ)) ∧
    (∀ χ ψ, (su2NatRep binaryIcosahedralSU2).mckayMultiplicity χ ψ ∈ ({0, 1} : Set ℕ)) :=
  ⟨fun Γ _ ↦ ⟨su2NatRep_connected Γ, su2NatRep_mckayMatrix_isSymm Γ⟩,
   ⟨isNotIrreducible_su2NatRep_cyclic q, isIrreducible_su2NatRep_binaryDihedral q hq2,
    isIrreducible_su2NatRep_binaryTetrahedral, isIrreducible_su2NatRep_binaryOctahedral,
    isIrreducible_su2NatRep_binaryIcosahedral⟩,
   su2NatRep_mckayMultiplicity_self_of_cyclic q hq2,
   fun χ ψ hq3 ↦ su2Cyclic_mckayMultiplicity_mem_zero_one q hq3 χ ψ,
   mckayMultiplicity_mem_zero_one_of_doubledQuiver _ (binaryDihedralMcKayQuiverEquiv q hq2),
   mckayMultiplicity_mem_zero_one_of_doubledQuiver _ binaryTetrahedralMcKayQuiverEquiv,
   mckayMultiplicity_mem_zero_one_of_doubledQuiver _ binaryOctahedralMcKayQuiverEquiv,
   mckayMultiplicity_mem_zero_one_of_doubledQuiver _ binaryIcosahedralMcKayQuiverEquiv⟩

/-- Complete extended Dynkin McKay quiver correspondence for all five families of finite subgroups
of `SU(2)`. -/
theorem su2NatRep_table3_mckay_correspondence (q : ℕ) [NeZero q] (hq2 : 2 ≤ q) (hq3 : 3 ≤ q) :
    Nonempty (Quiver.Equiv (McKayQuiver (su2NatRep (su2CyclicSubgroup q)))
      (DoubledQuiver (AffineDynkinType.A (q - 1)).graph)) ∧
    Nonempty (Quiver.Equiv (McKayQuiver (su2NatRep (SU2.binaryDihedralSubgroup q)))
      (DoubledQuiver (AffineDynkinType.D (q + 2)).graph)) ∧
    Nonempty (Quiver.Equiv (McKayQuiver (su2NatRep binaryTetrahedralSU2))
      (DoubledQuiver AffineDynkinType.E6.graph)) ∧
    Nonempty (Quiver.Equiv (McKayQuiver (su2NatRep binaryOctahedralSU2))
      (DoubledQuiver AffineDynkinType.E7.graph)) ∧
    Nonempty (Quiver.Equiv (McKayQuiver (su2NatRep binaryIcosahedralSU2))
      (DoubledQuiver AffineDynkinType.E8.graph)) :=
  ⟨⟨su2CyclicMcKayQuiverEquiv q hq3⟩, ⟨binaryDihedralMcKayQuiverEquiv q hq2⟩,
   ⟨binaryTetrahedralMcKayQuiverEquiv⟩, ⟨binaryOctahedralMcKayQuiverEquiv⟩,
   ⟨binaryIcosahedralMcKayQuiverEquiv⟩⟩
end SU2McKay

end Papers.arxiv_2507_23171
