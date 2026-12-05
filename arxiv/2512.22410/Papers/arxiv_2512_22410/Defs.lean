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

public import Papers.arxiv_2512_22410.PosetDefs
public import TauCeti.RepresentationTheory.CharacterTable.Table

import Mathlib.Data.Fintype.BigOperators
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.Induction.ClassFunction
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The Character-Subgroup Poset $\Gamma_{p,e}(G)$

This module defines the poset $\Gamma_{p,e}(G)$ of pairs $(H, \varphi)$ where
$H \in \mathcal{S}_{p,e}(G)$ and $\varphi \in \mathrm{Irr}(H)$ from Section 1 of
Hangyang Meng and Yuting Yang, *Connectivity of $p$-subgroup posets with irreducible characters*
(`arXiv:2512.22410`), together with constituent existence, functoriality along subgroup inclusions,
and transport along group isomorphisms.

## Main declarations

* `restrictIrredChar`, `irredCharToClassFun`, `charInnerProd`, `charInnerProd_eq_characterPairing`
* `Gamma_pe`, `Gamma_p`, `Gamma_pe.instPartialOrder`, `Gamma_pe.le_iff`
* `trivialIrredChar`, `exists_charInnerProd_ne_zero`, `exists_irredChar_le`, `exists_le_irredChar`
* `gammaProj`, `gammaProj_monotone`, `transportIrredChar`
* `gammaSubgroupEmbed`, `gammaSubgroupEmbed_monotone`
* `gammaOrderIsoOfMulEquiv`, `card_piZero_gamma_pe_of_mulEquiv`

## Source correspondence

* Section 1: `\Gamma_{p,e}(G)`, `\Gamma_p(G)`, and the partial order
  `(H, \varphi) \le (K, \psi)` iff `H \le K` and `[\varphi, \psi_H] \ne 0`.
-/

public section

namespace Papers.arxiv_2512_22410

section CharacterPoset

/-- Restriction of an irreducible character `ψ ∈ Irr(K)` along `H ≤ K` as a class function on `H`.
-/
noncomputable def restrictIrredChar {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K)
    (ψ : TauCeti.irreducibleCharacters ℂ K) : TauCeti.ClassFunction ℂ H :=
  ⟨fun h : H => ψ.1 ⟨h.1, hle h.2⟩, by
    rw [TauCeti.ClassFunction.mem_iff]
    intro x y
    obtain ⟨n, ρ, -, hρ⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ψ.2
    have hconj : (⟨(y * x * y⁻¹ : H).1, hle (y * x * y⁻¹).2⟩ : K) =
        ⟨y.1, hle y.2⟩ * ⟨x.1, hle x.2⟩ * (⟨y.1, hle y.2⟩)⁻¹ := by
      ext; simp [mul_assoc]
    simp only [← hρ, hconj, ρ.char_conj]⟩

@[simp]
theorem restrictIrredChar_apply {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K)
    (ψ : TauCeti.irreducibleCharacters ℂ K) (h : H) :
    (restrictIrredChar hle ψ).1 h = ψ.1 ⟨h.1, hle h.2⟩ := by
  rfl

/-- View an irreducible character `φ ∈ Irr(H)` as a class function on `H`. -/
noncomputable def irredCharToClassFun {G : Type*} [Group G] {H : Subgroup G}
    (φ : TauCeti.irreducibleCharacters ℂ H) : TauCeti.ClassFunction ℂ H :=
  ⟨φ.1, by
    rw [TauCeti.ClassFunction.mem_iff]
    intro x y
    obtain ⟨n, ρ, -, hρ⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ.2
    simp only [← hρ, ρ.char_conj]⟩

@[simp]
theorem irredCharToClassFun_apply {G : Type*} [Group G] {H : Subgroup G}
    (φ : TauCeti.irreducibleCharacters ℂ H) (h : H) :
    (irredCharToClassFun φ).1 h = φ.1 h := by
  rfl

/-- Inner product `[φ, η]` of an irreducible character `φ ∈ Irr(H)` with a class function `η` on
`H`. -/
noncomputable def charInnerProd {G : Type*} [Group G] {H : Subgroup G} [Finite H]
    (φ : TauCeti.irreducibleCharacters ℂ H) (η : TauCeti.ClassFunction ℂ H) : ℂ :=
  let _ := Fintype.ofFinite H
  TauCeti.ClassFunction.characterPairing (irredCharToClassFun φ) η

/-- `charInnerProd` agrees with `TauCeti.ClassFunction.characterPairing` for any `Fintype`
instance on `H`. -/
theorem charInnerProd_eq_characterPairing {G : Type*} [Group G] {H : Subgroup G} [Fintype H]
    (φ : TauCeti.irreducibleCharacters ℂ H) (η : TauCeti.ClassFunction ℂ H) :
    charInnerProd φ η = TauCeti.ClassFunction.characterPairing (irredCharToClassFun φ) η := by
  dsimp only [charInnerProd]
  congr!

theorem charInnerProd_apply {G : Type*} [Group G] {H : Subgroup G} [Fintype H]
    (φ : TauCeti.irreducibleCharacters ℂ H) (η : TauCeti.ClassFunction ℂ H) :
    charInnerProd φ η = (Nat.card ↥H : ℂ)⁻¹ * ∑ h : H, φ.1 h * η.1 h⁻¹ := by
  rw [charInnerProd_eq_characterPairing, TauCeti.ClassFunction.characterPairing_apply]
  rfl

private theorem irredCharToClassFun_eq_ofCharacter {G : Type*} [Group G] {H : Subgroup G}
    {φ : TauCeti.irreducibleCharacters ℂ H} {n : ℕ}
    {ρ : Representation ℂ H (Fin n → ℂ)} (hρ : ρ.character = φ.1) :
    irredCharToClassFun φ = TauCeti.ClassFunction.ofCharacter ρ := by
  ext h
  rw [irredCharToClassFun_apply, TauCeti.ClassFunction.ofCharacter_apply]
  exact (congrFun hρ h).symm

private theorem restrictIrredChar_eq_ofCharacter {G : Type*} [Group G] {H K : Subgroup G}
    (hle : H ≤ K) {ψ : TauCeti.irreducibleCharacters ℂ K} {n : ℕ}
    {ρ : Representation ℂ K (Fin n → ℂ)} (hρ : ρ.character = ψ.1) :
    restrictIrredChar hle ψ =
      TauCeti.ClassFunction.ofCharacter (ρ.comp (Subgroup.inclusion hle)) := by
  ext h
  rw [restrictIrredChar_apply, TauCeti.ClassFunction.ofCharacter_apply]
  exact (congrFun hρ (Subgroup.inclusion hle h)).symm

/-- The poset `Γ_{p,e}(G)` of pairs `(H, φ)` with `H ∈ S_{p,e}(G)` and `φ ∈ Irr(H)`. -/
structure Gamma_pe (G : Type*) [Group G] (p e : ℕ) where
  /-- Underlying `p`-subgroup of `G` with cardinality strictly greater than `p ^ e`. -/
  subgroup : S_pe G p e
  /-- Complex irreducible character of `subgroup`. -/
  char : TauCeti.irreducibleCharacters ℂ subgroup.1

/-- Equivalence between `Gamma_pe G p e` and the dependent pair type
`Σ H : S_pe G p e, Irr(H)`. -/
def Gamma_pe.equivSigma (G : Type*) [Group G] (p e : ℕ) :
    Gamma_pe G p e ≃ Σ H : S_pe G p e, TauCeti.irreducibleCharacters ℂ H.1 where
  toFun x := ⟨x.subgroup, x.char⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance Gamma_pe.instFinite {G : Type*} [Group G] [Finite G] {p e : ℕ} :
    Finite (Gamma_pe G p e) :=
  Finite.of_equiv _ (Gamma_pe.equivSigma G p e).symm

/-- Extensionality for `Gamma_pe`: two pairs are equal if their subgroups coincide and their
characters agree on equal underlying group elements. -/
theorem Gamma_pe.ext {G : Type*} [Group G] {p e : ℕ}
    {x y : Gamma_pe G p e} (hH : x.subgroup = y.subgroup)
    (hφ : ∀ (a : x.subgroup.1) (b : y.subgroup.1), (a : G) = (b : G) → x.char.1 a = y.char.1 b) :
    x = y := by
  rcases x with ⟨H₁, φ₁⟩
  rcases y with ⟨H₂, φ₂⟩
  dsimp only at hH hφ
  subst hH
  congr 1
  apply Subtype.ext
  ext a
  exact hφ a a rfl

/-- The poset `Γ_p(G) = Γ_{p,0}(G)` of pairs `(H, φ)` with `1 ≠ H ≤ G` a `p`-subgroup and
`φ ∈ Irr(H)`. -/
abbrev Gamma_p (G : Type*) [Group G] (p : ℕ) : Type _ :=
  Gamma_pe G p 0

/-- Transitivity of irreducible constituent relation across a chain of subgroups `H₁ ≤ H₂ ≤ H₃`. -/
theorem charInnerProd_restrict_trans_ne_zero {G : Type*} [Group G] [Finite G]
    {H₁ H₂ H₃ : Subgroup G} (h1 : H₁ ≤ H₂) (h2 : H₂ ≤ H₃)
    {φ₁ : TauCeti.irreducibleCharacters ℂ H₁}
    {φ₂ : TauCeti.irreducibleCharacters ℂ H₂}
    {φ₃ : TauCeti.irreducibleCharacters ℂ H₃}
    (hne1 : charInnerProd φ₁ (restrictIrredChar h1 φ₂) ≠ 0)
    (hne2 : charInnerProd φ₂ (restrictIrredChar h2 φ₃) ≠ 0) :
    charInnerProd φ₁ (restrictIrredChar (h1.trans h2) φ₃) ≠ 0 := by
  let _ := Fintype.ofFinite H₁
  let _ := Fintype.ofFinite H₂
  have : Invertible (Nat.card ↥H₁ : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have : Invertible (Nat.card ↥H₂ : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨n₁, ρ₁, hirr₁, hρ₁⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ₁.2
  obtain ⟨n₂, ρ₂, hirr₂, hρ₂⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ₂.2
  obtain ⟨n₃, ρ₃, hirr₃, hρ₃⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ₃.2
  have h1_eq := irredCharToClassFun_eq_ofCharacter hρ₁
  have h2_res := restrictIrredChar_eq_ofCharacter h1 hρ₂
  have h2_eq := irredCharToClassFun_eq_ofCharacter hρ₂
  have h3_res2 := restrictIrredChar_eq_ofCharacter h2 hρ₃
  have h3_res1 := restrictIrredChar_eq_ofCharacter (h1.trans h2) hρ₃
  have hdim1 : 0 < Module.finrank ℂ
      (Representation.IntertwiningMap (ρ₂.comp (Subgroup.inclusion h1)) ρ₁) := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    apply hne1
    rw [charInnerProd_eq_characterPairing, h1_eq, h2_res,
      TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank, h0, Nat.cast_zero]
  have hdim2 : 0 < Module.finrank ℂ
      (Representation.IntertwiningMap (ρ₃.comp (Subgroup.inclusion h2)) ρ₂) := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    apply hne2
    rw [charInnerProd_eq_characterPairing, h2_eq, h3_res2,
      TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank, h0, Nat.cast_zero]
  obtain ⟨g, hg⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hdim1
  obtain ⟨f, hf⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp hdim2
  have hfsurj : Function.Surjective f := by
    have hne_bot : f.range ≠ ⊥ := fun hbot =>
      hf ((Representation.IntertwiningMap.eq_zero_iff_range_eq_bot f).mpr hbot)
    rcases hirr₂.eq_bot_or_eq_top f.range with hbot | htop
    · exact (hne_bot hbot).elim
    · exact (Representation.IntertwiningMap.surjective_iff_range_eq_top f).mpr htop
  let fRes : Representation.IntertwiningMap
      (ρ₃.comp (Subgroup.inclusion (h1.trans h2)))
      (ρ₂.comp (Subgroup.inclusion h1)) := f.res (Subgroup.inclusion h1)
  let gf : Representation.IntertwiningMap
      (ρ₃.comp (Subgroup.inclusion (h1.trans h2))) ρ₁ := g.comp fRes
  have hgfne : gf ≠ 0 := by
    intro h0
    apply hg
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    obtain ⟨w, hw⟩ := hfsurj v
    have hgw : g (fRes w) = 0 := by change gf w = 0; rw [h0]; rfl
    have hfw : fRes w = f w :=
      congrFun (Representation.IntertwiningMap.coe_res f (Subgroup.inclusion h1)) w
    change g v = 0
    rw [← hw, ← hfw]
    exact hgw
  have hdim3 : 0 < Module.finrank ℂ
      (Representation.IntertwiningMap (ρ₃.comp (Subgroup.inclusion (h1.trans h2))) ρ₁) :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr ⟨gf, hgfne⟩
  rw [charInnerProd_eq_characterPairing, h1_eq, h3_res1,
    TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank]
  exact Nat.cast_ne_zero.mpr hdim3.ne'

/-- Partial order on `Γ_{p,e}(G)`: `(H, φ) ≤ (K, ψ)` iff `H ≤ K` and `[φ, ψ_H] ≠ 0`. -/
instance Gamma_pe.instPartialOrder {G : Type*} [Group G] [Finite G] {p e : ℕ} :
    PartialOrder (Gamma_pe G p e) where
  le x y := ∃ (hle : x.subgroup.1 ≤ y.subgroup.1),
    charInnerProd x.char (restrictIrredChar hle y.char) ≠ 0
  le_refl x := by
    refine ⟨le_rfl, ?_⟩
    let _ := Fintype.ofFinite x.subgroup.1
    have : Invertible (Nat.card ↥x.subgroup.1 : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    obtain ⟨n, ρ, hirr, hρ⟩ := TauCeti.mem_irreducibleCharacters_iff.mp x.char.2
    have h1 := irredCharToClassFun_eq_ofCharacter hρ
    have h2 : restrictIrredChar (le_rfl : x.subgroup.1 ≤ x.subgroup.1) x.char =
        TauCeti.ClassFunction.ofCharacter ρ := by
      ext h
      rw [restrictIrredChar_apply, TauCeti.ClassFunction.ofCharacter_apply]
      exact (congrFun hρ h).symm
    rw [charInnerProd_eq_characterPairing, h1, h2,
      TauCeti.ClassFunction.characterPairing_ofCharacter_self]
    exact one_ne_zero
  le_antisymm x y hxy hyx := by
    rcases hxy with ⟨hle1, hne1⟩
    rcases hyx with ⟨hle2, _⟩
    have hH : x.subgroup = y.subgroup := Subtype.ext (le_antisymm hle1 hle2)
    rcases x with ⟨H, φ⟩
    rcases y with ⟨K, ψ⟩
    dsimp only at hH
    subst hH
    let _ := Fintype.ofFinite H.1
    refine Gamma_pe.ext rfl fun a b hab => ?_
    have hab' : a = b := Subtype.ext hab
    subst hab'
    obtain ⟨n₁, ρ₁, hirr₁, hρ₁⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ.2
    obtain ⟨n₂, ρ₂, hirr₂, hρ₂⟩ := TauCeti.mem_irreducibleCharacters_iff.mp ψ.2
    suffices φ.1 = ψ.1 from congrFun this a
    rw [← hρ₁, ← hρ₂]
    by_contra hne
    have hempty : IsEmpty (ρ₂.Equiv ρ₁) :=
      ⟨fun eqv => hne (_root_.Representation.char_iso eqv).symm⟩
    have hzero := TauCeti.ClassFunction.characterPairing_ofCharacter_eq_zero ρ₁ ρ₂ hempty
    apply hne1
    have h1 := irredCharToClassFun_eq_ofCharacter hρ₁
    have h2 : restrictIrredChar (le_rfl : H.1 ≤ H.1) ψ =
        TauCeti.ClassFunction.ofCharacter ρ₂ := by
      ext h
      rw [restrictIrredChar_apply, TauCeti.ClassFunction.ofCharacter_apply]
      exact (congrFun hρ₂ h).symm
    rw [charInnerProd_eq_characterPairing, h1, h2]
    exact hzero
  le_trans _ _ _ hxy hyz := by
    rcases hxy with ⟨h1, hne1⟩
    rcases hyz with ⟨h2, hne2⟩
    exact ⟨h1.trans h2, charInnerProd_restrict_trans_ne_zero h1 h2 hne1 hne2⟩

/-- Order characterization in `Γ_{p,e}(G)`: `(H, φ) ≤ (K, ψ)` iff `H ≤ K` and `[φ, ψ_H] ≠ 0`. -/
theorem Gamma_pe.le_iff {G : Type*} [Group G] [Finite G] {p e : ℕ}
    {x y : Gamma_pe G p e} :
    x ≤ y ↔ ∃ (hle : x.subgroup.1 ≤ y.subgroup.1),
      charInnerProd x.char (restrictIrredChar hle y.char) ≠ 0 := by
  rfl

/-- The principal (trivial) irreducible character `1_H : H → ℂ` of a subgroup `H`. -/
noncomputable def trivialIrredChar {G : Type*} [Group G] (H : Subgroup G) :
    TauCeti.irreducibleCharacters ℂ H :=
  ⟨fun _ => 1, by
    have htriv : (Representation.trivial ℂ H ℂ).character = fun _ : H => (1 : ℂ) := by
      ext _; simp
    rw [← htriv]
    exact TauCeti.character_mem_irreducibleCharacters _⟩

@[simp]
theorem trivialIrredChar_apply {G : Type*} [Group G] (H : Subgroup G) (h : H) :
    (trivialIrredChar H).1 h = 1 := by
  rfl

/-- Every nonzero class function on a finite group `H` has nonzero character pairing with at least
one irreducible character of `H`. -/
theorem exists_charInnerProd_ne_zero {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    {η : TauCeti.ClassFunction ℂ H} (hη : η ≠ 0) :
    ∃ φ : TauCeti.irreducibleCharacters ℂ H, charInnerProd φ η ≠ 0 := by
  let _ := Fintype.ofFinite H
  have : Invertible (Nat.card ↥H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  by_contra hall
  push Not at hall
  apply hη
  refine TauCeti.ClassFunction.eq_of_forall_characterPairing_ofCharacter_eq
    (ρ := TauCeti.irreducibleRepresentation ℂ (G := H))
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ (G := H))
    (Nat.card_fin _) fun i => ?_
  rw [map_zero]
  let φ : TauCeti.irreducibleCharacters ℂ H :=
    ⟨TauCeti.irreducibleCharacter ℂ i, TauCeti.irreducibleCharacter_mem ℂ i⟩
  have h0 := hall φ
  rw [charInnerProd_eq_characterPairing] at h0
  have heq : irredCharToClassFun φ =
      TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := H) i) := by
    ext h
    rw [irredCharToClassFun_apply, TauCeti.ClassFunction.ofCharacter_apply,
      TauCeti.character_irreducibleRepresentation]
  rwa [← heq]

/-- For `H ≤ K` and `ψ ∈ Irr(K)`, there exists an irreducible constituent `φ ∈ Irr(H)` of `ψ_H`.
-/
theorem exists_irredChar_le {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (hle : H ≤ K)
    (ψ : TauCeti.irreducibleCharacters ℂ K) :
    ∃ φ : TauCeti.irreducibleCharacters ℂ H,
      charInnerProd φ (restrictIrredChar hle ψ) ≠ 0 := by
  refine exists_charInnerProd_ne_zero fun h0 => ?_
  obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ ψ.2
  have h1 : (restrictIrredChar hle ψ).1 1 = (TauCeti.characterDegree ℂ i : ℂ) := by
    rw [restrictIrredChar_apply]
    change ψ.1 1 = _
    rw [← hi, TauCeti.irreducibleCharacter_one]
  have hzero : (restrictIrredChar hle ψ).1 1 = 0 := by rw [h0]; rfl
  rw [hzero] at h1
  exact (Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne') h1.symm

/-- For `H ≤ K` and `φ ∈ Irr(H)`, there exists `ψ ∈ Irr(K)` lying over `φ`. -/
theorem exists_le_irredChar {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (hle : H ≤ K)
    (φ : TauCeti.irreducibleCharacters ℂ H) :
    ∃ ψ : TauCeti.irreducibleCharacters ℂ K,
      charInnerProd φ (restrictIrredChar hle ψ) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite K
  let S : Subgroup K := H.subgroupOf K
  let e : S ≃* H := Subgroup.subgroupOfEquivOfLe hle
  let φS : TauCeti.ClassFunction ℂ S :=
    ⟨fun s : S => φ.1 (e s), by
      rw [TauCeti.ClassFunction.mem_iff]
      intro x y
      have hmem := (irredCharToClassFun φ).2
      rw [TauCeti.ClassFunction.mem_iff] at hmem
      simpa only [irredCharToClassFun_apply, map_mul, map_inv] using hmem (e x) (e y)⟩
  let indφ : TauCeti.ClassFunction ℂ K := Subgroup.indClassFunction S φS
  have hind_ne : indφ ≠ 0 := by
    intro h0
    have hval0 : indφ.1 1 = 0 := by rw [h0]; rfl
    have hSunit : IsUnit (Nat.card ↥S : ℂ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have h1 : indφ.1 1 = (Nat.card ↥S : ℂ)⁻¹ * (Nat.card ↥K : ℂ) * φ.1 1 := by
      rw [show indφ.1 1 = Subgroup.indClassFun S φS.1 1 from
        Subgroup.indClassFunction_apply S φS 1]
      rw [Subgroup.indClassFun_eq_natCard_inv_mul_sum S hSunit φS.2 1]
      have hsum : (∑ x : K, if h : x⁻¹ * 1 * x ∈ S then φS.1 ⟨x⁻¹ * 1 * x, h⟩ else 0) =
          (Nat.card ↥K : ℂ) * φ.1 1 := by
        have hterm : ∀ x : K,
            (if h : x⁻¹ * 1 * x ∈ S then φS.1 ⟨x⁻¹ * 1 * x, h⟩ else 0) = φ.1 1 := fun x => by
          have h1S : x⁻¹ * 1 * x = 1 := by group
          have hmem1 : x⁻¹ * 1 * x ∈ S := h1S.symm ▸ S.one_mem
          simp only [hmem1, ↓reduceDIte]
          have hsub : (⟨x⁻¹ * 1 * x, hmem1⟩ : S) = 1 := Subtype.ext h1S
          rw [hsub]
          change φ.1 (e 1) = φ.1 1
          rw [map_one]
        simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.card_eq_fintype_card]
      rw [hsum, mul_assoc]
    obtain ⟨i, hi⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ φ.2
    have hdeg : φ.1 1 ≠ 0 := by
      rw [← hi, TauCeti.irreducibleCharacter_one]
      exact Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne'
    have hprod_ne : (Nat.card ↥S : ℂ)⁻¹ * (Nat.card ↥K : ℂ) * φ.1 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) hdeg
    exact hprod_ne (h1.symm.trans hval0)
  obtain ⟨ψ, hψ⟩ := exists_charInnerProd_ne_zero hind_ne
  refine ⟨ψ, ?_⟩
  rw [charInnerProd_eq_characterPairing, TauCeti.ClassFunction.characterPairing_symm] at hψ
  have hKunit : IsUnit (Nat.card ↥K : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [TauCeti.characterPairing_ind hKunit φS (irredCharToClassFun ψ)] at hψ
  have heq : TauCeti.ClassFunction.characterPairing φS
      (TauCeti.ClassFunction.comap S.subtype (irredCharToClassFun ψ)) =
      charInnerProd φ (restrictIrredChar hle ψ) := by
    rw [TauCeti.ClassFunction.characterPairing_apply, charInnerProd_apply]
    have hcard : (Nat.card ↥S : ℂ) = (Nat.card ↥H : ℂ) := by
      rw [Nat.card_congr e.toEquiv]
    rw [hcard]
    congr 1
    refine Fintype.sum_equiv e _ _ fun s => ?_
    simp only [φS, TauCeti.ClassFunction.comap_apply, irredCharToClassFun_apply,
      restrictIrredChar_apply]
    rfl
  exact heq ▸ hψ


/-- The forgetful projection `(H, φ) ↦ H` from `Γ_{p,e}(G)` to `S_{p,e}(G)`. -/
def gammaProj (G : Type*) [Group G] (p e : ℕ) : Gamma_pe G p e → S_pe G p e :=
  fun x => x.subgroup

@[simp]
theorem gammaProj_apply {G : Type*} [Group G] {p e : ℕ} (x : Gamma_pe G p e) :
    gammaProj G p e x = x.subgroup := by
  rfl

theorem gammaProj_monotone {G : Type*} [Group G] [Finite G] {p e : ℕ} :
    Monotone (gammaProj G p e) :=
  fun _ _ h => h.1

/-- Transport an irreducible character along a group isomorphism `e : H₁ ≃* H₂`. -/
noncomputable def transportIrredChar {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    (φ : TauCeti.irreducibleCharacters ℂ H₁) : TauCeti.irreducibleCharacters ℂ H₂ :=
  ⟨fun y => φ.1 (e.symm y), by
    obtain ⟨n, ρ, hirr, hρ⟩ := TauCeti.mem_irreducibleCharacters_iff.mp φ.2
    refine TauCeti.mem_irreducibleCharacters_iff.mpr
      ⟨n, ρ.comp e.symm.toMonoidHom, (e.symm.isIrreducible_comp_equiv_iff ρ).mpr hirr, ?_⟩
    ext y
    exact congrFun hρ (e.symm y)⟩

@[simp]
theorem transportIrredChar_apply {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂)
    (φ : TauCeti.irreducibleCharacters ℂ H₁) (y : H₂) :
    (transportIrredChar e φ).1 y = φ.1 (e.symm y) := by
  rfl

/-- Canonical order-preserving embedding `Γ_{p,e}(H) → Γ_{p,e}(G)` for a subgroup `H ≤ G`. -/
noncomputable def gammaSubgroupEmbed {G : Type*} [Group G] {p e : ℕ} (H : Subgroup G) :
    Gamma_pe H p e → Gamma_pe G p e :=
  fun x =>
    let K : Subgroup G := x.subgroup.1.map H.subtype
    let eqv : x.subgroup.1 ≃* K :=
      Subgroup.equivMapOfInjective x.subgroup.1 H.subtype (Subgroup.subtype_injective H)
    ⟨⟨K, x.subgroup.2.1.map H.subtype, by
        rw [← Nat.card_congr eqv.toEquiv]; exact x.subgroup.2.2⟩,
     transportIrredChar eqv x.char⟩

@[simp]
theorem gammaSubgroupEmbed_subgroup_val {G : Type*} [Group G] {p e : ℕ} (H : Subgroup G)
    (x : Gamma_pe H p e) :
    (gammaSubgroupEmbed H x).subgroup.1 = x.subgroup.1.map H.subtype := by
  rfl

theorem gammaSubgroupEmbed_char_apply {G : Type*} [Group G] {p e : ℕ} (H : Subgroup G)
    (x : Gamma_pe H p e) (k : (gammaSubgroupEmbed H x).subgroup.1) (h : x.subgroup.1)
    (hk : (k : G) = (h : G)) :
    (gammaSubgroupEmbed H x).char.1 k = x.char.1 h := by
  let eqv := Subgroup.equivMapOfInjective x.subgroup.1 H.subtype (Subgroup.subtype_injective H)
  change x.char.1 (eqv.symm k) = x.char.1 h
  apply congrArg x.char.1
  apply eqv.injective
  exact (eqv.apply_symm_apply k).trans (Subtype.ext hk)

theorem gammaSubgroupEmbed_monotone {G : Type*} [Group G] [Finite G] {p e : ℕ} (H : Subgroup G) :
    Monotone (gammaSubgroupEmbed (G := G) (p := p) (e := e) H) := by
  intro x y hxy
  rcases hxy with ⟨hle, hne⟩
  have hle' : (gammaSubgroupEmbed H x).subgroup.1 ≤ (gammaSubgroupEmbed H y).subgroup.1 :=
    Subgroup.map_mono hle
  refine ⟨hle', ?_⟩
  let _ := Fintype.ofFinite x.subgroup.1
  let _ := Fintype.ofFinite (gammaSubgroupEmbed H x).subgroup.1
  let eqvx : x.subgroup.1 ≃* (gammaSubgroupEmbed H x).subgroup.1 :=
    Subgroup.equivMapOfInjective x.subgroup.1 H.subtype (Subgroup.subtype_injective H)
  have heq : charInnerProd (gammaSubgroupEmbed H x).char
      (restrictIrredChar hle' (gammaSubgroupEmbed H y).char) =
      charInnerProd x.char (restrictIrredChar hle y.char) := by
    rw [charInnerProd_apply, charInnerProd_apply, Nat.card_congr eqvx.toEquiv]
    congr 1
    refine Fintype.sum_equiv eqvx.symm _ _ fun k => ?_
    have hk : (k : G) = ((eqvx.symm k : H) : G) :=
      (congrArg Subtype.val (eqvx.apply_symm_apply k)).symm
    have hkinv : ((k⁻¹ : (gammaSubgroupEmbed H x).subgroup.1) : G) =
        ((((eqvx.symm k)⁻¹ : x.subgroup.1) : H) : G) := by
      change (k : G)⁻¹ = ((eqvx.symm k : H) : G)⁻¹
      rw [hk]
    rw [gammaSubgroupEmbed_char_apply H x k (eqvx.symm k) hk,
      restrictIrredChar_apply, restrictIrredChar_apply,
      gammaSubgroupEmbed_char_apply H y ⟨k⁻¹.1, hle' k⁻¹.2⟩
        ⟨(eqvx.symm k)⁻¹.1, hle (eqvx.symm k)⁻¹.2⟩ hkinv]
    rfl
  rw [heq]
  exact hne

private def sPeMap {G G' : Type*} [Group G] [Group G'] {p e : ℕ} (φ : G ≃* G')
    (H : S_pe G p e) : S_pe G' p e :=
  ⟨H.1.map φ.toMonoidHom, H.2.1.map φ.toMonoidHom, by
    rw [Subgroup.card_map_of_injective φ.injective]; exact H.2.2⟩

/-- Order isomorphism `Γ_{p,e}(G) ≃o Γ_{p,e}(G')` induced by a group isomorphism `φ : G ≃* G'`. -/
noncomputable def gammaOrderIsoOfMulEquiv {G G' : Type*} [Group G] [Group G'] [Finite G]
    [Finite G'] {p e : ℕ} (φ : G ≃* G') :
    Gamma_pe G p e ≃o Gamma_pe G' p e where
  toFun x :=
    let eqv : x.subgroup.1 ≃* (sPeMap φ x.subgroup).1 :=
      Subgroup.equivMapOfInjective x.subgroup.1 φ.toMonoidHom φ.injective
    ⟨sPeMap φ x.subgroup, transportIrredChar eqv x.char⟩
  invFun y :=
    let eqv : y.subgroup.1 ≃* (sPeMap φ.symm y.subgroup).1 :=
      Subgroup.equivMapOfInjective y.subgroup.1 φ.symm.toMonoidHom φ.symm.injective
    ⟨sPeMap φ.symm y.subgroup, transportIrredChar eqv y.char⟩
  left_inv x := by
    rcases x with ⟨H, χ⟩
    have hH : sPeMap φ.symm (sPeMap φ H) = H := Subtype.ext (by ext g; simp [sPeMap])
    refine Gamma_pe.ext hH fun a b hab => ?_
    let eq1 := Subgroup.equivMapOfInjective H.1 φ.toMonoidHom φ.injective
    let eq2 := Subgroup.equivMapOfInjective (sPeMap φ H).1 φ.symm.toMonoidHom φ.symm.injective
    change χ.1 (eq1.symm (eq2.symm a)) = χ.1 b
    apply congrArg χ.1
    apply Subtype.ext
    have h1 : φ (eq1.symm (eq2.symm a) : G) = (eq2.symm a : G') :=
      congrArg Subtype.val (eq1.apply_symm_apply (eq2.symm a))
    have h2 : φ.symm (eq2.symm a : G') = (a : G) :=
      congrArg Subtype.val (eq2.apply_symm_apply a)
    have h3 : (eq1.symm (eq2.symm a) : G) = (a : G) := by
      rw [← h2, ← h1, φ.symm_apply_apply]
    exact h3.trans hab
  right_inv y := by
    rcases y with ⟨K, ψ⟩
    have hK : sPeMap φ (sPeMap φ.symm K) = K := Subtype.ext (by ext g'; simp [sPeMap])
    refine Gamma_pe.ext hK fun a b hab => ?_
    let eq1 := Subgroup.equivMapOfInjective K.1 φ.symm.toMonoidHom φ.symm.injective
    let eq2 := Subgroup.equivMapOfInjective (sPeMap φ.symm K).1 φ.toMonoidHom φ.injective
    change ψ.1 (eq1.symm (eq2.symm a)) = ψ.1 b
    apply congrArg ψ.1
    apply Subtype.ext
    have h1 : φ.symm (eq1.symm (eq2.symm a) : G') = (eq2.symm a : G) :=
      congrArg Subtype.val (eq1.apply_symm_apply (eq2.symm a))
    have h2 : φ (eq2.symm a : G) = (a : G') :=
      congrArg Subtype.val (eq2.apply_symm_apply a)
    have h3 : (eq1.symm (eq2.symm a) : G') = (a : G') := by
      rw [← h2, ← h1, φ.apply_symm_apply]
    exact h3.trans hab
  map_rel_iff' {x y} := by
    let eqvx : x.subgroup.1 ≃* (sPeMap φ x.subgroup).1 :=
      Subgroup.equivMapOfInjective x.subgroup.1 φ.toMonoidHom φ.injective
    let eqvy : y.subgroup.1 ≃* (sPeMap φ y.subgroup).1 :=
      Subgroup.equivMapOfInjective y.subgroup.1 φ.toMonoidHom φ.injective
    have hinner : ∀ (hle : x.subgroup.1 ≤ y.subgroup.1)
        (hle' : (sPeMap φ x.subgroup).1 ≤ (sPeMap φ y.subgroup).1),
        charInnerProd (transportIrredChar eqvx x.char)
          (restrictIrredChar hle' (transportIrredChar eqvy y.char)) =
        charInnerProd x.char (restrictIrredChar hle y.char) := by
      intro hle hle'
      let _ := Fintype.ofFinite x.subgroup.1
      let _ := Fintype.ofFinite (sPeMap φ x.subgroup).1
      rw [charInnerProd_apply, charInnerProd_apply, Nat.card_congr eqvx.toEquiv]
      congr 1
      refine Fintype.sum_equiv eqvx.symm _ _ fun k => ?_
      rw [transportIrredChar_apply, restrictIrredChar_apply, restrictIrredChar_apply,
        transportIrredChar_apply]
      congr 1
      have hinv : eqvy.symm ⟨(k⁻¹ : (sPeMap φ x.subgroup).1).1, hle' k⁻¹.2⟩ =
          ⟨((eqvx.symm k)⁻¹ : x.subgroup.1).1, hle (eqvx.symm k)⁻¹.2⟩ := by
        apply eqvy.injective
        apply Subtype.ext
        have h1 : (eqvy (eqvy.symm ⟨(k⁻¹ : (sPeMap φ x.subgroup).1).1, hle' k⁻¹.2⟩) : G') =
            (k : G')⁻¹ := by
          rw [eqvy.apply_symm_apply]; rfl
        have h2 : (eqvy ⟨((eqvx.symm k)⁻¹ : x.subgroup.1).1, hle (eqvx.symm k)⁻¹.2⟩ : G') =
            φ ((eqvx.symm k : G)⁻¹) := by
          change φ (((eqvx.symm k)⁻¹ : x.subgroup.1) : G) = φ ((eqvx.symm k : G)⁻¹)
          rfl
        have hk : φ (eqvx.symm k : G) = (k : G') :=
          congrArg Subtype.val (eqvx.apply_symm_apply k)
        rw [h1, h2, map_inv, hk]
      exact congrArg y.char.1 hinv
    have hmap_iff : (sPeMap φ x.subgroup).1 ≤ (sPeMap φ y.subgroup).1 ↔
        x.subgroup.1 ≤ y.subgroup.1 := by
      change x.subgroup.1.map φ.toMonoidHom ≤ y.subgroup.1.map φ.toMonoidHom ↔
        x.subgroup.1 ≤ y.subgroup.1
      constructor
      · intro h a ha
        rcases h ⟨a, ha, rfl⟩ with ⟨b, hb, hba⟩
        exact φ.injective hba ▸ hb
      · exact Subgroup.map_mono
    constructor
    · rintro ⟨hle', hne'⟩
      have hle : x.subgroup.1 ≤ y.subgroup.1 := hmap_iff.mp hle'
      exact ⟨hle, (hinner hle hle') ▸ hne'⟩
    · rintro ⟨hle, hne⟩
      have hle' : (sPeMap φ x.subgroup).1 ≤ (sPeMap φ y.subgroup).1 := hmap_iff.mpr hle
      exact ⟨hle', (hinner hle hle').symm ▸ hne⟩

@[simp]
theorem gammaOrderIsoOfMulEquiv_subgroup_val {G G' : Type*} [Group G] [Group G'] [Finite G]
    [Finite G'] {p e : ℕ} (φ : G ≃* G') (x : Gamma_pe G p e) :
    (gammaOrderIsoOfMulEquiv φ x).subgroup.1 = x.subgroup.1.map φ.toMonoidHom := by
  rfl

@[simp]
theorem gammaOrderIsoOfMulEquiv_symm_subgroup_val {G G' : Type*} [Group G] [Group G'] [Finite G]
    [Finite G'] {p e : ℕ} (φ : G ≃* G') (y : Gamma_pe G' p e) :
    ((gammaOrderIsoOfMulEquiv φ).symm y).subgroup.1 = y.subgroup.1.map φ.symm.toMonoidHom := by
  rfl

/-- Isomorphic finite groups have equal numbers of connected components in `Γ_{p,e}`. -/
theorem card_piZero_gamma_pe_of_mulEquiv {G G' : Type*} [Group G] [Group G'] [Finite G]
    [Finite G'] {p e : ℕ} (φ : G ≃* G') :
    Nat.card (PosetPiZero (Gamma_pe G p e)) = Nat.card (PosetPiZero (Gamma_pe G' p e)) :=
  Nat.card_congr (posetPiZeroOrderIso (gammaOrderIsoOfMulEquiv φ))

end CharacterPoset

end Papers.arxiv_2512_22410
