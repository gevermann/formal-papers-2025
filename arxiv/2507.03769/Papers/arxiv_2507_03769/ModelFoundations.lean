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

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2507_03769.AdjointClasses
public import TauCeti.RepresentationTheory.Induction.LinearCharacter

import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.Determined

/-!
# Models of Finite Groups, Twisted Functions, and Stabilizer Induced Characters

This module formalizes Sections 5.1 and 5.2 of Fuchs and Kirillov's study of representations of the
two-diagonal upper-unitriangular group `TD_n(Fq) = G_n` under standard Lean axioms:

1. **Models of finite groups and the character-sum criterion**: defines unbundled (`IsModel`) and
   bundled (`IsFDModel`) models of a group `G` over a field `k`, proves invariance under
   equivalence, universe-polymorphic multiplicity `1` over an algebraically closed field of
   characteristic zero when `G` is finite, and proves the character-sum model criterion: if a
   finite-dimensional representation `μ` has character equal to the sum of characters of a complete
   pairwise-inequivalent family of irreducibles `(ρ_i)`, then `μ` is equivalent to the finite
   direct sum `piRep ρ` and `IsModel μ` holds.
2. **Equivariant line-bundle ("twisted functions") construction**: for any `Ad`-invariant subset
   `M ⊆ G` and equivariant `1`-dimensional lifting cocycle `θ : G → M → kˣ`, defines the
   representation `twistedFunctionRep` on sections `M → k` by `(g f)(γ) = θ(g, g⁻¹ γ g) f(g⁻¹ γ g)`,
   restricts `θ` at each class representative `γ_c` to a centralizer character
   `χ_c : Z_G(γ_c) →* kˣ`, extends any family of centralizer characters `(χ_c)` back to an
   equivariant lifting cocycle `θ`, and proves that `twistedFunctionRep` has the same character as
   (and in characteristic zero is equivalent to) `⨁_{c ⊆ M} Ind_{Z_G(γ_c)}^G χ_c`.
3. **Stabilizer linear characters and Frobenius induced character formula for `G_n(Fq)`**:
   constructs the linear characters `stabilizerLinearChar` of `\mathrm{Stab}(I)` from coefficient
   pairs `(A, B)` satisfying `B_j = 0` whenever `j, j + 1 ∈ I⁺`, proves bijectivity onto
   `containerStabilizer Fq I →* ℂˣ` under `A_i = 0` (`i ∈ I⁻`) for any nontrivial additive character
   `e : AddChar Fq ℂ` using the commutator description of `\mathrm{Stab}(I)`, defines the induced
   representation `indStabilizerFDRep` of dimension `q^{|I⁻|}`, and proves the explicit Frobenius
   induced character formula on `TwoDiagonalGroup n Fq`.

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `IsModel`, `IsModel.of_equiv`, `IsModel.finrank_intertwiningMap`, `IsFDModel`,
  `isFDModel_iff_finrank_hom`
- `piRep`, `character_piRep`, `nonempty_equiv_directSum_of_character_eq_sum`,
  `isModel_of_character_eq_sum`, `isFDModel_of_character_eq_sum`
- `IsAdInvariant`, `isAdInvariant_mSet`, `IsLiftingCocycle`, `twistedFunctionRep`,
  `cocycleCentralizerChar`, `ConjClassesIn`, `extendCentralizerChars`,
  `isLiftingCocycle_extendCentralizerChars`, `cocycleCentralizerChar_extendCentralizerChars`,
  `character_twistedFunctionRep_eq_sum_indFDRep`, `nonempty_equiv_twistedFunctionRep_piRep_indFDRep`
- `IsValidStabilizerCharCoeff`, `stabilizerLinearChar`, `stabilizerLinearChar_surjective`,
  `stabilizerLinearChar_bijective`, `stabilizerLinearCharEquiv`
- `indStabilizerFDRep`, `finrank_indStabilizerFDRep`, `stabilizerAdjCondition`,
  `character_indStabilizerFDRep`, `character_indStabilizerFDRep_elem`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`):
  - Section 5.1, lines 1149–1153: `IsModel`, `IsFDModel`, `piRep`,
    `nonempty_equiv_directSum_of_character_eq_sum`, `isModel_of_character_eq_sum`.
  - Section 5.1, lines 1154–1161: `IsAdInvariant`, `IsLiftingCocycle`, `twistedFunctionRep`,
    `cocycleCentralizerChar`, `extendCentralizerChars`,
    `character_twistedFunctionRep_eq_sum_indFDRep`,
    `nonempty_equiv_twistedFunctionRep_piRep_indFDRep`.
  - Section 5.2, lines 1166–1173, equation (9): `isAdInvariant_mSet`,
    `IsValidStabilizerCharCoeff`, `stabilizerLinearChar`, `stabilizerLinearChar_surjective`,
    `stabilizerLinearChar_bijective`, `stabilizerLinearCharEquiv`.
  - Section 5.2, lines 1174–1184: `indStabilizerFDRep`, `finrank_indStabilizerFDRep`,
    `stabilizerAdjCondition`, `character_indStabilizerFDRep`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

open CategoryTheory
open scoped commutatorElement

namespace Papers.arxiv_2507_03769

universe u v w

/-! ### 1. Models of Finite Groups and the Character-Sum Model Criterion -/

/-- A representation `μ` of a group `G` over a field `k` is a model if it is finite-dimensional and
  every irreducible `k`-representation of `G` in the scalar universe occurs in `μ` with intertwiner
  multiplicity `1`. -/
@[expose] def IsModel {k : Type u} {G : Type v} {W : Type w} [Field k] [Group G] [AddCommGroup W]
    [Module k W] (μ : Representation k G W) : Prop :=
  FiniteDimensional k W ∧
    ∀ (V : Type u) [AddCommGroup V] [Module k V] (σ : Representation k G V) [σ.IsIrreducible],
      Module.finrank k (σ.IntertwiningMap μ) = 1

/-- Unfolding identity for `IsModel`. -/
theorem isModel_def {k : Type u} {G : Type v} {W : Type w} [Field k] [Group G] [AddCommGroup W]
    [Module k W] (μ : Representation k G W) : IsModel μ ↔ FiniteDimensional k W ∧
      ∀ (V : Type u) [AddCommGroup V] [Module k V] (σ : Representation k G V) [σ.IsIrreducible],
        Module.finrank k (σ.IntertwiningMap μ) = 1 := Iff.rfl

/-- Every model `μ` is finite-dimensional over `k`. -/
theorem IsModel.finiteDimensional {k : Type u} {G : Type v} {W : Type w} [Field k] [Group G]
    [AddCommGroup W] [Module k W] {μ : Representation k G W} (hμ : IsModel μ) :
    FiniteDimensional k W := hμ.1

private def intertwiningMapCongr {k G V₁ V₂ W₁ W₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {σ₁ : Representation k G V₁} {σ₂ : Representation k G V₂}
    {μ₁ : Representation k G W₁} {μ₂ : Representation k G W₂}
    (eσ : σ₁.Equiv σ₂) (eμ : μ₁.Equiv μ₂) :
    (σ₁.IntertwiningMap μ₁) ≃ₗ[k] (σ₂.IntertwiningMap μ₂) where
  toFun f := (eμ.toIntertwiningMap.comp f).comp eσ.symm.toIntertwiningMap
  invFun g := (eμ.symm.toIntertwiningMap.comp g).comp eσ.toIntertwiningMap
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
  left_inv _ := by ext v; simp
  right_inv _ := by ext v; simp

/-- `IsModel` is preserved along equivalences of representations. -/
theorem IsModel.of_equiv {k : Type u} {G : Type v} {W₁ W₂ : Type*} [Field k] [Group G]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {μ₁ : Representation k G W₁} {μ₂ : Representation k G W₂}
    (hμ : IsModel μ₁) (e : μ₁.Equiv μ₂) : IsModel μ₂ := by
  have hfd : FiniteDimensional k W₁ := hμ.1
  refine ⟨Module.Finite.equiv e.toLinearEquiv, fun V _ _ σ _ ↦ ?_⟩
  rw [← (intertwiningMapCongr (.refl σ) e).finrank_eq]
  exact hμ.2 V σ

/-- Equivalence invariance of `IsModel`. -/
theorem isModel_iff_of_equiv {k : Type u} {G : Type v} {W₁ W₂ : Type*} [Field k] [Group G]
    [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂] [Module k W₂]
    {μ₁ : Representation k G W₁} {μ₂ : Representation k G W₂} (e : μ₁.Equiv μ₂) :
    IsModel μ₁ ↔ IsModel μ₂ := ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Over an algebraically closed field of characteristic zero, a model `μ` of a finite group `G`
  contains every irreducible representation `σ` in an arbitrary carrier universe with intertwiner
  multiplicity `1`. -/
theorem IsModel.finrank_intertwiningMap {k : Type u} {G : Type v} {W : Type w} {V : Type*}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup W] [Module k W] {μ : Representation k G W} (hμ : IsModel μ)
    [AddCommGroup V] [Module k V] (σ : Representation k G V) [σ.IsIrreducible] :
    Module.finrank k (σ.IntertwiningMap μ) = 1 := by
  have hcard_ne : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : NeZero (Nat.card G : k) := ⟨hcard_ne⟩
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero hcard_ne
  obtain ⟨d, ρ, hirr, hind, -⟩ := TauCeti.exists_irreducible_family_conjClasses k G
  obtain ⟨C, ⟨e⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv ρ hind rfl σ
  have hC : (ρ C).IsIrreducible := hirr C
  rw [(intertwiningMapCongr e (.refl μ)).finrank_eq]
  exact hμ.2 (Fin (d C) → k) (ρ C)

/-- Bundled model predicate for finite-dimensional representations `M : FDRep k G`. -/
@[expose] def IsFDModel {k : Type u} {G : Type v} [Field k] [Group G] (M : FDRep k G) : Prop :=
  IsModel M.ρ

/-- Unfolding identity for `IsFDModel`. -/
theorem isFDModel_def {k : Type u} {G : Type v} [Field k] [Group G] (M : FDRep k G) :
    IsFDModel M ↔ IsModel M.ρ := Iff.rfl

/-- `IsFDModel` is invariant under isomorphisms in `FDRep k G`. -/
theorem IsFDModel.of_iso {k : Type u} {G : Type v} [Field k] [Group G] {M N : FDRep k G}
    (hM : IsFDModel M) (i : M ≅ N) : IsFDModel N :=
  IsModel.of_equiv hM (FDRep.isoToEquiv i)

/-- Isomorphic objects of `FDRep k G` satisfy `IsFDModel` simultaneously. -/
theorem isFDModel_iff_of_iso {k : Type u} {G : Type v} [Field k] [Group G] {M N : FDRep k G}
    (i : M ≅ N) : IsFDModel M ↔ IsFDModel N :=
  ⟨fun h ↦ h.of_iso i, fun h ↦ h.of_iso i.symm⟩

private noncomputable def fdRepHomEquivIntertwiningMap {k : Type u} {G : Type v} [CommRing k]
    [Monoid G] (X Y : FDRep k G) : (X ⟶ Y) ≃ₗ[k] Representation.IntertwiningMap X.ρ Y.ρ where
  toFun φ := ⟨φ.hom.hom.hom, fun g ↦ FDRep.hom_hom_hom_comm φ g⟩
  invFun ψ := FDRep.forget₂HomLinearEquiv X Y
    (ConcreteCategory.ofHom (C := Rep k G) ⟨ψ.toLinearMap, fun g ↦ ψ.isIntertwining' g⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext x; rfl
  right_inv _ := by ext x; rfl

/-- Every simple object `S : FDRep k G` maps into a bundled model `M` with `Hom`-space of dimension
  `1`. -/
theorem IsFDModel.finrank_hom {k : Type u} {G : Type v} [Field k] [Group G] {M : FDRep k G}
    (hM : IsFDModel M) (S : FDRep k G) [CategoryTheory.Simple S] :
    Module.finrank k (S ⟶ M) = 1 := by
  have hS : Representation.IsIrreducible S.ρ := FDRep.isIrreducible_of_simple S
  rw [(fdRepHomEquivIntertwiningMap S M).finrank_eq]
  exact hM.2 S S.ρ

/-- For a finite group `G`, `M : FDRep k G` is a model if and only if `dim_k Hom(S, M) = 1` for
  every simple object `S : FDRep k G`. -/
theorem isFDModel_iff_finrank_hom {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
    (M : FDRep k G) : IsFDModel M ↔
      ∀ (S : FDRep k G) [CategoryTheory.Simple S], Module.finrank k (S ⟶ M) = 1 := by
  refine ⟨fun hM S _ ↦ hM.finrank_hom S, fun h ↦ ⟨inferInstance, fun V _ _ σ _ ↦ ?_⟩⟩
  let _ : FiniteDimensional k V := σ.asModuleEquiv.finiteDimensional
  have hSimple : CategoryTheory.Simple (FDRep.of σ) :=
    (FDRep.simple_iff_isIrreducible (FDRep.of σ)).mpr ‹_›
  have hhom := @h (FDRep.of σ) hSimple
  rwa [(fdRepHomEquivIntertwiningMap (FDRep.of σ) M).finrank_eq] at hhom

/-- Coordinatewise finite direct-sum representation `⨁_{i : ι} V_i` of `G` on `∀ i : ι, V i`. -/
noncomputable def piRep {k G ι : Type*} [Semiring k] [Monoid G] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i)) :
    Representation k G (∀ i, V i) where
  toFun g := LinearMap.piMap fun i ↦ ρ i g
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Unfolding identity for `piRep` on a group element. -/
theorem piRep_def {k G ι : Type*} [Semiring k] [Monoid G] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i)) (g : G) :
    piRep ρ g = LinearMap.piMap fun i ↦ ρ i g := by rfl

/-- Coordinatewise action formula for `piRep`. -/
@[simp, grind =]
theorem piRep_apply {k G ι : Type*} [Semiring k] [Monoid G] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i)) (g : G)
    (v : ∀ i, V i) (i : ι) : piRep ρ g v i = ρ i g (v i) := by rfl

/-- The character of a finite coordinatewise direct sum `piRep ρ` is the sum of the component
  characters. -/
@[simp]
theorem character_piRep {k G ι : Type*} [Field k] [Monoid G] [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) : (piRep ρ).character = ∑ i : ι, (ρ i).character := by
  ext g; simp only [Representation.character, Finset.sum_apply, piRep_def]
  exact LinearMap.trace_piMap fun i ↦ ρ i g

/-- Pointwise character formula for `piRep`. -/
theorem character_piRep_apply {k G ι : Type*} [Field k] [Monoid G] [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (g : G) :
    (piRep ρ).character g = ∑ i : ι, (ρ i).character g := by
  rw [character_piRep, Finset.sum_apply]

private theorem nonempty_equiv_of_char_eq {k : Type u} {G : Type v} {V W : Type*}
    [Field k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W) (hchar : ρ.character = σ.character) :
    Nonempty (ρ.Equiv σ) := by
  have hsh : Representation.character (FDRep.ofShrink ρ).ρ =
      Representation.character (FDRep.ofShrink σ).ρ := by
    ext g; simp [FDRep.character_ρ, FDRep.character_ofShrink, hchar]
  obtain ⟨e⟩ :=
    Representation.nonempty_equiv_of_character_eq (FDRep.ofShrink ρ).ρ (FDRep.ofShrink σ).ρ hsh
  exact ⟨(FDRep.ofShrinkEquiv ρ).symm.trans (e.trans (FDRep.ofShrinkEquiv σ))⟩

/-- Over a field of characteristic zero, any finite-dimensional representation `μ` of a finite group
  `G` whose character equals `∑ i, (ρ i).character` is equivalent to the direct sum `piRep ρ`. -/
theorem nonempty_equiv_directSum_of_character_eq_sum {k : Type u} {G : Type v} {W ι : Type*}
    [Field k] [CharZero k] [Group G] [Finite G] [Fintype ι]
    {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)] (ρ : ∀ i, Representation k G (V i))
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (μ : Representation k G W)
    (hchar : μ.character = ∑ i : ι, (ρ i).character) : Nonempty (μ.Equiv (piRep ρ)) :=
  nonempty_equiv_of_char_eq μ (piRep ρ) (hchar.trans (character_piRep ρ).symm)

/-- **Character-Sum Model Theorem**: over an algebraically closed field of characteristic zero, if
  `(ρ i)` is a complete family of pairwise-inequivalent irreducible representations of a finite
  group `G` and `μ` is finite-dimensional with `μ.character = ∑ i, (ρ i).character`, then `μ` is a
  model of `G`. -/
theorem isModel_of_character_eq_sum {k : Type u} {G : Type v} {W ι : Type*}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Fintype ι]
    {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcomp : ∀ (U : Type u) [AddCommGroup U] [Module k U] (σ : Representation k G U)
      [σ.IsIrreducible], ∃ i, Nonempty (σ.Equiv (ρ i)))
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (μ : Representation k G W)
    (hchar : μ.character = ∑ i : ι, (ρ i).character) : IsModel μ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hcard_ne : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero hcard_ne
  refine ⟨inferInstance, fun U _ _ σ _ ↦ ?_⟩
  let _ : FiniteDimensional k U := σ.asModuleEquiv.finiteDimensional
  obtain ⟨i₀, ⟨e₀⟩⟩ := hcomp U σ
  have hcf : TauCeti.ClassFunction.ofCharacter μ =
      ∑ i : ι, TauCeti.ClassFunction.ofCharacter (ρ i) :=
    Subtype.ext <| funext fun g ↦ by simp [hchar]
  have hpair := congrArg (fun f ↦ TauCeti.ClassFunction.characterPairing f
      (TauCeti.ClassFunction.ofCharacter σ)) hcf
  rw [TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank μ σ, map_sum,
    LinearMap.sum_apply, Finset.sum_eq_single i₀] at hpair
  · rw [TauCeti.ClassFunction.characterPairing_ofCharacter_orthonormal (ρ i₀) σ,
      ite_eq_left ⟨e₀⟩] at hpair
    exact_mod_cast hpair
  · intro i _ hi
    have hemp : IsEmpty (σ.Equiv (ρ i)) := ⟨fun e ↦ (hind (Ne.symm hi)).false (e₀.symm.trans e)⟩
    exact TauCeti.ClassFunction.characterPairing_ofCharacter_eq_zero (ρ i) σ hemp
  · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀

/-- Character-sum model criterion when completeness is witnessed by `Nat.card ι` matching the
  number of conjugacy classes of `G`. -/
theorem isModel_of_character_eq_sum_of_card_eq {k : Type u} {G : Type v} {W ι : Type*}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Fintype ι]
    {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (μ : Representation k G W)
    (hchar : μ.character = ∑ i : ι, (ρ i).character) : IsModel μ := by
  have hcard_ne : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero hcard_ne
  exact isModel_of_character_eq_sum ρ hind
    (fun _ _ _ σ _ ↦ TauCeti.ClassFunction.exists_nonempty_equiv ρ hind hcard σ) μ hchar

/-- Bundled `FDRep` version of the Character-Sum Model Theorem. -/
theorem isFDModel_of_character_eq_sum {k : Type u} {G : Type v} {ι : Type*}
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] [Fintype ι]
    (Y : ι → FDRep k G) [∀ i, CategoryTheory.Simple (Y i)]
    (hind : Pairwise fun i j ↦ IsEmpty (Y i ≅ Y j))
    (hcomp : ∀ (S : FDRep k G) [CategoryTheory.Simple S], ∃ i, Nonempty (S ≅ Y i))
    (M : FDRep k G) (hchar : M.character = ∑ i : ι, (Y i).character) : IsFDModel M := by
  have hirr : ∀ i, Representation.IsIrreducible (Y i).ρ := fun i ↦ FDRep.isIrreducible_of_simple _
  have hind' : Pairwise fun i j ↦ IsEmpty (Representation.Equiv (Y i).ρ (Y j).ρ) := fun i j hij ↦
    ⟨fun e ↦ (hind hij).false (e.toLinearEquiv.toFDRepIso fun g x ↦
      Representation.IntertwiningMap.isIntertwining (Y i).ρ (Y j).ρ e.toIntertwiningMap g x)⟩
  refine @isModel_of_character_eq_sum k G M ι _ _ _ _ _ _ (fun i ↦ Y i) _ _
    (fun i ↦ (Y i).ρ) hirr hind' (fun U _ _ σ _ ↦ ?_) _ _ _ M.ρ hchar
  let _ : FiniteDimensional k U := σ.asModuleEquiv.finiteDimensional
  have hSimple : CategoryTheory.Simple (FDRep.of σ) :=
    (FDRep.simple_iff_isIrreducible (FDRep.of σ)).mpr ‹_›
  obtain ⟨i, ⟨iso⟩⟩ := @hcomp (FDRep.of σ) hSimple
  exact ⟨i, ⟨FDRep.isoToEquiv iso⟩⟩

/-! ### 2. Equivariant Line-Bundle ("Twisted Functions") Construction on `Ad`-Invariant Sets -/

/-- A subset `M ⊆ G` is `Ad`-invariant if it is closed under conjugation `x * g * x⁻¹`. -/
@[expose] def IsAdInvariant {G : Type*} [Group G] (M : Set G) : Prop :=
  ∀ g ∈ M, ∀ x : G, x * g * x⁻¹ ∈ M

/-- Unfolding identity for `IsAdInvariant`. -/
theorem isAdInvariant_def {G : Type*} [Group G] (M : Set G) :
    IsAdInvariant M ↔ ∀ g ∈ M, ∀ x : G, x * g * x⁻¹ ∈ M := Iff.rfl

/-- The subset `mSet n K ⊆ TwoDiagonalGroup n K` of elements with sparse `α`-support is
  `Ad`-invariant. -/
theorem isAdInvariant_mSet (n : ℕ) (K : Type*) [Field K] : IsAdInvariant (mSet n K) := by
  intro g hg x
  have hα : alphaCoord (x * g * x⁻¹) = alphaCoord g := by
    rw [← elem_alphaCoord_betaCoord x, ← elem_alphaCoord_betaCoord g, elem_inv, elem_mul_elem,
      elem_mul_elem]; ext i; simp
  rw [mem_mSet_iff] at hg ⊢; simpa [hα] using hg

/-- Conjugation action of `g : G` on an `Ad`-invariant subset `M ⊆ G`. -/
def adConj {G : Type*} [Group G] (M : Set G) (hM : IsAdInvariant M) (g : G) (γ : M) : M :=
  ⟨g * γ.1 * g⁻¹, hM γ.1 γ.2 g⟩

/-- Unfolding identity for `adConj`. -/
theorem adConj_def {G : Type*} [Group G] (M : Set G) (hM : IsAdInvariant M) (g : G) (γ : M) :
    adConj M hM g γ = ⟨g * γ.1 * g⁻¹, hM γ.1 γ.2 g⟩ := by rfl

/-- Underlying group element of `adConj M hM g γ`. -/
@[simp, grind =]
theorem coe_adConj {G : Type*} [Group G] (M : Set G) (hM : IsAdInvariant M) (g : G) (γ : M) :
    (adConj M hM g γ : G) = g * γ.1 * g⁻¹ := by rfl

@[simp]
theorem adConj_one {G : Type*} [Group G] (M : Set G) (hM : IsAdInvariant M) (γ : M) :
    adConj M hM 1 γ = γ := Subtype.ext (by simp)

@[simp]
theorem adConj_mul {G : Type*} [Group G] (M : Set G) (hM : IsAdInvariant M) (g₁ g₂ : G) (γ : M) :
    adConj M hM (g₁ * g₂) γ = adConj M hM g₁ (adConj M hM g₂ γ) :=
  Subtype.ext (by simp only [coe_adConj]; group)

/-- Cocycle condition for an equivariant `1`-dimensional fiberwise lifting `θ : G → M → kˣ` of the
  adjoint action on `M`, modeling `ĝ : k_γ →≃ₗ k_{g γ g⁻¹}` as scalar multiplication by `θ g γ`. -/
@[expose] def IsLiftingCocycle {k G : Type*} [Monoid k] [Group G] (M : Set G)
    (hM : IsAdInvariant M) (θ : G → M → kˣ) : Prop :=
  (∀ γ : M, θ 1 γ = 1) ∧
    ∀ (g₁ g₂ : G) (γ : M), θ (g₁ * g₂) γ = θ g₁ ⟨g₂ * γ.1 * g₂⁻¹, hM γ.1 γ.2 g₂⟩ * θ g₂ γ

/-- Unfolding identity for `IsLiftingCocycle`. -/
theorem isLiftingCocycle_def {k G : Type*} [Monoid k] [Group G] (M : Set G)
    (hM : IsAdInvariant M) (θ : G → M → kˣ) : IsLiftingCocycle M hM θ ↔
      (∀ γ : M, θ 1 γ = 1) ∧
        ∀ (g₁ g₂ : G) (γ : M), θ (g₁ * g₂) γ = θ g₁ ⟨g₂ * γ.1 * g₂⁻¹, hM γ.1 γ.2 g₂⟩ * θ g₂ γ :=
  Iff.rfl

/-- The representation of `G` on the space `M → k` of twisted functions (equivariant line-bundle
  sections) over `M`, given by `(g f)(γ) = θ(g, g⁻¹ γ g) · f(g⁻¹ γ g)`. -/
def twistedFunctionRep {k G : Type*} [CommSemiring k] [Group G] (M : Set G)
    (hM : IsAdInvariant M) (θ : G → M → kˣ) (hθ : IsLiftingCocycle M hM θ) :
    Representation k G (M → k) where
  toFun g :=
    { toFun := fun f γ ↦ (θ g ⟨g⁻¹ * γ.1 * g, by simpa using hM γ.1 γ.2 g⁻¹⟩ : k) *
        f ⟨g⁻¹ * γ.1 * g, by simpa using hM γ.1 γ.2 g⁻¹⟩
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact mul_left_comm _ _ _ }
  map_one' := LinearMap.ext fun f ↦ funext fun γ ↦ by
    have hγ : (⟨(1 : G)⁻¹ * γ.1 * 1, by simp [γ.2]⟩ : M) = γ := Subtype.ext (by group)
    change (θ 1 _ : k) * f _ = f γ; rw [hγ, hθ.1 γ, Units.val_one, one_mul]
  map_mul' g₁ g₂ := LinearMap.ext fun f ↦ funext fun γ ↦ by
    let γ₁ : M := ⟨g₁⁻¹ * γ.1 * g₁, by simpa using hM γ.1 γ.2 g₁⁻¹⟩
    let γ₂ : M := ⟨g₂⁻¹ * γ₁.1 * g₂, by simpa using hM γ₁.1 γ₁.2 g₂⁻¹⟩
    have hγ₁₂ : (⟨(g₁ * g₂)⁻¹ * γ.1 * (g₁ * g₂),
        by simpa using hM γ.1 γ.2 (g₁ * g₂)⁻¹⟩ : M) = γ₂ := Subtype.ext (by dsimp [γ₁, γ₂]; group)
    have hback : (⟨g₂ * γ₂.1 * g₂⁻¹, hM γ₂.1 γ₂.2 g₂⟩ : M) = γ₁ :=
      Subtype.ext (by dsimp [γ₁, γ₂]; group)
    have hcoc := hθ.2 g₁ g₂ γ₂; rw [hback] at hcoc
    change (θ (g₁ * g₂) _ : k) * f _ = (θ g₁ γ₁ : k) * ((θ g₂ γ₂ : k) * f γ₂)
    rw [hγ₁₂, hcoc, Units.val_mul, mul_assoc]

/-- Pointwise action formula for `twistedFunctionRep`. -/
@[simp, grind =]
theorem twistedFunctionRep_apply {k G : Type*} [CommSemiring k] [Group G] (M : Set G)
    (hM : IsAdInvariant M) (θ : G → M → kˣ) (hθ : IsLiftingCocycle M hM θ) (g : G) (f : M → k)
    (γ : M) : twistedFunctionRep M hM θ hθ g f γ =
      (θ g ⟨g⁻¹ * γ.1 * g, by simpa using hM γ.1 γ.2 g⁻¹⟩ : k) *
        f ⟨g⁻¹ * γ.1 * g, by simpa using hM γ.1 γ.2 g⁻¹⟩ := by rfl

/-- Restricting an equivariant lifting cocycle `θ` at `γ ∈ M` to the centralizer `Z_G(γ)` yields
  a linear character `Z_G(γ) →* kˣ`. -/
def cocycleCentralizerChar {k G : Type*} [Monoid k] [Group G] (M : Set G) (hM : IsAdInvariant M)
    (θ : G → M → kˣ) (hθ : IsLiftingCocycle M hM θ) (γ : M) : Subgroup.centralizer {γ.1} →* kˣ where
  toFun s := θ s.1 γ
  map_one' := hθ.1 γ
  map_mul' s₁ s₂ := by
    have hs₂ : (⟨s₂.1 * γ.1 * s₂.1⁻¹, hM γ.1 γ.2 s₂.1⟩ : M) = γ := Subtype.ext <| by
      have hc : γ.1 * s₂.1 = s₂.1 * γ.1 := Subgroup.mem_centralizer_iff.mp s₂.2 γ.1 rfl
      calc s₂.1 * γ.1 * s₂.1⁻¹ = γ.1 * s₂.1 * s₂.1⁻¹ := by rw [hc]
        _ = γ.1 := mul_inv_cancel_right γ.1 s₂.1
    rw [Subgroup.coe_mul, hθ.2 s₁.1 s₂.1 γ, hs₂]

/-- Evaluation of `cocycleCentralizerChar` on `s ∈ Z_G(γ)`. -/
@[simp, grind =]
theorem cocycleCentralizerChar_apply {k G : Type*} [Monoid k] [Group G] (M : Set G)
    (hM : IsAdInvariant M) (θ : G → M → kˣ) (hθ : IsLiftingCocycle M hM θ) (γ : M)
    (s : Subgroup.centralizer {γ.1}) : cocycleCentralizerChar M hM θ hθ γ s = θ s.1 γ := by rfl

/-- The conjugacy classes `c` of `G` whose carrier is contained in `M`. -/
@[ext]
structure ConjClassesIn {G : Type*} [Group G] (M : Set G) where
  /-- The underlying conjugacy class of `G`. -/
  conjClass : ConjClasses G
  /-- Inclusion of the conjugacy class carrier in `M`. -/
  subset : (conjClass.carrier : Set G) ⊆ M

/-- Equivalence between `ConjClassesIn M` and `{c : ConjClasses G // (c.carrier : Set G) ⊆ M}`. -/
def conjClassesInEquivSubtype {G : Type*} [Group G] (M : Set G) :
    ConjClassesIn M ≃ {c : ConjClasses G // (c.carrier : Set G) ⊆ M} :=
  ⟨fun c ↦ ⟨c.conjClass, c.subset⟩, fun c ↦ ⟨c.1, c.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFiniteConjClassesIn {G : Type*} [Group G] [Finite G] (M : Set G) :
    Finite (ConjClassesIn M) := Finite.of_equiv _ (conjClassesInEquivSubtype M).symm

noncomputable instance instFintypeConjClassesIn {G : Type*} [Group G] [Finite G] (M : Set G) :
    Fintype (ConjClassesIn M) := Fintype.ofFinite (ConjClassesIn M)

/-- Every element `γ ∈ M` of an `Ad`-invariant subset `M` determines a conjugacy class in
  `ConjClassesIn M`. -/
def conjClassInOfMem {G : Type*} [Group G] {M : Set G} (hM : IsAdInvariant M) (γ : M) :
    ConjClassesIn M where
  conjClass := ConjClasses.mk γ.1
  subset x hx := by
    rcases isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm) with ⟨u, rfl⟩
    exact hM γ.1 γ.2 u

@[simp]
theorem conjClass_conjClassInOfMem {G : Type*} [Group G] {M : Set G} (hM : IsAdInvariant M)
    (γ : M) : (conjClassInOfMem hM γ).conjClass = ConjClasses.mk γ.1 := by rfl

@[simp]
theorem conjClassInOfMem_adConj {G : Type*} [Group G] {M : Set G} (hM : IsAdInvariant M)
    (g : G) (γ : M) : conjClassInOfMem hM (adConj M hM g γ) = conjClassInOfMem hM γ := by
  ext1
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹, by simp only [coe_adConj]; group⟩)

/-- Canonical choice of representative in `M` for each conjugacy class `c : ConjClassesIn M`. -/
noncomputable def conjClassInRep {G : Type*} [Group G] (M : Set G) (c : ConjClassesIn M) : M :=
  ⟨(ConjClasses.exists_rep c.conjClass).choose, c.subset
    (ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.exists_rep c.conjClass).choose_spec)⟩

@[simp]
theorem mk_conjClassInRep {G : Type*} [Group G] (M : Set G) (c : ConjClassesIn M) :
    ConjClasses.mk (conjClassInRep M c).1 = c.conjClass :=
  (ConjClasses.exists_rep c.conjClass).choose_spec

/-- Any conjugacy class contained in a sparse container `container K I` defines an element of
  `ConjClassesIn (mSet n K)`. -/
def conjClassInOfContainer {n : ℕ} {K : Type*} [Field K] {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) (c : ConjClasses (TwoDiagonalGroup n K))
    (hc : (c.carrier : Set (TwoDiagonalGroup n K)) ⊆ container K I) : ConjClassesIn (mSet n K) :=
  ⟨c, fun _ hg ↦ by rw [mSet_eq_biUnion_container]; exact Set.mem_iUnion₂.mpr ⟨I, hI, hc hg⟩⟩

private lemma exists_conj_rep {G : Type*} [Group G] {M : Set G} (hM : IsAdInvariant M)
    (rep : ConjClassesIn M → M) (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass) (γ : M) :
    ∃ u : G, u * (rep (conjClassInOfMem hM γ)).1 * u⁻¹ = γ.1 :=
  isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hrep (conjClassInOfMem hM γ)))

private noncomputable def cocycleTransversal {G : Type*} [Group G] {M : Set G}
    (hM : IsAdInvariant M) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass) (γ : M) : G := by
  classical
  exact if γ = rep (conjClassInOfMem hM γ) then 1 else (exists_conj_rep hM rep hrep γ).choose

private lemma cocycleTransversal_conj {G : Type*} [Group G] {M : Set G}
    (hM : IsAdInvariant M) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass) (γ : M) :
    cocycleTransversal hM rep hrep γ * (rep (conjClassInOfMem hM γ)).1 *
        (cocycleTransversal hM rep hrep γ)⁻¹ = γ.1 := by
  classical
  dsimp only [cocycleTransversal]
  split_ifs with hγ
  · simp [← hγ]
  · exact (exists_conj_rep hM rep hrep γ).choose_spec

private lemma cocycleTransversal_rep {G : Type*} [Group G] {M : Set G}
    (hM : IsAdInvariant M) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass) (c : ConjClassesIn M) :
    cocycleTransversal hM rep hrep (rep c) = 1 := by
  classical
  have hc : conjClassInOfMem hM (rep c) = c := ConjClassesIn.ext (hrep c)
  simp [cocycleTransversal, hc]

private lemma transversal_factor_mem_centralizer {G : Type*} [Group G] {M : Set G}
    (hM : IsAdInvariant M) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass) (g : G) (γ : M) :
    (cocycleTransversal hM rep hrep (adConj M hM g γ))⁻¹ * g *
        cocycleTransversal hM rep hrep γ ∈
      Subgroup.centralizer {(rep (conjClassInOfMem hM γ)).1} := by
  simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  let u₁ := cocycleTransversal hM rep hrep γ
  let u₂ := cocycleTransversal hM rep hrep (adConj M hM g γ)
  let r := (rep (conjClassInOfMem hM γ)).1
  have hu₁ : u₁ * r * u₁⁻¹ = γ.1 := cocycleTransversal_conj hM rep hrep γ
  have hu₂ : u₂ * r * u₂⁻¹ = g * γ.1 * g⁻¹ := by
    have h := cocycleTransversal_conj hM rep hrep (adConj M hM g γ)
    rwa [conjClassInOfMem_adConj] at h
  have heq : u₂ * r * u₂⁻¹ = g * (u₁ * r * u₁⁻¹) * g⁻¹ := hu₂.trans (by rw [hu₁])
  calc r * (u₂⁻¹ * g * u₁) = u₂⁻¹ * (u₂ * r * u₂⁻¹) * g * u₁ := by group
    _ = u₂⁻¹ * (g * (u₁ * r * u₁⁻¹) * g⁻¹) * g * u₁ := by rw [heq]
    _ = (u₂⁻¹ * g * u₁) * r := by group

/-- Extension of any family of centralizer characters `χ_c : Z_G(γ_c) →* kˣ` across conjugacy
  classes `c ⊆ M` to an equivariant lifting cocycle `G → M → kˣ`. -/
noncomputable def extendCentralizerChars {k G : Type*} [Monoid k] [Group G] (M : Set G)
    (hM : IsAdInvariant M) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass)
    (χ : ∀ c : ConjClassesIn M, Subgroup.centralizer {(rep c).1} →* kˣ) : G → M → kˣ :=
  fun g γ ↦ χ (conjClassInOfMem hM γ)
    ⟨(cocycleTransversal hM rep hrep (adConj M hM g γ))⁻¹ * g * cocycleTransversal hM rep hrep γ,
      transversal_factor_mem_centralizer hM rep hrep g γ⟩

/-- `extendCentralizerChars` satisfies the equivariant lifting cocycle condition. -/
theorem isLiftingCocycle_extendCentralizerChars {k G : Type*} [Monoid k] [Group G]
    (M : Set G) (hM : IsAdInvariant M) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass)
    (χ : ∀ c : ConjClassesIn M, Subgroup.centralizer {(rep c).1} →* kˣ) :
    IsLiftingCocycle M hM (extendCentralizerChars M hM rep hrep χ) := by
  refine ⟨fun γ ↦ ?_, fun g₁ g₂ γ ↦ ?_⟩
  · have h1 : (⟨(cocycleTransversal hM rep hrep (adConj M hM 1 γ))⁻¹ * 1 *
        cocycleTransversal hM rep hrep γ, transversal_factor_mem_centralizer hM rep hrep 1 γ⟩ :
        Subgroup.centralizer {(rep (conjClassInOfMem hM γ)).1}) = 1 := Subtype.ext (by simp)
    exact (congrArg (χ (conjClassInOfMem hM γ)) h1).trans (map_one _)
  · let c := conjClassInOfMem hM γ
    let γ₂ := adConj M hM g₂ γ
    have hc₂ : conjClassInOfMem hM γ₂ = c := conjClassInOfMem_adConj hM g₂ γ
    let v₁ : G := (cocycleTransversal hM rep hrep (adConj M hM g₁ γ₂))⁻¹ * g₁ *
      cocycleTransversal hM rep hrep γ₂
    let s₁ : Subgroup.centralizer {(rep c).1} :=
      ⟨v₁, hc₂ ▸ transversal_factor_mem_centralizer hM rep hrep g₁ γ₂⟩
    let s₂ : Subgroup.centralizer {(rep c).1} :=
      ⟨(cocycleTransversal hM rep hrep γ₂)⁻¹ * g₂ * cocycleTransversal hM rep hrep γ,
        transversal_factor_mem_centralizer hM rep hrep g₂ γ⟩
    have hmul : (⟨(cocycleTransversal hM rep hrep (adConj M hM (g₁ * g₂) γ))⁻¹ * (g₁ * g₂) *
        cocycleTransversal hM rep hrep γ,
        transversal_factor_mem_centralizer hM rep hrep (g₁ * g₂) γ⟩ :
        Subgroup.centralizer {(rep c).1}) = s₁ * s₂ :=
      Subtype.ext (by simp only [Subgroup.coe_mul, adConj_mul, s₁, s₂, v₁, γ₂]; group)
    have hcast : ∀ (c' : ConjClassesIn M) (hc' : c' = c)
        (hm : v₁ ∈ Subgroup.centralizer {(rep c').1}),
        χ c' ⟨v₁, hm⟩ = χ c ⟨v₁, hc' ▸ hm⟩ := by rintro _ rfl _; rfl
    have hterm₁ : extendCentralizerChars M hM rep hrep χ g₁ γ₂ = χ c s₁ :=
      hcast (conjClassInOfMem hM γ₂) hc₂ (transversal_factor_mem_centralizer hM rep hrep g₁ γ₂)
    change χ c _ = extendCentralizerChars M hM rep hrep χ g₁ γ₂ * χ c s₂
    rw [hmul, map_mul, hterm₁]

/-- Restricting `extendCentralizerChars` to `Z_G(rep c)` recovers the prescribed character `χ c`. -/
@[simp]
theorem cocycleCentralizerChar_extendCentralizerChars {k G : Type*} [Monoid k] [Group G]
    (M : Set G) (hM : IsAdInvariant M) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass)
    (χ : ∀ c : ConjClassesIn M, Subgroup.centralizer {(rep c).1} →* kˣ) (c : ConjClassesIn M) :
    cocycleCentralizerChar M hM (extendCentralizerChars M hM rep hrep χ)
      (isLiftingCocycle_extendCentralizerChars M hM rep hrep χ) (rep c) = χ c := by
  refine MonoidHom.ext fun s ↦ ?_
  rw [cocycleCentralizerChar_apply]
  have had : adConj M hM s.1 (rep c) = rep c := by
    apply Subtype.ext
    have hs : (rep c).1 * s.1 = s.1 * (rep c).1 :=
      Subgroup.mem_centralizer_iff.mp s.2 (rep c).1 rfl
    calc s.1 * (rep c).1 * s.1⁻¹ = (rep c).1 * s.1 * s.1⁻¹ := by rw [hs]
      _ = (rep c).1 := mul_inv_cancel_right _ _
  have hc : conjClassInOfMem hM (rep c) = c := ConjClassesIn.ext (hrep c)
  have hu : cocycleTransversal hM rep hrep (rep c) = 1 := cocycleTransversal_rep hM rep hrep c
  dsimp only [extendCentralizerChars]
  have heq : ∀ (c' : ConjClassesIn M) (hc' : c' = c) (u₁ u₂ : G) (hu₁ : u₁ = 1) (hu₂ : u₂ = 1)
      (hmem : u₂⁻¹ * s.1 * u₁ ∈ Subgroup.centralizer {(rep c').1}),
      χ c' ⟨u₂⁻¹ * s.1 * u₁, hmem⟩ = χ c s := by
    rintro c' rfl _ _ rfl rfl hmem; congr 1; exact Subtype.ext (by group)
  exact heq (conjClassInOfMem hM (rep c)) hc (cocycleTransversal hM rep hrep (rep c))
    (cocycleTransversal hM rep hrep (adConj M hM s.1 (rep c))) hu (by rw [had, hu]) _

/-- Every family of centralizer characters `(χ_c)` on conjugacy classes in `M` extends to an
  equivariant lifting cocycle `θ : G → M → kˣ`. -/
theorem exists_liftingCocycle_of_centralizerChars {k G : Type*} [Monoid k] [Group G]
    (M : Set G) (hM : IsAdInvariant M) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass)
    (χ : ∀ c : ConjClassesIn M, Subgroup.centralizer {(rep c).1} →* kˣ) :
    ∃ (θ : G → M → kˣ) (hθ : IsLiftingCocycle M hM θ),
      ∀ c : ConjClassesIn M, cocycleCentralizerChar M hM θ hθ (rep c) = χ c :=
  ⟨extendCentralizerChars M hM rep hrep χ,
    isLiftingCocycle_extendCentralizerChars M hM rep hrep χ,
    cocycleCentralizerChar_extendCentralizerChars M hM rep hrep χ⟩

private theorem character_twistedFunctionRep_aux {k G : Type*} [Field k] [Group G]
    (M : Set G) [Fintype M] (hM : IsAdInvariant M) (θ : G → M → kˣ)
    (hθ : IsLiftingCocycle M hM θ) (g : G) :
    (twistedFunctionRep M hM θ hθ).character g =
      have _ := Classical.propDecidable
      ∑ γ : M, if g ∈ Subgroup.centralizer {γ.1} then (θ g γ : k) else 0 := by
  classical
  rw [Representation.character, LinearMap.trace_pi]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hcomm_iff : (⟨g⁻¹ * γ.1 * g, by simpa using hM γ.1 γ.2 g⁻¹⟩ : M) = γ ↔
      g ∈ Subgroup.centralizer {γ.1} := by
    rw [Subtype.ext_iff]
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h ↦ by calc γ.1 * g = g * (g⁻¹ * γ.1 * g) := by group
        _ = g * γ.1 := by rw [h],
      fun h ↦ by calc g⁻¹ * γ.1 * g = g⁻¹ * (γ.1 * g) := by group
        _ = g⁻¹ * (g * γ.1) := by rw [h]
        _ = γ.1 := inv_mul_cancel_left g γ.1⟩
  by_cases hg : g ∈ Subgroup.centralizer {γ.1}
  · have hγ : (⟨g⁻¹ * γ.1 * g, by simpa using hM γ.1 γ.2 g⁻¹⟩ : M) = γ := hcomm_iff.mpr hg
    have hblk : LinearMap.proj γ ∘ₗ twistedFunctionRep M hM θ hθ g ∘ₗ
          LinearMap.single k (fun _ : M ↦ k) γ = LinearMap.id.smulRight (θ g γ : k) := by
      apply LinearMap.ext; intro x; simp [twistedFunctionRep_apply, hγ, mul_comm]
    rw [hblk, LinearMap.trace_smulRight, LinearMap.id_apply, ite_eq_left hg]
  · have hγ : (⟨g⁻¹ * γ.1 * g, by simpa using hM γ.1 γ.2 g⁻¹⟩ : M) ≠ γ :=
      fun h ↦ hg (hcomm_iff.mp h)
    have hblk : LinearMap.proj γ ∘ₗ twistedFunctionRep M hM θ hθ g ∘ₗ
          LinearMap.single k (fun _ : M ↦ k) γ = 0 := by
      apply LinearMap.ext; intro x; simp [twistedFunctionRep_apply, hγ]
    rw [hblk, map_zero, ite_eq_right hg]

private noncomputable def quotientCentralizerEquivClassFiber {G : Type*} [Group G] {M : Set G}
    (hM : IsAdInvariant M) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass) (c : ConjClassesIn M) :
    (G ⧸ Subgroup.centralizer {(rep c).1}) ≃ {γ : M // conjClassInOfMem hM γ = c} := by
  let S := Subgroup.centralizer {(rep c).1}
  refine Equiv.ofBijective
    (fun t : G ⧸ S ↦ ⟨adConj M hM (Quotient.out t) (rep c),
      by rw [conjClassInOfMem_adConj]; exact ConjClassesIn.ext (hrep c)⟩)
    ⟨fun t₁ t₂ h ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
  · have had : (Quotient.out t₁) * (rep c).1 * (Quotient.out t₁)⁻¹ =
        (Quotient.out t₂) * (rep c).1 * (Quotient.out t₂)⁻¹ :=
      congrArg (fun z : {γ : M // conjClassInOfMem hM γ = c} ↦ z.1.1) h
    have hmem : (Quotient.out t₁)⁻¹ * Quotient.out t₂ ∈ S := by
      simp only [S, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      calc (rep c).1 * ((Quotient.out t₁)⁻¹ * Quotient.out t₂)
          = (Quotient.out t₁)⁻¹ * ((Quotient.out t₁) * (rep c).1 * (Quotient.out t₁)⁻¹) *
              Quotient.out t₂ := by group
        _ = (Quotient.out t₁)⁻¹ * ((Quotient.out t₂) * (rep c).1 * (Quotient.out t₂)⁻¹) *
              Quotient.out t₂ := by rw [had]
        _ = ((Quotient.out t₁)⁻¹ * Quotient.out t₂) * (rep c).1 := by group
    exact (Quotient.out_eq' t₁).symm.trans
      ((QuotientGroup.eq.mpr hmem).trans (Quotient.out_eq' t₂))
  · have hconj : ConjClasses.mk (rep c).1 = ConjClasses.mk γ.1 :=
      (hrep c).trans (congrArg ConjClassesIn.conjClass hγ).symm
    obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hconj)
    let t : G ⧸ S := QuotientGroup.mk x
    have hrel : (Quotient.out t)⁻¹ * x ∈ S := QuotientGroup.eq.mp (Quotient.out_eq' t)
    have hcomm : (rep c).1 * ((Quotient.out t)⁻¹ * x) = ((Quotient.out t)⁻¹ * x) * (rep c).1 :=
      Subgroup.mem_centralizer_iff.mp hrel (rep c).1 rfl
    refine ⟨t, Subtype.ext (Subtype.ext ?_)⟩
    rw [coe_adConj]
    calc Quotient.out t * (rep c).1 * (Quotient.out t)⁻¹
        = Quotient.out t * ((rep c).1 * ((Quotient.out t)⁻¹ * x)) * x⁻¹ := by group
      _ = Quotient.out t * (((Quotient.out t)⁻¹ * x) * (rep c).1) * x⁻¹ := by rw [hcomm]
      _ = x * (rep c).1 * x⁻¹ := by group
      _ = γ.1 := hx

private lemma cocycle_conj_eq_of_mem_centralizer {k G : Type*} [CommRing k] [Group G]
    (M : Set G) (hM : IsAdInvariant M) (θ : G → M → kˣ) (hθ : IsLiftingCocycle M hM θ)
    (x g : G) (γ : M) (hg : x⁻¹ * g * x ∈ Subgroup.centralizer {γ.1}) :
    θ (x⁻¹ * g * x) γ = θ g (adConj M hM x γ) := by
  have had : (⟨(x⁻¹ * g * x) * γ.1 * (x⁻¹ * g * x)⁻¹, hM γ.1 γ.2 (x⁻¹ * g * x)⟩ : M) = γ := by
    apply Subtype.ext
    have hc : γ.1 * (x⁻¹ * g * x) = (x⁻¹ * g * x) * γ.1 :=
      Subgroup.mem_centralizer_iff.mp hg γ.1 rfl
    calc (x⁻¹ * g * x) * γ.1 * (x⁻¹ * g * x)⁻¹
        = γ.1 * (x⁻¹ * g * x) * (x⁻¹ * g * x)⁻¹ := by rw [hc]
      _ = γ.1 := mul_inv_cancel_right _ _
  have h1 : θ (g * x) γ = θ g (adConj M hM x γ) * θ x γ := hθ.2 g x γ
  have h2 : θ (x * (x⁻¹ * g * x)) γ = θ x γ * θ (x⁻¹ * g * x) γ := by
    rw [hθ.2 x (x⁻¹ * g * x) γ, had]
  have hgx : x * (x⁻¹ * g * x) = g * x := by group
  rw [hgx, h1, mul_comm (θ x γ)] at h2
  exact (mul_right_cancel h2).symm

/-- The character of `twistedFunctionRep M hM θ hθ` equals the sum over conjugacy classes `c ⊆ M`
  of the induced characters `(Ind_{Z_G(rep c)}^G χ_c).character`. -/
theorem character_twistedFunctionRep_eq_sum_indFDRep {k : Type u} {G : Type v} [Field k] [Group G]
    [Finite G] (M : Set G) (hM : IsAdInvariant M) (θ : G → M → kˣ)
    (hθ : IsLiftingCocycle M hM θ) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass) :
    (twistedFunctionRep M hM θ hθ).character =
      ∑ c : ConjClassesIn M,
        (TauCeti.indFDRep
          (FDRep.ofLinearCharacter (cocycleCentralizerChar M hM θ hθ (rep c)))).character := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype M := Fintype.ofFinite M
  ext g
  rw [character_twistedFunctionRep_aux M hM θ hθ g, Finset.sum_apply,
    ← Fintype.sum_fiberwise (fun γ : M ↦ conjClassInOfMem hM γ)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [TauCeti.character_indFDRep_sum_quotient]
  let _ : Fintype (G ⧸ Subgroup.centralizer {(rep c).1}) := Fintype.ofFinite _
  symm
  refine Fintype.sum_equiv (quotientCentralizerEquivClassFiber hM rep hrep c)
    (fun t ↦ if h : (Quotient.out t)⁻¹ * g * Quotient.out t ∈ Subgroup.centralizer {(rep c).1}
      then (FDRep.ofLinearCharacter (cocycleCentralizerChar M hM θ hθ (rep c))).character
        ⟨(Quotient.out t)⁻¹ * g * Quotient.out t, h⟩ else 0)
    (fun γ ↦ if g ∈ Subgroup.centralizer {γ.1.1} then (θ g γ.1 : k) else 0) fun t ↦ ?_
  let x := Quotient.out t
  have hmem_iff : x⁻¹ * g * x ∈ Subgroup.centralizer {(rep c).1} ↔
      g ∈ Subgroup.centralizer {(adConj M hM x (rep c)).1} := by
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq, coe_adConj]
    exact ⟨fun h ↦ by
        calc (x * (rep c).1 * x⁻¹) * g = x * ((rep c).1 * (x⁻¹ * g * x)) * x⁻¹ := by group
          _ = x * ((x⁻¹ * g * x) * (rep c).1) * x⁻¹ := by rw [h]
          _ = g * (x * (rep c).1 * x⁻¹) := by group,
      fun h ↦ by
        calc (rep c).1 * (x⁻¹ * g * x) = x⁻¹ * ((x * (rep c).1 * x⁻¹) * g) * x := by group
          _ = x⁻¹ * (g * (x * (rep c).1 * x⁻¹)) * x := by rw [h]
          _ = (x⁻¹ * g * x) * (rep c).1 := by group⟩
  change (if h : x⁻¹ * g * x ∈ Subgroup.centralizer {(rep c).1} then _ else 0) =
    if g ∈ Subgroup.centralizer {(adConj M hM x (rep c)).1} then (θ g (adConj M hM x (rep c)) : k)
    else 0
  by_cases hx : x⁻¹ * g * x ∈ Subgroup.centralizer {(rep c).1}
  · have hg : g ∈ Subgroup.centralizer {(adConj M hM x (rep c)).1} := hmem_iff.mp hx
    rw [dite_eq_left hx, FDRep.char_ofLinearCharacter, cocycleCentralizerChar_apply,
      cocycle_conj_eq_of_mem_centralizer M hM θ hθ x g (rep c) hx]
    exact (ite_eq_left hg).symm
  · have hg : g ∉ Subgroup.centralizer {(adConj M hM x (rep c)).1} :=
      fun h ↦ hx (hmem_iff.mpr h)
    rw [dite_eq_right hx]; exact (ite_eq_right hg).symm

/-- Over a field of characteristic zero, the representation `twistedFunctionRep M hM θ hθ` on
  twisted functions over `M` is equivalent to `⨁_{c ⊆ M} Ind_{Z_G(rep c)}^G χ_c`. -/
theorem nonempty_equiv_twistedFunctionRep_piRep_indFDRep {k : Type u} {G : Type v} [Field k]
    [CharZero k] [Group G] [Finite G] (M : Set G) (hM : IsAdInvariant M) (θ : G → M → kˣ)
    (hθ : IsLiftingCocycle M hM θ) (rep : ConjClassesIn M → M)
    (hrep : ∀ c, ConjClasses.mk (rep c).1 = c.conjClass) :
    Nonempty ((twistedFunctionRep M hM θ hθ).Equiv
      (piRep fun c : ConjClassesIn M ↦
        (TauCeti.indFDRep
          (FDRep.ofLinearCharacter (cocycleCentralizerChar M hM θ hθ (rep c)))).ρ)) :=
  nonempty_equiv_directSum_of_character_eq_sum _ (twistedFunctionRep M hM θ hθ)
    (character_twistedFunctionRep_eq_sum_indFDRep M hM θ hθ rep hrep)

/-! ### 3. Linear Characters of `\mathrm{Stab}(I)` and Frobenius Induced Character Formula -/

/-- Validity condition on coefficients `(A, B)` parameterizing linear characters of
  `containerStabilizer Fq I`: `A_i = 0` for `i ∈ I⁻`, and `B_j = 0` whenever both `j` and `j + 1`
  lie in `I⁺`. -/
@[expose] def IsValidStabilizerCharCoeff {n : ℕ} {Fq : Type*} [Zero Fq] (I : Finset (Fin n))
    (A : Fin n → Fq) (B : Fin (n - 1) → Fq) : Prop :=
  (∀ i ∈ sparseMinus I, A i = 0) ∧
    ∀ j : Fin (n - 1),
      (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
        (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0

/-- Unfolding identity for `IsValidStabilizerCharCoeff`. -/
theorem isValidStabilizerCharCoeff_def {n : ℕ} {Fq : Type*} [Zero Fq] (I : Finset (Fin n))
    (A : Fin n → Fq) (B : Fin (n - 1) → Fq) : IsValidStabilizerCharCoeff I A B ↔
      (∀ i ∈ sparseMinus I, A i = 0) ∧
        ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
          (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0 := Iff.rfl

private noncomputable def addCharToUnits {A M : Type*} [AddGroup A] [CommMonoid M]
    (φ : AddChar A M) : AddChar A Mˣ where
  toFun a := (φ.val_isUnit a).unit
  map_zero_eq_one' := Units.ext (by simp)
  map_add_eq_mul' a b := Units.ext (by simp [AddChar.map_add_eq_mul])

@[simp]
private lemma coe_addCharToUnits {A M : Type*} [AddGroup A] [CommMonoid M] (φ : AddChar A M)
    (a : A) : ((addCharToUnits φ a : Mˣ) : M) = φ a :=
  (φ.val_isUnit a).unit_spec

private lemma units_val_prod {ι M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → Mˣ) :
    ((∏ i ∈ s, f i : Mˣ) : M) = ∏ i ∈ s, (f i : M) :=
  map_prod (Units.coeHom M) f s

/-- The multiplicative character `χ : \mathrm{Stab}(I) →* ℂˣ` attached to `(A, B)` (with
  `B_j = 0` whenever `j, j + 1 ∈ I⁺`), sending `g(a; b)` to `∏_i e(A_i a_i) · ∏_j e(B_j b_j)`. -/
noncomputable def stabilizerLinearChar {n : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (I : Finset (Fin n)) (hI : IsSparseSubset n I) (A : Fin n → Fq) (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0) :
    containerStabilizer Fq I →* ℂˣ where
  toFun g := (∏ i : Fin n, addCharToUnits e (A i * alphaCoord g.1 i)) *
      (∏ j : Fin (n - 1), addCharToUnits e (B j * betaCoord g.1 j))
  map_one' := Units.ext (by simp)
  map_mul' g₁ g₂ := by
    apply Units.ext
    simp only [Units.val_mul, units_val_prod, coe_addCharToUnits, Subgroup.coe_mul]
    have hα : (∏ i : Fin n, e (A i * alphaCoord (g₁.1 * g₂.1) i)) =
        (∏ i : Fin n, e (A i * alphaCoord g₁.1 i)) *
          (∏ i : Fin n, e (A i * alphaCoord g₂.1 i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [alphaCoord_mul, Pi.add_apply, mul_add, e.map_add_eq_mul]
    have hβ : (∏ j : Fin (n - 1), e (B j * betaCoord (g₁.1 * g₂.1) j)) =
        (∏ j : Fin (n - 1), e (B j * betaCoord g₁.1 j)) *
          (∏ j : Fin (n - 1), e (B j * betaCoord g₂.1 j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hextra : B j * (alphaCoord g₁.1 ⟨j.1, by omega⟩ *
          alphaCoord g₂.1 ⟨j.1 + 1, by omega⟩) = 0 := by
        by_cases hj0 : (⟨j.1, by omega⟩ : Fin n) ∈ sparseMinus I
        · rw [(mem_containerStabilizer_iff hI).mp g₁.2 _ hj0, zero_mul, mul_zero]
        · by_cases hj1 : (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparseMinus I
          · rw [(mem_containerStabilizer_iff hI).mp g₂.2 _ hj1, mul_zero, mul_zero]
          · rw [hB j (mem_sparsePlus_iff.mpr hj0) (mem_sparsePlus_iff.mpr hj1), zero_mul]
      rw [betaCoord_mul, mul_add, hextra, add_zero, mul_add, e.map_add_eq_mul]
    rw [hα, hβ]; ring

/-- Explicit value of `stabilizerLinearChar` in `ℂ`. -/
@[simp, grind =]
theorem coe_stabilizerLinearChar {n : ℕ} {Fq : Type*} [Field Fq] (e : AddChar Fq ℂ)
    (I : Finset (Fin n)) (hI : IsSparseSubset n I) (A : Fin n → Fq) (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0) (g : containerStabilizer Fq I) :
    ((stabilizerLinearChar e I hI A B hB g : ℂˣ) : ℂ) =
      (∏ i : Fin n, e (A i * alphaCoord g.1 i)) *
        (∏ j : Fin (n - 1), e (B j * betaCoord g.1 j)) := by
  dsimp only [stabilizerLinearChar, MonoidHom.coe_mk, OneHom.coe_mk]
  simp

/-- Since `alphaCoord g.1` vanishes on `sparseMinus I`, the `α`-product in `stabilizerLinearChar`
  restricts to `sparsePlus I`. -/
theorem coe_stabilizerLinearChar_eq_prod_sparsePlus {n : ℕ} {Fq : Type*} [Field Fq]
    (e : AddChar Fq ℂ) (I : Finset (Fin n)) (hI : IsSparseSubset n I) (A : Fin n → Fq)
    (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0) (g : containerStabilizer Fq I) :
    ((stabilizerLinearChar e I hI A B hB g : ℂˣ) : ℂ) =
      (∏ i ∈ sparsePlus I, e (A i * alphaCoord g.1 i)) *
        (∏ j : Fin (n - 1), e (B j * betaCoord g.1 j)) := by
  rw [coe_stabilizerLinearChar]; congr 1
  rw [← sparseMinus_union_sparsePlus I, Finset.prod_union (disjoint_sparseMinus_sparsePlus I)]
  have h1 : (∏ i ∈ sparseMinus I, e (A i * alphaCoord g.1 i)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [(mem_containerStabilizer_iff hI).mp g.2 i hi, mul_zero, e.map_zero_eq_one]
  rw [h1, one_mul]

private lemma exists_unique_mulShift_eq {Fq : Type*} [Field Fq] [Finite Fq] (e : AddChar Fq ℂ)
    (he : e ≠ 1) (φ : AddChar Fq ℂ) : ∃! c : Fq, e.mulShift c = φ := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  have hprim : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hinj : Function.Injective e.mulShift := AddChar.to_mulShift_inj_of_isPrimitive hprim
  suffices hex : ∃ c : Fq, e.mulShift c = φ by
    rcases hex with ⟨c, rfl⟩; exact ⟨c, rfl, fun _ hc' ↦ hinj hc'⟩
  by_contra hno; push Not at hno
  have hsum_zero : ∀ c : Fq, ∑ x : Fq, (φ * (e.mulShift c)⁻¹) x = 0 := fun c ↦
    AddChar.sum_eq_zero_of_ne_one fun h1 ↦ hno c (mul_inv_eq_one.mp h1).symm
  have h0 : (0 : ℂ) = ∑ c : Fq, ∑ x : Fq, φ x * e (c * (-x)) := by
    calc (0 : ℂ)
        = ∑ c : Fq, ∑ x : Fq, (φ * (e.mulShift c)⁻¹) x :=
          (Finset.sum_eq_zero fun c _ ↦ hsum_zero c).symm
      _ = ∑ c : Fq, ∑ x : Fq, φ x * e (c * (-x)) :=
          Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ by
            change φ x * (e.mulShift c) (-x) = φ x * e (c * (-x)); rw [AddChar.mulShift_apply]
  rw [Finset.sum_comm] at h0
  have hswap : (∑ x : Fq, ∑ c : Fq, φ x * e (c * (-x))) =
      ∑ x : Fq, φ x * ↑(if -x = 0 then Fintype.card Fq else 0) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, AddChar.sum_mulShift (-x) hprim]
  rw [hswap, Finset.sum_eq_single 0] at h0
  · simp only [neg_zero, ↓reduceIte, φ.map_zero_eq_one, one_mul] at h0
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero h0.symm
  · intro x _ hx0; simp [neg_ne_zero.mpr hx0]
  · exact fun h0mem ↦ absurd (Finset.mem_univ (0 : Fq)) h0mem

private lemma elem_zero_mem_stabilizer {n : ℕ} {Fq : Type*} [Field Fq] (I : Finset (Fin n))
    (hI : IsSparseSubset n I) (β : Fin (n - 1) → Fq) : elem 0 β ∈ containerStabilizer Fq I :=
  (mem_containerStabilizer_iff hI).mpr fun _ _ ↦ by simp

private lemma elem_single_mem_stabilizer {n : ℕ} {Fq : Type*} [Field Fq] {I : Finset (Fin n)}
    (hI : IsSparseSubset n I) {i : Fin n} (hi : i ∈ sparsePlus I) (t : Fq) :
    elem (Pi.single i t) 0 ∈ containerStabilizer Fq I :=
  (mem_containerStabilizer_iff hI).mpr fun k hk ↦ by
    rw [alphaCoord_elem, Pi.single_eq_of_ne]; rintro rfl; exact mem_sparsePlus_iff.mp hi hk

private lemma elem_single_mul {n : ℕ} {Fq : Type*} [CommRing Fq] (i : Fin n) (t₁ t₂ : Fq) :
    elem (Pi.single i t₁) (0 : Fin (n - 1) → Fq) * elem (Pi.single i t₂) 0 =
      elem (Pi.single i (t₁ + t₂)) 0 := by
  rw [elem_mul_elem, Pi.single_add]
  refine TwoDiagonalGroup.ext (by simp) (funext fun j ↦ ?_)
  simp only [betaCoord_elem, Pi.zero_apply, zero_add]
  by_cases hj : (⟨j.1, by omega⟩ : Fin n) = i
  · have hj1 : (⟨j.1 + 1, by omega⟩ : Fin n) ≠ i := by
      have hv : j.1 = i.1 := congrArg Fin.val hj
      exact Fin.ne_of_val_ne (by dsimp; omega)
    rw [Pi.single_eq_of_ne hj1, mul_zero]
  · rw [Pi.single_eq_of_ne hj, zero_mul]

private lemma coe_stabilizerLinearChar_zero_single {n : ℕ} {Fq : Type*} [Field Fq]
    (e : AddChar Fq ℂ) (I : Finset (Fin n)) (hI : IsSparseSubset n I) (A : Fin n → Fq)
    (B : Fin (n - 1) → Fq) (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0)
    (j : Fin (n - 1)) (t : Fq) :
    ((stabilizerLinearChar e I hI A B hB
      ⟨elem 0 (Pi.single j t), elem_zero_mem_stabilizer I hI _⟩ : ℂˣ) : ℂ) = e (B j * t) := by
  rw [coe_stabilizerLinearChar]
  have h1 : (∏ i : Fin n, e (A i * alphaCoord (elem 0 (Pi.single j t)) i)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp
  rw [h1, one_mul, Finset.prod_eq_single j]
  · simp
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private lemma coe_stabilizerLinearChar_single_zero {n : ℕ} {Fq : Type*} [Field Fq]
    (e : AddChar Fq ℂ) (I : Finset (Fin n)) (hI : IsSparseSubset n I) (A : Fin n → Fq)
    (B : Fin (n - 1) → Fq) (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0)
    {i : Fin n} (hi : i ∈ sparsePlus I) (t : Fq) :
    ((stabilizerLinearChar e I hI A B hB
      ⟨elem (Pi.single i t) 0, elem_single_mem_stabilizer hI hi t⟩ : ℂˣ) : ℂ) = e (A i * t) := by
  rw [coe_stabilizerLinearChar]
  have h2 : (∏ j : Fin (n - 1), e (B j * betaCoord (elem (Pi.single i t) 0) j)) = 1 :=
    Finset.prod_eq_one fun j _ ↦ by simp
  rw [h2, mul_one, Finset.prod_eq_single i]
  · simp
  · intro k _ hki; simp [Pi.single_eq_of_ne hki]
  · exact fun hi' ↦ absurd (Finset.mem_univ i) hi'

/-- Every linear character `χ : containerStabilizer Fq I →* ℂˣ` is of the form
  `stabilizerLinearChar e I hI A B hB` for coefficients `(A, B)` satisfying
  `IsValidStabilizerCharCoeff I A B` whenever `e ≠ 1`. -/
theorem stabilizerLinearChar_surjective {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    (e : AddChar Fq ℂ) (he : e ≠ 1) (I : Finset (Fin n)) (hI : IsSparseSubset n I)
    (χ : containerStabilizer Fq I →* ℂˣ) :
    ∃ (A : Fin n → Fq) (B : Fin (n - 1) → Fq) (hAB : IsValidStabilizerCharCoeff I A B),
      stabilizerLinearChar e I hI A B hAB.2 = χ := by
  classical
  have hprim : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hinj : Function.Injective e.mulShift := AddChar.to_mulShift_inj_of_isPrimitive hprim
  let eB (j : Fin (n - 1)) (t : Fq) : containerStabilizer Fq I :=
    ⟨elem 0 (Pi.single j t), elem_zero_mem_stabilizer I hI _⟩
  let φB (j : Fin (n - 1)) : AddChar Fq ℂ :=
    { toFun := fun t ↦ (χ (eB j t) : ℂ)
      map_zero_eq_one' := by
        have h0 : eB j 0 = 1 := Subtype.ext (by simp [eB, Pi.single_zero])
        rw [h0, map_one, Units.val_one]
      map_add_eq_mul' := fun t₁ t₂ ↦ by
        have hm : eB j (t₁ + t₂) = eB j t₁ * eB j t₂ := Subtype.ext <| by
          simp only [eB, Subgroup.coe_mul, elem_mul_elem, Pi.single_add]
          exact TwoDiagonalGroup.ext (by simp) (funext fun k ↦ by simp)
        rw [hm, map_mul, Units.val_mul] }
  let B : Fin (n - 1) → Fq := fun j ↦ (exists_unique_mulShift_eq e he (φB j)).choose
  have hB_spec : ∀ (j : Fin (n - 1)) (t : Fq), (χ (eB j t) : ℂ) = e (B j * t) := fun j t ↦
    (DFunLike.congr_fun (exists_unique_mulShift_eq e he (φB j)).choose_spec.1 t).symm
  have hcomm_ker : ⁅containerStabilizer Fq I, containerStabilizer Fq I⁆ ≤
      χ.ker.map (containerStabilizer Fq I).subtype := by
    rw [Subgroup.commutator_le]; intro g₁ hg₁ g₂ hg₂
    let s₁ : containerStabilizer Fq I := ⟨g₁, hg₁⟩; let s₂ : containerStabilizer Fq I := ⟨g₂, hg₂⟩
    refine ⟨⁅s₁, s₂⁆, ?_, rfl⟩; change χ ⁅s₁, s₂⁆ = 1; rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.mpr (mul_comm _ _)
  have hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0 := by
    intro j hj0 hj1; apply hinj; ext t
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply, zero_mul, e.map_zero_eq_one, ← hB_spec j t]
    have hmem : elem (0 : Fin n → Fq) (Pi.single j t) ∈
        ⁅containerStabilizer Fq I, containerStabilizer Fq I⁆ := by
      rw [mem_commutator_containerStabilizer_iff hI]; refine ⟨alphaCoord_elem _ _, fun k hk ↦ ?_⟩
      rw [betaCoord_elem] at hk
      have hkj : k = j := by by_contra hne; exact hk (by simp [Pi.single_eq_of_ne hne])
      subst hkj; exact ⟨hj0, hj1⟩
    rcases hcomm_ker hmem with ⟨s, hs, hse⟩
    rw [← (Subtype.ext hse : s = eB j t), MonoidHom.mem_ker.mp hs, Units.val_one]
  let eA (i : Fin n) (hi : i ∈ sparsePlus I) (t : Fq) : containerStabilizer Fq I :=
    ⟨elem (Pi.single i t) 0, elem_single_mem_stabilizer hI hi t⟩
  let φA (i : Fin n) (hi : i ∈ sparsePlus I) : AddChar Fq ℂ :=
    { toFun := fun t ↦ (χ (eA i hi t) : ℂ)
      map_zero_eq_one' := by
        have h0 : eA i hi 0 = 1 := Subtype.ext (by simp [eA, Pi.single_zero])
        rw [h0, map_one, Units.val_one]
      map_add_eq_mul' := fun t₁ t₂ ↦ by
        have hm : eA i hi (t₁ + t₂) = eA i hi t₁ * eA i hi t₂ :=
          Subtype.ext (by simp only [eA, Subgroup.coe_mul, elem_single_mul])
        rw [hm, map_mul, Units.val_mul] }
  let A : Fin n → Fq := fun i ↦
    if hi : i ∈ sparsePlus I then (exists_unique_mulShift_eq e he (φA i hi)).choose else 0
  have hA : ∀ i ∈ sparseMinus I, A i = 0 := fun i hi ↦
    dite_eq_right (fun hp ↦ mem_sparsePlus_iff.mp hp hi)
  have hA_spec : ∀ (i : Fin n) (hi : i ∈ sparsePlus I) (t : Fq),
      (χ ⟨elem (Pi.single i t) 0, elem_single_mem_stabilizer hI hi t⟩ : ℂ) = e (A i * t) := by
    intro i hi t; have hAi : A i = _ := dite_eq_left hi; rw [hAi]
    exact (DFunLike.congr_fun (exists_unique_mulShift_eq e he (φA i hi)).choose_spec.1 t).symm
  refine ⟨A, B, ⟨hA, hB⟩, ?_⟩
  let χ₀ := stabilizerLinearChar e I hI A B hB
  have hag_B : ∀ (j : Fin (n - 1)) (t : Fq),
      χ₀ ⟨elem 0 (Pi.single j t), elem_zero_mem_stabilizer I hI _⟩ =
        χ ⟨elem 0 (Pi.single j t), elem_zero_mem_stabilizer I hI _⟩ := fun j t ↦
    Units.ext ((coe_stabilizerLinearChar_zero_single e I hI A B hB j t).trans (hB_spec j t).symm)
  have hag_A : ∀ (i : Fin n) (hi : i ∈ sparsePlus I) (t : Fq),
      χ₀ ⟨elem (Pi.single i t) 0, elem_single_mem_stabilizer hI hi t⟩ =
        χ ⟨elem (Pi.single i t) 0, elem_single_mem_stabilizer hI hi t⟩ := fun i hi t ↦
    Units.ext ((coe_stabilizerLinearChar_single_zero e I hI A B hB hi t).trans
      (hA_spec i hi t).symm)
  have hag_zero_elem : ∀ β : Fin (n - 1) → Fq,
      χ₀ ⟨elem 0 β, elem_zero_mem_stabilizer I hI β⟩ =
        χ ⟨elem 0 β, elem_zero_mem_stabilizer I hI β⟩ := by
    intro β
    have hsum : ∀ s : Finset (Fin (n - 1)),
        χ₀ ⟨elem 0 (∑ j ∈ s, Pi.single j (β j)), elem_zero_mem_stabilizer I hI _⟩ =
          χ ⟨elem 0 (∑ j ∈ s, Pi.single j (β j)), elem_zero_mem_stabilizer I hI _⟩ := by
      intro s; induction s using Finset.induction_on with
      | empty =>
          have h1 : (⟨elem 0 (∑ j ∈ (∅ : Finset (Fin (n - 1))), Pi.single j (β j)),
              elem_zero_mem_stabilizer I hI _⟩ : containerStabilizer Fq I) = 1 :=
            Subtype.ext (by simp)
          rw [h1, map_one, map_one]
      | insert j s hjs ih =>
          have hmul : (⟨elem 0 (∑ k ∈ insert j s, Pi.single k (β k)),
                elem_zero_mem_stabilizer I hI _⟩ : containerStabilizer Fq I) =
              ⟨elem 0 (Pi.single j (β j)), elem_zero_mem_stabilizer I hI _⟩ *
                ⟨elem 0 (∑ k ∈ s, Pi.single k (β k)), elem_zero_mem_stabilizer I hI _⟩ :=
            Subtype.ext (by
              rw [Finset.sum_insert hjs, Subgroup.coe_mul, elem_mul_elem]
              exact TwoDiagonalGroup.ext (by simp) (funext fun k ↦ by simp))
          rw [hmul, map_mul, map_mul, hag_B j (β j), ih]
    have hβ : (∑ j ∈ Finset.univ, Pi.single j (β j)) = β := by ext; simp
    simpa [hβ] using hsum Finset.univ
  refine MonoidHom.ext fun g ↦ ?_
  have hprod_A : ∃ u : containerStabilizer Fq I, alphaCoord u.1 = alphaCoord g.1 ∧ χ₀ u = χ u := by
    suffices hsub : ∀ (s : Finset (Fin n)) (_ : s ⊆ sparsePlus I),
        ∃ u : containerStabilizer Fq I,
          (∀ i : Fin n, alphaCoord u.1 i = if i ∈ s then alphaCoord g.1 i else 0) ∧ χ₀ u = χ u by
      obtain ⟨u, huα, huχ⟩ := hsub (sparsePlus I) Finset.Subset.rfl
      refine ⟨u, funext fun i ↦ ?_, huχ⟩; rw [huα i]
      by_cases hi : i ∈ sparsePlus I
      · simp [hi]
      · simp [hi, ((mem_containerStabilizer_iff hI).mp g.2 i
          (not_not.mp (mem_sparsePlus_iff.not.mp hi))).symm]
    intro s hs; induction s using Finset.induction_on with
    | empty => exact ⟨1, fun _ ↦ by simp, by simp⟩
    | insert i s his ih =>
        have hi : i ∈ sparsePlus I := hs (Finset.mem_insert_self i s)
        obtain ⟨u, huα, huχ⟩ := ih (Finset.Subset.trans (Finset.subset_insert i s) hs)
        let w : containerStabilizer Fq I :=
          ⟨elem (Pi.single i (alphaCoord g.1 i)) 0, elem_single_mem_stabilizer hI hi _⟩
        refine ⟨w * u, fun k ↦ ?_, by rw [map_mul, map_mul, hag_A i hi _, huχ]⟩
        rw [Subgroup.coe_mul, alphaCoord_mul, Pi.add_apply, alphaCoord_elem, huα k]
        by_cases hki : k = i
        · subst hki; simp [his]
        · rw [Pi.single_eq_of_ne hki, zero_add]; simp [hki]
  obtain ⟨u, huα, huχ⟩ := hprod_A
  let v : containerStabilizer Fq I := u⁻¹ * g
  have hvα : alphaCoord v.1 = 0 := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, alphaCoord_mul, alphaCoord_inv, huα, neg_add_cancel]
  have hv_eq : v = ⟨elem 0 (betaCoord v.1), elem_zero_mem_stabilizer I hI _⟩ :=
    Subtype.ext (by conv_lhs => rw [← elem_alphaCoord_betaCoord v.1, hvα])
  have hvχ : χ₀ v = χ v := by rw [hv_eq]; exact hag_zero_elem (betaCoord v.1)
  have hg_uv : g = u * v := by simp [v]
  calc χ₀ g = χ₀ (u * v) := congrArg χ₀ hg_uv
    _ = χ₀ u * χ₀ v := map_mul χ₀ u v
    _ = χ u * χ v := by rw [huχ, hvχ]
    _ = χ g := (map_mul χ u v).symm.trans (congrArg χ hg_uv.symm)

/-- For `e ≠ 1`, `stabilizerLinearChar` defines a bijection from valid coefficient pairs `(A, B)`
  onto `containerStabilizer Fq I →* ℂˣ`. -/
theorem stabilizerLinearChar_bijective {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    (e : AddChar Fq ℂ) (he : e ≠ 1) (I : Finset (Fin n)) (hI : IsSparseSubset n I) :
    Function.Bijective
      (fun p : {p : (Fin n → Fq) × (Fin (n - 1) → Fq) // IsValidStabilizerCharCoeff I p.1 p.2} ↦
        stabilizerLinearChar e I hI p.1.1 p.1.2 p.2.2) := by
  have hprim : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hinj : Function.Injective e.mulShift := AddChar.to_mulShift_inj_of_isPrimitive hprim
  refine ⟨fun ⟨⟨A₁, B₁⟩, hA₁, hB₁⟩ ⟨⟨A₂, B₂⟩, hA₂, hB₂⟩ heq ↦ ?_, fun χ ↦ ?_⟩
  · refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))
    · by_cases hi : i ∈ sparseMinus I
      · rw [hA₁ i hi, hA₂ i hi]
      · have hp : i ∈ sparsePlus I := mem_sparsePlus_iff.mpr hi
        apply hinj; ext t
        have hval := congrArg (fun ψ : containerStabilizer Fq I →* ℂˣ ↦
          (ψ ⟨elem (Pi.single i t) 0, elem_single_mem_stabilizer hI hp t⟩ : ℂ)) heq
        simpa [AddChar.mulShift_apply, coe_stabilizerLinearChar_single_zero e I hI _ _ _ hp t]
          using hval
    · apply hinj; ext t
      have hval := congrArg (fun ψ : containerStabilizer Fq I →* ℂˣ ↦
        (ψ ⟨elem 0 (Pi.single j t), elem_zero_mem_stabilizer I hI _⟩ : ℂ)) heq
      simpa [AddChar.mulShift_apply, coe_stabilizerLinearChar_zero_single e I hI _ _ _ j t]
        using hval
  · obtain ⟨A, B, hAB, hχ⟩ := stabilizerLinearChar_surjective e he I hI χ
    exact ⟨⟨(A, B), hAB⟩, hχ⟩

/-- Equivalence between valid coefficient pairs `(A, B)` and linear characters
  `containerStabilizer Fq I →* ℂˣ` for `e ≠ 1`. -/
noncomputable def stabilizerLinearCharEquiv {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    (e : AddChar Fq ℂ) (he : e ≠ 1) (I : Finset (Fin n)) (hI : IsSparseSubset n I) :
    {p : (Fin n → Fq) × (Fin (n - 1) → Fq) // IsValidStabilizerCharCoeff I p.1 p.2} ≃
      (containerStabilizer Fq I →* ℂˣ) :=
  Equiv.ofBijective _ (stabilizerLinearChar_bijective e he I hI)

@[simp]
theorem stabilizerLinearCharEquiv_apply {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    (e : AddChar Fq ℂ) (he : e ≠ 1) (I : Finset (Fin n)) (hI : IsSparseSubset n I)
    (p : {p : (Fin n → Fq) × (Fin (n - 1) → Fq) // IsValidStabilizerCharCoeff I p.1 p.2}) :
    stabilizerLinearCharEquiv e he I hI p = stabilizerLinearChar e I hI p.1.1 p.1.2 p.2.2 := by
  rfl

/-- Finite-dimensional representation of `TwoDiagonalGroup n Fq` induced from the `1`-dimensional
  representation of `containerStabilizer Fq I` with character
  `stabilizerLinearChar e I hI A B hB`. -/
noncomputable def indStabilizerFDRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (e : AddChar Fq ℂ) (I : Finset (Fin n)) (hI : IsSparseSubset n I)
    (A : Fin n → Fq) (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0) :
    FDRep ℂ (TwoDiagonalGroup n Fq) :=
  TauCeti.indFDRep (FDRep.ofLinearCharacter (stabilizerLinearChar e I hI A B hB))

/-- Unfolding identity for `indStabilizerFDRep`. -/
theorem indStabilizerFDRep_def {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (e : AddChar Fq ℂ) (I : Finset (Fin n)) (hI : IsSparseSubset n I)
    (A : Fin n → Fq) (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0) :
    indStabilizerFDRep e I hI A B hB =
      TauCeti.indFDRep (FDRep.ofLinearCharacter (stabilizerLinearChar e I hI A B hB)) := by rfl

/-- The induced representation `indStabilizerFDRep` has dimension `|Fq|^{|I⁻|}`. -/
@[simp]
theorem finrank_indStabilizerFDRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (e : AddChar Fq ℂ) (I : Finset (Fin n)) (hI : IsSparseSubset n I)
    (A : Fin n → Fq) (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0) :
    Module.finrank ℂ (indStabilizerFDRep e I hI A B hB) =
      Fintype.card Fq ^ (sparseMinus I).card := by
  rw [indStabilizerFDRep_def, TauCeti.finrank_indFDRep_ofLinearCharacter]
  have hG : Nat.card (TwoDiagonalGroup n Fq) = Fintype.card Fq ^ (n - 1 + n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (elemEquiv n Fq).symm, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, mul_comm]
  have hS := card_containerStabilizer Fq hI
  have hlag := Subgroup.index_mul_card (containerStabilizer Fq I)
  have hsum := card_sparseMinus_add_card_sparsePlus I
  have hexp : n - 1 + n = (sparseMinus I).card + (n - 1 + (sparsePlus I).card) := by omega
  rw [hG, hS, hexp, Nat.pow_add (Fintype.card Fq) (sparseMinus I).card] at hlag
  exact Nat.mul_right_cancel (pow_pos (Fintype.card_pos (α := Fq)) _) hlag

/-- Support condition for the character of `indStabilizerFDRep` at `g(α; β)`: for every `j ∈ I⁻`,
  `α_j = 0` and `B_{j-1} α_{j-1} = B_j α_{j+1}` (with boundary terms interpreted as `0`). -/
@[expose] def stabilizerAdjCondition {n : ℕ} {Fq : Type*} [CommRing Fq] (I : Finset (Fin n))
    (B : Fin (n - 1) → Fq) (α : Fin n → Fq) : Prop :=
  (∀ j ∈ sparseMinus I, α j = 0) ∧
    ∀ j ∈ sparseMinus I,
      (if h1 : 0 < j.1 then B ⟨j.1 - 1, by omega⟩ * α ⟨j.1 - 1, by omega⟩ else 0) =
        (if h2 : j.1 + 1 < n then B ⟨j.1, by omega⟩ * α ⟨j.1 + 1, h2⟩ else 0)

/-- Unfolding identity for `stabilizerAdjCondition`. -/
theorem stabilizerAdjCondition_def {n : ℕ} {Fq : Type*} [CommRing Fq] (I : Finset (Fin n))
    (B : Fin (n - 1) → Fq) (α : Fin n → Fq) : stabilizerAdjCondition I B α ↔
      (∀ j ∈ sparseMinus I, α j = 0) ∧
        ∀ j ∈ sparseMinus I,
          (if h1 : 0 < j.1 then B ⟨j.1 - 1, by omega⟩ * α ⟨j.1 - 1, by omega⟩ else 0) =
            (if h2 : j.1 + 1 < n then B ⟨j.1, by omega⟩ * α ⟨j.1 + 1, h2⟩ else 0) := Iff.rfl

noncomputable instance instDecidableStabilizerAdjCondition {n : ℕ} {Fq : Type*} [CommRing Fq]
    (I : Finset (Fin n)) (B : Fin (n - 1) → Fq) (α : Fin n → Fq) :
    Decidable (stabilizerAdjCondition I B α) :=
  Classical.propDecidable _

@[simp]
theorem stabilizerAdjCondition_zero {n : ℕ} {Fq : Type*} [CommRing Fq] (I : Finset (Fin n))
    (B : Fin (n - 1) → Fq) : stabilizerAdjCondition I B (0 : Fin n → Fq) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ by split_ifs <;> simp⟩

private lemma addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M] (e : AddChar A M)
    (s : Finset ι) (f : ι → A) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => rw [Finset.sum_insert his, Finset.prod_insert his, e.map_add_eq_mul, ih]

private def conjShiftCoeff {n : ℕ} {Fq : Type*} [CommRing Fq] (B : Fin (n - 1) → Fq)
    (a : Fin n → Fq) (j : Fin n) : Fq :=
  (if h1 : 0 < j.1 then B ⟨j.1 - 1, by omega⟩ * a ⟨j.1 - 1, by omega⟩ else 0) -
    (if h2 : j.1 + 1 < n then B ⟨j.1, by omega⟩ * a ⟨j.1 + 1, h2⟩ else 0)

private lemma sum_conjShift_eq {n : ℕ} {Fq : Type*} [CommRing Fq] (B : Fin (n - 1) → Fq)
    (a α' : Fin n → Fq) : (∑ k : Fin (n - 1), (B k * a ⟨k.1, by omega⟩ * α' ⟨k.1 + 1, by omega⟩ -
      B k * a ⟨k.1 + 1, by omega⟩ * α' ⟨k.1, by omega⟩)) =
      ∑ j : Fin n, conjShiftCoeff B a j * α' j := by
  rw [Finset.sum_sub_distrib]
  have hleft : (∑ k : Fin (n - 1), B k * a ⟨k.1, by omega⟩ * α' ⟨k.1 + 1, by omega⟩) = ∑ j : Fin n,
        (if h1 : 0 < j.1 then B ⟨j.1 - 1, by omega⟩ * a ⟨j.1 - 1, by omega⟩ else 0) * α' j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ 0 < j.1)]
    have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ 0 < j.1),
        (if h1 : 0 < j.1 then B ⟨j.1 - 1, by omega⟩ * a ⟨j.1 - 1, by omega⟩ else 0) * α' j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun (k : Fin (n - 1)) _ ↦ (⟨k.1 + 1, by omega⟩ : Fin n))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
      (fun j hj ↦ ⟨⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩) fun k _ ↦ ?_
    have hpos : 0 < k.1 + 1 := by omega
    simp only [hpos, ↓reduceDIte]; rfl
  have hright : (∑ k : Fin (n - 1), B k * a ⟨k.1 + 1, by omega⟩ * α' ⟨k.1, by omega⟩) = ∑ j : Fin n,
        (if h2 : j.1 + 1 < n then B ⟨j.1, by omega⟩ * a ⟨j.1 + 1, h2⟩ else 0) * α' j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 + 1 < n)]
    have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 + 1 < n),
        (if h2 : j.1 + 1 < n then B ⟨j.1, by omega⟩ * a ⟨j.1 + 1, h2⟩ else 0) * α' j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun (k : Fin (n - 1)) _ ↦ (⟨k.1, by omega⟩ : Fin n))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
        Fin.ext rfl⟩) fun k _ ↦ ?_
    have hlt : k.1 + 1 < n := by omega
    simp [hlt]
  rw [hleft, hright, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [conjShiftCoeff]; ring

private lemma conjShiftCoeff_eq_zero_of_mem_sparsePlus {n : ℕ} {Fq : Type*} [CommRing Fq]
    (I : Finset (Fin n)) (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0)
    (a : Fin n → Fq) (ha : ∀ i ∈ sparseMinus I, a i = 0) {j : Fin n} (hj : j ∈ sparsePlus I) :
    conjShiftCoeff B a j = 0 := by
  dsimp only [conjShiftCoeff]
  have h1 : (if h1 : 0 < j.1 then B ⟨j.1 - 1, by omega⟩ * a ⟨j.1 - 1, by omega⟩ else 0) = 0 := by
    split_ifs with hpos
    · by_cases hm : (⟨j.1 - 1, by omega⟩ : Fin n) ∈ sparseMinus I
      · rw [ha _ hm, mul_zero]
      · have hp1 : (⟨(⟨j.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = j :=
          Fin.ext (by dsimp; omega)
        rw [hB ⟨j.1 - 1, by omega⟩ (mem_sparsePlus_iff.mpr hm) (hp1 ▸ hj), zero_mul]
    · rfl
  have h2 : (if h2 : j.1 + 1 < n then B ⟨j.1, by omega⟩ * a ⟨j.1 + 1, h2⟩ else 0) = 0 := by
    split_ifs with hlt
    · by_cases hm : (⟨j.1 + 1, hlt⟩ : Fin n) ∈ sparseMinus I
      · rw [ha _ hm, mul_zero]
      · rw [hB ⟨j.1, by omega⟩ hj (mem_sparsePlus_iff.mpr hm), zero_mul]
    · rfl
  rw [h1, h2, sub_zero]

/-- **Frobenius Induced Character Formula**: for any nontrivial additive character
  `e : AddChar Fq ℂ` (`e ≠ 1`) and sparse `I ⊆ Fin n`, the character of `indStabilizerFDRep` at
  `g ∈ TwoDiagonalGroup n Fq` equals `|Fq|^{|I⁻|} · χ(g)` if
  `stabilizerAdjCondition I B (alphaCoord g)` holds and `0` otherwise. -/
theorem character_indStabilizerFDRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (e : AddChar Fq ℂ) (he : e ≠ 1) (I : Finset (Fin n)) (hI : IsSparseSubset n I)
    (A : Fin n → Fq) (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0) (g : TwoDiagonalGroup n Fq) :
    (indStabilizerFDRep e I hI A B hB).character g =
      if stabilizerAdjCondition I B (alphaCoord g) then
        (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
          ((∏ i ∈ sparsePlus I, e (A i * alphaCoord g i)) *
            (∏ j : Fin (n - 1), e (B j * betaCoord g j)))
      else 0 := by
  classical
  let S := containerStabilizer Fq I
  let χ := stabilizerLinearChar e I hI A B hB
  by_cases hg : g ∈ S
  · have ha : ∀ j ∈ sparseMinus I, alphaCoord g j = 0 := (mem_containerStabilizer_iff hI).mp hg
    have hS_unit : IsUnit (Nat.card S : ℂ) :=
      IsUnit.mk0 _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [indStabilizerFDRep_def, TauCeti.character_ind hS_unit]
    have hconj_mem : ∀ x : TwoDiagonalGroup n Fq, x⁻¹ * g * x ∈ S := fun x ↦ by
      simpa using (instNormalContainerStabilizer Fq I).conj_mem g hg x⁻¹
    have hsum1 : (∑ x : TwoDiagonalGroup n Fq,
          if hx : x⁻¹ * g * x ∈ S then (FDRep.ofLinearCharacter χ).character ⟨x⁻¹ * g * x, hx⟩
          else 0) = ∑ p : (Fin n → Fq) × (Fin (n - 1) → Fq),
          ((χ ⟨(elem p.1 p.2)⁻¹ * g * elem p.1 p.2, hconj_mem (elem p.1 p.2)⟩ : ℂˣ) : ℂ) :=
      (Fintype.sum_equiv (elemEquiv n Fq)
        (fun p : (Fin n → Fq) × (Fin (n - 1) → Fq) ↦
          ((χ ⟨(elem p.1 p.2)⁻¹ * g * elem p.1 p.2, hconj_mem (elem p.1 p.2)⟩ : ℂˣ) : ℂ))
        (fun x : TwoDiagonalGroup n Fq ↦ if hx : x⁻¹ * g * x ∈ S then
          (FDRep.ofLinearCharacter χ).character ⟨x⁻¹ * g * x, hx⟩ else 0) fun p ↦ by
          rw [elemEquiv_apply, dite_eq_left (hconj_mem (elem p.1 p.2)),
            FDRep.char_ofLinearCharacter]).symm
    rw [hsum1]
    have hterm : ∀ (α' : Fin n → Fq) (β' : Fin (n - 1) → Fq),
        ((χ ⟨(elem α' β')⁻¹ * g * elem α' β', hconj_mem (elem α' β')⟩ : ℂˣ) : ℂ) =
          ((∏ i ∈ sparsePlus I, e (A i * alphaCoord g i)) *
            (∏ j : Fin (n - 1), e (B j * betaCoord g j))) *
            ∏ j : sparseMinus I, e (conjShiftCoeff B (alphaCoord g) j.1 * α' j.1) := by
      intro α' β'; rw [coe_stabilizerLinearChar_eq_prod_sparsePlus]
      have hconj : (elem α' β')⁻¹ * g * elem α' β' = elem (alphaCoord g) (fun k ↦ betaCoord g k +
            alphaCoord g ⟨k.1, by omega⟩ * α' ⟨k.1 + 1, by omega⟩ -
              alphaCoord g ⟨k.1 + 1, by omega⟩ * α' ⟨k.1, by omega⟩) := by
        conv_lhs => rw [← elem_alphaCoord_betaCoord g]
        exact elem_conj_elem (alphaCoord g) α' (betaCoord g) β'
      simp only [hconj, alphaCoord_elem, betaCoord_elem]
      have hβ_split : (∏ k : Fin (n - 1), e (B k * (betaCoord g k +
              alphaCoord g ⟨k.1, by omega⟩ * α' ⟨k.1 + 1, by omega⟩ -
                alphaCoord g ⟨k.1 + 1, by omega⟩ * α' ⟨k.1, by omega⟩))) =
            (∏ k : Fin (n - 1), e (B k * betaCoord g k)) *
              e (∑ k : Fin (n - 1), (B k * alphaCoord g ⟨k.1, by omega⟩ * α' ⟨k.1 + 1, by omega⟩ -
                B k * alphaCoord g ⟨k.1 + 1, by omega⟩ * α' ⟨k.1, by omega⟩)) := by
        rw [addChar_map_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [← e.map_add_eq_mul]; congr 1; ring
      rw [hβ_split, sum_conjShift_eq, ← sparseMinus_union_sparsePlus I,
        Finset.sum_union (disjoint_sparseMinus_sparsePlus I)]
      have hplus0 : (∑ j ∈ sparsePlus I, conjShiftCoeff B (alphaCoord g) j * α' j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [conjShiftCoeff_eq_zero_of_mem_sparsePlus I B hB (alphaCoord g) ha hj, zero_mul]
      rw [hplus0, add_zero, addChar_map_sum, ← Finset.prod_coe_sort (sparseMinus I), mul_assoc]
    simp_rw [Fintype.sum_prod_type, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
    have hpull_β : (∑ α' : Fin n → Fq, (Fintype.card Fq ^ (n - 1)) •
          (((∏ i ∈ sparsePlus I, e (A i * alphaCoord g i)) *
            (∏ j : Fin (n - 1), e (B j * betaCoord g j))) *
            ∏ j : sparseMinus I, e (conjShiftCoeff B (alphaCoord g) j.1 * α' j.1))) =
        ((Fintype.card Fq : ℂ) ^ (n - 1) * ((∏ i ∈ sparsePlus I, e (A i * alphaCoord g i)) *
            (∏ j : Fin (n - 1), e (B j * betaCoord g j)))) *
          ∑ α' : Fin n → Fq,
            ∏ j : sparseMinus I, e (conjShiftCoeff B (alphaCoord g) j.1 * α' j.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α' _ ↦ ?_
      rw [nsmul_eq_mul, Nat.cast_pow]; ring
    rw [hpull_β]
    let eSplit := Equiv.piEquivPiSubtypeProd (fun i : Fin n ↦ i ∈ sparseMinus I) (fun _ ↦ Fq)
    have hsplit_α : (∑ α' : Fin n → Fq,
          ∏ j : sparseMinus I, e (conjShiftCoeff B (alphaCoord g) j.1 * α' j.1)) =
        (Fintype.card Fq : ℂ) ^ (sparsePlus I).card *
          ∏ j : sparseMinus I, ∑ y : Fq, e (y * conjShiftCoeff B (alphaCoord g) j.1) := by
      have hev : (∑ α' : Fin n → Fq,
            ∏ j : sparseMinus I, e (conjShiftCoeff B (alphaCoord g) j.1 * α' j.1)) =
          ∑ uv : (sparseMinus I → Fq) × ({i : Fin n // i ∉ sparseMinus I} → Fq),
            ∏ j : sparseMinus I, e (conjShiftCoeff B (alphaCoord g) j.1 * eSplit.symm uv j.1) :=
        Fintype.sum_equiv eSplit
          (fun α' : Fin n → Fq ↦
            ∏ j : sparseMinus I, e (conjShiftCoeff B (alphaCoord g) j.1 * α' j.1))
          (fun uv : (sparseMinus I → Fq) × ({i : Fin n // i ∉ sparseMinus I} → Fq) ↦
            ∏ j : sparseMinus I, e (conjShiftCoeff B (alphaCoord g) j.1 * eSplit.symm uv j.1))
          fun _ ↦ by rw [Equiv.symm_apply_apply]
      rw [hev, Fintype.sum_prod_type]
      have hconst_plus : ∀ u : sparseMinus I → Fq, (∑ _v : {i : Fin n // i ∉ sparseMinus I} → Fq,
            ∏ j : sparseMinus I,
              e (conjShiftCoeff B (alphaCoord g) j.1 * eSplit.symm (u, _v) j.1)) =
          (Fintype.card Fq : ℂ) ^ (sparsePlus I).card *
            ∏ j : sparseMinus I, e (u j * conjShiftCoeff B (alphaCoord g) j.1) := by
        intro u
        have hcard_compl : Fintype.card ({i : Fin n // i ∉ sparseMinus I} → Fq) =
            Fintype.card Fq ^ (sparsePlus I).card := by
          rw [Fintype.card_fun]; congr 1; rw [← Fintype.card_coe (sparsePlus I)]
          exact Fintype.card_congr
            (Equiv.subtypeEquivRight fun (i : Fin n) ↦ mem_sparsePlus_iff.symm)
        have heq_inner : ∀ _v : {i : Fin n // i ∉ sparseMinus I} → Fq,
            (∏ j : sparseMinus I,
              e (conjShiftCoeff B (alphaCoord g) j.1 * eSplit.symm (u, _v) j.1)) =
              ∏ j : sparseMinus I, e (u j * conjShiftCoeff B (alphaCoord g) j.1) := fun _ ↦
          Finset.prod_congr rfl fun j _ ↦ by
            simp [eSplit, Equiv.piEquivPiSubtypeProd_symm_apply, j.2, mul_comm]
        simp_rw [heq_inner, Finset.sum_const, Finset.card_univ, hcard_compl, nsmul_eq_mul,
          Nat.cast_pow]
      simp_rw [hconst_plus, ← Finset.mul_sum]; congr 1
      exact (Fintype.prod_sum fun (j : sparseMinus I) (y : Fq) ↦
        e (y * conjShiftCoeff B (alphaCoord g) j.1)).symm
    rw [hsplit_α]
    have hcardS : (Nat.card S : ℂ) =
        (Fintype.card Fq : ℂ) ^ (n - 1) * (Fintype.card Fq : ℂ) ^ (sparsePlus I).card := by
      rw [card_containerStabilizer Fq hI, Nat.cast_pow, pow_add]
    have hq_ne : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hcancel : (Nat.card S : ℂ)⁻¹ * (((Fintype.card Fq : ℂ) ^ (n - 1) *
          ((∏ i ∈ sparsePlus I, e (A i * alphaCoord g i)) *
            (∏ j : Fin (n - 1), e (B j * betaCoord g j)))) *
          ((Fintype.card Fq : ℂ) ^ (sparsePlus I).card *
            ∏ j : sparseMinus I, ∑ y : Fq, e (y * conjShiftCoeff B (alphaCoord g) j.1))) =
        ((∏ i ∈ sparsePlus I, e (A i * alphaCoord g i)) *
          (∏ j : Fin (n - 1), e (B j * betaCoord g j))) *
          ∏ j : sparseMinus I, ∑ y : Fq, e (y * conjShiftCoeff B (alphaCoord g) j.1) := by
      calc (Nat.card S : ℂ)⁻¹ * _ = ((Nat.card S : ℂ)⁻¹ * (Nat.card S : ℂ)) *
            (((∏ i ∈ sparsePlus I, e (A i * alphaCoord g i)) *
              (∏ j : Fin (n - 1), e (B j * betaCoord g j))) *
              ∏ j : sparseMinus I, ∑ y : Fq, e (y * conjShiftCoeff B (alphaCoord g) j.1)) := by
            rw [hcardS]; ring
        _ = _ := by rw [inv_mul_cancel₀ hq_ne, one_mul]
    rw [hcancel]
    have hprim : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
    simp_rw [AddChar.sum_mulShift _ hprim, Nat.cast_ite, Nat.cast_zero]
    by_cases hadj : stabilizerAdjCondition I B (alphaCoord g)
    · rw [ite_eq_left hadj]
      have hall : ∀ j : sparseMinus I,
          (if conjShiftCoeff B (alphaCoord g) j.1 = 0 then (Fintype.card Fq : ℂ) else 0) =
            (Fintype.card Fq : ℂ) := fun j ↦ ite_eq_left (sub_eq_zero.mpr (hadj.2 j.1 j.2))
      simp_rw [hall, Finset.prod_const, Finset.card_univ, Fintype.card_coe]; ring
    · rw [ite_eq_right hadj]; rw [stabilizerAdjCondition_def, not_and] at hadj
      have hnot := hadj ha; push Not at hnot; rcases hnot with ⟨j, hj, hne⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : sparseMinus I))
        (ite_eq_right (sub_ne_zero.mpr hne)), mul_zero]
  · have hnot_adj : ¬ stabilizerAdjCondition I B (alphaCoord g) :=
      fun h ↦ hg ((mem_containerStabilizer_iff hI).mpr h.1)
    rw [indStabilizerFDRep_def, TauCeti.character_indFDRep_eq_zero_of_notMem _ hg,
      ite_eq_right hnot_adj]

/-- Coordinate specialization of `character_indStabilizerFDRep` at `elem a b`. -/
theorem character_indStabilizerFDRep_elem {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (e : AddChar Fq ℂ) (he : e ≠ 1) (I : Finset (Fin n)) (hI : IsSparseSubset n I)
    (A : Fin n → Fq) (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0)
    (a : Fin n → Fq) (b : Fin (n - 1) → Fq) :
    (indStabilizerFDRep e I hI A B hB).character (elem a b) =
      if stabilizerAdjCondition I B a then
        (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
          ((∏ i ∈ sparsePlus I, e (A i * a i)) * (∏ j : Fin (n - 1), e (B j * b j)))
      else 0 := by
  simpa using character_indStabilizerFDRep e he I hI A B hB (elem a b)

/-- Value of `(indStabilizerFDRep e I hI A B hB).character` at `1`. -/
theorem character_indStabilizerFDRep_one {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (e : AddChar Fq ℂ) (he : e ≠ 1) (I : Finset (Fin n)) (hI : IsSparseSubset n I)
    (A : Fin n → Fq) (B : Fin (n - 1) → Fq)
    (hB : ∀ j : Fin (n - 1), (⟨j.1, by omega⟩ : Fin n) ∈ sparsePlus I →
      (⟨j.1 + 1, by omega⟩ : Fin n) ∈ sparsePlus I → B j = 0) :
    (indStabilizerFDRep e I hI A B hB).character 1 =
      (Fintype.card Fq : ℂ) ^ (sparseMinus I).card := by
  rw [character_indStabilizerFDRep e he I hI A B hB 1]; simp

end Papers.arxiv_2507_03769
