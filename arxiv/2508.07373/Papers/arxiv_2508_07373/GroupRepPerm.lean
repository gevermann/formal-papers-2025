module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rusiru Gambheera, Daniel Vallières,
   "Iwasawa theory for branched $\mathbb{Z}_{p}$-towers of finite graphs and Ihara zeta and
   $L$-functions", arXiv:2508.07373, https://arxiv.org/abs/2508.07373v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Projective
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

import Mathlib.GroupTheory.Exponent
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Representation Theory of Finite Abelian Groups and Permutation Modules

Formalizes Sections 2.3 and 2.4 of Gambheera and Vallières (`arXiv:2508.07373v1`) under standard
Lean axioms, developing group-ring idempotent decompositions, Maschke projectivity, and
permutation-module isotypic dimension formulas over fields of characteristic zero.

## Main declarations

* `DualChars`, `charAlgHom`, `sum_char_mul_inv`, `charIdem`, `sum_charIdem`: dual characters,
  `K`-algebra character evaluations, character orthogonality, and primitive character idempotents.
* `isSemisimpleRing_monoidAlgebra`, `projective_of_monoidAlgebra`, `instProjectiveMonoidAlgebra`:
  Maschke semisimplicity of `K[G]` and projectivity of every `K[G]`-module when `G` is finite and
  `K` is a field of characteristic zero.
* `subgroupNorm`, `subgroupIdem`, `subgroupIdem_eq_sum_charIdem`: subgroup norm elements and
  subgroup idempotents decomposed into character idempotents.
* `quotProjAlgHom`, `augIdeal`, `quotProjLinearMap`, `quotSection`,
  `quotProjLinearMap_comp_quotSection`, `isCompl_augIdeal_range_quotSection`,
  `range_quotSection_eq_span`, `augIdeal_eq_span_one_sub`, `quotientSplittingEquiv`: relative
  augmentation ideals and explicit `K[G]`-linear splitting of `0 → I(H) → K[G] → K[G/H] → 0`.
* `PermModule`, `permBasisVec`, `permModuleBasis`, `orbitStabilizer`,
  `charIdem_smul_permBasisVec_of_not_le`: permutation `K[G]`-modules `K[T]` and vanishing of
  character idempotents on basis vectors whose stabilizer is not contained in `ker ψ`.
* `orbitSubmodule`, `orbitSubmoduleEquivQuotient`, `ann_permBasisVec_eq_span`,
  `orbitSubmoduleEquivIdem`, `PermSupplement`, `permModuleProdSupplementEquiv`: cyclic orbit
  submodules `K[G] t`, their annihilators and idempotent models, and the free-module supplement
  isomorphism `K[T] ⊕ M ≃ K[G]^g`.
* `ramifiedOrbitCount`, `isoComponentBasis`, `finrank_isoComponent`,
  `finrank_isoComponent_eq_sub`: explicit `K`-basis and dimension formula for the `ψ`-isotypic
  component `e_ψ K[T]`.

## Source correspondence

* Section 2.3, page 5, line 352 (Maschke semisimplicity and projectivity
  of `K[G]`-modules): `isSemisimpleRing_monoidAlgebra`, `projective_of_monoidAlgebra`,
  `instProjectiveMonoidAlgebra`.
* Equation `(2.6)`: `sum_char_mul_inv`.
* Equation `(2.7)`: `subgroupNorm`, `subgroupIdem`,
  `isIdempotentElem_subgroupIdem`, `subgroupIdem_eq_sum_charIdem`.
* Lemma 2.8: `quotProjAlgHom`, `augIdeal`, `quotSection`,
  `quotProjLinearMap_comp_quotSection`, `isCompl_augIdeal_range_quotSection`,
  `range_quotSection_eq_span`, `augIdeal_eq_span_one_sub`, `quotientSplittingEquiv`.
* Lemma 2.9: `charIdem_smul_permBasisVec_of_not_le`.
* Corollary 2.10 and `(2.10)`: `ann_permBasisVec_eq_span`,
  `orbitSubmoduleEquivQuotient`, `orbitSubmoduleEquivIdem`.
* Equation `(2.11)`: `PermSupplement`, `permModuleProdSupplementEquiv`.
* Equation `(2.12)`: `ramifiedOrbitCount`.
* Proposition 2.11: `isoComponentBasis`, `finrank_isoComponent`,
  `finrank_isoComponent_eq_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_07373

noncomputable section

open Finset
open scoped Pointwise

/-! ### Representation Theory of Finite Groups and Abelian Characters -/

section RepTheory

/-- Characters of a group `G` valued in the multiplicative group `Kˣ`. -/
abbrev DualChars (K G : Type*) [Field K] [Group G] : Type _ := G →* Kˣ

/-- Semisimplicity of the group algebra `K[G]` of a finite group `G` over a field `K` of
characteristic zero. -/
theorem isSemisimpleRing_monoidAlgebra (K G : Type*) [Field K] [CharZero K] [Group G]
    [Finite G] : IsSemisimpleRing (MonoidAlgebra K G) := by
  let _ : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  infer_instance

/-- Every `K[G]`-module over a finite group `G` and a field `K` of characteristic zero is
projective, since `K[G]` is semisimple by Maschke's theorem. -/
theorem projective_of_monoidAlgebra (K G M : Type*) [Field K] [CharZero K] [Group G]
    [Finite G] [AddCommGroup M] [Module (MonoidAlgebra K G) M] :
    Module.Projective (MonoidAlgebra K G) M := by
  let _ : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact Module.Projective.of_lifting_property'' fun f hf ↦
    IsSemisimpleModule.lifting_property f hf LinearMap.id

/-- Scoped projectivity instance for `K[G]`-modules when `G` is finite and `K` has characteristic
zero. -/
scoped instance instProjectiveMonoidAlgebra {K G M : Type*} [Field K] [CharZero K] [Group G]
    [Finite G] [AddCommGroup M] [Module (MonoidAlgebra K G) M] :
    Module.Projective (MonoidAlgebra K G) M :=
  projective_of_monoidAlgebra K G M

/-- The `K`-algebra homomorphism `K[G] →ₐ[K] K` linearly extending `ψ : G →* Kˣ`. -/
@[expose] def charAlgHom {K G : Type*} [Field K] [CommGroup G] (ψ : DualChars K G) :
    MonoidAlgebra K G →ₐ[K] K := MonoidHom.charEval ψ

/-- Evaluation of `charAlgHom ψ` on a single-supported element `MonoidAlgebra.single g c`. -/
@[simp]
theorem charAlgHom_single {K G : Type*} [Field K] [CommGroup G] (ψ : DualChars K G)
    (g : G) (c : K) : charAlgHom ψ (MonoidAlgebra.single g c) = c * (ψ g : K) := by
  simp [charAlgHom]

/-- Evaluation of `charAlgHom ψ` on a group basis element `MonoidAlgebra.of K G g`. -/
theorem charAlgHom_of {K G : Type*} [Field K] [CommGroup G] (ψ : DualChars K G) (g : G) :
    charAlgHom ψ (MonoidAlgebra.of K G g) = (ψ g : K) := by
  rw [MonoidAlgebra.of_apply, charAlgHom_single, one_mul]

/-- Orthogonality relation for `Kˣ`-valued characters of a finite abelian group over a field of
characteristic zero. -/
theorem sum_char_mul_inv {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    [DecidableEq (DualChars K G)] (ψ₁ ψ₂ : DualChars K G) :
    (Fintype.card G : K)⁻¹ * ∑ σ : G, (ψ₁ σ : K) * (ψ₂ σ⁻¹ : K) =
      if ψ₁ = ψ₂ then 1 else 0 := by
  have hcard : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs with h
  · subst h; simp [hcard]
  · have hne : (Units.coeHom K).comp (ψ₁ / ψ₂) ≠ 1 := fun heq ↦ h <| div_eq_one.mp <|
      MonoidHom.ext fun g ↦ Units.ext <| by simpa using DFunLike.congr_fun heq g
    have hsum : ∑ σ : G, (ψ₁ σ : K) * (ψ₂ σ⁻¹ : K) = 0 := by
      simpa [div_eq_mul_inv, map_inv] using
        sum_hom_units_eq_zero ((Units.coeHom K).comp (ψ₁ / ψ₂)) hne
    rw [hsum, mul_zero]

/-- The primitive character idempotent `e_ψ = |G|⁻¹ ∑_{σ ∈ G} ψ(σ) σ⁻¹` in `K[G]`. -/
@[expose] def charIdem (K : Type*) {G : Type*} [Field K] [Group G] [Fintype G]
    (ψ : DualChars K G) : MonoidAlgebra K G := TauCeti.charIdempotent ψ

/-- Explicit sum expansion `e_ψ = |G|⁻¹ • ∑_{σ ∈ G} ψ(σ) • σ⁻¹` in `K[G]`. -/
theorem charIdem_eq_sum (K : Type*) {G : Type*} [Field K] [Group G] [Fintype G]
    (ψ : DualChars K G) :
    charIdem K ψ = (Fintype.card G : K)⁻¹ • ∑ σ : G, (ψ σ : K) • MonoidAlgebra.of K G σ⁻¹ := by
  rw [charIdem, TauCeti.charIdempotent_eq_sum, Nat.card_eq_fintype_card, Ring.inverse_eq_inv']
  exact congrArg _ (Fintype.sum_equiv (Equiv.inv G) _ _ fun σ ↦ by simp)

/-- Left multiplication of `charIdem K ψ` by a group element scales by `ψ(g)`. -/
@[simp]
theorem single_mul_charIdem {K G : Type*} [Field K] [Group G] [Fintype G]
    (ψ : DualChars K G) (g : G) :
    MonoidAlgebra.single g (1 : K) * charIdem K ψ = (ψ g : K) • charIdem K ψ :=
  TauCeti.single_mul_charIdempotent ψ g

/-- Right multiplication of `charIdem K ψ` by a group element scales by `ψ(g)`. -/
@[simp]
theorem charIdem_mul_single {K G : Type*} [Field K] [Group G] [Fintype G]
    (ψ : DualChars K G) (g : G) :
    charIdem K ψ * MonoidAlgebra.single g (1 : K) = (ψ g : K) • charIdem K ψ :=
  TauCeti.charIdempotent_mul_single ψ g

/-- Each character idempotent `charIdem K ψ` is an idempotent element of `K[G]`. -/
theorem isIdempotentElem_charIdem (K : Type*) {G : Type*} [Field K] [Group G] [Fintype G]
    (ψ : DualChars K G) : IsIdempotentElem (charIdem K ψ) :=
  TauCeti.isIdempotentElem_charIdempotent ψ

/-- Pairwise orthogonality of character idempotents `e_{ψ₁} * e_{ψ₂} = δ_{ψ₁, ψ₂} e_{ψ₁}`. -/
theorem charIdem_mul (K : Type*) {G : Type*} [Field K] [Group G] [Fintype G]
    [DecidableEq (DualChars K G)] (ψ₁ ψ₂ : DualChars K G) :
    charIdem K ψ₁ * charIdem K ψ₂ = if ψ₁ = ψ₂ then charIdem K ψ₁ else 0 :=
  TauCeti.charIdempotent_mul ψ₁ ψ₂

/-- Character evaluation `ψ₁(e_{ψ₂})` equals `1` if `ψ₁ = ψ₂` and `0` otherwise. -/
@[simp]
theorem charAlgHom_charIdem {K G : Type*} [Field K] [CharZero K] [CommGroup G] [Fintype G]
    [DecidableEq (DualChars K G)] (ψ₁ ψ₂ : DualChars K G) :
    charAlgHom ψ₁ (charIdem K ψ₂) = if ψ₁ = ψ₂ then 1 else 0 := by
  rw [charIdem_eq_sum, map_smul, map_sum,
    Fintype.sum_equiv (Equiv.inv G) _ (fun σ : G ↦ (ψ₁ σ : K) * (ψ₂ σ⁻¹ : K))
      (fun σ ↦ by simp [mul_comm]), smul_eq_mul]
  exact sum_char_mul_inv ψ₁ ψ₂

private lemma hasEnoughRootsOfUnity_of_isAlgClosed (K G : Type*) [Field K] [IsAlgClosed K]
    [CharZero K] [Group G] [Finite G] : HasEnoughRootsOfUnity K (Monoid.exponent G) :=
  let _ : NeZero ((Monoid.exponent G : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  inferInstance

/-- Over an algebraically closed field of characteristic zero, the primitive character idempotents
of a finite abelian group sum to `1`. -/
theorem sum_charIdem (K G : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    [CommGroup G] [Fintype G] : ∑ ψ : DualChars K G, charIdem K ψ = 1 := by
  have _ := hasEnoughRootsOfUnity_of_isAlgClosed K G
  exact TauCeti.sum_charIdempotent (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

/-- The subgroup norm element `N_H = ∑_{h ∈ H} h` in `K[G]`. -/
def subgroupNorm (K : Type*) [Semiring K] {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) : MonoidAlgebra K G :=
  let _ := Fintype.ofFinite H
  TauCeti.subgroupCharSum (1 : G →* K) H

/-- Identification of `subgroupNorm K H` with `TauCeti.subgroupCharSum 1 H` for any `Fintype H`
instance. -/
theorem subgroupNorm_eq_subgroupCharSum (K : Type*) [Semiring K] {G : Type*} [Group G]
    [Fintype G] (H : Subgroup G) [Fintype H] :
    subgroupNorm K H = TauCeti.subgroupCharSum (1 : G →* K) H := by
  classical
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  change (@TauCeti.subgroupCharSum K G _ _ (1 : G →* K) H (Fintype.ofFinite H)).coeff g = _
  simp [TauCeti.subgroupCharSum_coeff]

/-- Left multiplication by an element `h ∈ H` fixes `subgroupNorm K H`. -/
@[simp]
theorem single_mul_subgroupNorm {K G : Type*} [Semiring K] [Group G] [Fintype G]
    (H : Subgroup G) {h : G} (hh : h ∈ H) :
    MonoidAlgebra.single h (1 : K) * subgroupNorm K H = subgroupNorm K H := by
  classical
  rw [subgroupNorm_eq_subgroupCharSum]
  simpa using TauCeti.single_mul_subgroupCharSum (1 : G →* K) H ⟨h, hh⟩

/-- The subgroup idempotent `e_H = |H|⁻¹ N_H` in `K[G]`. -/
@[expose] def subgroupIdem (K : Type*) [Field K] {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) : MonoidAlgebra K G := (Nat.card H : K)⁻¹ • subgroupNorm K H

/-- Unfolding equation for `subgroupIdem`. -/
theorem subgroupIdem_def (K : Type*) [Field K] {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) : subgroupIdem K H = (Nat.card H : K)⁻¹ • subgroupNorm K H := rfl

/-- Left multiplication by `h ∈ H` fixes `subgroupIdem K H`. -/
@[simp]
theorem single_mul_subgroupIdem {K G : Type*} [Field K] [Group G] [Fintype G]
    (H : Subgroup G) {h : G} (hh : h ∈ H) :
    MonoidAlgebra.single h (1 : K) * subgroupIdem K H = subgroupIdem K H := by
  rw [subgroupIdem, mul_smul_comm, single_mul_subgroupNorm H hh]

/-- In characteristic zero, `subgroupIdem K H` is an idempotent element of `K[G]`. -/
theorem isIdempotentElem_subgroupIdem {K G : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
    (H : Subgroup G) : IsIdempotentElem (subgroupIdem K H) := by
  classical
  have hH : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [IsIdempotentElem, subgroupIdem, subgroupNorm_eq_subgroupCharSum, smul_mul_smul_comm,
    TauCeti.subgroupCharSum_mul_self, ← Nat.cast_smul_eq_nsmul K, smul_smul, mul_assoc,
    inv_mul_cancel₀ hH, mul_one]

/-- Over an algebraically closed field of characteristic zero, `e_H` equals the sum of primitive
character idempotents `e_ψ` over all characters `ψ` trivial on `H`. -/
theorem subgroupIdem_eq_sum_charIdem {K G : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommGroup G] [Fintype G] (H : Subgroup G)
    [DecidablePred (fun ψ : DualChars K G ↦ H ≤ ψ.ker)] :
    subgroupIdem K H =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : DualChars K G ↦ H ≤ ψ.ker), charIdem K ψ := by
  classical
  have _ := hasEnoughRootsOfUnity_of_isAlgClosed K G
  apply TauCeti.eq_of_forall_charEval_eq
  intro ψ₀
  have hH : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [subgroupIdem, subgroupNorm_eq_subgroupCharSum, map_smul, smul_eq_mul]
  have hrhs : ψ₀.charEval
      (∑ ψ ∈ Finset.univ.filter (fun ψ : DualChars K G ↦ H ≤ ψ.ker), charIdem K ψ) =
      if H ≤ ψ₀.ker then 1 else 0 := by
    rw [map_sum]
    simp only [show ∀ ψ : DualChars K G, ψ₀.charEval (charIdem K ψ) =
      charAlgHom ψ₀ (charIdem K ψ) from fun _ ↦ rfl, charAlgHom_charIdem]
    split_ifs with hle
    · rw [Finset.sum_eq_single ψ₀
        (fun ψ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
        (fun hn ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ₀, hle⟩) hn)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    · refine Finset.sum_eq_zero fun ψ hψ ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
      exact absurd (heq ▸ (Finset.mem_filter.mp hψ).2) hle
  rw [hrhs]; split_ifs with hle
  · rw [MonoidHom.charEval_subgroupCharSum_one_of_le_ker ψ₀ H hle, inv_mul_cancel₀ hH]
  · rw [MonoidHom.charEval_subgroupCharSum_one_eq_zero ψ₀ H hle, mul_zero]

/-- Natural `K`-algebra projection `π_H : K[G] →ₐ[K] K[G/H]` induced by `G →* G ⧸ H`. -/
@[expose] def quotProjAlgHom (K : Type*) [CommSemiring K] {G : Type*} [CommGroup G]
    (H : Subgroup G) : MonoidAlgebra K G →ₐ[K] MonoidAlgebra K (G ⧸ H) :=
  MonoidAlgebra.mapDomainAlgHom K K (QuotientGroup.mk' H)

/-- Evaluation of `quotProjAlgHom K H` on `MonoidAlgebra.single g c`. -/
@[simp]
theorem quotProjAlgHom_single (K : Type*) [CommSemiring K] {G : Type*} [CommGroup G]
    (H : Subgroup G) (g : G) (c : K) :
    quotProjAlgHom K H (MonoidAlgebra.single g c) =
      MonoidAlgebra.single (QuotientGroup.mk' H g) c := by
  rw [quotProjAlgHom, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]

/-- The quotient projection `π_H` maps the subgroup idempotent `e_H` to `1`. -/
@[simp]
theorem quotProjAlgHom_subgroupIdem {K G : Type*} [Field K] [CharZero K] [CommGroup G]
    [Fintype G] (H : Subgroup G) : quotProjAlgHom K H (subgroupIdem K H) = 1 := by
  classical
  have hH : (Nat.card H : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [subgroupIdem, subgroupNorm_eq_subgroupCharSum, TauCeti.subgroupCharSum_def, map_smul, map_sum]
  have hterm (h : H) :
      quotProjAlgHom K H ((1 : G →* K) (h : G) • MonoidAlgebra.of K G (h : G)) = 1 := by
    simp only [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply, quotProjAlgHom_single,
      QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (h : G)).mpr h.2, MonoidAlgebra.one_def]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hH, one_smul]

/-- The relative augmentation ideal `I(H) = ker(π_H)` in `K[G]`. -/
def augIdeal (K : Type*) [CommRing K] {G : Type*} [CommGroup G] (H : Subgroup G) :
    Ideal (MonoidAlgebra K G) := RingHom.ker (quotProjAlgHom K H)

/-- Membership in `augIdeal K H` holds if and only if `quotProjAlgHom K H x = 0`. -/
theorem mem_augIdeal_iff {K G : Type*} [CommRing K] [CommGroup G] (H : Subgroup G)
    {x : MonoidAlgebra K G} : x ∈ augIdeal K H ↔ quotProjAlgHom K H x = 0 := Iff.rfl

/-- `K[G]`-algebra structure on `K[G ⧸ H]` induced by the quotient projection `π_H`. -/
scoped instance instAlgebraQuotMonoidAlgebra {K G : Type*} [CommSemiring K] [CommGroup G]
    {H : Subgroup G} : Algebra (MonoidAlgebra K G) (MonoidAlgebra K (G ⧸ H)) :=
  (quotProjAlgHom K H).toRingHom.toAlgebra

/-- Scalar tower compatibility `K → K[G] → K[G ⧸ H]` for the quotient `K[G]`-algebra structure. -/
scoped instance instIsScalarTowerQuotMonoidAlgebra {K G : Type*} [CommSemiring K] [CommGroup G]
    {H : Subgroup G} : IsScalarTower K (MonoidAlgebra K G) (MonoidAlgebra K (G ⧸ H)) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap K (MonoidAlgebra K (G ⧸ H)) r =
      quotProjAlgHom K H (algebraMap K (MonoidAlgebra K G) r)
    rw [AlgHom.commutes]

/-- The natural projection `π_H` viewed as a `K[G]`-linear map `K[G] →ₗ[K[G]] K[G ⧸ H]`. -/
@[expose] def quotProjLinearMap (K : Type*) [CommSemiring K] {G : Type*} [CommGroup G]
    (H : Subgroup G) : MonoidAlgebra K G →ₗ[MonoidAlgebra K G] MonoidAlgebra K (G ⧸ H) :=
  Algebra.linearMap (MonoidAlgebra K G) (MonoidAlgebra K (G ⧸ H))

/-- Underlying evaluation of `quotProjLinearMap K H` agrees with `quotProjAlgHom K H`. -/
@[simp]
theorem quotProjLinearMap_apply (K : Type*) [CommSemiring K] {G : Type*} [CommGroup G]
    (H : Subgroup G) (x : MonoidAlgebra K G) :
    quotProjLinearMap K H x = quotProjAlgHom K H x := rfl

private def cosetIdem (K : Type*) [Field K] {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) (q : G ⧸ H) : MonoidAlgebra K G :=
  Quotient.liftOn' q (fun σ ↦ MonoidAlgebra.of K G σ * subgroupIdem K H) fun σ₁ σ₂ h ↦ by
    have hinv : σ₁⁻¹ * σ₂ ∈ H := QuotientGroup.leftRel_apply.mp h
    calc MonoidAlgebra.of K G σ₁ * subgroupIdem K H
        = MonoidAlgebra.of K G σ₁ * (MonoidAlgebra.single (σ₁⁻¹ * σ₂) 1 * subgroupIdem K H) := by
          rw [single_mul_subgroupIdem H hinv]
      _ = MonoidAlgebra.of K G σ₂ * subgroupIdem K H := by
          simp [MonoidAlgebra.of_apply, ← mul_assoc, MonoidAlgebra.single_mul_single]

/-- `K[G]`-linear splitting section `ι_H : K[G ⧸ H] →ₗ[K[G]] K[G]` sending a coset `σ H` to
`σ * e_H`. -/
def quotSection (K : Type*) [Field K] {G : Type*} [CommGroup G] [Fintype G] (H : Subgroup G) :
    MonoidAlgebra K (G ⧸ H) →ₗ[MonoidAlgebra K G] MonoidAlgebra K G :=
  let toLin := (Finsupp.linearCombination K (cosetIdem K H)).comp
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  { toFun := toLin, map_add' := toLin.map_add, map_smul' := fun r x ↦ by
      change toLin (r • x) = r * toLin x
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ hr₁ hr₂ => rw [add_smul, map_add, hr₁, hr₂, add_mul]
      | single g c => induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x₁ x₂ hx₁ hx₂ => rw [smul_add, map_add, map_add, hx₁, hx₂, mul_add]
        | single q d =>
          induction q using Quotient.inductionOn' with | _ σ =>
          have hsmul : MonoidAlgebra.single g c •
              (MonoidAlgebra.single (QuotientGroup.mk σ) d : MonoidAlgebra K (G ⧸ H)) =
              MonoidAlgebra.single (QuotientGroup.mk (g * σ)) (c * d) := by
            change quotProjAlgHom K H (MonoidAlgebra.single g c) *
              MonoidAlgebra.single (QuotientGroup.mk σ) d = _
            rw [quotProjAlgHom_single, MonoidAlgebra.single_mul_single]; rfl
          rw [hsmul]
          simp only [toLin, LinearMap.comp_apply, LinearEquiv.coe_coe,
            MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
            Finsupp.linearCombination_single, cosetIdem, Quotient.liftOn'_mk'',
            MonoidAlgebra.of_apply]
          rw [← smul_mul_assoc, MonoidAlgebra.smul_single', mul_one,
            ← smul_mul_assoc, MonoidAlgebra.smul_single', mul_one,
            ← mul_assoc, MonoidAlgebra.single_mul_single] }

/-- Evaluation of `quotSection K H` on a single coset basis element `MonoidAlgebra.single ⟦σ⟧ c`. -/
@[simp]
theorem quotSection_single (K : Type*) [Field K] {G : Type*} [CommGroup G] [Fintype G]
    (H : Subgroup G) (σ : G) (c : K) :
    quotSection K H (MonoidAlgebra.single (QuotientGroup.mk σ) c) =
      MonoidAlgebra.single σ c * subgroupIdem K H := by
  change (Finsupp.linearCombination K (cosetIdem K H))
    (MonoidAlgebra.coeffLinearEquiv K (MonoidAlgebra.single (QuotientGroup.mk σ) c)) = _
  simp only [MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, cosetIdem, Quotient.liftOn'_mk'', MonoidAlgebra.of_apply]
  rw [← smul_mul_assoc, MonoidAlgebra.smul_single', mul_one]

/-- Composing `quotSection K H` after `quotProjAlgHom K H` multiplies on the right by `e_H`. -/
@[simp]
theorem quotSection_comp_quotProj (K : Type*) [Field K] {G : Type*}
    [CommGroup G] [Fintype G] (H : Subgroup G) (x : MonoidAlgebra K G) :
    quotSection K H (quotProjAlgHom K H x) = x * subgroupIdem K H := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  | single g c => rw [quotProjAlgHom_single, QuotientGroup.mk'_apply, quotSection_single]

/-- The `K[G]`-linear section `ι_H` splits `π_H`, satisfying `π_H ∘ ι_H = id` on `K[G ⧸ H]`. -/
theorem quotProjLinearMap_comp_quotSection (K : Type*) [Field K] [CharZero K] {G : Type*}
    [CommGroup G] [Fintype G] (H : Subgroup G) :
    (quotProjLinearMap K H).comp (quotSection K H) = LinearMap.id := by
  apply LinearMap.ext; intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [LinearMap.comp_apply, map_add, LinearMap.id_apply] at hx hy ⊢
    rw [hx, hy]
  | single q c =>
    induction q using Quotient.inductionOn' with | _ σ =>
    simp only [LinearMap.comp_apply, quotSection_single, quotProjLinearMap_apply, map_mul,
      quotProjAlgHom_single, quotProjAlgHom_subgroupIdem, mul_one, LinearMap.id_apply]; rfl

/-- Underlying `K`-linear splitting identity `π_H ∘ ι_H = id`. -/
theorem quotProjAlgHom_comp_quotSection (K : Type*) [Field K] [CharZero K] {G : Type*}
    [CommGroup G] [Fintype G] (H : Subgroup G) :
    (quotProjAlgHom K H).toLinearMap.comp ((quotSection K H).restrictScalars K) = LinearMap.id :=
  LinearMap.ext fun x ↦ DFunLike.congr_fun (quotProjLinearMap_comp_quotSection K H) x

/-- Direct-sum complement decomposition `K[G] = I(H) ⊕ ι_H(K[G ⧸ H])` of `K[G]`-submodules. -/
theorem isCompl_augIdeal_range_quotSection (K : Type*) [Field K] [CharZero K] {G : Type*}
    [CommGroup G] [Fintype G] (H : Subgroup G) :
    IsCompl (augIdeal K H : Submodule (MonoidAlgebra K G) (MonoidAlgebra K G))
      (LinearMap.range (quotSection K H)) := by
  have hproj : ∀ x : MonoidAlgebra K (G ⧸ H), quotProjLinearMap K H (quotSection K H x) = x :=
    DFunLike.congr_fun (quotProjLinearMap_comp_quotSection K H)
  constructor
  · rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxI, y, rfl⟩
    have hy : y = 0 := (hproj y).symm.trans hxI; subst hy; simp
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    rw [← sub_add_cancel x (quotSection K H (quotProjLinearMap K H x))]
    refine Submodule.add_mem_sup ?_ ⟨quotProjLinearMap K H x, rfl⟩
    change quotProjAlgHom K H (x - quotSection K H (quotProjLinearMap K H x)) = 0
    rw [map_sub, ← quotProjLinearMap_apply K H (quotSection K H _), hproj, quotProjLinearMap_apply,
      sub_self]

/-- The image of `quotSection K H` equals the principal ideal `K[G] e_H`. -/
theorem range_quotSection_eq_span (K : Type*) [Field K] [CharZero K] {G : Type*}
    [CommGroup G] [Fintype G] (H : Subgroup G) :
    LinearMap.range (quotSection K H) = Ideal.span {subgroupIdem K H} := by
  ext x; simp only [LinearMap.mem_range, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left]
  constructor
  · rintro ⟨y, rfl⟩
    have hid := DFunLike.congr_fun (quotProjLinearMap_comp_quotSection K H) y
    simp only [LinearMap.comp_apply, quotProjLinearMap_apply, LinearMap.id_apply] at hid
    exact ⟨quotSection K H y, by rw [← quotSection_comp_quotProj K H, hid]⟩
  · rintro ⟨a, rfl⟩; exact ⟨quotProjAlgHom K H a, quotSection_comp_quotProj K H a⟩

/-- The relative augmentation ideal `I(H)` equals the principal ideal `K[G](1 - e_H)`. -/
theorem augIdeal_eq_span_one_sub (K : Type*) [Field K] [CharZero K] {G : Type*}
    [CommGroup G] [Fintype G] (H : Subgroup G) :
    augIdeal K H = Ideal.span {1 - subgroupIdem K H} := by
  ext x; rw [mem_augIdeal_iff, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left]
  constructor
  · intro hx
    have hmul : x * subgroupIdem K H = 0 := by rw [← quotSection_comp_quotProj K H x, hx, map_zero]
    exact ⟨x, by calc x = x * 1 - x * subgroupIdem K H := by rw [mul_one, hmul, sub_zero]
      _ = x * (1 - subgroupIdem K H) := by ring⟩
  · rintro ⟨a, rfl⟩
    rw [map_mul, map_sub, map_one, quotProjAlgHom_subgroupIdem, sub_self, mul_zero]

/-- Explicit `K[G]`-linear isomorphism `I(H) × K[G ⧸ H] ≃ₗ[K[G]] K[G]` induced by `ι_H`. -/
def quotientSplittingEquiv (K : Type*) [Field K] [CharZero K] {G : Type*}
    [CommGroup G] [Fintype G] (H : Subgroup G) :
    (augIdeal K H × MonoidAlgebra K (G ⧸ H)) ≃ₗ[MonoidAlgebra K G] MonoidAlgebra K G :=
  let hinj : Function.Injective (quotSection K H) := Function.HasLeftInverse.injective
    ⟨quotProjLinearMap K H, DFunLike.congr_fun (quotProjLinearMap_comp_quotSection K H)⟩
  (LinearEquiv.prodCongr (LinearEquiv.refl _ _) (LinearEquiv.ofInjective _ hinj)).trans
    (Submodule.prodEquivOfIsCompl _ _ (isCompl_augIdeal_range_quotSection K H))

end RepTheory

/-! ### Permutation Modules and Isotypic Components -/

section PermutationModules

/-- The permutation `K[G]`-module `K[T]` associated to a left action of `G` on `T`. -/
abbrev PermModule (K G T : Type*) [CommSemiring K] [Monoid G] [MulAction G T] : Type _ :=
  (Representation.ofMulAction K G T).asModule

/-- The standard basis vector `[t]` in `PermModule K G T` corresponding to `t : T`. -/
@[expose] def permBasisVec (K G : Type*) {T : Type*} [CommSemiring K] [Monoid G] [MulAction G T]
    (t : T) : PermModule K G T :=
  (Representation.ofMulAction K G T).asModuleEquiv.symm (MonoidAlgebra.single t 1)

/-- Action of `MonoidAlgebra.single g c` on a basis vector `permBasisVec K G t`. -/
theorem single_smul_permBasisVec {K G T : Type*} [CommSemiring K] [Monoid G] [MulAction G T]
    (g : G) (c : K) (t : T) :
    MonoidAlgebra.single g c • permBasisVec K G t = c • permBasisVec K G (g • t) := by
  apply (Representation.ofMulAction K G T).asModuleEquiv.injective
  rw [Representation.asModuleEquiv_map_smul, map_smul, Representation.asAlgebraHom_single,
    LinearMap.smul_apply, permBasisVec, LinearEquiv.apply_symm_apply, permBasisVec,
    LinearEquiv.apply_symm_apply, Representation.ofMulAction_single, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

/-- The canonical `K`-basis of `PermModule K G T` indexed by `T`. -/
@[expose] def permModuleBasis (K G T : Type*) [CommSemiring K] [Monoid G] [MulAction G T] :
    Module.Basis T K (PermModule K G T) :=
  (MonoidAlgebra.basis T K).map (Representation.ofMulAction K G T).asModuleEquiv.symm

/-- Evaluation of `permModuleBasis K G T` at `t` yields `permBasisVec K G t`. -/
@[simp]
theorem permModuleBasis_apply {K G T : Type*} [CommSemiring K] [Monoid G] [MulAction G T]
    (t : T) : permModuleBasis K G T t = permBasisVec K G t := rfl

/-- Commutativity of `K[G]`-scalar multiplication and `K`-scalar multiplication on
`PermModule K G T`. -/
scoped instance instSMulCommClassMonoidAlgebraAsModule {K G T : Type*} [CommSemiring K]
    [Monoid G] [MulAction G T] :
    SMulCommClass (MonoidAlgebra K G) K (PermModule K G T) where
  smul_comm r c x := by
    rw [← algebraMap_smul (MonoidAlgebra K G) c x, smul_smul,
      ← Algebra.commutes c r, ← smul_smul, algebraMap_smul]

/-- Pointwise action `e_ψ • ⊤` on `PermModule K G T` coincides with the range of left
multiplication by `e_ψ`. -/
theorem charIdem_smul_top_eq_range_lsmul {K G T : Type*} [Field K] [Group G] [Fintype G]
    [MulAction G T] (ψ : DualChars K G) :
    charIdem K ψ • (⊤ : Submodule K (PermModule K G T)) =
      LinearMap.range (Algebra.lsmul K K (PermModule K G T) (charIdem K ψ)) := by
  rw [Submodule.pointwise_smul_def, Submodule.map_top]; rfl

/-- Stabilizer subgroup `G_s` attached to an orbit `s ∈ G \ T` of an abelian group action,
well-defined independently of the orbit representative. -/
@[expose] def orbitStabilizer (G : Type*) {T : Type*} [CommGroup G] [MulAction G T]
    (s : MulAction.orbitRel.Quotient G T) : Subgroup G :=
  Quotient.liftOn' s (MulAction.stabilizer G) fun t₁ t₂ h ↦ by
    obtain ⟨g, rfl⟩ := h
    ext x; simp

/-- The orbit stabilizer of `⟦t⟧` equals `MulAction.stabilizer G t`. -/
@[simp]
theorem orbitStabilizer_mk (G : Type*) {T : Type*} [CommGroup G] [MulAction G T] (t : T) :
    orbitStabilizer G (Quotient.mk (MulAction.orbitRel G T) t) = MulAction.stabilizer G t := rfl

/-- If the stabilizer `G_t` is not contained in `ker ψ`, then `e_ψ • [t] = 0` in `K[T]`. -/
theorem charIdem_smul_permBasisVec_of_not_le {K G T : Type*} [Field K] [CharZero K]
    [CommGroup G] [Fintype G] [MulAction G T] {t : T} {ψ : DualChars K G}
    (hnot : ¬ (MulAction.stabilizer G t ≤ ψ.ker)) :
    charIdem K ψ • permBasisVec K G t = 0 := by
  have hG : IsUnit (Nat.card G : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hm : charIdem K ψ • permBasisVec K G t ∈
      charIdem K ψ • (⊤ : Submodule K (PermModule K G T)) :=
    ⟨permBasisVec K G t, Submodule.mem_top, rfl⟩
  have heigen := (TauCeti.mem_charIdempotent_smul_top_iff hG ψ).mp hm
  rw [IsConcreteLE.not_le_iff_exists] at hnot
  obtain ⟨h, hhStab, hhKer⟩ := hnot
  have hfix : MonoidAlgebra.single h (1 : K) • (charIdem K ψ • permBasisVec K G t) =
      charIdem K ψ • permBasisVec K G t := by
    rw [smul_smul, mul_comm, ← smul_smul, single_smul_permBasisVec, one_smul,
      MulAction.mem_stabilizer_iff.mp hhStab]
  have hsub : ((ψ h : K) - 1) • (charIdem K ψ • permBasisVec K G t) = 0 := by
    rw [sub_smul, one_smul, (heigen h).symm.trans hfix, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun heq ↦ hhKer (Units.ext heq))

/-- The cyclic `K[G]`-submodule `K[G] [t]` of `PermModule K G T` generated by `[t]`. -/
abbrev orbitSubmodule (K G : Type*) {T : Type*} [CommSemiring K] [Monoid G] [MulAction G T]
    (t : T) : Submodule (MonoidAlgebra K G) (PermModule K G T) :=
  Submodule.span (MonoidAlgebra K G) {permBasisVec K G t}

private def quotientToPermLinearMap (K G : Type*) {T : Type*} [CommSemiring K] [Group G]
    [MulAction G T] (t : T) :
    MonoidAlgebra K (G ⧸ MulAction.stabilizer G t) →ₗ[K] PermModule K G T :=
  (Finsupp.linearCombination K fun q : G ⧸ MulAction.stabilizer G t ↦
      permBasisVec K G (MulAction.ofQuotientStabilizer G t q)).comp
    (MonoidAlgebra.coeffLinearEquiv K).toLinearMap

@[simp]
private theorem quotientToPermLinearMap_single (K G : Type*) {T : Type*} [CommSemiring K]
    [Group G] [MulAction G T] (t : T) (g : G) (c : K) :
    quotientToPermLinearMap K G t (MonoidAlgebra.single (QuotientGroup.mk g) c) =
      c • permBasisVec K G (g • t) := by
  simp [quotientToPermLinearMap, MulAction.ofQuotientStabilizer_mk]

/-- Explicit `K[G]`-linear isomorphism `K[G] [t] ≃ₗ[K[G]] K[G ⧸ G_t]` sending `r • [t]` to
`π_{G_t}(r)`. -/
def orbitSubmoduleEquivQuotient (K G : Type*) {T : Type*} [Field K] [CommGroup G]
    [MulAction G T] (t : T) :
    orbitSubmodule K G t ≃ₗ[MonoidAlgebra K G] MonoidAlgebra K (G ⧸ MulAction.stabilizer G t) :=
  let f : MonoidAlgebra K (G ⧸ MulAction.stabilizer G t) →ₗ[MonoidAlgebra K G]
      orbitSubmodule K G t :=
    { toFun := fun x ↦ ⟨quotientToPermLinearMap K G t x, by
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | single q c =>
          induction q using Quotient.inductionOn' with | _ g =>
          rw [quotientToPermLinearMap_single, ← single_smul_permBasisVec]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun r x ↦ by
        apply Subtype.ext
        change quotientToPermLinearMap K G t (quotProjAlgHom K (MulAction.stabilizer G t) r * x) =
          r • quotientToPermLinearMap K G t x
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ hr₁ hr₂ => simp only [map_add, add_mul, hr₁, hr₂, add_smul]
        | single g c =>
          induction x using MonoidAlgebra.induction_linear with
          | zero => simp
          | add x₁ x₂ hx₁ hx₂ => simp only [mul_add, map_add, hx₁, hx₂, smul_add]
          | single q d =>
            induction q using Quotient.inductionOn' with | _ σ =>
            rw [quotProjAlgHom_single, QuotientGroup.mk'_apply]
            change quotientToPermLinearMap K G t
              (MonoidAlgebra.single (QuotientGroup.mk g) c *
                MonoidAlgebra.single (QuotientGroup.mk σ) d) = _
            rw [MonoidAlgebra.single_mul_single]
            change quotientToPermLinearMap K G t
              (MonoidAlgebra.single (QuotientGroup.mk (g * σ)) (c * d)) = _
            rw [quotientToPermLinearMap_single, quotientToPermLinearMap_single,
              ← single_smul_permBasisVec, ← single_smul_permBasisVec, smul_smul,
              MonoidAlgebra.single_mul_single] }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hv : quotientToPermLinearMap K G t (x - y) = 0 := by
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
      have hinj := (permModuleBasis K G T).linearIndependent.comp _
        (MulAction.injective_ofQuotientStabilizer G t)
      have hz := linearIndependent_iff.mp hinj (MonoidAlgebra.coeffLinearEquiv K (x - y)) hv
      exact sub_eq_zero.mp ((MonoidAlgebra.coeffLinearEquiv K).injective hz)
    · rintro ⟨v, hv⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
      refine ⟨quotProjAlgHom K (MulAction.stabilizer G t) r, Subtype.ext ?_⟩
      change quotientToPermLinearMap K G t (quotProjAlgHom K (MulAction.stabilizer G t) r) =
        r • permBasisVec K G t
      clear hv
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ hr₁ hr₂ => simp only [map_add, add_smul]; rw [hr₁, hr₂]
      | single g c =>
        rw [quotProjAlgHom_single, QuotientGroup.mk'_apply,
          quotientToPermLinearMap_single, single_smul_permBasisVec]
  (LinearEquiv.ofBijective f hbij).symm

/-- `orbitSubmoduleEquivQuotient K G t` sends `r • [t]` to `quotProjAlgHom K G_t r`. -/
@[simp]
theorem orbitSubmoduleEquivQuotient_smul {K G T : Type*} [Field K] [CommGroup G]
    [MulAction G T] (t : T) (r : MonoidAlgebra K G) :
    orbitSubmoduleEquivQuotient K G t
      ⟨r • permBasisVec K G t, Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩ =
      quotProjAlgHom K (MulAction.stabilizer G t) r := by
  unfold orbitSubmoduleEquivQuotient
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  change r • permBasisVec K G t =
    quotientToPermLinearMap K G t (quotProjAlgHom K (MulAction.stabilizer G t) r)
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add r₁ r₂ hr₁ hr₂ => simp only [map_add, add_smul] at hr₁ hr₂ ⊢; rw [hr₁, hr₂]
  | single g c =>
    rw [quotProjAlgHom_single, QuotientGroup.mk'_apply,
      quotientToPermLinearMap_single, single_smul_permBasisVec]

/-- The annihilator in `K[G]` of `[t] ∈ K[T]` equals the principal ideal `K[G](1 - e_{G_t})`. -/
theorem ann_permBasisVec_eq_span {K G T : Type*} [Field K] [CharZero K] [CommGroup G]
    [Fintype G] [MulAction G T] (t : T) :
    LinearMap.ker (LinearMap.toSpanSingleton (MonoidAlgebra K G) (PermModule K G T)
      (permBasisVec K G t)) =
      Ideal.span {1 - subgroupIdem K (MulAction.stabilizer G t)} := by
  rw [← augIdeal_eq_span_one_sub K (MulAction.stabilizer G t)]
  ext r; rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mem_augIdeal_iff]
  constructor
  · intro hr
    have h0 : (⟨r • permBasisVec K G t,
        Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩ : orbitSubmodule K G t) = 0 :=
      Subtype.ext hr
    simpa [orbitSubmoduleEquivQuotient_smul] using congrArg (orbitSubmoduleEquivQuotient K G t) h0
  · intro hr
    have h0 : orbitSubmoduleEquivQuotient K G t
        ⟨r • permBasisVec K G t, Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩ = 0 := by
      simpa [orbitSubmoduleEquivQuotient_smul] using hr
    exact congrArg Subtype.val ((orbitSubmoduleEquivQuotient K G t).map_eq_zero_iff.mp h0)

/-- Explicit `K[G]`-linear isomorphism `K[G] [t] ≃ₗ[K[G]] K[G] e_{G_t}` sending `r • [t]` to
`r * e_{G_t}`. -/
def orbitSubmoduleEquivIdem (K G : Type*) {T : Type*} [Field K] [CharZero K] [CommGroup G]
    [Fintype G] [MulAction G T] (t : T) :
    orbitSubmodule K G t ≃ₗ[MonoidAlgebra K G]
      (Ideal.span {subgroupIdem K (MulAction.stabilizer G t)} : Ideal (MonoidAlgebra K G)) :=
  let H := MulAction.stabilizer G t
  let hinj : Function.Injective (quotSection K H) := Function.HasLeftInverse.injective
    ⟨quotProjLinearMap K H, DFunLike.congr_fun (quotProjLinearMap_comp_quotSection K H)⟩
  (orbitSubmoduleEquivQuotient K G t).trans
    ((LinearEquiv.ofInjective (quotSection K H) hinj).trans
      (LinearEquiv.ofEq _ _ (range_quotSection_eq_span K H)))

/-- Underlying value of `orbitSubmoduleEquivIdem K G t` on `r • [t]` is `r * e_{G_t}`. -/
@[simp]
theorem orbitSubmoduleEquivIdem_smul {K G T : Type*} [Field K] [CharZero K] [CommGroup G]
    [Fintype G] [MulAction G T] (t : T) (r : MonoidAlgebra K G) :
    ((orbitSubmoduleEquivIdem K G t
      ⟨r • permBasisVec K G t, Submodule.smul_mem _ r (Submodule.subset_span rfl)⟩ :
      Ideal.span {subgroupIdem K (MulAction.stabilizer G t)}) : MonoidAlgebra K G) =
      r * subgroupIdem K (MulAction.stabilizer G t) := by
  simp [orbitSubmoduleEquivIdem]

/-- The supplementary `K[G]`-module `M = ∏_{s ∈ G \ T} K[G](1 - e_{G_s})` complementing `K[T]` in
a finite free `K[G]`-module. -/
abbrev PermSupplement (K G T : Type*) [Field K] [CommGroup G] [Fintype G] [MulAction G T] :
    Type _ :=
  (s : MulAction.orbitRel.Quotient G T) →
    (Ideal.span {1 - subgroupIdem K (orbitStabilizer G s)} : Ideal (MonoidAlgebra K G))

private noncomputable def permModuleEquivOrbits (K G T : Type*) [Field K] [CommGroup G]
    [MulAction G T] [Finite T] :
    PermModule K G T ≃ₗ[MonoidAlgebra K G]
      ((s : MulAction.orbitRel.Quotient G T) → orbitSubmodule K G s.out) := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G T)
  let sOf (t : T) : MulAction.orbitRel.Quotient G T := Quotient.mk (MulAction.orbitRel G T) t
  have hex : ∀ t : T, ∃ g : G, g • (sOf t).out = t := fun t ↦
    MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.eq''.mp (Quotient.out_eq' (sOf t)).symm))
  let elt (t : T) : orbitSubmodule K G (sOf t).out := ⟨permBasisVec K G t, by
    obtain ⟨g, hg⟩ := hex t
    refine Submodule.mem_span_singleton.mpr ⟨MonoidAlgebra.single g (1 : K), ?_⟩
    rw [single_smul_permBasisVec, one_smul, hg]⟩
  let fwdK : PermModule K G T →ₗ[K]
      ((s : MulAction.orbitRel.Quotient G T) → orbitSubmodule K G s.out) :=
    (permModuleBasis K G T).constr K fun t s ↦ if h : s = sOf t then h ▸ elt t else 0
  let inv :
      ((s : MulAction.orbitRel.Quotient G T) → orbitSubmodule K G s.out) →ₗ[MonoidAlgebra K G]
      PermModule K G T :=
    { toFun := fun φ ↦ ∑ s : MulAction.orbitRel.Quotient G T, (φ s : PermModule K G T)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  have hinv_fwd : ∀ x : PermModule K G T, inv (fwdK x) = x := by
    let g1 : PermModule K G T →ₗ[K] PermModule K G T := (inv.restrictScalars K).comp fwdK
    suffices g1 = LinearMap.id from fun x ↦ DFunLike.congr_fun this x
    refine (permModuleBasis K G T).ext fun t ↦ ?_
    have hconstr : fwdK (permModuleBasis K G T t) =
        fun s ↦ if h : s = sOf t then h ▸ elt t else 0 :=
      (permModuleBasis K G T).constr_basis K _ t
    change ∑ s : MulAction.orbitRel.Quotient G T,
      (fwdK (permModuleBasis K G T t) s : PermModule K G T) = permModuleBasis K G T t
    rw [hconstr, Finset.sum_eq_single (sOf t) (fun s _ hs ↦ by simp [hs])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [elt]
  have hfwd_inv (φ : (s : MulAction.orbitRel.Quotient G T) → orbitSubmodule K G s.out) :
      fwdK (inv φ) = φ := by
    ext s : 1
    apply Subtype.ext
    have hmem (s' : MulAction.orbitRel.Quotient G T) (y : orbitSubmodule K G s'.out) :
        (fwdK (y : PermModule K G T) s : PermModule K G T) =
          if s = s' then (y : PermModule K G T) else 0 := by
      rcases y with ⟨y, hy⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      change (fwdK (r • permBasisVec K G s'.out) s : PermModule K G T) =
        if s = s' then r • permBasisVec K G s'.out else 0
      clear hy
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add r₁ r₂ h₁ h₂ =>
        rw [add_smul, map_add, Pi.add_apply, Submodule.coe_add, h₁, h₂]
        split_ifs <;> simp
      | single g c =>
        have hcb : fwdK (permBasisVec K G (g • s'.out)) =
            fun s₀ ↦ if h : s₀ = sOf (g • s'.out) then h ▸ elt (g • s'.out) else 0 := by
          rw [← permModuleBasis_apply (K := K) (G := G) (g • s'.out)]
          exact (permModuleBasis K G T).constr_basis K _ (g • s'.out)
        have heq : sOf (g • s'.out) = s' := by
          change Quotient.mk (MulAction.orbitRel G T) (g • s'.out) = s'
          conv_rhs => rw [← Quotient.out_eq s']
          exact Quotient.sound ⟨g, rfl⟩
        have hcast : ∀ {s₀ : MulAction.orbitRel.Quotient G T} (h : s = s₀)
            (z : orbitSubmodule K G s₀.out),
            ((h ▸ z : orbitSubmodule K G s.out) : PermModule K G T) = (z : PermModule K G T) := by
          rintro _ rfl _; rfl
        rw [single_smul_permBasisVec, map_smul, Pi.smul_apply, Submodule.coe_smul_of_tower, hcb]
        dsimp only
        split_ifs with hs1 hs2 hs2
        · subst hs2
          rw [hcast hs1 (elt (g • s.out))]
        · exact absurd (hs1.trans heq) hs2
        · exact absurd (hs2.trans heq.symm) hs1
        · simp
    have hcoe : (fwdK (inv φ) s : PermModule K G T) =
        ∑ s' : MulAction.orbitRel.Quotient G T,
          (fwdK (φ s' : PermModule K G T) s : PermModule K G T) := by
      change (fwdK (∑ s', (φ s' : PermModule K G T)) s : PermModule K G T) = _
      rw [map_sum, Finset.sum_apply, Submodule.coe_sum]
    rw [hcoe, Finset.sum_eq_single s]
    · simp [hmem s (φ s)]
    · intro s' _ hs'; simp [hmem s' (φ s'), hs'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact LinearEquiv.ofBijective
    { toFun := fwdK, map_add' := fwdK.map_add, map_smul' := fun r x ↦ by
        have hr : ∀ y, fwdK (r • inv y) = r • y := fun y ↦ by rw [← map_smul inv r y, hfwd_inv]
        simpa [hinv_fwd] using hr (fwdK x) }
    ⟨fun x y h ↦ by simpa [hinv_fwd] using congrArg inv h, fun φ ↦ ⟨inv φ, hfwd_inv φ⟩⟩

private def piProdLinearEquiv {R ι : Type*} [Semiring R] (A : ι → Type*) (B : ι → Type*)
    [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
    [∀ i, Module R (A i)] [∀ i, Module R (B i)] :
    (((i : ι) → A i) × ((i : ι) → B i)) ≃ₗ[R] ((i : ι) → A i × B i) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Direct-sum `K[G]`-module isomorphism `K[T] × M ≃ₗ[K[G]] (G \ T → K[G])` realizing `K[T]` as a
direct summand of a finite free `K[G]`-module indexed by the orbits `G \ T`. -/
def permModuleProdSupplementEquiv (K G T : Type*) [Field K] [CharZero K] [CommGroup G]
    [Fintype G] [MulAction G T] [Finite T] :
    (PermModule K G T × PermSupplement K G T) ≃ₗ[MonoidAlgebra K G]
      (MulAction.orbitRel.Quotient G T → MonoidAlgebra K G) :=
  let e1 : (PermModule K G T × PermSupplement K G T) ≃ₗ[MonoidAlgebra K G]
      ((s : MulAction.orbitRel.Quotient G T) → ↥(orbitSubmodule K G s.out) ×
        ↥(Ideal.span {1 - subgroupIdem K (orbitStabilizer G s)} : Ideal (MonoidAlgebra K G))) :=
    (LinearEquiv.prodCongr (permModuleEquivOrbits K G T) (LinearEquiv.refl _ _)).trans
      (piProdLinearEquiv (fun s ↦ ↥(orbitSubmodule K G s.out)) (fun s ↦
        ↥(Ideal.span {1 - subgroupIdem K (orbitStabilizer G s)} : Ideal (MonoidAlgebra K G))))
  let e2 : ∀ s : MulAction.orbitRel.Quotient G T,
      (↥(orbitSubmodule K G s.out) ×
        ↥(Ideal.span {1 - subgroupIdem K (orbitStabilizer G s)} : Ideal (MonoidAlgebra K G)))
        ≃ₗ[MonoidAlgebra K G] MonoidAlgebra K G := fun s ↦ by
    have hstab : orbitStabilizer G s = MulAction.stabilizer G s.out := by
      conv_lhs => rw [← Quotient.out_eq' s]
      rfl
    have heI : ↥(Ideal.span {1 - subgroupIdem K (orbitStabilizer G s)} :
          Ideal (MonoidAlgebra K G)) ≃ₗ[MonoidAlgebra K G]
        augIdeal K (MulAction.stabilizer G s.out) :=
      LinearEquiv.ofEq _ _ (by rw [hstab, augIdeal_eq_span_one_sub])
    exact (LinearEquiv.prodComm _ _ _).trans
      ((LinearEquiv.prodCongr heI (orbitSubmoduleEquivQuotient K G s.out)).trans
        (quotientSplittingEquiv K (MulAction.stabilizer G s.out)))
  e1.trans (LinearEquiv.piCongrRight e2)

/-- Number `r_T(ψ)` of `G`-orbits `s ∈ G \ T` whose stabilizer `G_s` is not contained in
`ker ψ`. -/
def ramifiedOrbitCount {K G T : Type*} [Field K] [CommGroup G] [MulAction G T]
    (ψ : DualChars K G) : ℕ :=
  Nat.card {s : MulAction.orbitRel.Quotient G T // ¬ (orbitStabilizer G s ≤ ψ.ker)}

/-- Unfolding equation for `ramifiedOrbitCount`. -/
theorem ramifiedOrbitCount_def {K G : Type*} (T : Type*) [Field K] [CommGroup G] [MulAction G T]
    (ψ : DualChars K G) :
    ramifiedOrbitCount (T := T) ψ =
      Nat.card {s : MulAction.orbitRel.Quotient G T // ¬ (orbitStabilizer G s ≤ ψ.ker)} := by
  unfold ramifiedOrbitCount; rfl

/-- Explicit `K`-basis `{e_ψ • [rep s] | G_s ≤ ker ψ}` for the `ψ`-isotypic component `e_ψ K[T]`
given any choice of orbit representatives `rep : (G \ T) → T`. -/
def isoComponentBasis (K G T : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    [MulAction G T] [Finite T] (ψ : DualChars K G)
    (rep : MulAction.orbitRel.Quotient G T → T)
    (hrep : ∀ s, Quotient.mk (MulAction.orbitRel G T) (rep s) = s) :
    Module.Basis {s : MulAction.orbitRel.Quotient G T // orbitStabilizer G s ≤ ψ.ker} K
      (LinearMap.range (Algebra.lsmul K K (PermModule K G T) (charIdem K ψ))) := by
  classical
  let _ := Fintype.ofFinite T; let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G T)
  let V := LinearMap.range (Algebra.lsmul K K (PermModule K G T) (charIdem K ψ))
  let v (s : {s : MulAction.orbitRel.Quotient G T // orbitStabilizer G s ≤ ψ.ker}) : V :=
    ⟨charIdem K ψ • permBasisVec K G (rep s.1), permBasisVec K G (rep s.1), rfl⟩
  let evalAt (t : T) : PermModule K G T →ₗ[K] K :=
    (Finsupp.lapply t).comp (permModuleBasis K G T).repr.toLinearMap
  have hevalAt_basis (t₁ t₂ : T) :
      evalAt t₂ (permBasisVec K G t₁) = if t₁ = t₂ then 1 else 0 := by
    change (permModuleBasis K G T).repr (permBasisVec K G t₁) t₂ = _
    rw [← permModuleBasis_apply (K := K) (G := G) t₁, Module.Basis.repr_self, Finsupp.single_apply]
  have hrep_coeff (s₁ s₂ : {s : MulAction.orbitRel.Quotient G T // orbitStabilizer G s ≤ ψ.ker}) :
      evalAt (rep s₂.1) (v s₁ : PermModule K G T) =
        if s₁ = s₂ then
          ((Fintype.card G : K)⁻¹ * (Nat.card (MulAction.stabilizer G (rep s₂.1)) : K))
        else 0 := by
    have hsum : charIdem K ψ • permBasisVec K G (rep s₁.1) =
        (Fintype.card G : K)⁻¹ • ∑ σ : G, (ψ σ⁻¹ : K) • permBasisVec K G (σ • rep s₁.1) := by
      rw [charIdem_eq_sum, smul_assoc, Finset.sum_smul]
      refine congrArg _ (Fintype.sum_equiv (Equiv.inv G) _ _ fun σ ↦ ?_)
      simp only [Equiv.inv_apply, inv_inv]
      rw [MonoidAlgebra.of_apply, smul_assoc, single_smul_permBasisVec, one_smul]
    change evalAt (rep s₂.1) (charIdem K ψ • permBasisVec K G (rep s₁.1)) = _
    rw [hsum, map_smul, map_sum]
    simp only [map_smul, hevalAt_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hs
    · subst hs
      have hterm (σ : G) :
          (if σ • rep s₁.1 = rep s₁.1 then (ψ σ⁻¹ : K) else 0) =
            if σ ∈ MulAction.stabilizer G (rep s₁.1) then 1 else 0 := by
        split_ifs with h1 h2 h2
        · have hker : orbitStabilizer G s₁.1 ≤ ψ.ker := s₁.2
          rw [← hrep s₁.1, orbitStabilizer_mk] at hker
          exact Units.val_eq_one.mpr (ψ.ker.inv_mem (hker h2))
        · exact absurd (MulAction.mem_stabilizer_iff.mpr h1) h2
        · exact absurd (MulAction.mem_stabilizer_iff.mp h2) h1
        · rfl
      simp_rw [hterm, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    · have hne : ∀ σ : G, σ • rep s₁.1 ≠ rep s₂.1 := fun σ hσ ↦ hs <| Subtype.ext <| by
        rw [← hrep s₁.1, ← hrep s₂.1, Quotient.eq'']
        exact ⟨σ⁻¹, by dsimp; rw [← hσ, inv_smul_smul]⟩
      simp [hne]
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [linearIndependent_iff'ₛ]
    intro S f g hsum s₀ hs₀
    have hcoeff := congrArg (fun x : V ↦ evalAt (rep s₀.1) (x : PermModule K G T)) hsum
    simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul] at hcoeff
    simp only [hrep_coeff, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', hs₀,
      ite_true] at hcoeff
    have hnz : (Fintype.card G : K)⁻¹ * (Nat.card (MulAction.stabilizer G (rep s₀.1)) : K) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    exact mul_right_cancel₀ hnz hcoeff
  · rintro ⟨y, t₀, hy⟩ _
    subst hy
    have hexp : charIdem K ψ • t₀ =
        ∑ t ∈ ((permModuleBasis K G T).repr t₀).support,
          ((permModuleBasis K G T).repr t₀ t) • (charIdem K ψ • permBasisVec K G t) := by
      conv_lhs => rw [← (permModuleBasis K G T).linearCombination_repr t₀]
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [permModuleBasis_apply, smul_comm]
    have hsub : (⟨Algebra.lsmul K K (PermModule K G T) (charIdem K ψ) t₀, t₀, rfl⟩ : V) =
        ∑ t ∈ ((permModuleBasis K G T).repr t₀).support,
          ((permModuleBasis K G T).repr t₀ t) •
            (⟨charIdem K ψ • permBasisVec K G t, permBasisVec K G t, rfl⟩ : V) := by
      ext
      simpa [Submodule.coe_sum, SetLike.val_smul] using hexp
    rw [hsub]
    refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ ?_
    let s : MulAction.orbitRel.Quotient G T := Quotient.mk (MulAction.orbitRel G T) t
    by_cases hle : orbitStabilizer G s ≤ ψ.ker
    · obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
        (MulAction.orbitRel_apply.mp (Quotient.eq''.mp (hrep s).symm))
      have hcomm : charIdem K ψ • permBasisVec K G t =
          (ψ g : K) • (charIdem K ψ • permBasisVec K G (rep s)) := by
        rw [← hg, ← one_smul K (permBasisVec K G (g • rep s)), ← single_smul_permBasisVec,
          ← mul_smul, charIdem_mul_single, smul_assoc]
      rw [show (⟨charIdem K ψ • permBasisVec K G t, permBasisVec K G t, rfl⟩ : V) =
          (ψ g : K) • v ⟨s, hle⟩ from Subtype.ext hcomm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, hle⟩, rfl⟩)
    · have h0 : (⟨charIdem K ψ • permBasisVec K G t, permBasisVec K G t, rfl⟩ : V) = 0 :=
        Subtype.ext (charIdem_smul_permBasisVec_of_not_le (by simpa [s] using hle))
      rw [h0]; exact Submodule.zero_mem _

/-- The `K`-dimension of the `ψ`-isotypic component `e_ψ K[T]` equals the number of `G`-orbits
`s ∈ G \ T` whose stabilizer `G_s` is contained in `ker ψ`. -/
theorem finrank_isoComponent (K G T : Type*) [Field K] [CharZero K] [CommGroup G] [Fintype G]
    [MulAction G T] [Finite T] (ψ : DualChars K G) :
    Module.finrank K (LinearMap.range (Algebra.lsmul K K (PermModule K G T) (charIdem K ψ))) =
      Nat.card {s : MulAction.orbitRel.Quotient G T // orbitStabilizer G s ≤ ψ.ker} := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G T)
  let b := isoComponentBasis K G T ψ Quotient.out fun s ↦ Quotient.out_eq s
  rw [Module.finrank_eq_card_basis b, Nat.card_eq_fintype_card]

/-- Subtraction form of the `ψ`-isotypic dimension formula:
`dim_K(e_ψ K[T]) = |G \ T| - r_T(ψ)`. -/
theorem finrank_isoComponent_eq_sub (K G T : Type*) [Field K] [CharZero K] [CommGroup G]
    [Fintype G] [MulAction G T] [Finite T] (ψ : DualChars K G) :
    Module.finrank K (LinearMap.range (Algebra.lsmul K K (PermModule K G T) (charIdem K ψ))) =
      Nat.card (MulAction.orbitRel.Quotient G T) -
        ramifiedOrbitCount (K := K) (G := G) (T := T) ψ := by
  classical
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G T)
  let pred : MulAction.orbitRel.Quotient G T → Prop := fun s ↦ ¬ (orbitStabilizer G s ≤ ψ.ker)
  have hcard := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset pred (Finset.univ : Finset (MulAction.orbitRel.Quotient G T)))
  have hsdiff : Finset.univ \ Finset.univ.filter pred =
      Finset.univ.filter fun s : MulAction.orbitRel.Quotient G T ↦ orbitStabilizer G s ≤ ψ.ker := by
    ext s; simp [pred]
  rw [hsdiff] at hcard
  rw [finrank_isoComponent, ramifiedOrbitCount, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, ← Finset.card_univ, ← hcard]
  exact (Nat.add_sub_cancel _ _).symm

end PermutationModules

end

end Papers.arxiv_2508_07373
