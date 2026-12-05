module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad Maassarani, "One generator
   algebras", arXiv:2512.20187 (v1), https://arxiv.org/abs/2512.20187. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Ring.Pi
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import Papers.arxiv_2512_20187.ProductClassification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Wreath-Product Decomposition of Automorphism Groups

This module formalizes Section 2 of Mohamad Maassarani's *One generator algebras*
(`arXiv:2512.20187v1`) under standard Lean axioms, proving the block stabilization and
wreath-product decomposition of the ring and `K`-algebra automorphism groups of finite products of
powers of pairwise non-isomorphic two-idempotent rings or `K`-algebras.

## Main declarations

* `ringAut_maps_unitBasis`, `algAut_maps_unitBasis`: any automorphism of
  `∀ i, Fin (n i) → R i` sends each unit basis idempotent `1_{i,j}` to a unique `1_{i,k}` within
  the same block `i`.
* `ringAut_permutes_unitBasis`, `algAut_permutes_unitBasis`, `EOneUnitBasisCongrRingEquiv`,
  `EOneUnitBasisCongrAlgEquiv`, `ringAut_permutes_EOne`, `algAut_permutes_EOne`: within each
  block `i`, an automorphism permutes the unit basis idempotents and restricts to an isomorphism
  between the `j`-th and `σ j`-th copies `E₁(1_{i,j})` and `E₁(1_{i,σ j})`.
* `blockRestrictRingEquiv`, `blockRestrictAlgEquiv`, `ringAut_map_piSingle`,
  `algAut_map_piSingle`: every automorphism stabilizes each factor `Fin (n i) → R i` and restricts
  to a block automorphism.
* `piBlockAutPhiRing`, `piBlockAutPhiAlg`, `piBlockAutMulEquivRing`, `piBlockAutMulEquivAlg`:
  natural group isomorphism `Ψ` with inverse `Φ` between `Aut(∏ i, R_i^{n_i})` and
  `∏ i, Aut(R_i^{n_i})`.
* `permRingAut`, `permAlgAut`, `wreathToRingAutMonoidHom`, `wreathToAlgAutMonoidHom`,
  `wreathToRingAutMonoidHom_eq_mul_permRingAut`, `wreathToAlgAutMonoidHom_eq_mul_permAlgAut`,
  `wreathToRingAutMonoidHom_injective`, `wreathToAlgAutMonoidHom_injective`: the coordinate
  permutation automorphism `f_σ`, the natural wreath-product action homomorphism
  `Θ : Aut(B) ≀ S_n →* Aut(B^n)` with factorization `(f₁ × ⋯ × fₙ) ∘ f_σ`, and its injectivity
  for nontrivial `B`.
* `wreathRingAutMulEquiv`, `wreathAlgAutMulEquiv`: upgrade of `Θ` to a group isomorphism when `B`
  is two-idempotent.
* `piRingAutMulEquivWreath`, `piAlgAutMulEquivWreath`: full decomposition
  `Aut(∏ i, R_i^{n_i}) ≃* ∏ i, Aut(R_i) ≀ S_{n_i}`.

## Source correspondence

* Section 2 (`\label{s2}`, lines 135–223) of
  `one_generator_algebras.tex`:
  * Proposition (`\label{per}`, part 1): `ringAut_maps_unitBasis`, `algAut_maps_unitBasis`,
    `ringAut_permutes_unitBasis`, `algAut_permutes_unitBasis`, `EOneUnitBasisCongrRingEquiv`,
    `EOneUnitBasisCongrAlgEquiv`, `ringAut_permutes_EOne`, `algAut_permutes_EOne`.
  * Proposition (`\label{per}`, part 2): `blockRestrictRingEquiv`, `blockRestrictAlgEquiv`,
    `ringAut_map_piSingle`, `algAut_map_piSingle`, `blockRestrictRingEquiv_apply_coord`,
    `blockRestrictAlgEquiv_apply_coord`.
  * Proposition: `piBlockAutPhiRing`, `piBlockAutPhiAlg`,
    `piBlockAutMulEquivRing`, `piBlockAutMulEquivAlg`.
  * Permutation automorphism `f_σ` and Proposition (lines 176–186): `permRingAut`, `permAlgAut`,
    `wreathToRingAutMonoidHom`, `wreathToAlgAutMonoidHom`,
    `wreathToRingAutMonoidHom_eq_mul_permRingAut`, `wreathToAlgAutMonoidHom_eq_mul_permAlgAut`,
    `wreathToRingAutMonoidHom_injective`, `wreathToAlgAutMonoidHom_injective`.
  * Proposition (line 208): `wreathToRingAutMonoidHom_surjective`,
    `wreathToAlgAutMonoidHom_surjective`, `wreathRingAutMulEquiv`, `wreathAlgAutMulEquiv`.
  * Proposition: `piRingAutMulEquivWreath`, `piAlgAutMulEquivWreath`.

## Formalization Notes

None for the formalized statements; the nontriviality hypothesis `[Nontrivial B]` on injectivity
of the wreath-product action (line 182) is made explicit to exclude the zero ring, and all
decompositions are stated over arbitrary finite index types and exponent families `n : ι → ℕ`
(including `n i = 0`).
-/

namespace Papers.arxiv_2512_20187

public section

section UnitBasisPermutation

private def EOneCongrAddEquiv {A B : Type*} [Ring A] [Ring B]
    (f : A ≃+* B) {a : A} {b : B} (hab : f a = b) :
    ↥(EOne a) ≃+ ↥(EOne b) where
  toFun x := ⟨f x.1, by rw [mem_EOne_iff, ← hab, ← map_mul, mem_EOne_iff.mp x.2]⟩
  invFun y := ⟨f.symm y.1, by
    rw [mem_EOne_iff]
    apply f.injective
    rw [map_mul, f.apply_symm_apply, hab]
    exact mem_EOne_iff.mp y.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  map_add' x y := Subtype.ext (map_add f x.1 y.1)

private theorem EOneCongrAddEquiv_mul {A B : Type*} [Ring A] [Ring B]
    (f : A ≃+* B) {a : A} {b : B} (hab : f a = b) (x y : ↥(EOne a)) :
    EOneCongrAddEquiv f hab (x * y) =
      EOneCongrAddEquiv f hab x * EOneCongrAddEquiv f hab y :=
  Subtype.ext (map_mul f x.1 y.1)

private def EOneCongrLinearEquiv {K A B : Type*} [CommSemiring K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] (f : A ≃ₐ[K] B) {a : A} {b : B} (hab : f a = b) :
    ↥(EOne a) ≃ₗ[K] ↥(EOne b) :=
  { EOneCongrAddEquiv f.toRingEquiv hab with
    map_smul' := fun k x ↦ Subtype.ext (map_smul f k x.1) }

private theorem unitBasis_snd_injective {ι : Type*} [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (n : ι → ℕ) (i : ι) [Nontrivial (R i)] :
    Function.Injective (fun j : Fin (n i) ↦ unitBasis R n i j) := by
  intro j₁ j₂ h
  have h1 := congrArg (fun x : ∀ k, Fin (n k) → R k ↦ x i j₁) h
  by_cases hj : j₁ = j₂
  · exact hj
  · simp [hj] at h1

/-- A ring automorphism of `∀ i, Fin (n i) → R i` maps each unit basis idempotent `1_{i,j}` to
a unique `1_{i,k}` in the same factor block `i`. -/
theorem ringAut_maps_unitBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    {n : ι → ℕ} (f : (∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i))
    (i : ι) (j : Fin (n i)) :
    ∃! k : Fin (n i), f (unitBasis R n i j) = unitBasis R n i k := by
  have hfid : IsIdempotentElem (f (unitBasis R n i j)) :=
    (isIdempotentElem_unitBasis R n i j).map f.toRingHom
  let e : ↥(EOne (f (unitBasis R n i j))) ≃+ ↥(EOne (unitBasis R n i j)) :=
    EOneCongrAddEquiv f.symm (f.symm_apply_apply _)
  have hemul : ∀ x y, e (x * y) = e x * e y :=
    EOneCongrAddEquiv_mul f.symm (f.symm_apply_apply _)
  obtain ⟨k, hk⟩ :=
    (exists_addEquiv_mul_EOne_unitBasis_iff R hR hpair hfid i j).mp ⟨e, hemul⟩
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  let _ := (hR i).nontrivial
  exact unitBasis_snd_injective R n i (hk'.symm.trans hk)

/-- A `K`-algebra automorphism of `∀ i, Fin (n i) → R i` maps each unit basis idempotent
`1_{i,j}` to a unique `1_{i,k}` in the same factor block `i`. -/
theorem algAut_maps_unitBasis {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    {n : ι → ℕ} (f : (∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i))
    (i : ι) (j : Fin (n i)) :
    ∃! k : Fin (n i), f (unitBasis R n i j) = unitBasis R n i k := by
  have hfid : IsIdempotentElem (f (unitBasis R n i j)) :=
    (isIdempotentElem_unitBasis R n i j).map f.toRingHom
  let e : ↥(EOne (f (unitBasis R n i j))) ≃ₗ[K] ↥(EOne (unitBasis R n i j)) :=
    EOneCongrLinearEquiv f.symm (f.symm_apply_apply _)
  have hemul : ∀ x y, e (x * y) = e x * e y :=
    EOneCongrAddEquiv_mul f.symm.toRingEquiv (f.symm_apply_apply _)
  obtain ⟨k, hk⟩ :=
    (exists_linearEquiv_mul_EOne_unitBasis_iff R hR hpair hfid i j).mp ⟨e, hemul⟩
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  let _ := (hR i).nontrivial
  exact unitBasis_snd_injective R n i (hk'.symm.trans hk)

private theorem perm_of_maps_unitBasis {ι : Type*} [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, Nontrivial (R i))
    {n : ι → ℕ} (f : (∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i)) (i : ι)
    (hf : ∀ j : Fin (n i), ∃ k : Fin (n i), f (unitBasis R n i j) = unitBasis R n i k)
    (hfs : ∀ k : Fin (n i),
      ∃ j : Fin (n i), f.symm (unitBasis R n i k) = unitBasis R n i j) :
    ∃ σ : Equiv.Perm (Fin (n i)), ∀ j, f (unitBasis R n i j) = unitBasis R n i (σ j) := by
  classical
  choose toFun hto using hf
  choose invFun hinv using hfs
  let _ := hR i
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun j ↦ unitBasis_snd_injective R n i <| by
      dsimp only
      rw [← hinv (toFun j), ← hto j, f.symm_apply_apply]
    right_inv := fun k ↦ unitBasis_snd_injective R n i <| by
      dsimp only
      rw [← hto (invFun k), ← hinv k, f.apply_symm_apply] }, hto⟩

/-- A ring automorphism of `∀ i, Fin (n i) → R i` permutes the unit basis idempotents within
each block `i`. -/
theorem ringAut_permutes_unitBasis {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    {n : ι → ℕ} (f : (∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i)) (i : ι) :
    ∃ σ : Equiv.Perm (Fin (n i)), ∀ j, f (unitBasis R n i j) = unitBasis R n i (σ j) :=
  perm_of_maps_unitBasis R (fun r ↦ (hR r).nontrivial) f i
    (fun j ↦ (ringAut_maps_unitBasis R hR hpair f i j).exists)
    (fun k ↦ (ringAut_maps_unitBasis R hR hpair f.symm i k).exists)

/-- A `K`-algebra automorphism of `∀ i, Fin (n i) → R i` permutes the unit basis idempotents
within each block `i`. -/
theorem algAut_permutes_unitBasis {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    {n : ι → ℕ} (f : (∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i)) (i : ι) :
    ∃ σ : Equiv.Perm (Fin (n i)), ∀ j, f (unitBasis R n i j) = unitBasis R n i (σ j) :=
  perm_of_maps_unitBasis R (fun r ↦ (hR r).nontrivial) f.toRingEquiv i
    (fun j ↦ (algAut_maps_unitBasis R hR hpair f i j).exists)
    (fun k ↦ (algAut_maps_unitBasis R hR hpair f.symm i k).exists)

/-- Restriction of a ring automorphism `f` mapping `1_{i,j}` to `1_{i,k}` to a ring isomorphism
`E₁(1_{i,j}) ≃+* E₁(1_{i,k})`. -/
def EOneUnitBasisCongrRingEquiv {ι : Type*} [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (n : ι → ℕ)
    (f : (∀ r, Fin (n r) → R r) ≃+* (∀ r, Fin (n r) → R r))
    {i : ι} {j k : Fin (n i)} (h : f (unitBasis R n i j) = unitBasis R n i k) :
    ↥(EOne (unitBasis R n i j)) ≃+* ↥(EOne (unitBasis R n i k)) :=
  { EOneCongrAddEquiv f h with
    map_mul' := EOneCongrAddEquiv_mul f h }

@[simp]
theorem EOneUnitBasisCongrRingEquiv_coe {ι : Type*} [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (n : ι → ℕ)
    (f : (∀ r, Fin (n r) → R r) ≃+* (∀ r, Fin (n r) → R r))
    {i : ι} {j k : Fin (n i)} (h : f (unitBasis R n i j) = unitBasis R n i k)
    (x : ↥(EOne (unitBasis R n i j))) :
    ((EOneUnitBasisCongrRingEquiv R n f h x : ↥(EOne (unitBasis R n i k))) :
      ∀ r, Fin (n r) → R r) = f x.1 := by
  simp [EOneUnitBasisCongrRingEquiv, EOneCongrAddEquiv]

/-- Restriction of a `K`-algebra automorphism `f` mapping `1_{i,j}` to `1_{i,k}` to a
`K`-algebra isomorphism `E₁(1_{i,j}) ≃ₐ[K] E₁(1_{i,k})`. -/
def EOneUnitBasisCongrAlgEquiv {K ι : Type*} [CommSemiring K] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)] (n : ι → ℕ)
    (f : (∀ r, Fin (n r) → R r) ≃ₐ[K] (∀ r, Fin (n r) → R r))
    {i : ι} {j k : Fin (n i)} (h : f (unitBasis R n i j) = unitBasis R n i k) :
    ↥(EOne (unitBasis R n i j)) ≃ₐ[K] ↥(EOne (unitBasis R n i k)) :=
  { toFun := EOneUnitBasisCongrRingEquiv R n f.toRingEquiv h
    invFun := (EOneUnitBasisCongrRingEquiv R n f.toRingEquiv h).symm
    left_inv := (EOneUnitBasisCongrRingEquiv R n f.toRingEquiv h).left_inv
    right_inv := (EOneUnitBasisCongrRingEquiv R n f.toRingEquiv h).right_inv
    map_mul' := (EOneUnitBasisCongrRingEquiv R n f.toRingEquiv h).map_mul'
    map_add' := (EOneUnitBasisCongrRingEquiv R n f.toRingEquiv h).map_add'
    commutes' := fun c ↦ Subtype.ext <| by
      rw [EOneUnitBasisCongrRingEquiv_coe, EOne.coe_algebraMap_unitBasis,
        EOne.coe_algebraMap_unitBasis, AlgEquiv.coe_toRingEquiv, map_smul, h] }

@[simp]
theorem EOneUnitBasisCongrAlgEquiv_coe {K ι : Type*} [CommSemiring K] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)] (n : ι → ℕ)
    (f : (∀ r, Fin (n r) → R r) ≃ₐ[K] (∀ r, Fin (n r) → R r))
    {i : ι} {j k : Fin (n i)} (h : f (unitBasis R n i j) = unitBasis R n i k)
    (x : ↥(EOne (unitBasis R n i j))) :
    ((EOneUnitBasisCongrAlgEquiv R n f h x : ↥(EOne (unitBasis R n i k))) :
      ∀ r, Fin (n r) → R r) = f x.1 := by
  rfl

/-- A ring automorphism of `∀ i, Fin (n i) → R i` permutes isomorphically the `n i` factor
subrings `E₁(1_{i,j})` within each block `i`. -/
theorem ringAut_permutes_EOne {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    {n : ι → ℕ} (f : (∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i)) (i : ι) :
    ∃ σ : Equiv.Perm (Fin (n i)),
      (∀ j, f (unitBasis R n i j) = unitBasis R n i (σ j)) ∧
      ∀ j, ∃ e : ↥(EOne (unitBasis R n i j)) ≃+* ↥(EOne (unitBasis R n i (σ j))),
        ∀ x, (e x : ∀ k, Fin (n k) → R k) = f x.1 := by
  obtain ⟨σ, hσ⟩ := ringAut_permutes_unitBasis R hR hpair f i
  exact ⟨σ, hσ, fun j ↦ ⟨EOneUnitBasisCongrRingEquiv R n f (hσ j), fun _ ↦ rfl⟩⟩

/-- A `K`-algebra automorphism of `∀ i, Fin (n i) → R i` permutes isomorphically the `n i`
factor subalgebras `E₁(1_{i,j})` within each block `i`. -/
theorem algAut_permutes_EOne {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    {n : ι → ℕ} (f : (∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i)) (i : ι) :
    ∃ σ : Equiv.Perm (Fin (n i)),
      (∀ j, f (unitBasis R n i j) = unitBasis R n i (σ j)) ∧
      ∀ j, ∃ e : ↥(EOne (unitBasis R n i j)) ≃ₐ[K] ↥(EOne (unitBasis R n i (σ j))),
        ∀ x, (e x : ∀ k, Fin (n k) → R k) = f x.1 := by
  obtain ⟨σ, hσ⟩ := algAut_permutes_unitBasis R hR hpair f i
  exact ⟨σ, hσ, fun j ↦ ⟨EOneUnitBasisCongrAlgEquiv R n f (hσ j), fun _ ↦ rfl⟩⟩

end UnitBasisPermutation

section BlockStabilization

private theorem piSingle_one_eq_sum_unitBasis {ι : Type*} [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (n : ι → ℕ) (i : ι) :
    (Pi.single i (1 : Fin (n i) → R i) : ∀ k, Fin (n k) → R k) =
      ∑ j : Fin (n i), unitBasis R n i j := by
  ext k l
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same, Pi.one_apply, Finset.sum_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hl
      exact False.elim (hl (Finset.mem_univ l))
  · rw [Pi.single_eq_of_ne hk, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_zero]
    · simp
    · intro j _
      simp [hk]

private theorem map_piSingle_one_of_perm {ι : Type*} [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] {n : ι → ℕ}
    (f : (∀ k, Fin (n k) → R k) ≃+* (∀ k, Fin (n k) → R k)) (i : ι)
    (σ : Equiv.Perm (Fin (n i)))
    (hσ : ∀ j, f (unitBasis R n i j) = unitBasis R n i (σ j)) :
    f (Pi.single i (1 : Fin (n i) → R i)) = Pi.single i 1 := by
  rw [piSingle_one_eq_sum_unitBasis, map_sum]
  simp_rw [hσ]
  rw [Equiv.sum_comp σ (unitBasis R n i), ← piSingle_one_eq_sum_unitBasis]

private theorem piSingle_one_mul_eq {ι : Type*} [DecidableEq ι]
    (A : ι → Type*) [∀ i, Ring (A i)] (i : ι) (x : ∀ k, A k) :
    Pi.single i (1 : A i) * x = Pi.single i (x i) := by
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

private theorem ringEquiv_map_piSingle_of_fix {ι : Type*} [DecidableEq ι]
    (A : ι → Type*) [∀ i, Ring (A i)]
    (f : (∀ k, A k) ≃+* (∀ k, A k)) (i : ι)
    (hf1 : f (Pi.single i (1 : A i)) = Pi.single i 1) (v : A i) :
    f (Pi.single i v) = Pi.single i ((f (Pi.single i v)) i) := by
  have hmul : Pi.single i v = Pi.single i (1 : A i) * Pi.single i v := by
    rw [piSingle_one_mul_eq, Pi.single_eq_same]
  conv_lhs => rw [hmul, map_mul, hf1, piSingle_one_mul_eq]

private theorem ringEquiv_symm_fix_piSingle_one {ι : Type*} [DecidableEq ι]
    (A : ι → Type*) [∀ i, Ring (A i)]
    (f : (∀ k, A k) ≃+* (∀ k, A k)) (i : ι)
    (hf1 : f (Pi.single i (1 : A i)) = Pi.single i 1) :
    f.symm (Pi.single i (1 : A i)) = Pi.single i 1 :=
  (f.symm_apply_eq).mpr hf1.symm

private theorem ringEquiv_apply_coord_of_fix {ι : Type*} [DecidableEq ι]
    (A : ι → Type*) [∀ i, Ring (A i)]
    (f : (∀ k, A k) ≃+* (∀ k, A k)) (i : ι)
    (hf1 : f (Pi.single i (1 : A i)) = Pi.single i 1) (x : ∀ k, A k) :
    (f x) i = (f (Pi.single i (x i))) i := by
  have h1 : Pi.single i ((f x) i) = f (Pi.single i (x i)) := by
    calc
      Pi.single i ((f x) i) = Pi.single i (1 : A i) * f x :=
        (piSingle_one_mul_eq A i (f x)).symm
      _ = f (Pi.single i 1) * f x := by rw [hf1]
      _ = f (Pi.single i 1 * x) := (map_mul f _ _).symm
      _ = f (Pi.single i (x i)) := by rw [piSingle_one_mul_eq]
  simpa using congrArg (fun y : ∀ k, A k ↦ y i) h1

private def blockRestrictOfFix {ι : Type*} [DecidableEq ι]
    (A : ι → Type*) [∀ i, Ring (A i)]
    (f : (∀ k, A k) ≃+* (∀ k, A k)) (i : ι)
    (hf1 : f (Pi.single i (1 : A i)) = Pi.single i 1) :
    A i ≃+* A i where
  toFun v := (f (Pi.single i v)) i
  invFun w := (f.symm (Pi.single i w)) i
  left_inv v := by
    have hv := ringEquiv_map_piSingle_of_fix A f i hf1 v
    have h := congrArg (fun y : ∀ k, A k ↦ (f.symm y) i) hv.symm
    simpa [f.symm_apply_apply] using h
  right_inv w := by
    have hfs1 := ringEquiv_symm_fix_piSingle_one A f i hf1
    have hw := ringEquiv_map_piSingle_of_fix A f.symm i hfs1 w
    have h := congrArg (fun y : ∀ k, A k ↦ (f y) i) hw.symm
    simpa [f.apply_symm_apply] using h
  map_mul' v₁ v₂ := by
    have hm : Pi.single i (v₁ * v₂) = Pi.single i v₁ * Pi.single i v₂ := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [hm, map_mul, Pi.mul_apply]
  map_add' v₁ v₂ := by
    have ha : Pi.single i (v₁ + v₂) = Pi.single i v₁ + Pi.single i v₂ := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [ha, map_add, Pi.add_apply]

/-- A ring automorphism of `∀ i, Fin (n i) → R i` fixes the block unit `Pi.single i 1`. -/
theorem ringAut_map_piSingle_one {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    {n : ι → ℕ} (f : (∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i)) (i : ι) :
    f (Pi.single i (1 : Fin (n i) → R i)) = Pi.single i 1 := by
  obtain ⟨σ, hσ⟩ := ringAut_permutes_unitBasis R hR hpair f i
  exact map_piSingle_one_of_perm R f i σ hσ

/-- A `K`-algebra automorphism of `∀ i, Fin (n i) → R i` fixes the block unit `Pi.single i 1`. -/
theorem algAut_map_piSingle_one {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    {n : ι → ℕ} (f : (∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i)) (i : ι) :
    f (Pi.single i (1 : Fin (n i) → R i)) = Pi.single i 1 := by
  obtain ⟨σ, hσ⟩ := algAut_permutes_unitBasis R hR hpair f i
  exact map_piSingle_one_of_perm R f.toRingEquiv i σ hσ

/-- Coordinate restriction of a ring automorphism `f` of `∀ i, Fin (n i) → R i` to the `i`-th
factor `Fin (n i) → R i`. -/
def blockRestrictRingEquiv {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    (n : ι → ℕ) (f : (∀ k, Fin (n k) → R k) ≃+* (∀ k, Fin (n k) → R k)) (i : ι) :
    (Fin (n i) → R i) ≃+* (Fin (n i) → R i) :=
  blockRestrictOfFix (fun k ↦ Fin (n k) → R k) f i
    (ringAut_map_piSingle_one R hR hpair f i)

@[simp]
theorem blockRestrictRingEquiv_apply {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    (n : ι → ℕ) (f : (∀ k, Fin (n k) → R k) ≃+* (∀ k, Fin (n k) → R k)) (i : ι)
    (v : Fin (n i) → R i) :
    blockRestrictRingEquiv R hR hpair n f i v = (f (Pi.single i v)) i := by
  simp [blockRestrictRingEquiv, blockRestrictOfFix]

@[simp]
theorem blockRestrictRingEquiv_symm_apply {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    (n : ι → ℕ) (f : (∀ k, Fin (n k) → R k) ≃+* (∀ k, Fin (n k) → R k)) (i : ι)
    (w : Fin (n i) → R i) :
    (blockRestrictRingEquiv R hR hpair n f i).symm w = (f.symm (Pi.single i w)) i := by
  simp [blockRestrictRingEquiv, blockRestrictOfFix]

/-- A ring automorphism stabilizes each block `Fin (n i) → R i` and acts on `Pi.single i v` via
`blockRestrictRingEquiv`. -/
theorem ringAut_map_piSingle {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    {n : ι → ℕ} (f : (∀ k, Fin (n k) → R k) ≃+* (∀ k, Fin (n k) → R k)) (i : ι)
    (v : Fin (n i) → R i) :
    f (Pi.single i v) = Pi.single i (blockRestrictRingEquiv R hR hpair n f i v) := by
  rw [blockRestrictRingEquiv_apply]
  exact ringEquiv_map_piSingle_of_fix (fun k ↦ Fin (n k) → R k) f i
    (ringAut_map_piSingle_one R hR hpair f i) v

/-- Evaluating `blockRestrictRingEquiv` at the `i`-th coordinate of `x` recovers `(f x) i`. -/
theorem blockRestrictRingEquiv_apply_coord {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂))
    (n : ι → ℕ) (f : (∀ k, Fin (n k) → R k) ≃+* (∀ k, Fin (n k) → R k)) (i : ι)
    (x : ∀ k, Fin (n k) → R k) :
    blockRestrictRingEquiv R hR hpair n f i (x i) = (f x) i := by
  rw [blockRestrictRingEquiv_apply]
  exact (ringEquiv_apply_coord_of_fix (fun k ↦ Fin (n k) → R k) f i
    (ringAut_map_piSingle_one R hR hpair f i) x).symm

/-- Coordinate restriction of a `K`-algebra automorphism `f` of `∀ i, Fin (n i) → R i` to the
`i`-th factor `Fin (n i) → R i`. -/
def blockRestrictAlgEquiv {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    (n : ι → ℕ) (f : (∀ k, Fin (n k) → R k) ≃ₐ[K] (∀ k, Fin (n k) → R k)) (i : ι) :
    (Fin (n i) → R i) ≃ₐ[K] (Fin (n i) → R i) :=
  { blockRestrictOfFix (fun k ↦ Fin (n k) → R k) f.toRingEquiv i
      (algAut_map_piSingle_one R hR hpair f i) with
    commutes' := fun c ↦ by
      have hf1 := algAut_map_piSingle_one R hR hpair f i
      have hsc : Pi.single i (algebraMap K (Fin (n i) → R i) c) =
          c • (Pi.single i (1 : Fin (n i) → R i) : ∀ k, Fin (n k) → R k) := by
        ext k j
        by_cases hk : k = i
        · subst hk; simp [Algebra.algebraMap_eq_smul_one]
        · rw [Pi.single_eq_of_ne hk, Pi.smul_apply, Pi.single_eq_of_ne hk, smul_zero]
      change (f (Pi.single i (algebraMap K (Fin (n i) → R i) c))) i =
        algebraMap K (Fin (n i) → R i) c
      rw [hsc, map_smul, hf1]
      simp [Algebra.algebraMap_eq_smul_one] }

@[simp]
theorem blockRestrictAlgEquiv_apply {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    (n : ι → ℕ) (f : (∀ k, Fin (n k) → R k) ≃ₐ[K] (∀ k, Fin (n k) → R k)) (i : ι)
    (v : Fin (n i) → R i) :
    blockRestrictAlgEquiv R hR hpair n f i v = (f (Pi.single i v)) i := by
  rfl

@[simp]
theorem blockRestrictAlgEquiv_symm_apply {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    (n : ι → ℕ) (f : (∀ k, Fin (n k) → R k) ≃ₐ[K] (∀ k, Fin (n k) → R k)) (i : ι)
    (w : Fin (n i) → R i) :
    (blockRestrictAlgEquiv R hR hpair n f i).symm w = (f.symm (Pi.single i w)) i := by
  rfl

/-- A `K`-algebra automorphism stabilizes each block `Fin (n i) → R i` and acts on `Pi.single i v`
via `blockRestrictAlgEquiv`. -/
theorem algAut_map_piSingle {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    {n : ι → ℕ} (f : (∀ k, Fin (n k) → R k) ≃ₐ[K] (∀ k, Fin (n k) → R k)) (i : ι)
    (v : Fin (n i) → R i) :
    f (Pi.single i v) = Pi.single i (blockRestrictAlgEquiv R hR hpair n f i v) := by
  rw [blockRestrictAlgEquiv_apply]
  exact ringEquiv_map_piSingle_of_fix (fun k ↦ Fin (n k) → R k) f.toRingEquiv i
    (algAut_map_piSingle_one R hR hpair f i) v

/-- Evaluating `blockRestrictAlgEquiv` at the `i`-th coordinate of `x` recovers `(f x) i`. -/
theorem blockRestrictAlgEquiv_apply_coord {K ι : Type*} [CommSemiring K]
    [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂))
    (n : ι → ℕ) (f : (∀ k, Fin (n k) → R k) ≃ₐ[K] (∀ k, Fin (n k) → R k)) (i : ι)
    (x : ∀ k, Fin (n k) → R k) :
    blockRestrictAlgEquiv R hR hpair n f i (x i) = (f x) i := by
  rw [blockRestrictAlgEquiv_apply]
  exact (ringEquiv_apply_coord_of_fix (fun k ↦ Fin (n k) → R k) f.toRingEquiv i
    (algAut_map_piSingle_one R hR hpair f i) x).symm

end BlockStabilization

section BlockProductDecomposition

/-- The product homomorphism `Φ` assembling block ring automorphisms into a ring automorphism of
`∀ i, Fin (n i) → R i`. -/
def piBlockAutPhiRing {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)] (n : ι → ℕ) :
    (∀ i, (Fin (n i) → R i) ≃+* (Fin (n i) → R i)) →*
      ((∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i)) where
  toFun g := RingEquiv.piCongrRight g
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem piBlockAutPhiRing_apply {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)] (n : ι → ℕ)
    (g : ∀ i, (Fin (n i) → R i) ≃+* (Fin (n i) → R i)) (x : ∀ i, Fin (n i) → R i) (i : ι) :
    piBlockAutPhiRing R n g x i = g i (x i) := by
  rfl

@[simp]
theorem piBlockAutPhiRing_symm_apply {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)] (n : ι → ℕ)
    (g : ∀ i, (Fin (n i) → R i) ≃+* (Fin (n i) → R i)) (x : ∀ i, Fin (n i) → R i) (i : ι) :
    (piBlockAutPhiRing R n g).symm x i = (g i).symm (x i) := by
  rfl

/-- The product homomorphism `Φ` assembling block `K`-algebra automorphisms into a `K`-algebra
automorphism of `∀ i, Fin (n i) → R i`. -/
def piBlockAutPhiAlg {K ι : Type*} [CommSemiring K]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)] (n : ι → ℕ) :
    (∀ i, (Fin (n i) → R i) ≃ₐ[K] (Fin (n i) → R i)) →*
      ((∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i)) where
  toFun g := AlgEquiv.piCongrRight g
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem piBlockAutPhiAlg_apply {K ι : Type*} [CommSemiring K]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)] (n : ι → ℕ)
    (g : ∀ i, (Fin (n i) → R i) ≃ₐ[K] (Fin (n i) → R i)) (x : ∀ i, Fin (n i) → R i) (i : ι) :
    piBlockAutPhiAlg R n g x i = g i (x i) := by
  rfl

@[simp]
theorem piBlockAutPhiAlg_symm_apply {K ι : Type*} [CommSemiring K]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)] (n : ι → ℕ)
    (g : ∀ i, (Fin (n i) → R i) ≃ₐ[K] (Fin (n i) → R i)) (x : ∀ i, Fin (n i) → R i) (i : ι) :
    (piBlockAutPhiAlg R n g).symm x i = (g i).symm (x i) := by
  rfl

/-- Natural group isomorphism `Ψ` between the ring automorphism group of `∀ i, Fin (n i) → R i`
and the product of the block ring automorphism groups `∀ i, ((Fin (n i) → R i) ≃+* ...)`, with
inverse `Φ`. -/
def piBlockAutMulEquivRing {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂)) (n : ι → ℕ) :
    ((∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i)) ≃*
      ∀ i, ((Fin (n i) → R i) ≃+* (Fin (n i) → R i)) where
  toFun f i := blockRestrictRingEquiv R hR hpair n f i
  invFun := piBlockAutPhiRing R n
  left_inv f := RingEquiv.ext fun x ↦ funext fun i ↦
    blockRestrictRingEquiv_apply_coord R hR hpair n f i x
  right_inv g := funext fun i ↦ RingEquiv.ext fun v ↦ by simp
  map_mul' f₁ f₂ := funext fun i ↦ RingEquiv.ext fun v ↦ by
    change f₁ (f₂ (Pi.single i v)) i =
      blockRestrictRingEquiv R hR hpair n f₁ i (blockRestrictRingEquiv R hR hpair n f₂ i v)
    rw [ringAut_map_piSingle R hR hpair f₂ i v, ← blockRestrictRingEquiv_apply]

@[simp]
theorem piBlockAutMulEquivRing_apply {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂)) (n : ι → ℕ)
    (f : (∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i)) (i : ι) :
    piBlockAutMulEquivRing R hR hpair n f i = blockRestrictRingEquiv R hR hpair n f i := by
  rfl

@[simp]
theorem piBlockAutMulEquivRing_symm_apply {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂)) (n : ι → ℕ)
    (g : ∀ i, (Fin (n i) → R i) ≃+* (Fin (n i) → R i)) :
    (piBlockAutMulEquivRing R hR hpair n).symm g = piBlockAutPhiRing R n g := by
  rfl

/-- Natural group isomorphism `Ψ` between the `K`-algebra automorphism group of
`∀ i, Fin (n i) → R i` and the product of the block `K`-algebra automorphism groups
`∀ i, ((Fin (n i) → R i) ≃ₐ[K] ...)`, with inverse `Φ`. -/
def piBlockAutMulEquivAlg {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂)) (n : ι → ℕ) :
    ((∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i)) ≃*
      ∀ i, ((Fin (n i) → R i) ≃ₐ[K] (Fin (n i) → R i)) where
  toFun f i := blockRestrictAlgEquiv R hR hpair n f i
  invFun := piBlockAutPhiAlg R n
  left_inv f := AlgEquiv.ext fun x ↦ funext fun i ↦
    blockRestrictAlgEquiv_apply_coord R hR hpair n f i x
  right_inv g := funext fun i ↦ AlgEquiv.ext fun v ↦ by simp
  map_mul' f₁ f₂ := funext fun i ↦ AlgEquiv.ext fun v ↦ by
    change f₁ (f₂ (Pi.single i v)) i =
      blockRestrictAlgEquiv R hR hpair n f₁ i (blockRestrictAlgEquiv R hR hpair n f₂ i v)
    rw [algAut_map_piSingle R hR hpair f₂ i v, ← blockRestrictAlgEquiv_apply]

@[simp]
theorem piBlockAutMulEquivAlg_apply {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂)) (n : ι → ℕ)
    (f : (∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i)) (i : ι) :
    piBlockAutMulEquivAlg R hR hpair n f i = blockRestrictAlgEquiv R hR hpair n f i := by
  rfl

@[simp]
theorem piBlockAutMulEquivAlg_symm_apply {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂)) (n : ι → ℕ)
    (g : ∀ i, (Fin (n i) → R i) ≃ₐ[K] (Fin (n i) → R i)) :
    (piBlockAutMulEquivAlg R hR hpair n).symm g = piBlockAutPhiAlg R n g := by
  rfl

end BlockProductDecomposition

section WreathAction

/-- The coordinate-permutation ring automorphism `f_σ` of `Fin n → B` associated to a permutation
`σ : Equiv.Perm (Fin n)`, sending `v` to `fun j ↦ v (σ⁻¹ j)`. -/
def permRingAut (B : Type*) [Ring B] (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (Fin n → B) ≃+* (Fin n → B) where
  toFun v j := v (σ⁻¹ j)
  invFun v j := v (σ j)
  left_inv v := funext fun j ↦ by simp
  right_inv v := funext fun j ↦ by simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem permRingAut_apply (B : Type*) [Ring B] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Fin n → B) (j : Fin n) :
    permRingAut B n σ v j = v (σ⁻¹ j) := by
  simp [permRingAut]

@[simp]
theorem permRingAut_symm_apply (B : Type*) [Ring B] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Fin n → B) (j : Fin n) :
    (permRingAut B n σ).symm v j = v (σ j) := by
  simp [permRingAut]

private def wreathToRingEquiv (B : Type*) [Ring B] (n : ℕ)
    (w : TauCeti.WreathProduct (B ≃+* B) (Fin n)) :
    (Fin n → B) ≃+* (Fin n → B) where
  toFun v j := w.left j (v (w.right⁻¹ j))
  invFun v j := (w.left (w.right j)).symm (v (w.right j))
  left_inv v := funext fun j ↦ by simp
  right_inv v := funext fun j ↦ by simp
  map_mul' v₁ v₂ := funext fun j ↦ by simp
  map_add' v₁ v₂ := funext fun j ↦ by simp

/-- The natural wreath-product homomorphism
`Θ : (B ≃+* B) ≀ S_n →* ((Fin n → B) ≃+* (Fin n → B))`,
sending `(f, σ)` to `v ↦ (j ↦ f j (v (σ⁻¹ j)))`. -/
def wreathToRingAutMonoidHom (B : Type*) [Ring B] (n : ℕ) :
    TauCeti.WreathProduct (B ≃+* B) (Fin n) →* ((Fin n → B) ≃+* (Fin n → B)) where
  toFun := wreathToRingEquiv B n
  map_one' := RingEquiv.ext fun v ↦ funext fun j ↦ by
    change (1 : TauCeti.WreathProduct (B ≃+* B) (Fin n)).left j
      (v ((1 : TauCeti.WreathProduct (B ≃+* B) (Fin n)).right⁻¹ j)) = v j
    simp
  map_mul' a b := RingEquiv.ext fun v ↦ funext fun j ↦ by
    change (a * b).left j (v ((a * b).right⁻¹ j)) =
      a.left j (b.left (a.right⁻¹ j) (v (b.right⁻¹ (a.right⁻¹ j))))
    simp [TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def]

@[simp]
theorem wreathToRingAutMonoidHom_apply (B : Type*) [Ring B] (n : ℕ)
    (w : TauCeti.WreathProduct (B ≃+* B) (Fin n)) (v : Fin n → B) (j : Fin n) :
    wreathToRingAutMonoidHom B n w v j = w.left j (v (w.right⁻¹ j)) := by
  simp [wreathToRingAutMonoidHom, wreathToRingEquiv]

@[simp]
theorem wreathToRingAutMonoidHom_symm_apply (B : Type*) [Ring B] (n : ℕ)
    (w : TauCeti.WreathProduct (B ≃+* B) (Fin n)) (v : Fin n → B) (j : Fin n) :
    (wreathToRingAutMonoidHom B n w).symm v j = (w.left (w.right j)).symm (v (w.right j)) := by
  simp [wreathToRingAutMonoidHom, wreathToRingEquiv]

/-- Factorization of `wreathToRingAutMonoidHom` into the product of the coordinatewise ring
automorphism `RingEquiv.piCongrRight w.left` and the coordinate permutation
`permRingAut B n w.right`. -/
theorem wreathToRingAutMonoidHom_eq_mul_permRingAut (B : Type*) [Ring B] (n : ℕ)
    (w : TauCeti.WreathProduct (B ≃+* B) (Fin n)) :
    wreathToRingAutMonoidHom B n w =
      RingEquiv.piCongrRight w.left * permRingAut B n w.right := by
  ext v j
  rfl

/-- Agreement of `wreathToRingAutMonoidHom` with `TauCeti.WreathProduct.productToPerm`. -/
theorem wreathToRingAutMonoidHom_eq_productToPerm (B : Type*) [Ring B] (n : ℕ)
    (w : TauCeti.WreathProduct (B ≃+* B) (Fin n)) :
    ⇑(wreathToRingAutMonoidHom B n w) =
      TauCeti.WreathProduct.productToPerm (B ≃+* B) (Fin n) B w := by
  funext v j
  rw [wreathToRingAutMonoidHom_apply, TauCeti.WreathProduct.productToPerm_apply]
  rfl

/-- For a nontrivial ring `B`, `wreathToRingAutMonoidHom B n` is injective. -/
theorem wreathToRingAutMonoidHom_injective (B : Type*) [Ring B] [Nontrivial B] (n : ℕ) :
    Function.Injective (wreathToRingAutMonoidHom B n) := by
  intro w₁ w₂ h
  apply TauCeti.WreathProduct.productToPerm_injective (B ≃+* B) (Fin n) B
  ext v j
  simpa only [← wreathToRingAutMonoidHom_eq_productToPerm] using
    congrArg (fun e : (Fin n → B) ≃+* (Fin n → B) ↦ e v j) h

/-- The coordinate-permutation `K`-algebra automorphism `f_σ` of `Fin n → B` associated to a
permutation `σ : Equiv.Perm (Fin n)`, sending `v` to `fun j ↦ v (σ⁻¹ j)`. -/
def permAlgAut (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (Fin n → B) ≃ₐ[K] (Fin n → B) where
  toFun v j := v (σ⁻¹ j)
  invFun v j := v (σ j)
  left_inv v := funext fun j ↦ by simp
  right_inv v := funext fun j ↦ by simp
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' c := funext fun j ↦ by simp

@[simp]
theorem permAlgAut_apply (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → B) (j : Fin n) :
    permAlgAut K B n σ v j = v (σ⁻¹ j) := by
  simp [permAlgAut]

@[simp]
theorem permAlgAut_symm_apply (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → B) (j : Fin n) :
    (permAlgAut K B n σ).symm v j = v (σ j) := by
  simp [permAlgAut]

/-- The natural wreath-product homomorphism
`Θ : (B ≃ₐ[K] B) ≀ S_n →* ((Fin n → B) ≃ₐ[K] (Fin n → B))`. -/
def wreathToAlgAutMonoidHom (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B] (n : ℕ) :
    TauCeti.WreathProduct (B ≃ₐ[K] B) (Fin n) →* ((Fin n → B) ≃ₐ[K] (Fin n → B)) where
  toFun w :=
    { toFun := fun v j ↦ w.left j (v (w.right⁻¹ j))
      invFun := fun v j ↦ (w.left (w.right j)).symm (v (w.right j))
      left_inv := fun v ↦ funext fun j ↦ by simp
      right_inv := fun v ↦ funext fun j ↦ by simp
      map_mul' := fun v₁ v₂ ↦ funext fun j ↦ by simp
      map_add' := fun v₁ v₂ ↦ funext fun j ↦ by simp
      commutes' := fun c ↦ funext fun j ↦ by simp }
  map_one' := AlgEquiv.ext fun v ↦ funext fun j ↦ by
    change (1 : TauCeti.WreathProduct (B ≃ₐ[K] B) (Fin n)).left j
      (v ((1 : TauCeti.WreathProduct (B ≃ₐ[K] B) (Fin n)).right⁻¹ j)) = v j
    simp
  map_mul' a b := AlgEquiv.ext fun v ↦ funext fun j ↦ by
    change (a * b).left j (v ((a * b).right⁻¹ j)) =
      a.left j (b.left (a.right⁻¹ j) (v (b.right⁻¹ (a.right⁻¹ j))))
    simp [TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def]

@[simp]
theorem wreathToAlgAutMonoidHom_apply (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B]
    (n : ℕ) (w : TauCeti.WreathProduct (B ≃ₐ[K] B) (Fin n)) (v : Fin n → B) (j : Fin n) :
    wreathToAlgAutMonoidHom K B n w v j = w.left j (v (w.right⁻¹ j)) := by
  simp [wreathToAlgAutMonoidHom]

@[simp]
theorem wreathToAlgAutMonoidHom_symm_apply (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B]
    (n : ℕ) (w : TauCeti.WreathProduct (B ≃ₐ[K] B) (Fin n)) (v : Fin n → B) (j : Fin n) :
    (wreathToAlgAutMonoidHom K B n w).symm v j = (w.left (w.right j)).symm (v (w.right j)) := by
  simp [wreathToAlgAutMonoidHom]

/-- Factorization of `wreathToAlgAutMonoidHom` into the product of the coordinatewise `K`-algebra
automorphism `AlgEquiv.piCongrRight w.left` and the coordinate permutation
`permAlgAut K B n w.right`. -/
theorem wreathToAlgAutMonoidHom_eq_mul_permAlgAut (K B : Type*) [CommSemiring K] [Ring B]
    [Algebra K B] (n : ℕ) (w : TauCeti.WreathProduct (B ≃ₐ[K] B) (Fin n)) :
    wreathToAlgAutMonoidHom K B n w =
      AlgEquiv.piCongrRight w.left * permAlgAut K B n w.right := by
  ext v j
  rfl

/-- Agreement of `wreathToAlgAutMonoidHom` with `TauCeti.WreathProduct.productToPerm`. -/
theorem wreathToAlgAutMonoidHom_eq_productToPerm (K B : Type*) [CommSemiring K] [Ring B]
    [Algebra K B] (n : ℕ) (w : TauCeti.WreathProduct (B ≃ₐ[K] B) (Fin n)) :
    ⇑(wreathToAlgAutMonoidHom K B n w) =
      TauCeti.WreathProduct.productToPerm (B ≃ₐ[K] B) (Fin n) B w := by
  funext v j
  rw [wreathToAlgAutMonoidHom_apply, TauCeti.WreathProduct.productToPerm_apply]
  rfl

/-- For a nontrivial `K`-algebra `B`, `wreathToAlgAutMonoidHom K B n` is injective. -/
theorem wreathToAlgAutMonoidHom_injective (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B]
    [Nontrivial B] (n : ℕ) :
    Function.Injective (wreathToAlgAutMonoidHom K B n) := by
  intro w₁ w₂ h
  apply TauCeti.WreathProduct.productToPerm_injective (B ≃ₐ[K] B) (Fin n) B
  ext v j
  simpa only [← wreathToAlgAutMonoidHom_eq_productToPerm] using
    congrArg (fun e : (Fin n → B) ≃ₐ[K] (Fin n → B) ↦ e v j) h

end WreathAction

section WreathSurjectivity

private def coordEquivOfPermPiSingle {B : Type*} [Ring B] {n : ℕ}
    (f : (Fin n → B) ≃+* (Fin n → B)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ j : Fin n, f (Pi.single j 1) = Pi.single (σ j) 1) (k : Fin n) :
    B ≃+* B where
  toFun r := (f (Pi.single (σ⁻¹ k) r)) k
  invFun s := (f.symm (Pi.single k s)) (σ⁻¹ k)
  left_inv r := by
    have hfr : f (Pi.single (σ⁻¹ k) r) =
        Pi.single k ((f (Pi.single (σ⁻¹ k) r)) k) := by
      have hm : (Pi.single (σ⁻¹ k) r : Fin n → B) =
          Pi.single (σ⁻¹ k) 1 * Pi.single (σ⁻¹ k) r := by
        ext j
        by_cases hj : j = σ⁻¹ k
        · subst hj; simp
        · rw [Pi.single_eq_of_ne hj, Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul]
      calc
        f (Pi.single (σ⁻¹ k) r) =
            f (Pi.single (σ⁻¹ k) 1) * f (Pi.single (σ⁻¹ k) r) := by
          conv_lhs => rw [hm, map_mul]
        _ = Pi.single k 1 * f (Pi.single (σ⁻¹ k) r) := by
          rw [hσ (σ⁻¹ k), Equiv.Perm.inv_def, σ.apply_symm_apply]
        _ = Pi.single k ((f (Pi.single (σ⁻¹ k) r)) k) :=
          piSingle_one_mul_eq (fun _ : Fin n ↦ B) k _
    have h := congrArg (fun y : Fin n → B ↦ (f.symm y) (σ⁻¹ k)) hfr.symm
    simpa [f.symm_apply_apply] using h
  right_inv s := by
    have hfs : f.symm (Pi.single k s) =
        Pi.single (σ⁻¹ k) ((f.symm (Pi.single k s)) (σ⁻¹ k)) := by
      have hm : (Pi.single k s : Fin n → B) = Pi.single k 1 * Pi.single k s := by
        ext j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      have hsymm1 : f.symm (Pi.single k (1 : B)) = Pi.single (σ⁻¹ k) 1 := by
        rw [f.symm_apply_eq, hσ (σ⁻¹ k), Equiv.Perm.inv_def, σ.apply_symm_apply]
      calc
        f.symm (Pi.single k s) = f.symm (Pi.single k 1) * f.symm (Pi.single k s) := by
          conv_lhs => rw [hm, map_mul]
        _ = Pi.single (σ⁻¹ k) 1 * f.symm (Pi.single k s) := by rw [hsymm1]
        _ = Pi.single (σ⁻¹ k) ((f.symm (Pi.single k s)) (σ⁻¹ k)) :=
          piSingle_one_mul_eq (fun _ : Fin n ↦ B) (σ⁻¹ k) _
    have h := congrArg (fun y : Fin n → B ↦ (f y) k) hfs.symm
    simpa [f.apply_symm_apply] using h
  map_mul' r₁ r₂ := by
    have hm : (Pi.single (σ⁻¹ k) (r₁ * r₂) : Fin n → B) =
        Pi.single (σ⁻¹ k) r₁ * Pi.single (σ⁻¹ k) r₂ := by
      ext j
      by_cases hj : j = σ⁻¹ k
      · subst hj; simp
      · rw [Pi.single_eq_of_ne hj, Pi.mul_apply, Pi.single_eq_of_ne hj, zero_mul]
    rw [hm, map_mul, Pi.mul_apply]
  map_add' r₁ r₂ := by
    have ha : (Pi.single (σ⁻¹ k) (r₁ + r₂) : Fin n → B) =
        Pi.single (σ⁻¹ k) r₁ + Pi.single (σ⁻¹ k) r₂ := by
      ext j
      by_cases hj : j = σ⁻¹ k
      · subst hj; simp
      · rw [Pi.single_eq_of_ne hj, Pi.add_apply, Pi.single_eq_of_ne hj,
          Pi.single_eq_of_ne hj, zero_add]
    rw [ha, map_add, Pi.add_apply]

private theorem finRingEquiv_apply_of_perm_piSingle {B : Type*} [Ring B] {n : ℕ}
    (f : (Fin n → B) ≃+* (Fin n → B)) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ j : Fin n, f (Pi.single j 1) = Pi.single (σ j) 1)
    (v : Fin n → B) (k : Fin n) :
    coordEquivOfPermPiSingle f σ hσ k (v (σ⁻¹ k)) = (f v) k := by
  have h1 : Pi.single k ((f v) k) = f (Pi.single (σ⁻¹ k) (v (σ⁻¹ k))) := by
    calc
      Pi.single k ((f v) k) = Pi.single k (1 : B) * f v :=
        (piSingle_one_mul_eq (fun _ : Fin n ↦ B) k (f v)).symm
      _ = f (Pi.single (σ⁻¹ k) 1) * f v := by
        rw [hσ (σ⁻¹ k), Equiv.Perm.inv_def, σ.apply_symm_apply]
      _ = f (Pi.single (σ⁻¹ k) 1 * v) := (map_mul f _ _).symm
      _ = f (Pi.single (σ⁻¹ k) (v (σ⁻¹ k))) := by
        rw [piSingle_one_mul_eq (fun _ : Fin n ↦ B) (σ⁻¹ k) v]
  simpa [coordEquivOfPermPiSingle] using (congrArg (fun y : Fin n → B ↦ y k) h1).symm

/-- For a two-idempotent ring `B`, `wreathToRingAutMonoidHom B n` is surjective. -/
theorem wreathToRingAutMonoidHom_surjective (B : Type*) [Ring B] (hB : IsTwoIdempotentRing B)
    (n : ℕ) :
    Function.Surjective (wreathToRingAutMonoidHom B n) := by
  intro f
  let e : (∀ _ : Unit, Fin n → B) ≃+* (Fin n → B) :=
    RingEquiv.piUnique (fun _ : Unit ↦ Fin n → B)
  let f' : (∀ _ : Unit, Fin n → B) ≃+* (∀ _ : Unit, Fin n → B) :=
    (e.trans f).trans e.symm
  have hpair : Pairwise fun i₁ i₂ : Unit ↦ IsEmpty (B ≃+* B) :=
    fun i₁ i₂ h ↦ False.elim (h (Subsingleton.elim i₁ i₂))
  obtain ⟨σ, hσ⟩ := ringAut_permutes_unitBasis (fun _ : Unit ↦ B) (fun _ ↦ hB) hpair f' ()
  have hσ' : ∀ j : Fin n, f (Pi.single j 1) = Pi.single (σ j) 1 := fun j ↦ by
    have h := congrArg (fun y : ∀ _ : Unit, Fin n → B ↦ y ()) (hσ j)
    simpa [f', e, unitBasis_def] using h
  refine ⟨⟨coordEquivOfPermPiSingle f σ hσ', σ⟩, RingEquiv.ext fun v ↦ funext fun k ↦ ?_⟩
  exact finRingEquiv_apply_of_perm_piSingle f σ hσ' v k

/-- Natural group isomorphism `(B ≃+* B) ≀ S_n ≃* ((Fin n → B) ≃+* (Fin n → B))` for a
two-idempotent ring `B`. -/
noncomputable def wreathRingAutMulEquiv (B : Type*) [Ring B] (hB : IsTwoIdempotentRing B)
    (n : ℕ) :
    TauCeti.WreathProduct (B ≃+* B) (Fin n) ≃* ((Fin n → B) ≃+* (Fin n → B)) :=
  let _ := hB.nontrivial
  MulEquiv.ofBijective (wreathToRingAutMonoidHom B n)
    ⟨wreathToRingAutMonoidHom_injective B n, wreathToRingAutMonoidHom_surjective B hB n⟩

/-- Definitional unfolding of `wreathRingAutMulEquiv`. -/
theorem wreathRingAutMulEquiv_def (B : Type*) [Ring B] (hB : IsTwoIdempotentRing B) (n : ℕ) :
    wreathRingAutMulEquiv B hB n =
      let _ := hB.nontrivial
      MulEquiv.ofBijective (wreathToRingAutMonoidHom B n)
        ⟨wreathToRingAutMonoidHom_injective B n, wreathToRingAutMonoidHom_surjective B hB n⟩ := by
  unfold wreathRingAutMulEquiv
  rfl

@[simp]
theorem wreathRingAutMulEquiv_apply (B : Type*) [Ring B] (hB : IsTwoIdempotentRing B) (n : ℕ)
    (w : TauCeti.WreathProduct (B ≃+* B) (Fin n)) :
    wreathRingAutMulEquiv B hB n w = wreathToRingAutMonoidHom B n w := by
  rfl

@[simp]
theorem wreathToRingAutMonoidHom_wreathRingAutMulEquiv_symm
    (B : Type*) [Ring B] (hB : IsTwoIdempotentRing B) (n : ℕ)
    (f : (Fin n → B) ≃+* (Fin n → B)) :
    wreathToRingAutMonoidHom B n ((wreathRingAutMulEquiv B hB n).symm f) = f := by
  rw [← wreathRingAutMulEquiv_apply B hB n, MulEquiv.apply_symm_apply]

/-- Evaluating the wreath-product preimage of a ring automorphism `f` at a vector `v` and
coordinate `j` recovers `f v j`. -/
theorem wreathRingAutMulEquiv_symm_apply_eval
    (B : Type*) [Ring B] (hB : IsTwoIdempotentRing B) (n : ℕ)
    (f : (Fin n → B) ≃+* (Fin n → B)) (v : Fin n → B) (j : Fin n) :
    ((wreathRingAutMulEquiv B hB n).symm f).left j
        (v (((wreathRingAutMulEquiv B hB n).symm f).right⁻¹ j)) = f v j := by
  rw [← wreathToRingAutMonoidHom_apply, wreathToRingAutMonoidHom_wreathRingAutMulEquiv_symm]

/-- For a two-idempotent `K`-algebra `B`, `wreathToAlgAutMonoidHom K B n` is surjective. -/
theorem wreathToAlgAutMonoidHom_surjective (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B]
    (hB : IsTwoIdempotentRing B) (n : ℕ) :
    Function.Surjective (wreathToAlgAutMonoidHom K B n) := by
  intro f
  let e : (∀ _ : Unit, Fin n → B) ≃ₐ[K] (Fin n → B) :=
    AlgEquiv.funUnique K Unit (Fin n → B)
  let f' : (∀ _ : Unit, Fin n → B) ≃ₐ[K] (∀ _ : Unit, Fin n → B) :=
    (e.trans f).trans e.symm
  have hpair : Pairwise fun i₁ i₂ : Unit ↦ IsEmpty (B ≃ₐ[K] B) :=
    fun i₁ i₂ h ↦ False.elim (h (Subsingleton.elim i₁ i₂))
  obtain ⟨σ, hσ⟩ := algAut_permutes_unitBasis (fun _ : Unit ↦ B) (fun _ ↦ hB) hpair f' ()
  have hσ' : ∀ j : Fin n, f (Pi.single j 1) = Pi.single (σ j) 1 := fun j ↦ by
    have h := congrArg (fun y : ∀ _ : Unit, Fin n → B ↦ y ()) (hσ j)
    simpa [f', e, unitBasis_def] using h
  let φ : Fin n → (B ≃ₐ[K] B) := fun k ↦
    { coordEquivOfPermPiSingle f.toRingEquiv σ hσ' k with
      commutes' := fun c ↦ by
        change (f (Pi.single (σ⁻¹ k) (algebraMap K B c))) k = algebraMap K B c
        have hsc : Pi.single (σ⁻¹ k) (algebraMap K B c) =
            c • (Pi.single (σ⁻¹ k) (1 : B) : Fin n → B) := by
          ext j
          by_cases hj : j = σ⁻¹ k
          · subst hj; simp [Algebra.algebraMap_eq_smul_one]
          · rw [Pi.single_eq_of_ne hj, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        rw [hsc, map_smul, hσ' (σ⁻¹ k), Equiv.Perm.inv_def, σ.apply_symm_apply]
        simp [Algebra.algebraMap_eq_smul_one] }
  refine ⟨⟨φ, σ⟩, AlgEquiv.ext fun v ↦ funext fun k ↦ ?_⟩
  exact finRingEquiv_apply_of_perm_piSingle f.toRingEquiv σ hσ' v k

/-- Natural group isomorphism `(B ≃ₐ[K] B) ≀ S_n ≃* ((Fin n → B) ≃ₐ[K] (Fin n → B))` for a
two-idempotent `K`-algebra `B`. -/
noncomputable def wreathAlgAutMulEquiv (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B]
    (hB : IsTwoIdempotentRing B) (n : ℕ) :
    TauCeti.WreathProduct (B ≃ₐ[K] B) (Fin n) ≃* ((Fin n → B) ≃ₐ[K] (Fin n → B)) :=
  let _ := hB.nontrivial
  MulEquiv.ofBijective (wreathToAlgAutMonoidHom K B n)
    ⟨wreathToAlgAutMonoidHom_injective K B n, wreathToAlgAutMonoidHom_surjective K B hB n⟩

/-- Definitional unfolding of `wreathAlgAutMulEquiv`. -/
theorem wreathAlgAutMulEquiv_def (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B]
    (hB : IsTwoIdempotentRing B) (n : ℕ) :
    wreathAlgAutMulEquiv K B hB n =
      let _ := hB.nontrivial
      MulEquiv.ofBijective (wreathToAlgAutMonoidHom K B n)
        ⟨wreathToAlgAutMonoidHom_injective K B n,
          wreathToAlgAutMonoidHom_surjective K B hB n⟩ := by
  unfold wreathAlgAutMulEquiv
  rfl

@[simp]
theorem wreathAlgAutMulEquiv_apply (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B]
    (hB : IsTwoIdempotentRing B) (n : ℕ)
    (w : TauCeti.WreathProduct (B ≃ₐ[K] B) (Fin n)) :
    wreathAlgAutMulEquiv K B hB n w = wreathToAlgAutMonoidHom K B n w := by
  rfl

@[simp]
theorem wreathToAlgAutMonoidHom_wreathAlgAutMulEquiv_symm
    (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B]
    (hB : IsTwoIdempotentRing B) (n : ℕ)
    (f : (Fin n → B) ≃ₐ[K] (Fin n → B)) :
    wreathToAlgAutMonoidHom K B n ((wreathAlgAutMulEquiv K B hB n).symm f) = f := by
  rw [← wreathAlgAutMulEquiv_apply K B hB n, MulEquiv.apply_symm_apply]

/-- Evaluating the wreath-product preimage of a `K`-algebra automorphism `f` at a vector `v` and
coordinate `j` recovers `f v j`. -/
theorem wreathAlgAutMulEquiv_symm_apply_eval
    (K B : Type*) [CommSemiring K] [Ring B] [Algebra K B]
    (hB : IsTwoIdempotentRing B) (n : ℕ)
    (f : (Fin n → B) ≃ₐ[K] (Fin n → B)) (v : Fin n → B) (j : Fin n) :
    ((wreathAlgAutMulEquiv K B hB n).symm f).left j
        (v (((wreathAlgAutMulEquiv K B hB n).symm f).right⁻¹ j)) = f v j := by
  rw [← wreathToAlgAutMonoidHom_apply, wreathToAlgAutMonoidHom_wreathAlgAutMulEquiv_symm]

end WreathSurjectivity

section WreathDecomposition

/-- Natural group isomorphism decomposing the ring automorphism group of `∀ i, Fin (n i) → R i`
into the product of wreath products `∀ i, (R i ≃+* R i) ≀ S_{n i}`. -/
noncomputable def piRingAutMulEquivWreath {ι : Type*} [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂)) (n : ι → ℕ) :
    ((∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i)) ≃*
      ∀ i, TauCeti.WreathProduct (R i ≃+* R i) (Fin (n i)) :=
  let _ := Classical.decEq ι
  (piBlockAutMulEquivRing R hR hpair n).trans
    (MulEquiv.piCongrRight fun i ↦ (wreathRingAutMulEquiv (R i) (hR i) (n i)).symm)

/-- Definitional unfolding of `piRingAutMulEquivWreath`. -/
theorem piRingAutMulEquivWreath_def {ι : Type*} [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂)) (n : ι → ℕ) :
    piRingAutMulEquivWreath R hR hpair n =
      let _ := Classical.decEq ι
      (piBlockAutMulEquivRing R hR hpair n).trans
        (MulEquiv.piCongrRight fun i ↦ (wreathRingAutMulEquiv (R i) (hR i) (n i)).symm) := by
  unfold piRingAutMulEquivWreath
  rfl

@[simp]
theorem piRingAutMulEquivWreath_apply {ι : Type*} [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂)) (n : ι → ℕ)
    (f : (∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i)) (i : ι) :
    piRingAutMulEquivWreath R hR hpair n f i =
      (wreathRingAutMulEquiv (R i) (hR i) (n i)).symm
        (blockRestrictRingEquiv R hR hpair n f i) := by
  rw [piRingAutMulEquivWreath_def]
  simp only [MulEquiv.trans_apply, MulEquiv.piCongrRight_apply, piBlockAutMulEquivRing_apply]
  congr 2

/-- Inverse action of `piRingAutMulEquivWreath` as an assembled product automorphism. -/
theorem piRingAutMulEquivWreath_symm_apply {ι : Type*} [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂)) (n : ι → ℕ)
    (w : ∀ i, TauCeti.WreathProduct (R i ≃+* R i) (Fin (n i))) :
    (piRingAutMulEquivWreath R hR hpair n).symm w =
      piBlockAutPhiRing R n (fun i ↦ wreathRingAutMulEquiv (R i) (hR i) (n i) (w i)) := by
  ext x i
  simp [piRingAutMulEquivWreath]

@[simp]
theorem piRingAutMulEquivWreath_symm_apply_apply {ι : Type*} [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂)) (n : ι → ℕ)
    (w : ∀ i, TauCeti.WreathProduct (R i ≃+* R i) (Fin (n i)))
    (x : ∀ i, Fin (n i) → R i) (i : ι) (j : Fin (n i)) :
    (piRingAutMulEquivWreath R hR hpair n).symm w x i j =
      (w i).left j (x i ((w i).right⁻¹ j)) := by
  simp [piRingAutMulEquivWreath]

/-- Evaluation of a ring automorphism `f` in terms of its wreath-product decomposition
`piRingAutMulEquivWreath R hR hpair n f`. -/
theorem ringAut_apply_of_wreath {ι : Type*} [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃+* R i₂)) (n : ι → ℕ)
    (f : (∀ i, Fin (n i) → R i) ≃+* (∀ i, Fin (n i) → R i))
    (x : ∀ i, Fin (n i) → R i) (i : ι) (j : Fin (n i)) :
    f x i j =
      ((piRingAutMulEquivWreath R hR hpair n f i).left j)
        (x i ((piRingAutMulEquivWreath R hR hpair n f i).right⁻¹ j)) := by
  have hf := ((piRingAutMulEquivWreath R hR hpair n).symm_apply_apply f).symm
  simpa only [piRingAutMulEquivWreath_symm_apply_apply] using
    congrArg (fun e : (∀ r, Fin (n r) → R r) ≃+* (∀ r, Fin (n r) → R r) ↦ e x i j) hf

/-- Natural group isomorphism decomposing the `K`-algebra automorphism group of
`∀ i, Fin (n i) → R i` into the product of wreath products
`∀ i, (R i ≃ₐ[K] R i) ≀ S_{n i}`. -/
noncomputable def piAlgAutMulEquivWreath {K ι : Type*} [CommSemiring K] [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂)) (n : ι → ℕ) :
    ((∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i)) ≃*
      ∀ i, TauCeti.WreathProduct (R i ≃ₐ[K] R i) (Fin (n i)) :=
  let _ := Classical.decEq ι
  (piBlockAutMulEquivAlg R hR hpair n).trans
    (MulEquiv.piCongrRight fun i ↦ (wreathAlgAutMulEquiv K (R i) (hR i) (n i)).symm)

/-- Definitional unfolding of `piAlgAutMulEquivWreath`. -/
theorem piAlgAutMulEquivWreath_def {K ι : Type*} [CommSemiring K] [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂)) (n : ι → ℕ) :
    piAlgAutMulEquivWreath R hR hpair n =
      let _ := Classical.decEq ι
      (piBlockAutMulEquivAlg R hR hpair n).trans
        (MulEquiv.piCongrRight fun i ↦ (wreathAlgAutMulEquiv K (R i) (hR i) (n i)).symm) := by
  unfold piAlgAutMulEquivWreath
  rfl

@[simp]
theorem piAlgAutMulEquivWreath_apply {K ι : Type*} [CommSemiring K] [Finite ι] [DecidableEq ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂)) (n : ι → ℕ)
    (f : (∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i)) (i : ι) :
    piAlgAutMulEquivWreath R hR hpair n f i =
      (wreathAlgAutMulEquiv K (R i) (hR i) (n i)).symm
        (blockRestrictAlgEquiv R hR hpair n f i) := by
  rw [piAlgAutMulEquivWreath_def]
  simp only [MulEquiv.trans_apply, MulEquiv.piCongrRight_apply, piBlockAutMulEquivAlg_apply]
  congr 2

/-- Inverse action of `piAlgAutMulEquivWreath` as an assembled product automorphism. -/
theorem piAlgAutMulEquivWreath_symm_apply {K ι : Type*} [CommSemiring K] [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂)) (n : ι → ℕ)
    (w : ∀ i, TauCeti.WreathProduct (R i ≃ₐ[K] R i) (Fin (n i))) :
    (piAlgAutMulEquivWreath R hR hpair n).symm w =
      piBlockAutPhiAlg R n
        (fun i ↦ wreathAlgAutMulEquiv K (R i) (hR i) (n i) (w i)) := by
  ext x i
  simp [piAlgAutMulEquivWreath]

@[simp]
theorem piAlgAutMulEquivWreath_symm_apply_apply {K ι : Type*} [CommSemiring K] [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂)) (n : ι → ℕ)
    (w : ∀ i, TauCeti.WreathProduct (R i ≃ₐ[K] R i) (Fin (n i)))
    (x : ∀ i, Fin (n i) → R i) (i : ι) (j : Fin (n i)) :
    (piAlgAutMulEquivWreath R hR hpair n).symm w x i j =
      (w i).left j (x i ((w i).right⁻¹ j)) := by
  simp [piAlgAutMulEquivWreath]

/-- Evaluation of a `K`-algebra automorphism `f` in terms of its wreath-product decomposition
`piAlgAutMulEquivWreath R hR hpair n f`. -/
theorem algAut_apply_of_wreath {K ι : Type*} [CommSemiring K] [Finite ι]
    (R : ι → Type*) [∀ i, Ring (R i)] [∀ i, Algebra K (R i)]
    (hR : ∀ i, IsTwoIdempotentRing (R i))
    (hpair : Pairwise fun i₁ i₂ ↦ IsEmpty (R i₁ ≃ₐ[K] R i₂)) (n : ι → ℕ)
    (f : (∀ i, Fin (n i) → R i) ≃ₐ[K] (∀ i, Fin (n i) → R i))
    (x : ∀ i, Fin (n i) → R i) (i : ι) (j : Fin (n i)) :
    f x i j =
      ((piAlgAutMulEquivWreath R hR hpair n f i).left j)
        (x i ((piAlgAutMulEquivWreath R hR hpair n f i).right⁻¹ j)) := by
  have hf := ((piAlgAutMulEquivWreath R hR hpair n).symm_apply_apply f).symm
  simpa only [piAlgAutMulEquivWreath_symm_apply_apply] using
    congrArg (fun e : (∀ r, Fin (n r) → R r) ≃ₐ[K] (∀ r, Fin (n r) → R r) ↦ e x i j) hf

end WreathDecomposition

section SanityChecks

private theorem sanityAlg_twoIdem : ∀ i : Fin 2, IsTwoIdempotentRing (sanityAlg i)
  | ⟨0, _⟩ => isTwoIdempotentRing_of_isDomain ℚ
  | ⟨1, _⟩ => isTwoIdempotentRing_dualNumber ℚ (isTwoIdempotentRing_of_isDomain ℚ)

private theorem sanityAlg_pair :
    Pairwise fun i₁ i₂ : Fin 2 ↦ IsEmpty (sanityAlg i₁ ≃ₐ[ℚ] sanityAlg i₂) := by
  intro i₁ i₂ hne
  fin_cases i₁ <;> fin_cases i₂
  · exact False.elim (hne rfl)
  · exact ⟨fun e ↦ isEmpty_rat_ringEquiv_dualNumber_rat.false e.toRingEquiv⟩
  · exact ⟨fun e ↦ isEmpty_rat_ringEquiv_dualNumber_rat.false e.symm.toRingEquiv⟩
  · exact False.elim (hne rfl)

private def piFinTwoMulEquiv (G : Fin 2 → Type*) [∀ i, Group (G i)] :
    (∀ i, G i) ≃* G 0 × G 1 where
  toFun f := (f 0, f 1)
  invFun p i := Fin.cases p.1 (fun ⟨0, _⟩ ↦ p.2) i
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Non-vacuity witness on `ℚ × (DualNumber ℚ)^2`: `piAlgAutMulEquivWreath` decomposes its
`ℚ`-algebra automorphism group into
`(ℚ ≃ₐ[ℚ] ℚ) ≀ S_1 × (DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) ≀ S_2`. -/
noncomputable def sanity_rat_dualNumber_autEquivWreath :
    ((∀ i : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) i) → sanityAlg i) ≃ₐ[ℚ]
      (∀ i : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) i) → sanityAlg i)) ≃*
      TauCeti.WreathProduct (ℚ ≃ₐ[ℚ] ℚ) (Fin 1) ×
        TauCeti.WreathProduct (DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) (Fin 2) :=
  (piAlgAutMulEquivWreath sanityAlg sanityAlg_twoIdem sanityAlg_pair ![1, 2]).trans
    (piFinTwoMulEquiv fun i ↦
      TauCeti.WreathProduct (sanityAlg i ≃ₐ[ℚ] sanityAlg i) (Fin ((![1, 2] : Fin 2 → ℕ) i)))

/-- The `ℚ`-algebra automorphism of `DualNumber ℚ` scaling the dual unit `ε` by `2`. -/
def dualNumberDoubleEps : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ where
  toFun z := TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (2 * z.snd)
  invFun z := TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (z.snd / 2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp; ring
  map_mul' z₁ z₂ := by
    ext <;> simp
    ring
  map_add' z₁ z₂ := by ext <;> simp [mul_add]
  commutes' q := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

@[simp]
theorem dualNumberDoubleEps_apply (z : DualNumber ℚ) :
    dualNumberDoubleEps z = ⟨z.fst, 2 * z.snd⟩ := by
  ext <;> simp [dualNumberDoubleEps]

/-- Non-vacuity witness: a concrete element of the wreath-product model maps to an automorphism of
`ℚ × (DualNumber ℚ)^2` swapping the two `DualNumber ℚ` coordinates and scaling `ε` by `2` on one
of them. -/
theorem sanity_rat_dualNumber_swap_scale
    (x : ∀ i : Fin 2, Fin ((![1, 2] : Fin 2 → ℕ) i) → sanityAlg i) :
    let w : TauCeti.WreathProduct (ℚ ≃ₐ[ℚ] ℚ) (Fin 1) ×
        TauCeti.WreathProduct (DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) (Fin 2) :=
      (1, ⟨fun j ↦ if j = 0 then dualNumberDoubleEps else AlgEquiv.refl, Equiv.swap 0 1⟩)
    (sanity_rat_dualNumber_autEquivWreath.symm w) x 1 (0 : Fin 2) =
      dualNumberDoubleEps (x 1 (1 : Fin 2)) ∧
    (sanity_rat_dualNumber_autEquivWreath.symm w) x 1 (1 : Fin 2) = x 1 (0 : Fin 2) := by
  intro w
  let G : Fin 2 → Type := fun i ↦
    TauCeti.WreathProduct (sanityAlg i ≃ₐ[ℚ] sanityAlg i) (Fin ((![1, 2] : Fin 2 → ℕ) i))
  have h0 : (sanity_rat_dualNumber_autEquivWreath.symm w) x 1 (0 : Fin 2) =
      (w.2).left (0 : Fin 2) (x 1 ((w.2).right⁻¹ (0 : Fin 2))) :=
    piAlgAutMulEquivWreath_symm_apply_apply sanityAlg sanityAlg_twoIdem sanityAlg_pair ![1, 2]
      ((piFinTwoMulEquiv G).symm w) x 1 (0 : Fin 2)
  have h1 : (sanity_rat_dualNumber_autEquivWreath.symm w) x 1 (1 : Fin 2) =
      (w.2).left (1 : Fin 2) (x 1 ((w.2).right⁻¹ (1 : Fin 2))) :=
    piAlgAutMulEquivWreath_symm_apply_apply sanityAlg sanityAlg_twoIdem sanityAlg_pair ![1, 2]
      ((piFinTwoMulEquiv G).symm w) x 1 (1 : Fin 2)
  rw [h0, h1]
  dsimp [w]
  constructor
  · simp; rfl
  · simp; rfl

end SanityChecks

end

end Papers.arxiv_2512_20187
