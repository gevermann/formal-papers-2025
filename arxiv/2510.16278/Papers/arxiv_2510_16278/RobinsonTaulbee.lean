module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Vallejo, Pedro David Sánchez
   Salazar, "On the computation of Kronecker coefficients I: column-row polytopes",
   arXiv:2510.16278, https://arxiv.org/abs/2510.16278. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16278.Defs
public import PaperLib.Combinatorics.Young.KostkaMatrix
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson

import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HsymmPart

/-!
# Composition Permutation Characters and the Robinson–Taulbee Formula

Formalization of Section 2 and `\label{ecua:robinson-taulbee}` of
*On the computation of Kronecker coefficients I: column-row polytopes* (`arXiv:2510.16278`) under
standard Lean axioms.

## Source correspondence

* `\label{ecua:liri caracter}`: `lrMultitableauCount_eq_characterPairing`,
  `lrMultitableauCount_eq_pairing`,
  `hallInner_internalKroneckerMul_prod_hsymm_eq_lrMultitableauCount`.
* `\label{ecua:liri number}`: `lrMultitableauCount_comp_perm`.
* `\label{ecua:robinson-taulbee}`: `spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_pairing`,
  `spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_lrMultitableauCount`.
* `\label{ecua:kron-rt}`: `ecua_kron_rt_literal_false` (disproof of literal printed
  $K_{\lambda\gamma}^{(-1)}$) and
  `spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_lrMultitableauCount` (repaired
  $K_{\gamma\nu}^{(-1)}$).
-/

public section

namespace Papers.arxiv_2510_16278

open TauCeti MvPolynomial
open scoped BigOperators

/-! ### Composition partitions and permutation characters -/

section CompPartition

/-- Precomposing a weak composition by a permutation preserves the weak composition property. -/
theorem isWeakComp_comp_perm {n r : ℕ} {tau : Fin r → ℕ} (htau : IsWeakComp n tau)
    (e : Equiv.Perm (Fin r)) : IsWeakComp n (tau ∘ e) := by
  rw [isWeakComp_iff] at htau ⊢
  simpa only [Function.comp_apply] using (Equiv.sum_comp e tau).trans htau

/-- Partition $\tilde{\tau} \vdash n$ formed by the nonzero parts of a weak composition $\tau$. -/
def compPartition {n r : ℕ} (tau : Fin r → ℕ) (htau : IsWeakComp n tau) : n.Partition where
  parts := (Finset.univ.val.map tau).filter (· ≠ 0)
  parts_pos h := Nat.pos_of_ne_zero (Multiset.mem_filter.mp h).2
  parts_sum := by
    have hs := congrArg Multiset.sum
      (Multiset.filter_add_not (fun x : ℕ ↦ x ≠ 0) (Finset.univ.val.map tau))
    rw [Multiset.sum_add, Multiset.sum_eq_zero fun x hx ↦
      not_not.mp (Multiset.mem_filter.mp hx).2, add_zero] at hs
    exact hs.trans (by simpa [Finset.sum_eq_multiset_sum] using isWeakComp_iff.mp htau)

/-- Unfolding identity for the parts multiset of `compPartition`. -/
@[simp, grind =]
theorem compPartition_parts {n r : ℕ} (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    (compPartition tau htau).parts = (Finset.univ.val.map tau).filter (· ≠ 0) := (rfl)

/-- Reconstructing the partition from `partVec ν` returns `ν`. -/
@[simp]
theorem compPartition_partVec {n : ℕ} (ν : n.Partition) :
    compPartition (partVec ν) (isWeakComp_iff.mpr (sum_partVec ν)) = ν := by
  apply Nat.Partition.ext
  rw [compPartition_parts, Multiset.filter_eq_self.mpr fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact (partVec_pos ν i).ne',
    show partVec ν = (YoungDiagram.ofPartition ν).rowLen ∘ Fin.val from funext (partVec_apply ν),
    ← Multiset.map_map, show (Finset.univ : Finset (Fin ν.parts.card)).val.map Fin.val =
      (Finset.range ν.parts.card).val from by simpa using congrArg Finset.val (show
      (Finset.univ : Finset (Fin ν.parts.card)).map ⟨Fin.val, Fin.val_injective⟩ =
        Finset.range ν.parts.card from by ext k; simp [Finset.mem_map, Fin.exists_iff]),
    ← YoungDiagram.colLen_zero_ofPartition ν, ← YoungDiagram.coe_rowLens,
    YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

/-- Permuting the coordinates of a weak composition preserves `compPartition`. -/
theorem compPartition_comp_perm {n r : ℕ} {tau : Fin r → ℕ} (htau : IsWeakComp n tau)
    (e : Equiv.Perm (Fin r)) :
    compPartition (tau ∘ e) (isWeakComp_comp_perm htau e) = compPartition tau htau := by
  apply Nat.Partition.ext; simp only [compPartition_parts]; rw [← Multiset.map_map]; simp

/-- Product $\prod_k h_{\tau_k}$ equals `hsymmPart σ R (compPartition tau htau)`. -/
theorem prod_hsymm_eq_hsymmPart_compPartition {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] {n r : ℕ} (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    ∏ k : Fin r, MvPolynomial.hsymm σ R (tau k) =
      MvPolynomial.hsymmPart σ R (compPartition tau htau) := by
  rw [MvPolynomial.hsymmPart, compPartition_parts, Finset.prod_eq_multiset_prod]
  change (Finset.univ.val.map (MvPolynomial.hsymm σ R ∘ tau)).prod = _
  rw [← Multiset.map_map]
  conv_lhs => rw [← Multiset.filter_add_not (fun x : ℕ ↦ x ≠ 0) (Finset.univ.val.map tau)]
  have h1 : (((Finset.univ.val.map tau).filter fun x : ℕ ↦ ¬x ≠ 0).map
      (MvPolynomial.hsymm σ R)).prod = 1 := Multiset.prod_eq_one fun p hp ↦ by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hp
    rw [not_not.mp (Multiset.mem_filter.mp hx).2, MvPolynomial.hsymm_zero]
  rw [Multiset.map_add, Multiset.prod_add, h1, mul_one]

/-- Membership of $\prod_k h_{\tau_k}$ in the degree-$n$ symmetric homogeneous submodule. -/
theorem prod_hsymm_mem_symmetricHomogeneousSubmodule {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] {n r : ℕ} (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    (∏ k : Fin r, MvPolynomial.hsymm σ R (tau k)) ∈ symmetricHomogeneousSubmodule σ R n := by
  rw [prod_hsymm_eq_hsymmPart_compPartition tau htau]
  exact hsymmPart_mem_symmetricHomogeneousSubmodule (compPartition tau htau)

/-- Diagram Kostka number for $\tau$ equals the partition Kostka number for `compPartition`. -/
theorem diagramKostkaNumber_eq_kostkaNumber_compPartition {n r : ℕ} {tau : Fin r → ℕ}
    (htau : IsWeakComp n tau) (α : n.Partition) :
    TauCeti.diagramKostkaNumber (YoungDiagram.ofPartition α)
        (fun k ↦ if h : k < r then tau ⟨k, h⟩ else 0) =
      TauCeti.kostkaNumber α (compPartition tau htau) := by
  let d : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm tau
  have hmap : (Finsupp.mapDomain Fin.val d : ℕ → ℕ) =
      fun k ↦ if h : k < r then tau ⟨k, h⟩ else 0 := by
    funext k; by_cases hk : k < r
    · rw [dite_eq_left hk, Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp [d, Finsupp.single_apply, fun b : Fin r ↦ (Fin.ext_iff (a := b) (b := ⟨k, hk⟩)).symm]
    · rw [dite_eq_right hk, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨i, hi⟩; exact hk (hi ▸ i.isLt)
  have h1 := prod_hsymm_eq_sum_diagramKostkaNumber_smul_schurPoly (σ := Fin n) (R := ℤ) (n := n) d
    (by rw [Finsupp.degree_eq_sum]; simpa [d] using isWeakComp_iff.mp htau)
  rw [show (∏ i : Fin r, MvPolynomial.hsymm (Fin n) ℤ (d i)) =
      MvPolynomial.hsymmPart (Fin n) ℤ (compPartition tau htau) from by
        simpa [d] using prod_hsymm_eq_hsymmPart_compPartition (σ := Fin n) (R := ℤ) tau htau,
    hsymmPart_eq_sum_kostkaNumber_smul_schurPoly (Fin n) (R := ℤ) (compPartition tau htau)] at h1
  let s (μ : n.Partition) : symmetricHomogeneousSubmodule (Fin n) ℤ n :=
    ⟨schurPoly (Fin n) ℤ μ, schurPoly_mem_symmetricHomogeneousSubmodule μ⟩
  have hα : α.parts.card ≤ Fintype.card (Fin n) := (Fintype.card_fin n).symm ▸ α.card_parts_le
  have hall := congrArg (fun p ↦ TauCeti.hallInner (Fin n) ℤ n p (s α)) (Subtype.ext (by
    simpa [Submodule.coe_sum, s] using h1) :
      ∑ μ : n.Partition, (kostkaNumber μ (compPartition tau htau) : ℤ) • s μ =
        ∑ μ : n.Partition, (diagramKostkaNumber (YoungDiagram.ofPartition μ)
          (Finsupp.mapDomain Fin.val d) : ℤ) • s μ)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, s,
    hallInner_schurPoly _ α hα, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hall
  rw [← hmap]; exact_mod_cast hall.symm

/-- Permutation character $\phi^\tau \in \mathrm{CF}_{\mathbb{C}}(S_n)$ attached to $\tau$. -/
noncomputable def compPermChar {n r : ℕ} (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    TauCeti.ClassFunction ℂ (Equiv.Perm (Fin n)) :=
  TauCeti.ClassFunction.ofFDRep (TauCeti.permutationModuleFDRep (R := ℂ) (compPartition tau htau))

/-- Defining equation for `compPermChar`. -/
theorem compPermChar_def {n r : ℕ} (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    compPermChar tau htau = TauCeti.ClassFunction.ofFDRep
      (TauCeti.permutationModuleFDRep (R := ℂ) (compPartition tau htau)) := (rfl)

/-- Pointwise evaluation of `compPermChar`. -/
@[simp, grind =]
theorem compPermChar_apply {n r : ℕ} (tau : Fin r → ℕ) (htau : IsWeakComp n tau)
    (σ : Equiv.Perm (Fin n)) : (compPermChar tau htau).1 σ =
      (TauCeti.permutationModuleFDRep (R := ℂ) (compPartition tau htau)).character σ := by
  rw [compPermChar_def, ClassFunction.ofFDRep_apply]

private theorem compPermChar_apply_eq_ratCast {n r : ℕ} (tau : Fin r → ℕ)
    (htau : IsWeakComp n tau) (σ : Equiv.Perm (Fin n)) : (compPermChar tau htau).1 σ =
      ((TauCeti.permutationModule (R := ℚ) (compPartition tau htau)).ρ.character σ : ℂ) := by
  rw [compPermChar_apply, char_permutationModuleFDRep, char_permutationModule, Rat.cast_natCast]

/-- Evaluating `compPermChar` at `partVec ν` yields the Young permutation character of `ν`. -/
@[simp]
theorem compPermChar_partVec {n : ℕ} (ν : n.Partition) :
    compPermChar (partVec ν) (isWeakComp_iff.mpr (sum_partVec ν)) =
      TauCeti.ClassFunction.ofFDRep (TauCeti.permutationModuleFDRep (R := ℂ) ν) := by
  rw [compPermChar_def, compPartition_partVec]

/-- Permuting the coordinates of a weak composition preserves `compPermChar`. -/
theorem compPermChar_comp_perm {n r : ℕ} {tau : Fin r → ℕ} (htau : IsWeakComp n tau)
    (e : Equiv.Perm (Fin r)) :
    compPermChar (tau ∘ e) (isWeakComp_comp_perm htau e) = compPermChar tau htau := by
  rw [compPermChar_def, compPermChar_def, compPartition_comp_perm]

end CompPartition

/-! ### Frobenius characteristic and iterated outer induction -/

section OuterInduction

private theorem characterPairing_specht_compPermChar {n r : ℕ} (α : n.Partition)
    (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    ClassFunction.characterPairing (ClassFunction.ofFDRep (spechtModuleℂ α))
        (compPermChar tau htau) = (kostkaNumber α (compPartition tau htau) : ℂ) := by
  have hq := congrArg (Rat.cast : ℚ → ℂ)
    (sum_spechtChar_mul_char_permutationModule α (compPartition tau htau))
  push_cast at hq
  rw [ClassFunction.characterPairing_apply, Nat.card_perm, Nat.card_fin]
  have hsum : ∑ σ : Equiv.Perm (Fin n), (ClassFunction.ofFDRep (spechtModuleℂ α)).1 σ *
        (compPermChar tau htau).1 σ⁻¹ =
      (n.factorial : ℂ) * (kostkaNumber α (compPartition tau htau) : ℂ) := by
    rw [← hq]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [ClassFunction.ofFDRep_apply, character_spechtModuleℂ_intCast, ClassFunction.eq_of_isConj
      (compPermChar tau htau) (Equiv.Perm.isConj_iff_cycleType_eq.mpr
        (Equiv.Perm.cycleType_inv σ).symm).symm, compPermChar_apply_eq_ratCast]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul]

/-- Frobenius characteristic of `compPermChar tau htau` equals $\prod_k h_{\tau_k}$. -/
theorem frobeniusCharacteristic_compPermChar {n r : ℕ} (tau : Fin r → ℕ)
    (htau : IsWeakComp n tau) :
    (TauCeti.frobeniusCharacteristic (Fin n) n (by simp [Fintype.card_fin])
        (compPermChar tau htau) : MvPolynomial (Fin n) ℂ) =
      ∏ k : Fin r, MvPolynomial.hsymm (Fin n) ℂ (tau k) := by
  rw [frobeniusCharacteristic_apply, prod_hsymm_eq_hsymmPart_compPartition tau htau,
    hsymmPart_eq_sum_kostkaNumber_smul_schurPoly]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [← ClassFunction.ofFDRep_eq_ofCharacter, characterPairing_specht_compPermChar]

/-- Recursive partial sum of `tau : Fin r → ℕ`, reducibly equal to `a + b` at `r + 1`. -/
abbrev finSum : (r : ℕ) → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r + 1, tau => finSum r (tau ∘ Fin.castSucc) + tau (Fin.last r)

/-- Unfolding identity `finSum r tau = ∑ k, tau k`. -/
theorem finSum_eq_sum : ∀ (r : ℕ) (tau : Fin r → ℕ), finSum r tau = ∑ k : Fin r, tau k
  | 0, _ => by simp [finSum]
  | r + 1, tau => by rw [finSum, finSum_eq_sum r (tau ∘ Fin.castSucc), Fin.sum_univ_castSucc]; rfl

/-- Iterated outer induction product of trivial characters along `tau : Fin r → ℕ`. -/
noncomputable def iterOuterIndTrivial :
    ∀ {r : ℕ} (tau : Fin r → ℕ), TauCeti.ClassFunction ℂ (Equiv.Perm (Fin (finSum r tau)))
  | 0, _ => ClassFunction.ofFDRep (spechtModuleℂ (Nat.Partition.indiscrete 0))
  | r + 1, tau =>
    ClassFunction.outerIndProd (iterOuterIndTrivial (tau ∘ Fin.castSucc))
      (ClassFunction.ofFDRep (spechtModuleℂ (Nat.Partition.indiscrete (tau (Fin.last r)))))

/-- Finite-alphabet Frobenius characteristic of `iterOuterIndTrivial tau` equals
$\prod_k h_{\tau_k}$. -/
theorem frobeniusCharacteristicPoly_iterOuterIndTrivial (X : Type*) [Fintype X] [DecidableEq X] :
    ∀ {r : ℕ} (tau : Fin r → ℕ),
      TauCeti.frobeniusCharacteristicPoly X (iterOuterIndTrivial tau) =
        ∏ k : Fin r, MvPolynomial.hsymm X ℂ (tau k)
  | 0, _ => by
    rw [iterOuterIndTrivial, ClassFunction.ofFDRep_eq_ofCharacter,
      frobeniusCharacteristicPoly_spechtCharacter, schurPoly_indiscrete, hsymm_zero,
      Fin.prod_univ_zero]
  | r + 1, tau => by
    rw [iterOuterIndTrivial, frobeniusCharacteristicPoly_outerIndProd,
      frobeniusCharacteristicPoly_iterOuterIndTrivial X (tau ∘ Fin.castSucc),
      ClassFunction.ofFDRep_eq_ofCharacter, frobeniusCharacteristicPoly_spechtCharacter,
      schurPoly_indiscrete, Fin.prod_univ_castSucc]; rfl

/-- Iterated outer induction of trivial characters equals `compPermChar`. -/
theorem iterOuterIndTrivial_eq_compPermChar {r : ℕ} (tau : Fin r → ℕ) :
    iterOuterIndTrivial tau =
      compPermChar tau (isWeakComp_iff.mpr (finSum_eq_sum r tau).symm) := by
  have hle : finSum r tau ≤ Fintype.card (Fin (finSum r tau)) := by simp
  refine (frobeniusCharacteristic (Fin (finSum r tau)) (finSum r tau) hle).injective
    (Subtype.ext ?_)
  simp_rw [← frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (Fin (finSum r tau)) hle]
  rw [frobeniusCharacteristicPoly_iterOuterIndTrivial,
    frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (Fin (finSum r tau)) hle,
    frobeniusCharacteristic_compPermChar]

end OuterInduction

/-! ### Character pairings, Littlewood–Richardson multitableaux, and `s_λ * s_μ` identities -/

section CharacterAndLR

private theorem characterPairing_externalProd {k G H : Type*} [Field k] [Group G] [Group H]
    [Fintype G] [Fintype H] (u₁ u₂ : ClassFunction k G) (v₁ v₂ : ClassFunction k H) :
    ClassFunction.characterPairing
        (ClassFunction.externalProd u₁ v₁) (ClassFunction.externalProd u₂ v₂) =
      ClassFunction.characterPairing u₁ u₂ * ClassFunction.characterPairing v₁ v₂ := by
  simp only [ClassFunction.characterPairing_apply, Nat.card_prod, Nat.cast_mul, mul_inv,
    Fintype.sum_prod_type, ClassFunction.externalProd_apply, Prod.inv_mk]
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring)

private theorem characterPairing_outerIndProd_right {a b : ℕ}
    (f : ClassFunction ℂ (Equiv.Perm (Fin (a + b))))
    (u : ClassFunction ℂ (Equiv.Perm (Fin a))) (v : ClassFunction ℂ (Equiv.Perm (Fin b))) :
    ClassFunction.characterPairing f (ClassFunction.outerIndProd u v) =
      ClassFunction.characterPairing (ClassFunction.comap (Equiv.Perm.finSumPermHom a b) f)
        (ClassFunction.externalProd u v) := by
  classical
  have hG : IsUnit (Nat.card (Equiv.Perm (Fin (a + b))) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [ClassFunction.characterPairing_symm f, ClassFunction.outerIndProd_def,
    TauCeti.characterPairing_ind hG, ClassFunction.characterPairing_symm,
    ClassFunction.characterPairing_apply, ClassFunction.characterPairing_apply,
    Nat.card_congr (Equiv.Perm.finSumPermRangeEquiv a b).toEquiv]
  refine congrArg _ (Eq.symm <| Fintype.sum_equiv
    (Equiv.Perm.finSumPermRangeEquiv a b).toEquiv _ _ fun p ↦ ?_)
  dsimp; simp [Equiv.Perm.finSumPermHom_apply, Equiv.Perm.coe_finSumPermRangeEquiv_apply]

private theorem classFunction_sum_specht {m : ℕ} (f : ClassFunction ℂ (Equiv.Perm (Fin m)))
    (σ : Equiv.Perm (Fin m)) : f.1 σ = ∑ α : m.Partition,
      ((m.factorial : ℂ)⁻¹ * ∑ x : Equiv.Perm (Fin m),
        (spechtModuleℂ α).character x * f.1 x⁻¹) * (spechtModuleℂ α).character σ := by
  simpa [spechtCharacterBasis_repr, spechtCharacterBasis_apply, Nat.card_perm, Nat.card_fin,
    ClassFunction.characterPairing_apply, ClassFunction.ofCharacter_apply,
    Fintype.card_perm, Fintype.card_fin] using
    (congrArg (fun g : ClassFunction ℂ (Equiv.Perm (Fin m)) ↦ g.1 σ)
      ((spechtCharacterBasis m).sum_repr f)).symm

private theorem classFunction_prod_eq_sum_externalProd {a b : ℕ}
    (F : ClassFunction ℂ (Equiv.Perm (Fin a) × Equiv.Perm (Fin b))) :
    F = ∑ α : a.Partition, ∑ β : b.Partition,
      ClassFunction.characterPairing
          (ClassFunction.externalProd (ClassFunction.ofFDRep (spechtModuleℂ α))
            (ClassFunction.ofFDRep (spechtModuleℂ β))) F •
        ClassFunction.externalProd (ClassFunction.ofFDRep (spechtModuleℂ α))
          (ClassFunction.ofFDRep (spechtModuleℂ β)) := by
  ext ⟨σ, τ⟩
  let fL : ClassFunction ℂ (Equiv.Perm (Fin a)) := ⟨fun x ↦ F.1 (x, τ),
    ClassFunction.mem_iff.mpr fun x g ↦ by simpa using ClassFunction.mem_iff.mp F.2 (x, τ) (g, 1)⟩
  let gR (α : a.Partition) : ClassFunction ℂ (Equiv.Perm (Fin b)) :=
    ⟨fun y ↦ (a.factorial : ℂ)⁻¹ * ∑ x : Equiv.Perm (Fin a),
        (spechtModuleℂ α).character x * F.1 (x⁻¹, y),
      ClassFunction.mem_iff.mpr fun y h ↦ congrArg _ <| Finset.sum_congr rfl fun x _ ↦
        congrArg _ (by simpa using ClassFunction.mem_iff.mp F.2 (x⁻¹, y) (1, h))⟩
  rw [show F.1 (σ, τ) = fL.1 σ from rfl, classFunction_sum_specht fL σ]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, ClassFunction.externalProd_apply, ClassFunction.ofFDRep_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [show ((a.factorial : ℂ)⁻¹ * ∑ x, (spechtModuleℂ α).character x * fL.1 x⁻¹) = (gR α).1 τ
      from rfl, classFunction_sum_specht (gR α) τ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show (b.factorial : ℂ)⁻¹ * ∑ y : Equiv.Perm (Fin b),
        (spechtModuleℂ β).character y * (gR α).1 y⁻¹ =
      ClassFunction.characterPairing
        (ClassFunction.externalProd (ClassFunction.ofFDRep (spechtModuleℂ α))
          (ClassFunction.ofFDRep (spechtModuleℂ β))) F from by
    simp only [ClassFunction.characterPairing_apply, Nat.card_prod, Nat.card_perm, Nat.card_fin,
      Nat.cast_mul, mul_inv, Fintype.sum_prod_type, ClassFunction.externalProd_apply,
      ClassFunction.ofFDRep_apply, Prod.inv_mk, gR, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ by ring).symm]
  ring

private theorem comap_finSumPermHom_spechtModuleℂ {a b : ℕ} (lam : (a + b).Partition) :
    ClassFunction.comap (Equiv.Perm.finSumPermHom a b)
        (ClassFunction.ofFDRep (spechtModuleℂ lam)) =
      ∑ α : a.Partition, ∑ β : b.Partition, (littlewoodRichardsonCoeff α β lam : ℂ) •
        ClassFunction.externalProd (ClassFunction.ofFDRep (spechtModuleℂ α))
          (ClassFunction.ofFDRep (spechtModuleℂ β)) := by
  conv_lhs => rw [classFunction_prod_eq_sum_externalProd (ClassFunction.comap
    (Equiv.Perm.finSumPermHom a b) (ClassFunction.ofFDRep (spechtModuleℂ lam)))]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ congrArg (· • _) ?_
  let _ : Invertible (Nat.card (Equiv.Perm (Fin (a + b))) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [ClassFunction.characterPairing_symm, ← characterPairing_outerIndProd_right,
    outerIndProd_spechtModuleℂ_eq_sum, map_sum]
  simp_rw [map_nsmul, ClassFunction.characterPairing_ofFDRep_orthonormal, spechtModuleℂ_iso_iff]
  simp

private theorem characterPairing_specht_mul_indiscrete {b : ℕ} (β₁ β₂ : b.Partition) :
    ClassFunction.characterPairing
        (ClassFunction.ofFDRep (spechtModuleℂ β₁) * ClassFunction.ofFDRep (spechtModuleℂ β₂))
        (ClassFunction.ofFDRep (spechtModuleℂ (Nat.Partition.indiscrete b))) =
      if β₁ = β₂ then 1 else 0 := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin b)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hc (π : Equiv.Perm (Fin b)) :
      (ClassFunction.ofFDRep (spechtModuleℂ β₁) * ClassFunction.ofFDRep (spechtModuleℂ β₂)).1 π *
        (ClassFunction.ofFDRep (spechtModuleℂ (Nat.Partition.indiscrete b))).1 π⁻¹ =
      (ClassFunction.ofFDRep (spechtModuleℂ β₁)).1 π *
        (ClassFunction.ofFDRep (spechtModuleℂ β₂)).1 π⁻¹ := by
    simp [character_spechtModuleℂ_intCast, spechtChar_indiscrete, spechtChar_eq_of_isConj β₂
      (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv π).symm)]
  rw [ClassFunction.characterPairing_apply]; simp_rw [hc]
  rw [← ClassFunction.characterPairing_apply,
    ClassFunction.characterPairing_ofFDRep_orthonormal, spechtModuleℂ_iso_iff]
  by_cases h : β₁ = β₂ <;> simp [h]

private def lrTableauCast {a₁ a₂ b₁ b₂ c₁ c₂ : YoungDiagram} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hc : c₁ = c₂) (T : TauCeti.LRTableau a₁ b₁ c₁) : TauCeti.LRTableau a₂ b₂ c₂ :=
  ha ▸ hb ▸ hc ▸ T
private theorem lrTableauCast_entry {a₁ a₂ b₁ b₂ c₁ c₂ : YoungDiagram} (ha : a₁ = a₂)
    (hb : b₁ = b₂) (hc : c₁ = c₂) (T : TauCeti.LRTableau a₁ b₁ c₁) (i j : ℕ) :
    (lrTableauCast ha hb hc T).1.entry i j = T.1.entry i j := by subst ha hb hc; rfl
private theorem lrTableau_heq {a₁ a₂ b₁ b₂ c₁ c₂ : YoungDiagram} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hc : c₁ = c₂) {t₁ : TauCeti.LRTableau a₁ b₁ c₁} {t₂ : TauCeti.LRTableau a₂ b₂ c₂}
    (he : ∀ i j, t₁.1.entry i j = t₂.1.entry i j) : HEq t₁ t₂ := by
  subst ha hb hc; exact heq_of_eq (Subtype.ext (SkewSemistandardYoungTableau.ext he))

private def lrMultitableauInit {r : ℕ} {lam : YoungDiagram} {g : Fin (r + 1) → YoungDiagram}
    (T : LRMultitableau lam g) :
    LRMultitableau (T.chain (Fin.last r).castSucc) (fun k : Fin r ↦ g k.castSucc) where
  chain i := T.chain i.castSucc; chain_zero := T.chain_zero; chain_last := rfl
  tabs k := lrTableauCast rfl (congrArg T.chain (Fin.castSucc_succ k)) rfl (T.tabs k.castSucc)
private theorem lrMultitableauInit_tabs {r : ℕ} {lam : YoungDiagram}
    {g : Fin (r + 1) → YoungDiagram} (T : LRMultitableau lam g) (k : Fin r) (i j : ℕ) :
    ((lrMultitableauInit T).tabs k).1.entry i j = (T.tabs k.castSucc).1.entry i j :=
  lrTableauCast_entry _ _ _ _ i j

private def snocChain {r : ℕ} (lam : YoungDiagram) (c : Fin (r + 1) → YoungDiagram)
    (i : Fin (r + 2)) : YoungDiagram :=
  if h : i.1 ≤ r then c ⟨i.1, Nat.lt_succ_of_le h⟩ else lam
private theorem snocChain_castSucc {r : ℕ} (lam : YoungDiagram) (c : Fin (r + 1) → YoungDiagram)
    (i : Fin (r + 1)) : snocChain lam c i.castSucc = c i :=
  dite_eq_left (Nat.le_of_lt_succ i.isLt)
private theorem snocChain_last {r : ℕ} (lam : YoungDiagram) (c : Fin (r + 1) → YoungDiagram) :
    snocChain lam c (Fin.last (r + 1)) = lam := dite_eq_right (by simp)

private def lrMultitableauSnoc {r : ℕ} {D lam : YoungDiagram} {g : Fin (r + 1) → YoungDiagram}
    (tL : TauCeti.LRTableau D lam (g (Fin.last r)))
    (T' : LRMultitableau D (fun k : Fin r ↦ g k.castSucc)) : LRMultitableau lam g where
  chain := snocChain lam T'.chain
  chain_zero := (snocChain_castSucc lam T'.chain 0).trans T'.chain_zero
  chain_last := snocChain_last lam T'.chain
  tabs k := if hk : k.1 < r then
    lrTableauCast (snocChain_castSucc lam T'.chain (⟨k.1, hk⟩ : Fin r).castSucc).symm
      (snocChain_castSucc lam T'.chain (⟨k.1, hk⟩ : Fin r).succ).symm rfl (T'.tabs ⟨k.1, hk⟩)
  else
    have hkr : k = Fin.last r := Fin.ext (by simp; omega)
    lrTableauCast (hkr ▸ (snocChain_castSucc lam T'.chain (Fin.last r)).trans T'.chain_last).symm
      (hkr ▸ (congrArg (snocChain lam T'.chain) (Fin.succ_last r)).trans
        (snocChain_last lam T'.chain)).symm (congrArg g hkr.symm) tL
private theorem lrMultitableauSnoc_tabs_last {r : ℕ} {D lam : YoungDiagram}
    {g : Fin (r + 1) → YoungDiagram} (tL : TauCeti.LRTableau D lam (g (Fin.last r)))
    (T' : LRMultitableau D (fun k : Fin r ↦ g k.castSucc)) (i j : ℕ) :
    ((lrMultitableauSnoc tL T').tabs (Fin.last r)).1.entry i j = tL.1.entry i j := by
  dsimp only [lrMultitableauSnoc]; rw [dite_eq_right (by simp), lrTableauCast_entry]
private theorem lrMultitableauSnoc_tabs_of_lt {r : ℕ} {D lam : YoungDiagram}
    {g : Fin (r + 1) → YoungDiagram} (tL : TauCeti.LRTableau D lam (g (Fin.last r)))
    (T' : LRMultitableau D (fun k : Fin r ↦ g k.castSucc)) {k : Fin (r + 1)} (hk : k.1 < r)
    (i j : ℕ) : ((lrMultitableauSnoc tL T').tabs k).1.entry i j =
      (T'.tabs ⟨k.1, hk⟩).1.entry i j := by
  dsimp only [lrMultitableauSnoc]; rw [dite_eq_left hk, lrTableauCast_entry]

private def lrMultitableauSuccEquiv {r : ℕ} (lam : YoungDiagram)
    (gamma : Fin (r + 1) → YoungDiagram) :
    LRMultitableau lam gamma ≃
      Σ D : {D : YoungDiagram // D.card = ∑ k : Fin r, (gamma k.castSucc).card},
        TauCeti.LRTableau D.1 lam (gamma (Fin.last r)) ×
          LRMultitableau D.1 (fun k : Fin r ↦ gamma k.castSucc) where
  toFun T := ⟨⟨T.chain (Fin.last r).castSucc, (lrMultitableauInit T).card_eq_sum⟩,
    lrTableauCast rfl ((congrArg T.chain (Fin.succ_last r)).trans T.chain_last) rfl
      (T.tabs (Fin.last r)), lrMultitableauInit T⟩
  invFun p := lrMultitableauSnoc p.2.1 p.2.2
  left_inv T := by
    have hc : (lrMultitableauSnoc (lrTableauCast rfl ((congrArg T.chain (Fin.succ_last r)).trans
        T.chain_last) rfl (T.tabs (Fin.last r))) (lrMultitableauInit T)).chain = T.chain :=
      funext <| Fin.lastCases ((snocChain_last _ _).trans T.chain_last.symm)
        (fun i ↦ snocChain_castSucc _ _ i)
    refine LRMultitableau.ext hc (Function.hfunext rfl fun k₁ k₂ hk ↦ ?_)
    obtain rfl := eq_of_heq hk; clear hk
    refine lrTableau_heq (congrFun hc k₁.castSucc) (congrFun hc k₁.succ) rfl fun i j ↦ ?_
    by_cases hlt : k₁.1 < r
    · rw [lrMultitableauSnoc_tabs_of_lt _ _ hlt, lrMultitableauInit_tabs]; rfl
    · obtain rfl : k₁ = Fin.last r := Fin.ext (by simp; omega)
      rw [lrMultitableauSnoc_tabs_last, lrTableauCast_entry]
  right_inv p := by
    rcases p with ⟨⟨D₁, h₁⟩, ⟨t₁, T₁⟩⟩
    have hD : (⟨(lrMultitableauSnoc t₁ T₁).chain (Fin.last r).castSucc,
        (lrMultitableauInit (lrMultitableauSnoc t₁ T₁)).card_eq_sum⟩ :
          {D : YoungDiagram // D.card = _}) = ⟨D₁, h₁⟩ :=
      Subtype.ext ((snocChain_castSucc lam T₁.chain (Fin.last r)).trans T₁.chain_last)
    refine Sigma.ext hD ?_
    have hPair {E₁ E₂ : YoungDiagram} (hE : E₁ = E₂)
        {t₁ : TauCeti.LRTableau E₁ lam (gamma (Fin.last r))}
        {t₂ : TauCeti.LRTableau E₂ lam (gamma (Fin.last r))}
        {T₁ : LRMultitableau E₁ (fun k : Fin r ↦ gamma k.castSucc)}
        {T₂ : LRMultitableau E₂ (fun k : Fin r ↦ gamma k.castSucc)}
        (ht : ∀ i j, t₁.1.entry i j = t₂.1.entry i j) (hc : T₁.chain = T₂.chain)
        (hT : ∀ k i j, (T₁.tabs k).1.entry i j = (T₂.tabs k).1.entry i j) :
        HEq (t₁, T₁) (t₂, T₂) := by
      subst hE; refine heq_of_eq (Prod.ext (Subtype.ext (SkewSemistandardYoungTableau.ext ht))
        (LRMultitableau.ext hc (Function.hfunext rfl fun k₁ k₂ hk ↦ ?_)))
      obtain rfl := eq_of_heq hk
      exact lrTableau_heq (congrFun hc k₁.castSucc) (congrFun hc k₁.succ) rfl (hT k₁)
    exact hPair (congrArg Subtype.val hD)
      (fun i j ↦ by rw [lrTableauCast_entry, lrMultitableauSnoc_tabs_last])
      (funext fun i ↦ snocChain_castSucc lam T₁.chain i)
      (fun k i j ↦ by rw [lrMultitableauInit_tabs, lrMultitableauSnoc_tabs_of_lt _ _ k.isLt]; rfl)

private def diagSnoc {r : ℕ} {tau : Fin (r + 1) → ℕ}
    (x : {D : YoungDiagram // D.card = tau (Fin.last r)})
    (y : (k : Fin r) → {D : YoungDiagram // D.card = (tau ∘ Fin.castSucc) k})
    (k : Fin (r + 1)) : {D : YoungDiagram // D.card = tau k} :=
  if h : k.1 < r then y ⟨k.1, h⟩ else (congrArg (fun j ↦ {D : YoungDiagram // D.card = tau j})
    (Fin.ext (by simp; omega) : k = Fin.last r)).mpr x

private def diagPiEquiv {r : ℕ} (tau : Fin (r + 1) → ℕ) :
    ((k : Fin (r + 1)) → {D : YoungDiagram // D.card = tau k}) ≃ (tau (Fin.last r)).Partition ×
      ((k : Fin r) → {D : YoungDiagram // D.card = (tau ∘ Fin.castSucc) k}) where
  toFun f := (youngDiagramCardEquivPartition _ (f (Fin.last r)), fun k ↦ f k.castSucc)
  invFun p := diagSnoc ((youngDiagramCardEquivPartition _).symm p.1) p.2
  left_inv f := funext fun k ↦ by
    by_cases h : k.1 < r
    · simp only [diagSnoc, dite_eq_left h]; rfl
    · simp only [diagSnoc, dite_eq_right h]
      exact (Fin.ext (by simp; omega) : k = Fin.last r) ▸
        (youngDiagramCardEquivPartition _).left_inv _
  right_inv p := Prod.ext (by simp [diagSnoc]) (funext fun k ↦ by simp [diagSnoc])

/-- Base-case multitableau count at $r = 0$: $\mathrm{lr}(\lambda, \mu; ()) = 1$. -/
theorem lrMultitableauCount_zero (tau : Fin 0 → ℕ) (lam mu : (finSum 0 tau).Partition) :
    lrMultitableauCount lam mu tau = 1 := by
  have hbot (ν : (finSum 0 tau).Partition) : YoungDiagram.ofPartition ν = ⊥ :=
    YoungDiagram.ext (by simp [Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition ν)])
  have huniqD (d : (k : Fin 0) → {D : YoungDiagram // D.card = tau k}) :
      Unique (LRMultitableau ⊥ (fun k : Fin 0 ↦ (d k).1)) :=
    { default := ⟨fun _ ↦ ⊥, rfl, rfl, fun k ↦ k.elim0⟩
      uniq := fun T ↦ LRMultitableau.ext (funext fun i ↦ by rw [Fin.eq_zero i, T.chain_zero])
        (Function.hfunext rfl fun k _ _ ↦ k.elim0) }
  rw [lrMultitableauCount_def, hbot lam, hbot mu, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun ⟨d₁, T₁, S₁⟩ ⟨d₂, T₂, S₂⟩ ↦ ?_⟩,
    ⟨⟨fun k ↦ k.elim0, (huniqD _).default, (huniqD _).default⟩⟩⟩
  obtain rfl : d₁ = d₂ := funext fun k ↦ k.elim0
  exact congrArg (Sigma.mk d₁) (Prod.ext (((huniqD d₁).uniq T₁).trans ((huniqD d₁).uniq T₂).symm)
    (((huniqD d₁).uniq S₁).trans ((huniqD d₁).uniq S₂).symm))

/-- Recursive expansion of $\mathrm{lr}(\lambda, \mu; \tau)$ at length $r + 1$
via Littlewood–Richardson coefficients. -/
theorem lrMultitableauCount_succ {r : ℕ} (tau : Fin (r + 1) → ℕ)
    (lam mu : (finSum (r + 1) tau).Partition) :
    lrMultitableauCount lam mu tau =
      ∑ α₁ : (finSum r (tau ∘ Fin.castSucc)).Partition,
        ∑ α₂ : (finSum r (tau ∘ Fin.castSucc)).Partition,
          ∑ γ : (tau (Fin.last r)).Partition,
            TauCeti.littlewoodRichardsonCoeff α₁ γ lam *
              TauCeti.littlewoodRichardsonCoeff α₂ γ mu *
              lrMultitableauCount α₁ α₂ (tau ∘ Fin.castSucc) := by
  let _ (m : ℕ) : Fintype {D : YoungDiagram // D.card = m} := Fintype.ofFinite _
  have hcard (D : YoungDiagram) (g : Fin (r + 1) → YoungDiagram)
      (ha : ∑ k : Fin r, (g k.castSucc).card = finSum r (tau ∘ Fin.castSucc)) :
      Nat.card (LRMultitableau D g) = ∑ α : (finSum r (tau ∘ Fin.castSucc)).Partition,
        Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition α) D (g (Fin.last r))) *
          Nat.card (LRMultitableau (YoungDiagram.ofPartition α) (fun k ↦ g k.castSucc)) := by
    let e : {E : YoungDiagram // E.card = ∑ k : Fin r, (g k.castSucc).card} ≃
        (finSum r (tau ∘ Fin.castSucc)).Partition :=
      (Equiv.subtypeEquivRight fun _ ↦ by rw [ha]).trans (youngDiagramCardEquivPartition _)
    rw [Nat.card_congr (lrMultitableauSuccEquiv D g), Nat.card_sigma]; simp_rw [Nat.card_prod]
    exact (Fintype.sum_equiv e.symm (fun α ↦
      Nat.card (TauCeti.LRTableau (YoungDiagram.ofPartition α) D (g (Fin.last r))) *
        Nat.card (LRMultitableau (YoungDiagram.ofPartition α) (fun k ↦ g k.castSucc)))
      _ fun _ ↦ by simp [e]).symm
  let F (γ : (tau (Fin.last r)).Partition)
      (d' : (k : Fin r) → {D : YoungDiagram // D.card = (tau ∘ Fin.castSucc) k})
      (α₁ α₂ : (finSum r (tau ∘ Fin.castSucc)).Partition) : ℕ :=
    TauCeti.littlewoodRichardsonCoeff α₁ γ lam * TauCeti.littlewoodRichardsonCoeff α₂ γ mu *
      (Nat.card (LRMultitableau (YoungDiagram.ofPartition α₁) (fun k ↦ (d' k).1)) *
        Nat.card (LRMultitableau (YoungDiagram.ofPartition α₂) (fun k ↦ (d' k).1)))
  have hstep (γ : (tau (Fin.last r)).Partition)
      (d' : (k : Fin r) → {D : YoungDiagram // D.card = (tau ∘ Fin.castSucc) k}) :
      Nat.card (LRMultitableau (YoungDiagram.ofPartition lam)
          (fun k ↦ (diagSnoc ((youngDiagramCardEquivPartition _).symm γ) d' k).1)) *
        Nat.card (LRMultitableau (YoungDiagram.ofPartition mu)
          (fun k ↦ (diagSnoc ((youngDiagramCardEquivPartition _).symm γ) d' k).1)) =
        ∑ α₁, ∑ α₂, F γ d' α₁ α₂ := by
    have hC (k : Fin r) : (diagSnoc ((youngDiagramCardEquivPartition _).symm γ) d'
        k.castSucc).1 = (d' k).1 := by simp [diagSnoc]
    have ha : ∑ k : Fin r, (diagSnoc ((youngDiagramCardEquivPartition _).symm γ) d'
        k.castSucc).1.card = finSum r (tau ∘ Fin.castSucc) := by
      simp_rw [hC, (d' _).2]; exact (finSum_eq_sum r _).symm
    rw [hcard _ _ ha, hcard _ _ ha, Finset.sum_mul]; refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
    have hL : (diagSnoc ((youngDiagramCardEquivPartition (tau (Fin.last r))).symm γ) d'
        (Fin.last r)).1 = YoungDiagram.ofPartition γ := by simp [diagSnoc]
    simp_rw [F, hL, hC, littlewoodRichardsonCoeff_def]; ring
  rw [lrMultitableauCount_def, Nat.card_sigma]; simp_rw [Nat.card_prod]
  rw [(Fintype.sum_equiv (diagPiEquiv tau).symm (fun p ↦
    Nat.card (LRMultitableau (YoungDiagram.ofPartition lam)
        (fun k ↦ (diagSnoc ((youngDiagramCardEquivPartition _).symm p.1) p.2 k).1)) *
      Nat.card (LRMultitableau (YoungDiagram.ofPartition mu)
        (fun k ↦ (diagSnoc ((youngDiagramCardEquivPartition _).symm p.1) p.2 k).1)))
    _ fun _ ↦ rfl).symm, Fintype.sum_prod_type]
  simp_rw [hstep]
  conv_lhs => enter [2, γ]; rw [Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm)]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α₂ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
  dsimp only [F]; rw [← Finset.mul_sum, lrMultitableauCount_def, Nat.card_sigma]
  simp_rw [Nat.card_prod]

private theorem characterPairing_externalProd_step {a b : ℕ} (lam mu : (a + b).Partition)
    (u : ClassFunction ℂ (Equiv.Perm (Fin a))) (α₁ α₂ : a.Partition) (β₁ β₂ : b.Partition) :
    ClassFunction.characterPairing
        (((littlewoodRichardsonCoeff α₁ β₁ lam : ℂ) •
            ClassFunction.externalProd (ClassFunction.ofFDRep (spechtModuleℂ α₁))
              (ClassFunction.ofFDRep (spechtModuleℂ β₁))) *
          ((littlewoodRichardsonCoeff α₂ β₂ mu : ℂ) •
            ClassFunction.externalProd (ClassFunction.ofFDRep (spechtModuleℂ α₂))
              (ClassFunction.ofFDRep (spechtModuleℂ β₂))))
        (ClassFunction.externalProd u
          (ClassFunction.ofFDRep (spechtModuleℂ (Nat.Partition.indiscrete b)))) =
      if β₁ = β₂ then (littlewoodRichardsonCoeff α₁ β₁ lam : ℂ) *
        (littlewoodRichardsonCoeff α₂ β₂ mu : ℂ) * ClassFunction.characterPairing
          (ClassFunction.ofFDRep (spechtModuleℂ α₁) * ClassFunction.ofFDRep (spechtModuleℂ α₂)) u
      else 0 := by
  have hp (x₁ x₂ : ClassFunction ℂ (Equiv.Perm (Fin a)))
      (y₁ y₂ : ClassFunction ℂ (Equiv.Perm (Fin b))) :
      ClassFunction.externalProd x₁ y₁ * ClassFunction.externalProd x₂ y₂ =
        ClassFunction.externalProd (x₁ * x₂) (y₁ * y₂) := by ext p; simp; ring
  rw [smul_mul_smul_comm, hp, map_smul, LinearMap.smul_apply, smul_eq_mul,
    characterPairing_externalProd, characterPairing_specht_mul_indiscrete]
  by_cases h : β₁ = β₂ <;> simp [h, mul_assoc]

private theorem characterPairing_specht_mul_iterOuterIndTrivial :
    ∀ {r : ℕ} (tau : Fin r → ℕ) (lam mu : (finSum r tau).Partition),
      ClassFunction.characterPairing
          (ClassFunction.ofFDRep (spechtModuleℂ lam) * ClassFunction.ofFDRep (spechtModuleℂ mu))
          (iterOuterIndTrivial tau) = (lrMultitableauCount lam mu tau : ℂ)
  | 0, tau, lam, mu => by
    have h0 (ν : (0 : ℕ).Partition) : ν = Nat.Partition.indiscrete 0 := Nat.Partition.ext
      (Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
        have := ν.parts_pos ha; have := ν.parts_sum; have := Multiset.le_sum_of_mem ha; omega)
    rw [iterOuterIndTrivial, lrMultitableauCount_zero, h0 lam, h0 mu,
      characterPairing_specht_mul_indiscrete]; simp
  | r + 1, tau, lam, mu => by
    set h := Equiv.Perm.finSumPermHom (finSum r (tau ∘ Fin.castSucc)) (tau (Fin.last r))
    rw [iterOuterIndTrivial, characterPairing_outerIndProd_right,
      show ClassFunction.comap h (ClassFunction.ofFDRep (spechtModuleℂ lam) *
          ClassFunction.ofFDRep (spechtModuleℂ mu)) =
        ClassFunction.comap h (ClassFunction.ofFDRep (spechtModuleℂ lam)) *
          ClassFunction.comap h (ClassFunction.ofFDRep (spechtModuleℂ mu)) from by ext p; simp,
      comap_finSumPermHom_spechtModuleℂ, comap_finSumPermHom_spechtModuleℂ, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum, LinearMap.sum_apply,
      characterPairing_externalProd_step, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte, characterPairing_specht_mul_iterOuterIndTrivial (tau ∘ Fin.castSucc)]
    rw [lrMultitableauCount_succ tau lam mu]; push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Rational character-sum formula for Specht Kronecker coefficients. -/
theorem spechtKroneckerCoeff_eq_rat_pairing {n : ℕ} (lam mu nu : n.Partition) :
    (TauCeti.spechtKroneckerCoeff lam mu nu : ℚ) =
      (n.factorial : ℚ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        (TauCeti.spechtChar lam σ : ℚ) * (TauCeti.spechtChar mu σ : ℚ) *
          (TauCeti.spechtChar nu σ : ℚ) := by
  have h := congrArg (Int.cast : ℤ → ℚ)
    (factorial_mul_spechtKroneckerCoeff_eq_sum_spechtChar lam mu nu)
  push_cast at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_mul]

/-- Complex character-pairing formula $g(\lambda, \mu, \nu) =
\langle \chi^\lambda \otimes \chi^\mu, \chi^\nu \rangle$. -/
theorem spechtKroneckerCoeff_eq_pairing {n : ℕ} (lam mu nu : n.Partition) :
    TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ lam) *
          TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ mu))
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ nu)) =
      (TauCeti.spechtKroneckerCoeff lam mu nu : ℂ) := by
  have h := congrArg (Rat.cast : ℚ → ℂ) (spechtKroneckerCoeff_eq_rat_pairing lam mu nu)
  push_cast at h; rw [ClassFunction.characterPairing_apply, Nat.card_perm, Nat.card_fin, h]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  simp [ClassFunction.ofFDRep_apply, character_spechtModuleℂ_intCast, spechtChar_eq_of_isConj nu
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv σ).symm), mul_assoc]

/-- Symmetric-function inner-product identity $g(\lambda, \mu, \nu) =
\langle s_\lambda * s_\mu, s_\nu \rangle$. -/
theorem spechtKroneckerCoeff_eq_hallInner_internalKroneckerMul {σ R : Type*} [Fintype σ]
    [CommRing R] {n : ℕ} (h : n ≤ Fintype.card σ) (lam mu nu : n.Partition) :
    TauCeti.hallInner σ R n
        (TauCeti.internalKroneckerMul σ R n h
          ⟨TauCeti.schurPoly σ R lam, TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule lam⟩
          ⟨TauCeti.schurPoly σ R mu, TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule mu⟩)
        ⟨TauCeti.schurPoly σ R nu, TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule nu⟩ =
      (TauCeti.spechtKroneckerCoeff lam mu nu : R) :=
  hallInner_internalKroneckerMul_schurPoly h lam mu nu

/-- **Equation `\label{ecua:liri caracter}`** (complex character-pairing form):
$\mathrm{lr}(\lambda, \mu; \tau) = \langle \chi^\lambda \otimes \chi^\mu, \phi^\tau \rangle$. -/
theorem lrMultitableauCount_eq_characterPairing {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (htau : IsWeakComp n tau) :
    (lrMultitableauCount lam mu tau : ℂ) =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ lam) *
          TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ mu))
        (compPermChar tau htau) := by
  obtain rfl : n = finSum r tau := (isWeakComp_iff.mp htau).symm.trans (finSum_eq_sum r tau).symm
  rw [← iterOuterIndTrivial_eq_compPermChar tau,
    characterPairing_specht_mul_iterOuterIndTrivial tau lam mu]

/-- **Equation `\label{ecua:liri caracter}`** (rational character-sum form):
$\mathrm{lr}(\lambda, \mu; \tau) = \frac{1}{n!} \sum_{\sigma \in S_n} \chi^\lambda(\sigma)
\chi^\mu(\sigma) \phi^{\tilde{\tau}}(\sigma)$. -/
theorem lrMultitableauCount_eq_pairing {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (htau : IsWeakComp n tau) :
    (lrMultitableauCount lam mu tau : ℚ) =
      (n.factorial : ℚ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        (TauCeti.spechtChar lam σ : ℚ) * (TauCeti.spechtChar mu σ : ℚ) *
          (TauCeti.permutationModule (R := ℚ) (compPartition tau htau)).ρ.character σ := by
  refine Rat.cast_injective (α := ℂ) ?_
  rw [Rat.cast_natCast, lrMultitableauCount_eq_characterPairing lam mu tau htau,
    ClassFunction.characterPairing_apply, Nat.card_perm, Nat.card_fin]
  simp only [Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum, Rat.cast_intCast]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rw [ClassFunction.coe_mul, Pi.mul_apply, ClassFunction.ofFDRep_apply,
    ClassFunction.ofFDRep_apply, character_spechtModuleℂ_intCast, character_spechtModuleℂ_intCast,
    ClassFunction.eq_of_isConj (compPermChar tau htau) (Equiv.Perm.isConj_iff_cycleType_eq.mpr
      (Equiv.Perm.cycleType_inv σ).symm).symm, compPermChar_apply_eq_ratCast]

/-- Expansion $\mathrm{lr}(\lambda, \mu; \tau) = \sum_{\nu \vdash n} g(\lambda, \mu, \nu)\,
K_{\nu, \tilde{\tau}}$. -/
theorem lrMultitableauCount_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber {n r : ℕ}
    (lam mu : n.Partition) (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    lrMultitableauCount lam mu tau = ∑ ν : n.Partition,
      TauCeti.spechtKroneckerCoeff lam mu ν *
        TauCeti.kostkaNumber ν (compPartition tau htau) := by
  refine Nat.cast_injective (R := ℂ) ?_
  rw [lrMultitableauCount_eq_characterPairing lam mu tau htau, show
      ClassFunction.ofFDRep (spechtModuleℂ lam) * ClassFunction.ofFDRep (spechtModuleℂ mu) =
      ∑ ν : n.Partition, (spechtKroneckerCoeff lam mu ν : ℂ) •
        ClassFunction.ofFDRep (spechtModuleℂ ν) from by
    ext σ; simp only [ClassFunction.coe_mul, Pi.mul_apply, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ClassFunction.ofFDRep_apply,
      character_spechtModuleℂ_intCast]
    exact_mod_cast spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff lam mu σ,
    map_sum, LinearMap.sum_apply]; push_cast
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, characterPairing_specht_compPermChar]

/-- Symmetric-function inner-product identity:
$\langle s_\lambda * s_\mu, h_\tau \rangle = \mathrm{lr}(\lambda, \mu; \tau)$. -/
theorem hallInner_internalKroneckerMul_prod_hsymm_eq_lrMultitableauCount {σ R : Type*}
    [Fintype σ] [DecidableEq σ] [CommRing R] {n r : ℕ} (h : n ≤ Fintype.card σ)
    (lam mu : n.Partition) (tau : Fin r → ℕ) (htau : IsWeakComp n tau) :
    TauCeti.hallInner σ R n
        (TauCeti.internalKroneckerMul σ R n h
          ⟨TauCeti.schurPoly σ R lam, TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule lam⟩
          ⟨TauCeti.schurPoly σ R mu, TauCeti.schurPoly_mem_symmetricHomogeneousSubmodule mu⟩)
        ⟨∏ k : Fin r, MvPolynomial.hsymm σ R (tau k),
          prod_hsymm_mem_symmetricHomogeneousSubmodule tau htau⟩ =
      (lrMultitableauCount lam mu tau : R) := by
  rw [show (⟨∏ k : Fin r, MvPolynomial.hsymm σ R (tau k),
        prod_hsymm_mem_symmetricHomogeneousSubmodule tau htau⟩ :
          symmetricHomogeneousSubmodule σ R n) =
      ∑ ν : n.Partition, (kostkaNumber ν (compPartition tau htau) : R) •
        ⟨schurPoly σ R ν, schurPoly_mem_symmetricHomogeneousSubmodule ν⟩ from Subtype.ext <| by
      simpa [Submodule.coe_sum] using (prod_hsymm_eq_hsymmPart_compPartition tau htau).trans
        (hsymmPart_eq_sum_kostkaNumber_smul_schurPoly σ (compPartition tau htau)),
    map_sum, lrMultitableauCount_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber lam mu tau htau]
  push_cast; exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [map_smul, smul_eq_mul, hallInner_internalKroneckerMul_schurPoly, mul_comm]

/-- If $\sum_k \tau_k \ne n$, then $\mathrm{lr}(\lambda, \mu; \tau) = 0$. -/
theorem lrMultitableauCount_eq_zero_of_not_isWeakComp {n r : ℕ} (lam mu : n.Partition)
    {tau : Fin r → ℕ} (htau : ¬ IsWeakComp n tau) : lrMultitableauCount lam mu tau = 0 := by
  have : IsEmpty (LRMultitableauPair (YoungDiagram.ofPartition lam)
      (YoungDiagram.ofPartition mu) tau) := ⟨fun ⟨delta, T, _⟩ ↦ htau <| isWeakComp_iff.mpr <| by
    have hc := T.card_eq_sum; rw [YoungDiagram.card_ofPartition] at hc
    simp_rw [(delta _).2] at hc; exact hc.symm⟩
  rw [lrMultitableauCount_def, Nat.card_of_isEmpty]

/-- **Equation `\label{ecua:liri number}`**: permuting the parts of $\tau$ leaves
$\mathrm{lr}(\lambda, \mu; \tau)$ invariant. -/
theorem lrMultitableauCount_comp_perm {n r : ℕ} (lam mu : n.Partition) (tau : Fin r → ℕ)
    (e : Equiv.Perm (Fin r)) :
    lrMultitableauCount lam mu (tau ∘ e) = lrMultitableauCount lam mu tau := by
  by_cases htau : IsWeakComp n tau
  · refine Nat.cast_injective (R := ℂ) ?_
    rw [lrMultitableauCount_eq_characterPairing lam mu (tau ∘ e) (isWeakComp_comp_perm htau e),
      lrMultitableauCount_eq_characterPairing lam mu tau htau, compPermChar_comp_perm]
  · have htau' : ¬ IsWeakComp n (tau ∘ e) := fun h ↦ htau <| by
      simpa [Function.comp_assoc] using isWeakComp_comp_perm h e.symm
    rw [lrMultitableauCount_eq_zero_of_not_isWeakComp lam mu htau',
      lrMultitableauCount_eq_zero_of_not_isWeakComp lam mu htau]

end CharacterAndLR

/-! ### Repaired Robinson–Taulbee formula and counterexample to literal `ecua:kron-rt` -/

section RobinsonTaulbee

/-- **Equation `\label{ecua:robinson-taulbee}`** (character-pairing form):
$g(\lambda, \mu, \nu) = \sum_{\gamma \unrhd \nu} K_{\gamma\nu}^{(-1)}
\langle \chi^\lambda \otimes \chi^\mu, \phi^\gamma \rangle$. -/
theorem spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_pairing {n : ℕ}
    (lam mu nu : n.Partition) :
    (TauCeti.spechtKroneckerCoeff lam mu nu : ℚ) =
      ∑ γ ∈ Finset.univ.filter (fun γ : n.Partition ↦ γ.Dominates nu),
        (Nat.Partition.invKostkaMatrix n γ nu : ℚ) *
          ((n.factorial : ℚ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
            (TauCeti.spechtChar lam σ : ℚ) * (TauCeti.spechtChar mu σ : ℚ) *
              (TauCeti.permutationModule (R := ℚ) γ).ρ.character σ) := by
  rw [spechtKroneckerCoeff_eq_rat_pairing lam mu nu]
  simp_rw [Nat.Partition.spechtChar_eq_sum_dominates_invKostkaMatrix_mul_char_permutationModule
    nu, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring

/-- **Repaired Robinson–Taulbee identity** (`\label{ecua:robinson-taulbee}` / repaired
`\label{ecua:kron-rt}`):
$g(\lambda, \mu, \nu) = \sum_{\gamma \unrhd \nu} K_{\gamma\nu}^{(-1)}\,
\mathrm{lr}(\lambda, \mu; \gamma)$. -/
theorem spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_lrMultitableauCount {n : ℕ}
    (lam mu nu : n.Partition) :
    (TauCeti.spechtKroneckerCoeff lam mu nu : ℤ) =
      ∑ γ ∈ Finset.univ.filter (fun γ : n.Partition ↦ γ.Dominates nu),
        Nat.Partition.invKostkaMatrix n γ nu * (lrMultitableauCount lam mu (partVec γ) : ℤ) := by
  refine Int.cast_injective (α := ℚ) ?_; push_cast
  rw [spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_pairing lam mu nu]
  refine Finset.sum_congr rfl fun γ _ ↦ congrArg (_ * ·) ?_
  have h := lrMultitableauCount_eq_pairing lam mu (partVec γ) (isWeakComp_iff.mpr (sum_partVec γ))
  rw [compPartition_partVec] at h; exact h.symm

/-- **Counterexample disproof for literal printed `\label{ecua:kron-rt}`**:
the literal printed formula with $K_{\lambda\gamma}^{(-1)}$ in place of $K_{\gamma\nu}^{(-1)}$
fails at $n = 3$, $\lambda = (3)$, $\mu = \nu = (2, 1)$. -/
theorem ecua_kron_rt_literal_false :
    ∃ (n : ℕ) (lam mu nu : n.Partition),
      (TauCeti.spechtKroneckerCoeff lam mu nu : ℤ) ≠
        ∑ γ ∈ Finset.univ.filter (fun γ : n.Partition ↦ γ.Dominates nu),
          Nat.Partition.invKostkaMatrix n lam γ *
            (lrMultitableauCount lam mu (partVec γ) : ℤ) := by
  let lam : (3 : ℕ).Partition := Nat.Partition.indiscrete 3
  let mu : (3 : ℕ).Partition := Nat.Partition.twoRow 3 1 (by decide)
  refine ⟨3, lam, mu, mu, ?_⟩
  have hlam : lam = Nat.Partition.twoRow 3 0 (by decide) :=
    (Nat.Partition.twoRow_zero 3 (by decide)).symm
  have hne : lam ≠ mu := fun h ↦ by have := Nat.Partition.twoRow_inj (hlam.symm.trans h); omega
  have hfilt : Finset.univ.filter (fun γ : (3 : ℕ).Partition ↦ γ.Dominates mu) = {lam, mu} := by
    ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [YoungDiagram.dominates_twoRow_iff_exists (n := 3) (r := 1) (by decide)]
    constructor
    · rintro ⟨j, _, rfl⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl; exacts [Or.inl hlam.symm, Or.inr rfl]
    · rintro (rfl | rfl); exacts [⟨0, by decide, hlam⟩, ⟨1, by decide, rfl⟩]
  have hlr (γ : (3 : ℕ).Partition) :
      lrMultitableauCount lam mu (partVec γ) = kostkaNumber mu γ := by
    rw [lrMultitableauCount_eq_sum_spechtKroneckerCoeff_mul_kostkaNumber _ _ _
      (isWeakComp_iff.mpr (sum_partVec γ)), compPartition_partVec]
    simp [lam, spechtKroneckerCoeff_indiscrete_left]
  have hk0 : kostkaNumber mu lam = 0 := hlam ▸ kostkaNumber_twoRow_eq_zero_of_not (by decide)
    fun ⟨j, _, h⟩ ↦ hne (hlam.trans ((by obtain rfl : j = 0 := (by omega); exact h.symm) :
      Nat.Partition.twoRow 3 0 (by decide) = mu))
  rw [hfilt, Finset.sum_pair hne, hlr lam, hlr mu, hk0, kostkaNumber_self,
    Nat.Partition.invKostkaMatrix_self, Nat.Partition.kostkaMatrix_three_witnesses.1]
  simp [lam, spechtKroneckerCoeff_indiscrete_left]

end RobinsonTaulbee

end Papers.arxiv_2510_16278
