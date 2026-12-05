module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, "Multivariate Tutte polynomials
   of semimatroids", arXiv:2508.00561, https://arxiv.org/abs/2508.00561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Catalan
public import Papers.arxiv_2508_00561.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Multivariate Tutte Polynomials, Basis Activities, Convolutions, and Weighted Sums

Formalizes Sections 1 and 2 of Houshan Fu, *Multivariate Tutte polynomials of semimatroids*
(`arXiv:2508.00561`):
- Crapo's formula for finite matroids (Section 1, bridging
  `PaperLib.Combinatorics.Matroid.Catalan.tuttePoly_eq_finsum_activities`);
- Deletion-contraction recurrences for the multivariate Tutte polynomial,
  dichromatic polynomial, and standard Tutte polynomial
  (Proposition, Ardila 2007 Proposition 8.2);
- Basis activities expansions for the multivariate Tutte polynomial,
  dichromatic polynomial, and standard Tutte polynomial
  (Proposition, Ardila 2007 Theorem 9.5), following the disjoint interval decomposition;
- Convolution formulae for the multivariate Tutte polynomial,
  dichromatic polynomial, and characteristic polynomial
  (`\label{Characteristic-Convolution-Formula}` and its restriction to flats);
- Weighted-sum identities.

## Main declarations

- `Papers.arxiv_2508_00561.crapo_formula_matroid`: Crapo's basis activities formula for finite
  matroids.
- `Papers.arxiv_2508_00561.mvTutte_deleteElem_of_isLoop`,
  `Papers.arxiv_2508_00561.mvTutte_deleteElem_of_isIsthmus`,
  `Papers.arxiv_2508_00561.mvTutte_delete_contract`,
  `Papers.arxiv_2508_00561.mvTutte_deleteElem_of_notMem`: deletion-contraction formula.
- `Papers.arxiv_2508_00561.central_activity_decomposition`: Ardila's interval decomposition.
- `Papers.arxiv_2508_00561.mvTutte_basis_activities`: multivariate basis activities expansion.
- `Papers.arxiv_2508_00561.dichromatic_deleteElem_of_isLoop`,
  `Papers.arxiv_2508_00561.dichromatic_deleteElem_of_isIsthmus`,
  `Papers.arxiv_2508_00561.dichromatic_delete_contract`,
  `Papers.arxiv_2508_00561.dichromatic_deleteElem_of_notMem`,
  `Papers.arxiv_2508_00561.dichromatic_basis_activities`: dichromatic deletion-contraction and
  basis activities expansion.
- `Papers.arxiv_2508_00561.tuttePoly_deleteElem_of_isLoop`,
  `Papers.arxiv_2508_00561.tuttePoly_deleteElem_of_isIsthmus`,
  `Papers.arxiv_2508_00561.tuttePoly_delete_contract`,
  `Papers.arxiv_2508_00561.tuttePoly_deleteElem_of_notMem`,
  `Papers.arxiv_2508_00561.tuttePoly_basis_activities`: standard Tutte polynomial recurrences
  and Crapo's formula for semimatroids (Ardila Proposition 8.2 and Theorem 9.5).
- `Papers.arxiv_2508_00561.mvTutte_convolution`,
  `Papers.arxiv_2508_00561.mvTutte_convolution_one`: multivariate convolution formulae.
- `Papers.arxiv_2508_00561.dichromatic_convolution`,
  `Papers.arxiv_2508_00561.dichromatic_convolution_one`: dichromatic convolution formulae.
- `Papers.arxiv_2508_00561.charPoly_convolution`,
  `Papers.arxiv_2508_00561.charPoly_convolution_flats`: characteristic polynomial convolution
  formulae.
- `Papers.arxiv_2508_00561.mvTutte_restrict_one`,
  `Papers.arxiv_2508_00561.mvTutte_weighted_sum`,
  `Papers.arxiv_2508_00561.mvTutte_eq_sum_flats_charPoly`,
  `Papers.arxiv_2508_00561.dichromatic_eq_sum_flats_charPoly`: weighted-sum identities.

## Source correspondence

From `Manuscript.tex` (`arXiv:2508.00561`):
- Section 1 (`Manuscript.tex:254-260`): `crapo_formula_matroid`.
- Section 2.1 (`\label{Mul-DCF}`, Proposition at `Manuscript.tex:483-498`): deletion-contraction
  and basis-activity theorems for `mvTutte`, `dichromatic`, and `tuttePoly`.
- Section 2.2 (`\label{Mul-Convolution-Formula}`,
  `\label{Characteristic-Convolution-Formula}` and remark at `Manuscript.tex:580-586`):
  convolution identities for `mvTutte`, `dichromatic`, and `charPoly`.
- Section 2.3: weighted-sum identities.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00561

open Finset Matroid

/-! ### Section 1: Crapo's Formula for Matroids -/

section CrapoMatroid

/-- Crapo's formula (Section 1, `Manuscript.tex:254-260`): for a finite matroid `M` on a linearly
ordered ambient type `α`, the Tutte polynomial `M.tuttePoly` equals the sum over bases `B` of
`X_0^{|IA(B)|} X_1^{|EA(B)|}`. -/
theorem crapo_formula_matroid {α : Type*} [LinearOrder α] (M : Matroid α) [M.Finite] :
    M.tuttePoly =
      ∑ᶠ B : {B : Set α // M.IsBase B},
        MvPolynomial.X 0 ^ M.internalActivity B.1 * MvPolynomial.X 1 ^ M.externalActivity B.1 :=
  M.tuttePoly_eq_finsum_activities

end CrapoMatroid

/-! ### Section 2.1: Deletion-Contraction Recurrences -/

section DeletionContraction

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

/-- Partition `S.C` into central sets containing `e` and central sets not containing `e`. -/
private lemma sum_central_split (S : Semimatroid α) (e : α) (f : Finset α → R) :
    ∑ A ∈ S.C, f A =
      ∑ A ∈ S.C.filter (fun A ↦ e ∈ A), f A + ∑ A ∈ (S.deleteElem e).C, f A := by
  have hpart := (Finset.sum_filter_add_sum_filter_not S.C (fun A ↦ e ∈ A) f).symm
  rw [hpart]
  congr 1
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext A
  simp only [mem_filter, Semimatroid.mem_deleteElem_C_iff]

/-- Reindex the sum over `{A ∈ S.C | e ∈ A}` by removing `e`, when `e` can be inserted into
every set in `(S.deleteElem e).C` (loop or isthmus case). -/
private lemma sum_central_mem_eq_deleteElem (S : Semimatroid α) (e : α)
    (hins : ∀ A ∈ (S.deleteElem e).C, insert e A ∈ S.C) (f : Finset α → R) :
    ∑ A ∈ S.C.filter (fun A ↦ e ∈ A), f A =
      ∑ A ∈ (S.deleteElem e).C, f (insert e A) := by
  refine sum_nbij (fun A ↦ A.erase e) ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter] at hA
    rw [Semimatroid.mem_deleteElem_C_iff]
    exact ⟨S.lower_C hA.1 (erase_subset e A), notMem_erase e A⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    dsimp only at heq
    rw [mem_coe, mem_filter] at hA₁ hA₂
    rw [← insert_erase hA₁.2, ← insert_erase hA₂.2, heq]
  · intro A hA
    rw [mem_coe] at hA
    have heA : e ∉ A := (Semimatroid.mem_deleteElem_C_iff.mp hA).2
    refine ⟨insert e A, mem_coe.mpr (mem_filter.mpr ⟨hins A hA, mem_insert_self e A⟩),
      erase_insert heA⟩
  · intro A hA
    rw [mem_filter] at hA
    rw [insert_erase hA.2]

/-- Reindex the sum over `{A ∈ S.C | e ∈ A}` by `S.contractElem e he` for any `{e} ∈ S.C`. -/
private lemma sum_central_mem_eq_contractElem (S : Semimatroid α) (e : α) (he : {e} ∈ S.C)
    (f : Finset α → R) :
    ∑ A ∈ S.C.filter (fun A ↦ e ∈ A), f A =
      ∑ A ∈ (S.contractElem e he).C, f (insert e A) := by
  refine sum_nbij (fun A ↦ A.erase e) ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_filter] at hA
    rw [Semimatroid.mem_contractElem_C_iff, insert_erase hA.2]
    exact ⟨notMem_erase e A, hA.1⟩
  · intro A₁ hA₁ A₂ hA₂ heq
    dsimp only at heq
    rw [mem_coe, mem_filter] at hA₁ hA₂
    rw [← insert_erase hA₁.2, ← insert_erase hA₂.2, heq]
  · intro A hA
    rw [mem_coe, Semimatroid.mem_contractElem_C_iff] at hA
    refine ⟨insert e A, mem_coe.mpr (mem_filter.mpr ⟨hA.2, mem_insert_self e A⟩),
      erase_insert hA.1⟩
  · intro A hA
    rw [mem_filter] at hA
    rw [insert_erase hA.2]

/-- Theorem `\label{Mul-DCF}`, Case 1 (loop): if `e` is a loop of `S`, then
`Z(C; λ, x) = (x_e + 1) Z(C \ e; λ, x)`. -/
theorem mvTutte_deleteElem_of_isLoop (S : Semimatroid α) (lam : Rˣ) (x : α → R)
    {e : α} (he : S.IsLoop e) :
    mvTutte S lam x = (x e + 1) * mvTutte (S.deleteElem e) lam x := by
  rw [mvTutte_def, mvTutte_def, sum_central_split S e]
  rw [sum_central_mem_eq_deleteElem S e (fun A hA ↦
    (he.insert_mem_and_rk_eq (Semimatroid.mem_deleteElem_C_iff.mp hA).1).1)]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
  have hrk := (he.insert_mem_and_rk_eq hA'.1).2
  have hrdel := S.deleteElem_rk_of_notMem hA'.2 hA'.1
  rw [hrk, hrdel, prod_insert hA'.2]
  ring

/-- Theorem `\label{Mul-DCF}`, Case 2 (isthmus): if `e` is an isthmus of `S`, then
`Z(C; λ, x) = (x_e λ⁻¹ + 1) Z(C \ e; λ, x)`. -/
theorem mvTutte_deleteElem_of_isIsthmus (S : Semimatroid α) (lam : Rˣ) (x : α → R)
    {e : α} (he : S.IsIsthmus e) :
    mvTutte S lam x = (x e * ((lam⁻¹ : Rˣ) : R) + 1) * mvTutte (S.deleteElem e) lam x := by
  rw [mvTutte_def, mvTutte_def, sum_central_split S e]
  rw [sum_central_mem_eq_deleteElem S e (fun A hA ↦ by
    have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
    exact (he.insert_mem_and_rk_eq hA'.1 hA'.2).1)]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun A hA ↦ ?_
  have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
  have hrk := (he.insert_mem_and_rk_eq hA'.1 hA'.2).2
  have hrdel := S.deleteElem_rk_of_notMem hA'.2 hA'.1
  rw [hrk, hrdel, pow_succ, prod_insert hA'.2]
  ring

/-- Theorem `\label{Mul-DCF}`, Case 3 (neither loop nor isthmus, and in fact any non-loop
element `{e} ∈ S.C`): `Z(C; λ, x) = Z(C \ e; λ, x) + x_e λ⁻¹ Z(C / e; λ, x)`. -/
theorem mvTutte_delete_contract (S : Semimatroid α) (lam : Rˣ) (x : α → R)
    {e : α} (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) :
    mvTutte S lam x =
      mvTutte (S.deleteElem e) lam x +
        x e * ((lam⁻¹ : Rˣ) : R) * mvTutte (S.contractElem e he) lam x := by
  rw [mvTutte_def, mvTutte_def, mvTutte_def, sum_central_split S e, add_comm]
  rw [sum_central_mem_eq_contractElem S e he, mul_sum]
  congr 1
  · refine sum_congr rfl fun A hA ↦ ?_
    have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
    rw [S.deleteElem_rk_of_notMem hA'.2 hA'.1]
  · refine sum_congr rfl fun A hA ↦ ?_
    have hA' := Semimatroid.mem_contractElem_C_iff.mp hA
    have hr1 : S.rk {e} = 1 := S.rk_singleton_of_not_isLoop he hnl
    have hrk : (S.contractElem e he).rk A = S.rk (insert e A) - 1 := by
      rw [S.contractElem_rk_of_mem hA, hr1]
    have hge : 1 ≤ S.rk (insert e A) := by
      have hm := S.rk_mono he hA'.2 (singleton_subset_iff.mpr (mem_insert_self e A))
      omega
    have hr_ins : S.rk (insert e A) = (S.contractElem e he).rk A + 1 := by omega
    rw [hr_ins, pow_succ, prod_insert hA'.1]
    ring

/-- Theorem `\label{Mul-DCF}`, Case 4 (`e ∉ C`, i.e. `{e} ∉ S.C`):
`Z(C; λ, x) = Z(C \ e; λ, x)`. -/
theorem mvTutte_deleteElem_of_notMem (S : Semimatroid α) (lam : Rˣ) (x : α → R)
    {e : α} (he : {e} ∉ S.C) :
    mvTutte S lam x = mvTutte (S.deleteElem e) lam x := by
  rw [mvTutte_def, mvTutte_def, sum_central_split S e]
  have hempty : S.C.filter (fun A ↦ e ∈ A) = ∅ := by
    rw [filter_eq_empty_iff]
    intro A hA heA
    exact he (S.lower_C hA (singleton_subset_iff.mpr heA))
  rw [hempty, sum_empty, zero_add]
  refine sum_congr rfl fun A hA ↦ ?_
  have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
  rw [S.deleteElem_rk_of_notMem hA'.2 hA'.1]

/-- Corollary `\label{Mul-Dichromatic-IEA}` (deletion-contraction part), Cases 1–4. -/
theorem dichromatic_deleteElem_of_isLoop (S : Semimatroid α) (lam : Rˣ) (x : R)
    {e : α} (he : S.IsLoop e) :
    dichromatic S lam x = (x + 1) * dichromatic (S.deleteElem e) lam x := by
  rw [← mvTutte_const, ← mvTutte_const]
  exact mvTutte_deleteElem_of_isLoop S lam (fun _ ↦ x) he

theorem dichromatic_deleteElem_of_isIsthmus (S : Semimatroid α) (lam : Rˣ) (x : R)
    {e : α} (he : S.IsIsthmus e) :
    dichromatic S lam x = (x * ((lam⁻¹ : Rˣ) : R) + 1) * dichromatic (S.deleteElem e) lam x := by
  rw [← mvTutte_const, ← mvTutte_const]
  exact mvTutte_deleteElem_of_isIsthmus S lam (fun _ ↦ x) he

theorem dichromatic_delete_contract (S : Semimatroid α) (lam : Rˣ) (x : R)
    {e : α} (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) :
    dichromatic S lam x =
      dichromatic (S.deleteElem e) lam x +
        x * ((lam⁻¹ : Rˣ) : R) * dichromatic (S.contractElem e he) lam x := by
  rw [← mvTutte_const, ← mvTutte_const, ← mvTutte_const]
  exact mvTutte_delete_contract S lam (fun _ ↦ x) he hnl

theorem dichromatic_deleteElem_of_notMem (S : Semimatroid α) (lam : Rˣ) (x : R)
    {e : α} (he : {e} ∉ S.C) :
    dichromatic S lam x = dichromatic (S.deleteElem e) lam x := by
  rw [← mvTutte_const, ← mvTutte_const]
  exact mvTutte_deleteElem_of_notMem S lam (fun _ ↦ x) he

/-- Proposition (Ardila 2007, Proposition 8.2), deletion-contraction for the standard Tutte
polynomial `T(C; λ, x)` over any commutative ring `R`, Cases 1–4. -/
theorem tuttePoly_deleteElem_of_isLoop (S : Semimatroid α) (lam x : R)
    {e : α} (he : S.IsLoop e) :
    tuttePoly S lam x = x * tuttePoly (S.deleteElem e) lam x := by
  rw [tuttePoly_def, tuttePoly_def, sum_central_split S e]
  rw [sum_central_mem_eq_deleteElem S e (fun A hA ↦
    (he.insert_mem_and_rk_eq (Semimatroid.mem_deleteElem_C_iff.mp hA).1).1)]
  rw [← sum_add_distrib, mul_sum]
  have htr : (S.deleteElem e).totalRank = S.totalRank :=
    S.totalRank_deleteElem_of_not_isIsthmus (fun his ↦ his.not_isLoop he)
  refine sum_congr rfl fun A hA ↦ ?_
  have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
  have hrk := (he.insert_mem_and_rk_eq hA'.1).2
  have hrdel := S.deleteElem_rk_of_notMem hA'.2 hA'.1
  have hrle : S.rk A ≤ A.card := S.rk_le_card A
  have hcard : (insert e A).card - S.rk A = (A.card - S.rk A) + 1 := by
    rw [card_insert_of_notMem hA'.2]; omega
  rw [hrk, htr, hrdel, hcard, pow_succ]
  ring

theorem tuttePoly_deleteElem_of_isIsthmus (S : Semimatroid α) (lam x : R)
    {e : α} (he : S.IsIsthmus e) :
    tuttePoly S lam x = lam * tuttePoly (S.deleteElem e) lam x := by
  rw [tuttePoly_def, tuttePoly_def, sum_central_split S e]
  rw [sum_central_mem_eq_deleteElem S e (fun A hA ↦ by
    have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
    exact (he.insert_mem_and_rk_eq hA'.1 hA'.2).1)]
  rw [← sum_add_distrib, mul_sum]
  have htr : (S.deleteElem e).totalRank + 1 = S.totalRank :=
    S.totalRank_deleteElem_of_isIsthmus he
  refine sum_congr rfl fun A hA ↦ ?_
  have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
  have hrk := (he.insert_mem_and_rk_eq hA'.1 hA'.2).2
  have hrdel := S.deleteElem_rk_of_notMem hA'.2 hA'.1
  have hle_del : (S.deleteElem e).rk A ≤ (S.deleteElem e).totalRank :=
    (S.deleteElem e).rk_le_totalRank A
  have hexp1 : S.totalRank - (S.rk A + 1) = (S.deleteElem e).totalRank - (S.deleteElem e).rk A := by
    omega
  have hexp2 : S.totalRank - S.rk A = ((S.deleteElem e).totalRank - (S.deleteElem e).rk A) + 1 := by
    omega
  have hexp3 : (insert e A).card - (S.rk A + 1) = A.card - (S.deleteElem e).rk A := by
    rw [card_insert_of_notMem hA'.2, hrdel]; omega
  rw [hrk, hexp1, hexp2, hexp3, hrdel, pow_succ]
  ring

theorem tuttePoly_delete_contract (S : Semimatroid α) (lam x : R)
    {e : α} (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) (hni : ¬ S.IsIsthmus e) :
    tuttePoly S lam x =
      tuttePoly (S.contractElem e he) lam x + tuttePoly (S.deleteElem e) lam x := by
  rw [tuttePoly_def, tuttePoly_def, tuttePoly_def, sum_central_split S e]
  rw [sum_central_mem_eq_contractElem S e he]
  have htr_del : (S.deleteElem e).totalRank = S.totalRank :=
    S.totalRank_deleteElem_of_not_isIsthmus hni
  have htr_con : (S.contractElem e he).totalRank + 1 = S.totalRank :=
    S.totalRank_contractElem_of_not_isLoop he hnl
  have hr1 : S.rk {e} = 1 := S.rk_singleton_of_not_isLoop he hnl
  congr 1
  · refine sum_congr rfl fun A hA ↦ ?_
    have hA' := Semimatroid.mem_contractElem_C_iff.mp hA
    have hrk : (S.contractElem e he).rk A = S.rk (insert e A) - 1 := by
      rw [S.contractElem_rk_of_mem hA, hr1]
    have hge : 1 ≤ S.rk (insert e A) := by
      have hm := S.rk_mono he hA'.2 (singleton_subset_iff.mpr (mem_insert_self e A))
      omega
    have hexp1 : S.totalRank - S.rk (insert e A) =
        (S.contractElem e he).totalRank - (S.contractElem e he).rk A := by omega
    have hexp2 : (insert e A).card - S.rk (insert e A) =
        A.card - (S.contractElem e he).rk A := by
      rw [card_insert_of_notMem hA'.1]; omega
    rw [hexp1, hexp2]
  · refine sum_congr rfl fun A hA ↦ ?_
    have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
    rw [htr_del, S.deleteElem_rk_of_notMem hA'.2 hA'.1]

theorem tuttePoly_deleteElem_of_notMem (S : Semimatroid α) (lam x : R)
    {e : α} (he : {e} ∉ S.C) :
    tuttePoly S lam x = tuttePoly (S.deleteElem e) lam x := by
  rw [tuttePoly_def, tuttePoly_def, sum_central_split S e]
  have hempty : S.C.filter (fun A ↦ e ∈ A) = ∅ := by
    rw [filter_eq_empty_iff]
    intro A hA heA
    exact he (S.lower_C hA (singleton_subset_iff.mpr heA))
  have hni : ¬ S.IsIsthmus e := fun his ↦ he his.mem_C
  have htr_del : (S.deleteElem e).totalRank = S.totalRank :=
    S.totalRank_deleteElem_of_not_isIsthmus hni
  rw [hempty, sum_empty, zero_add]
  refine sum_congr rfl fun A hA ↦ ?_
  have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
  rw [htr_del, S.deleteElem_rk_of_notMem hA'.2 hA'.1]

end DeletionContraction

/-! ### Section 2.1 (continued): Basis Activities Expansions -/

section BasisActivities

variable {α : Type*} [DecidableEq α] [LinearOrder α] {R : Type*} [CommRing R]

/-- Lemma `\label{Decomposition}` (Ardila 2007, Proposition 9.11): the central complex `S.C` is
the pairwise disjoint union of `[B \ IA(B), B ∪ EA(B)]` over `B ∈ S.bases`. -/
theorem central_activity_decomposition (S : Semimatroid α) :
    S.C = S.bases.biUnion S.activityInterval ∧
      (S.bases : Set (Finset α)).PairwiseDisjoint S.activityInterval :=
  ⟨S.central_eq_biUnion_activityInterval, S.pairwiseDisjoint_activityInterval⟩

/-- Bijection between `S.internallyActive B ×ˢ S.externallyActive B` powersets and the activity
interval `S.activityInterval B`, sending `(I, A) ↦ (B \ I) ∪ A`. -/
private lemma sum_activityInterval_eq_sum_powerset (S : Semimatroid α) {B : Finset α}
    (f : Finset α → R) :
    ∑ A ∈ S.activityInterval B, f A =
      ∑ I ∈ (S.internallyActive B).powerset, ∑ T ∈ (S.externallyActive B).powerset,
        f ((B \ I) ∪ T) := by
  rw [← sum_product']
  refine sum_nbij (fun A ↦ (B \ A, A \ B)) ?_ ?_ ?_ ?_
  · intro A hA
    rw [Semimatroid.mem_activityInterval_iff] at hA
    rw [mem_product, mem_powerset, mem_powerset]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [mem_sdiff] at hx
      by_contra hnot
      exact hx.2 (hA.1 (mem_sdiff.mpr ⟨hx.1, hnot⟩))
    · rw [mem_sdiff] at hx
      exact (mem_union.mp (hA.2 hx.1)).resolve_left hx.2
  · intro A₁ hA₁ A₂ hA₂ heq
    rw [Prod.mk.injEq] at heq
    ext x
    by_cases hxB : x ∈ B
    · constructor <;> intro hx
      · by_contra hx2
        have hx_in : x ∈ B \ A₂ := mem_sdiff.mpr ⟨hxB, hx2⟩
        rw [← heq.1] at hx_in
        exact (mem_sdiff.mp hx_in).2 hx
      · by_contra hx1
        have hx_in : x ∈ B \ A₁ := mem_sdiff.mpr ⟨hxB, hx1⟩
        rw [heq.1] at hx_in
        exact (mem_sdiff.mp hx_in).2 hx
    · constructor <;> intro hx
      · have hx_in : x ∈ A₁ \ B := mem_sdiff.mpr ⟨hx, hxB⟩
        rw [heq.2] at hx_in
        exact (mem_sdiff.mp hx_in).1
      · have hx_in : x ∈ A₂ \ B := mem_sdiff.mpr ⟨hx, hxB⟩
        rw [← heq.2] at hx_in
        exact (mem_sdiff.mp hx_in).1
  · rintro ⟨I, T⟩ hIT
    rw [mem_coe, mem_product, mem_powerset, mem_powerset] at hIT
    have hIB : I ⊆ B := hIT.1.trans (S.internallyActive_subset B)
    have hTdisj : Disjoint T B := (S.externallyActive_disjoint B).mono_left hIT.2
    refine ⟨(B \ I) ∪ T, mem_coe.mpr (Semimatroid.mem_activityInterval_iff.mpr ⟨?_, ?_⟩), ?_⟩
    · exact (sdiff_subset_sdiff Subset.rfl hIT.1).trans subset_union_left
    · exact union_subset_union sdiff_subset hIT.2
    · ext x
      · simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hxB, hnot⟩
          by_contra hxI
          exact hnot (Or.inl ⟨hxB, hxI⟩)
        · intro hxI
          refine ⟨hIB hxI, fun h ↦ ?_⟩
          rcases h with ⟨_, hnotI⟩ | hxT
          · exact hnotI hxI
          · exact disjoint_left.mp hTdisj hxT (hIB hxI)
      · simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨⟨hxB, _⟩ | hxT, hnotB⟩
          · exact (hnotB hxB).elim
          · exact hxT
        · intro hxT
          exact ⟨Or.inr hxT, disjoint_left.mp hTdisj hxT⟩
  · intro A _
    congr 1
    ext x
    simp only [mem_union, mem_sdiff]
    by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A <;> simp [hxB, hxA]

omit [DecidableEq α] [LinearOrder α] in
/-- Product-of-sums expansion `∑_{T ⊆ U} ∏_{e ∈ T} f e = ∏_{e ∈ U} (f e + 1)`. -/
private lemma sum_powerset_prod (U : Finset α) (f : α → R) :
    ∑ T ∈ U.powerset, ∏ e ∈ T, f e = ∏ e ∈ U, (f e + 1) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [powerset_insert, sum_union, prod_insert has]
    · rw [sum_image (fun X hX Y hY h ↦ ?_)]
      · have h1 : ∑ x ∈ s.powerset, ∏ e ∈ insert a x, f e =
            f a * ∑ x ∈ s.powerset, ∏ e ∈ x, f e := by
          rw [mul_sum]
          refine sum_congr rfl fun X hX ↦ ?_
          have haX : a ∉ X := fun h ↦ has (mem_powerset.mp hX h)
          rw [prod_insert haX]
        rw [h1, ih]
        ring
      · have haX : a ∉ X := fun hx ↦ has (mem_powerset.mp hX hx)
        have haY : a ∉ Y := fun hy ↦ has (mem_powerset.mp hY hy)
        have h' := congr_arg (fun t ↦ t.erase a) h
        simpa [erase_insert haX, erase_insert haY] using h'
    · rw [disjoint_left]
      intro X hX hX'
      rw [mem_image] at hX'
      obtain ⟨Y, _, rfl⟩ := hX'
      exact has (mem_powerset.mp hX (mem_insert_self a Y))

/-- General division-free basis activities expansion for `subsetCorank`: for any `lam : R` and
`x : α → R` (no invertibility needed!),
`SC(C; λ, x) = ∑_{B ∈ B(C)} (∏_{b ∈ B \ IA(B)} x_b) (∏_{e ∈ EA(B)} (x_e + 1))
  (∏_{i ∈ IA(B)} (λ + x_i))`. -/
theorem subsetCorank_basis_activities_poly (S : Semimatroid α) (lam : R) (x : α → R) :
    subsetCorank S lam x =
      ∑ B ∈ S.bases,
        (∏ b ∈ B \ S.internallyActive B, x b) *
          (∏ e ∈ S.externallyActive B, (x e + 1)) *
          (∏ i ∈ S.internallyActive B, (lam + x i)) := by
  rw [subsetCorank_def, S.central_eq_biUnion_activityInterval,
    sum_biUnion S.pairwiseDisjoint_activityInterval]
  refine sum_congr rfl fun B hB ↦ ?_
  have hB' : S.IsBase B := Semimatroid.mem_bases_iff.mp hB
  rw [sum_activityInterval_eq_sum_powerset]
  have hterm :
      ∑ I ∈ (S.internallyActive B).powerset, ∑ T ∈ (S.externallyActive B).powerset,
          lam ^ (S.totalRank - S.rk ((B \ I) ∪ T)) * ∏ e ∈ (B \ I) ∪ T, x e =
        (∏ b ∈ B \ S.internallyActive B, x b) *
          (∑ T ∈ (S.externallyActive B).powerset, ∏ e ∈ T, x e) *
          (∑ I ∈ (S.internallyActive B).powerset,
            lam ^ I.card * ∏ i ∈ S.internallyActive B \ I, x i) := by
    rw [mul_sum]
    refine sum_congr rfl fun I hI ↦ ?_
    have hIsub : I ⊆ S.internallyActive B := mem_powerset.mp hI
    have hIAsub : S.internallyActive B ⊆ B := S.internallyActive_subset B
    have hdisj_BI : Disjoint (B \ S.internallyActive B) (S.internallyActive B \ I) :=
      disjoint_left.mpr fun a ha1 ha2 ↦ (mem_sdiff.mp ha1).2 (mem_sdiff.mp ha2).1
    have hunion_BI : (B \ S.internallyActive B) ∪ (S.internallyActive B \ I) = B \ I := by
      ext a
      simp only [mem_union, mem_sdiff]
      constructor
      · rintro (⟨haB, haIA⟩ | ⟨haIA, haI⟩)
        · exact ⟨haB, fun h ↦ haIA (hIsub h)⟩
        · exact ⟨hIAsub haIA, haI⟩
      · rintro ⟨haB, haI⟩
        by_cases haIA : a ∈ S.internallyActive B
        · exact Or.inr ⟨haIA, haI⟩
        · exact Or.inl ⟨haB, haIA⟩
    have hprod_BI : ∏ b ∈ B \ I, x b =
        (∏ b ∈ B \ S.internallyActive B, x b) * ∏ i ∈ S.internallyActive B \ I, x i := by
      rw [← hunion_BI, prod_union hdisj_BI]
    rw [mul_assoc, mul_comm (∑ T ∈ (S.externallyActive B).powerset, ∏ e ∈ T, x e), ← mul_assoc,
      mul_sum]
    refine sum_congr rfl fun T hT ↦ ?_
    have hTsub : T ⊆ S.externallyActive B := mem_powerset.mp hT
    have hrk := (S.rk_base_sdiff_union_activity hB' hIsub hTsub).2
    have hdisj_T : Disjoint (B \ I) T :=
      (S.externallyActive_disjoint B).symm.mono sdiff_subset hTsub
    rw [hrk, prod_union hdisj_T, hprod_BI]
    ring
  rw [hterm, sum_powerset_prod]
  congr 1
  -- Show `∑ I ∈ U.powerset, lam ^ I.card * ∏ i ∈ U \ I, x i = ∏ i ∈ U, (lam + x i)`
  have hbinom : ∀ U : Finset α,
      ∑ I ∈ U.powerset, lam ^ I.card * ∏ i ∈ U \ I, x i = ∏ i ∈ U, (lam + x i) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [powerset_insert, sum_union, prod_insert has]
      · rw [sum_image]
        · have h1 : ∑ I ∈ s.powerset, lam ^ I.card * ∏ i ∈ insert a s \ I, x i =
              x a * ∑ I ∈ s.powerset, lam ^ I.card * ∏ i ∈ s \ I, x i := by
            rw [mul_sum]
            refine sum_congr rfl fun I hI ↦ ?_
            have haI : a ∉ I := fun h ↦ has (mem_powerset.mp hI h)
            have hsdiff : insert a s \ I = insert a (s \ I) := insert_sdiff_of_notMem s haI
            have hanot : a ∉ s \ I := fun h ↦ has (mem_sdiff.mp h).1
            rw [hsdiff, prod_insert hanot]
            ring
          have h2 : ∑ I ∈ s.powerset,
                lam ^ (insert a I).card * ∏ i ∈ insert a s \ insert a I, x i =
              lam * ∑ I ∈ s.powerset, lam ^ I.card * ∏ i ∈ s \ I, x i := by
            rw [mul_sum]
            refine sum_congr rfl fun I hI ↦ ?_
            have haI : a ∉ I := fun h ↦ has (mem_powerset.mp hI h)
            have hsdiff : insert a s \ insert a I = s \ I := by
              ext y; simp only [mem_sdiff, mem_insert]
              by_cases hya : y = a
              · subst hya; simp [has]
              · simp [hya]
            rw [card_insert_of_notMem haI, pow_succ, hsdiff]
            ring
          rw [h1, h2, ih]
          ring
        · intro X hX Y hY h
          have haX : a ∉ X := fun hx ↦ has (mem_powerset.mp hX hx)
          have haY : a ∉ Y := fun hy ↦ has (mem_powerset.mp hY hy)
          have h' := congr_arg (fun t ↦ t.erase a) h
          simpa [erase_insert haX, erase_insert haY] using h'
      · rw [disjoint_left]
        intro X hX hX'
        rw [mem_image] at hX'
        obtain ⟨Y, _, rfl⟩ := hX'
        exact has (mem_powerset.mp hX (mem_insert_self a Y))
  exact hbinom (S.internallyActive B)

/-- Theorem `\label{Mul-EIA}`: basis activities expansion for the multivariate Tutte polynomial
`Z(C; λ, x)` when `λ : Rˣ` and `x : α → Rˣ`:
`Z(C; λ, x) = λ^{-r(C)} ∑_{B ∈ B(C)} (∏_{b ∈ B} x_b) (∏_{e ∈ EA(B)} (x_e + 1))
  (∏_{i ∈ IA(B)} (λ x_i⁻¹ + 1))`. -/
theorem mvTutte_basis_activities (S : Semimatroid α) (lam : Rˣ) (x : α → Rˣ) :
    mvTutte S lam (fun e ↦ (x e : R)) =
      ((lam⁻¹ : Rˣ) : R) ^ S.totalRank *
        ∑ B ∈ S.bases,
          (∏ b ∈ B, (x b : R)) *
            (∏ e ∈ S.externallyActive B, ((x e : R) + 1)) *
            (∏ i ∈ S.internallyActive B, ((lam : R) * (((x i)⁻¹ : Rˣ) : R) + 1)) := by
  have hsc := subsetCorank_eq_mvTutte S lam (fun e ↦ (x e : R))
  have hpoly := subsetCorank_basis_activities_poly S (lam : R) (fun e ↦ (x e : R))
  have hcancel : ((lam⁻¹ : Rˣ) : R) ^ S.totalRank * (lam : R) ^ S.totalRank = 1 := by
    rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
  calc mvTutte S lam (fun e ↦ (x e : R))
      = ((lam⁻¹ : Rˣ) : R) ^ S.totalRank * ((lam : R) ^ S.totalRank *
          mvTutte S lam (fun e ↦ (x e : R))) := by rw [← mul_assoc, hcancel, one_mul]
    _ = ((lam⁻¹ : Rˣ) : R) ^ S.totalRank * subsetCorank S (lam : R) (fun e ↦ (x e : R)) := by
        rw [← hsc]
    _ = ((lam⁻¹ : Rˣ) : R) ^ S.totalRank *
          ∑ B ∈ S.bases,
            (∏ b ∈ B \ S.internallyActive B, (x b : R)) *
              (∏ e ∈ S.externallyActive B, ((x e : R) + 1)) *
              (∏ i ∈ S.internallyActive B, ((lam : R) + (x i : R))) := by rw [hpoly]
    _ = _ := by
        congr 1
        refine sum_congr rfl fun B _ ↦ ?_
        have hIAsub : S.internallyActive B ⊆ B := S.internallyActive_subset B
        have hprodB : ∏ b ∈ B, (x b : R) =
            (∏ b ∈ B \ S.internallyActive B, (x b : R)) *
              ∏ i ∈ S.internallyActive B, (x i : R) := by
          rw [← prod_union sdiff_disjoint, sdiff_union_of_subset hIAsub]
        have hprodIA :
            (∏ i ∈ S.internallyActive B, (x i : R)) *
              (∏ i ∈ S.internallyActive B, ((lam : R) * (((x i)⁻¹ : Rˣ) : R) + 1)) =
            ∏ i ∈ S.internallyActive B, ((lam : R) + (x i : R)) := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun i _ ↦ ?_
          have hxi : (x i : R) * (((x i)⁻¹ : Rˣ) : R) = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          calc (x i : R) * ((lam : R) * (((x i)⁻¹ : Rˣ) : R) + 1)
              = (lam : R) * ((x i : R) * (((x i)⁻¹ : Rˣ) : R)) + (x i : R) := by ring
            _ = (lam : R) + (x i : R) := by rw [hxi, mul_one]
        rw [hprodB]
        calc (∏ b ∈ B \ S.internallyActive B, (x b : R)) *
              (∏ e ∈ S.externallyActive B, ((x e : R) + 1)) *
              (∏ i ∈ S.internallyActive B, ((lam : R) + (x i : R)))
            = (∏ b ∈ B \ S.internallyActive B, (x b : R)) *
                (∏ e ∈ S.externallyActive B, ((x e : R) + 1)) *
                ((∏ i ∈ S.internallyActive B, (x i : R)) *
                  (∏ i ∈ S.internallyActive B, ((lam : R) * (((x i)⁻¹ : Rˣ) : R) + 1))) := by
              rw [hprodIA]
          _ = _ := by ring

/-- Corollary `\label{Mul-Dichromatic-IEA}` (basis activities part): for `λ, x : Rˣ`,
`Z(C; λ, x) = λ^{-r(C)} x^{r(C)} ∑_{B ∈ B(C)} (λ x⁻¹ + 1)^{|IA(B)|} (x + 1)^{|EA(B)|}`. -/
theorem dichromatic_basis_activities (S : Semimatroid α) (lam x : Rˣ) :
    dichromatic S lam (x : R) =
      ((lam⁻¹ : Rˣ) : R) ^ S.totalRank * (x : R) ^ S.totalRank *
        ∑ B ∈ S.bases,
          ((lam : R) * ((x⁻¹ : Rˣ) : R) + 1) ^ (S.internallyActive B).card *
            ((x : R) + 1) ^ (S.externallyActive B).card := by
  rw [← mvTutte_const, mvTutte_basis_activities S lam (fun _ ↦ x), mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun B hB ↦ ?_
  have hB' : S.IsBase B := Semimatroid.mem_bases_iff.mp hB
  simp only [prod_const, hB'.card_eq_totalRank]
  ring

/-- Proposition (Ardila 2007, Theorem 9.5): Crapo's basis activities expansion for the standard
Tutte polynomial of a semimatroid over any commutative ring `R`:
`T(C; λ, x) = ∑_{B ∈ B(C)} λ^{|IA(B)|} x^{|EA(B)|}`. -/
theorem tuttePoly_basis_activities (S : Semimatroid α) (lam x : R) :
    tuttePoly S lam x =
      ∑ B ∈ S.bases,
        lam ^ (S.internallyActive B).card * x ^ (S.externallyActive B).card := by
  rw [tuttePoly_def, S.central_eq_biUnion_activityInterval,
    sum_biUnion S.pairwiseDisjoint_activityInterval]
  refine sum_congr rfl fun B hB ↦ ?_
  have hB' : S.IsBase B := Semimatroid.mem_bases_iff.mp hB
  rw [sum_activityInterval_eq_sum_powerset]
  have hsum :
      ∑ I ∈ (S.internallyActive B).powerset, ∑ T ∈ (S.externallyActive B).powerset,
          (lam - 1) ^ (S.totalRank - S.rk ((B \ I) ∪ T)) *
            (x - 1) ^ (((B \ I) ∪ T).card - S.rk ((B \ I) ∪ T)) =
        (∑ I ∈ (S.internallyActive B).powerset, (lam - 1) ^ I.card) *
          (∑ T ∈ (S.externallyActive B).powerset, (x - 1) ^ T.card) := by
    rw [sum_mul]
    refine sum_congr rfl fun I hI ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun T hT ↦ ?_
    have hIsub : I ⊆ S.internallyActive B := mem_powerset.mp hI
    have hTsub : T ⊆ S.externallyActive B := mem_powerset.mp hT
    have hIB : I ⊆ B := hIsub.trans (S.internallyActive_subset B)
    have hrk := S.rk_base_sdiff_union_activity hB' hIsub hTsub
    have hdisj : Disjoint (B \ I) T :=
      (S.externallyActive_disjoint B).symm.mono sdiff_subset hTsub
    have hcard : ((B \ I) ∪ T).card = (S.totalRank - I.card) + T.card := by
      rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hIB, hB'.card_eq_totalRank]
    have hnull : ((B \ I) ∪ T).card - S.rk ((B \ I) ∪ T) = T.card := by
      rw [hcard, hrk.1]; omega
    rw [hrk.2, hnull]
  rw [hsum]
  have hpow : ∀ (U : Finset α) (z : R),
      ∑ T ∈ U.powerset, (z - 1) ^ T.card = z ^ U.card := by
    intro U z
    have h := sum_powerset_prod U (fun _ ↦ z - 1)
    simpa [prod_const, sub_add_cancel] using h
  rw [hpow, hpow]

end BasisActivities

/-! ### Section 2.2: Convolution Formulae -/

section Convolution

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

/-- Standard alternating sum over a Boolean interval `[B, A]`:
`∑_{B ⊆ T ⊆ A} (-1)^{|T \ B|} = if B = A then 1 else 0`. -/
private lemma sum_Icc_neg_one_pow {B A : Finset α} (hBA : B ⊆ A) :
    ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card =
      if B = A then 1 else 0 := by
  have hbij : ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card =
      ∑ U ∈ (A \ B).powerset, (-1 : R) ^ U.card := by
    refine sum_nbij (fun T ↦ T \ B) ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_filter, mem_powerset] at hT
      exact mem_powerset.mpr (sdiff_subset_sdiff hT.1 Subset.rfl)
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      rw [mem_coe, mem_filter] at hT₁ hT₂
      rw [← sdiff_union_of_subset hT₁.2, ← sdiff_union_of_subset hT₂.2, heq]
    · intro U hU
      rw [mem_coe, mem_powerset] at hU
      have hdisj : Disjoint U B := disjoint_sdiff_self_left.mono_left hU
      refine ⟨U ∪ B, mem_coe.mpr (mem_filter.mpr
        ⟨mem_powerset.mpr (union_subset (hU.trans sdiff_subset) hBA), subset_union_right⟩),
        union_sdiff_cancel_right hdisj⟩
    · intro _ _; rfl
  rw [hbij]
  have hprod : ∑ U ∈ (A \ B).powerset, (-1 : R) ^ U.card =
      ∏ _e ∈ A \ B, ((-1 : R) + 1) := by
    have h := sum_powerset_prod (A \ B) (fun _ ↦ (-1 : R))
    simpa [prod_const] using h
  rw [hprod]
  by_cases hEq : B = A
  · subst hEq; simp
  · rw [ite_eq_right (fun h ↦ (hEq h).elim)]
    have hne : (A \ B).Nonempty := by
      rw [nonempty_iff_ne_empty, ne_eq, sdiff_eq_empty_iff_subset]
      exact fun hAB ↦ hEq (Subset.antisymm hBA hAB)
    obtain ⟨e, he⟩ := hne
    exact prod_eq_zero he (by ring)

/-- Theorem `\label{Mul-Convolution-Formula}` (first identity): for units `lam, xi : Rˣ` and
weights `x, y : α → R`,
`Z(C; λ ξ, x y) = ∑_{T ∈ C} ξ^{-r_C(T)} (-y)^T Z(C | T; λ, -x) Z(C / T; ξ, y)`. -/
theorem mvTutte_convolution (S : Semimatroid α) (lam xi : Rˣ) (x y : α → R) :
    mvTutte S (lam * xi) (fun e ↦ x e * y e) =
      ∑ T ∈ S.C.attach,
        ((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 * (∏ e ∈ T.1, -y e) *
          mvTutte (S.restrict T.1) lam (fun e ↦ -x e) *
          mvTutte (S.contract T.1 T.2) xi y := by
  -- Expand the RHS and swap summation order to `B ⊆ T ⊆ A`
  have hrhs :
      ∑ T ∈ S.C.attach,
          ((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 * (∏ e ∈ T.1, -y e) *
            mvTutte (S.restrict T.1) lam (fun e ↦ -x e) *
            mvTutte (S.contract T.1 T.2) xi y =
        ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A),
          ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, x e) *
            ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e) * (-1 : R) ^ (T \ B).card := by
    rw [← sum_attach S.C]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [mvTutte_def, mvTutte_def, S.restrict_C_eq_powerset T.2]
    -- Reindex `(S.contract T.1 T.2).C` to `S.C.filter (fun A ↦ T.1 ⊆ A)` via `Y ↦ Y ∪ T.1`
    have hcon :
        ∑ Y ∈ (S.contract T.1 T.2).C,
            ((xi⁻¹ : Rˣ) : R) ^ (S.contract T.1 T.2).rk Y * ∏ e ∈ Y, y e =
          ∑ A ∈ S.C.filter (fun A ↦ T.1 ⊆ A),
            ((xi⁻¹ : Rˣ) : R) ^ (S.rk A - S.rk T.1) * ∏ e ∈ A \ T.1, y e := by
      refine sum_nbij (fun Y ↦ Y ∪ T.1) ?_ ?_ ?_ ?_
      · intro Y hY
        rw [Semimatroid.mem_contract_C_iff] at hY
        exact mem_filter.mpr ⟨hY.2, subset_union_right⟩
      · intro Y₁ hY₁ Y₂ hY₂ heq
        dsimp only at heq
        rw [mem_coe, Semimatroid.mem_contract_C_iff] at hY₁ hY₂
        have h1 := union_sdiff_cancel_right hY₁.1
        have h2 := union_sdiff_cancel_right hY₂.1
        rw [← h1, ← h2, heq]
      · intro A hA
        rw [mem_coe, mem_filter] at hA
        refine ⟨A \ T.1, mem_coe.mpr (Semimatroid.mem_contract_C_iff.mpr
          ⟨sdiff_disjoint, by rw [sdiff_union_of_subset hA.2]; exact hA.1⟩),
          sdiff_union_of_subset hA.2⟩
      · intro Y hY
        have hY' := Semimatroid.mem_contract_C_iff.mp hY
        rw [S.contract_rk_of_mem hY, union_sdiff_cancel_right hY'.1]
    rw [hcon, mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun B hB ↦ ?_
    have hBT : B ⊆ T.1 := mem_powerset.mp hB
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    rw [mem_filter] at hA
    rw [S.restrict_rk_of_subset hBT]
    have hxi_pow : ((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 * ((xi⁻¹ : Rˣ) : R) ^ (S.rk A - S.rk T.1) =
        ((xi⁻¹ : Rˣ) : R) ^ S.rk A := by
      rw [← pow_add, Nat.add_sub_of_le (S.rk_mono T.2 hA.1 hA.2)]
    have hy_prod : (∏ e ∈ T.1, -y e) * (∏ e ∈ A \ T.1, y e) =
        (-1 : R) ^ T.1.card * ∏ e ∈ A, y e := by
      have h1 : ∏ e ∈ T.1, -y e = (-1 : R) ^ T.1.card * ∏ e ∈ T.1, y e := by
        simp [prod_neg]
      rw [h1, mul_assoc, ← prod_union sdiff_disjoint.symm, union_sdiff_of_subset hA.2]
    have hx_prod : ∏ e ∈ B, -x e = (-1 : R) ^ B.card * ∏ e ∈ B, x e := by
      simp [prod_neg]
    have hsign : (-1 : R) ^ T.1.card * (-1 : R) ^ B.card = (-1 : R) ^ (T.1 \ B).card := by
      have hcard : T.1.card = (T.1 \ B).card + B.card := (card_sdiff_add_card_eq_card hBT).symm
      rw [hcard, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    calc ((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 * (∏ e ∈ T.1, -y e) *
            ((((lam⁻¹ : Rˣ) : R) ^ S.rk B * ∏ e ∈ B, -x e) *
              (((xi⁻¹ : Rˣ) : R) ^ (S.rk A - S.rk T.1) * ∏ e ∈ A \ T.1, y e))
        = (((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 * ((xi⁻¹ : Rˣ) : R) ^ (S.rk A - S.rk T.1)) *
            ((∏ e ∈ T.1, -y e) * (∏ e ∈ A \ T.1, y e)) *
            ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, -x e) := by ring
      _ = ((xi⁻¹ : Rˣ) : R) ^ S.rk A * ((-1 : R) ^ T.1.card * ∏ e ∈ A, y e) *
            ((lam⁻¹ : Rˣ) : R) ^ S.rk B * ((-1 : R) ^ B.card * ∏ e ∈ B, x e) := by
          rw [hxi_pow, hy_prod, hx_prod]
      _ = ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, x e) *
            ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e) *
            ((-1 : R) ^ T.1.card * (-1 : R) ^ B.card) := by ring
      _ = _ := by rw [hsign]
  rw [hrhs]
  -- Swap the triple sum over `B ⊆ T ⊆ A` in `S.C` cleanly via `sum_filter` and `sum_comm`
  have hswap :
      ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A),
          ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, x e) *
            ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e) * (-1 : R) ^ (T \ B).card =
        ∑ A ∈ S.C, ∑ B ∈ A.powerset,
          ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, x e) *
            ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e) *
            ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card := by
    let g : Finset α → Finset α → Finset α → R := fun B T A ↦
      ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, x e) *
        ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e) * (-1 : R) ^ (T \ B).card
    -- Rewrite LHS as `∑ T ∈ S.C, ∑ B ∈ S.C, ∑ A ∈ S.C, if B ⊆ T ∧ T ⊆ A then g B T A else 0`
    have hlhs :
        ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A), g B T A =
          ∑ T ∈ S.C, ∑ B ∈ S.C, ∑ A ∈ S.C, if B ⊆ T ∧ T ⊆ A then g B T A else 0 := by
      refine sum_congr rfl fun T hT ↦ ?_
      have hpow : T.powerset = S.C.filter (fun B ↦ B ⊆ T) := by
        ext B; simp only [mem_powerset, mem_filter]
        exact ⟨fun hBT ↦ ⟨S.lower_C hT hBT, hBT⟩, fun h ↦ h.2⟩
      rw [hpow, sum_filter]
      refine sum_congr rfl fun B _ ↦ ?_
      rw [sum_filter]
      by_cases hBT : B ⊆ T
      · simp [hBT]
      · simp [hBT]
    have hrhs' :
        ∑ A ∈ S.C, ∑ B ∈ A.powerset,
            ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, x e) *
              ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e) *
              ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card =
          ∑ A ∈ S.C, ∑ B ∈ S.C, ∑ T ∈ S.C, if B ⊆ T ∧ T ⊆ A then g B T A else 0 := by
      refine sum_congr rfl fun A hA ↦ ?_
      have hpowA : A.powerset = S.C.filter (fun B ↦ B ⊆ A) := by
        ext B; simp only [mem_powerset, mem_filter]
        exact ⟨fun hBA ↦ ⟨S.lower_C hA hBA, hBA⟩, fun h ↦ h.2⟩
      rw [hpowA, sum_filter]
      refine sum_congr rfl fun B _ ↦ ?_
      by_cases hBA : B ⊆ A
      · rw [ite_eq_left hBA, mul_sum]
        have hflt : (S.C.filter (fun B ↦ B ⊆ A)).filter (fun T ↦ B ⊆ T) =
            S.C.filter (fun T ↦ B ⊆ T ∧ T ⊆ A) := by
          ext T; simp only [mem_filter]
          exact ⟨fun ⟨⟨hTC, hTA⟩, hBT⟩ ↦ ⟨hTC, hBT, hTA⟩,
            fun ⟨hTC, hBT, hTA⟩ ↦ ⟨⟨hTC, hTA⟩, hBT⟩⟩
        rw [hflt, sum_filter]
      · rw [ite_eq_right (fun h ↦ (hBA h).elim)]
        symm
        refine sum_eq_zero fun T _ ↦ ?_
        rw [ite_eq_right (fun ⟨hBT, hTA⟩ ↦ (hBA (hBT.trans hTA)).elim)]
    change ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A), g B T A = _
    rw [hlhs, hrhs']
    -- Now just reorder the three sums over `S.C`: `(T, B, A) ↦ (A, B, T)`
    calc ∑ T ∈ S.C, ∑ B ∈ S.C, ∑ A ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0)
        = ∑ B ∈ S.C, ∑ T ∈ S.C, ∑ A ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0) := sum_comm
      _ = ∑ B ∈ S.C, ∑ A ∈ S.C, ∑ T ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0) :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ A ∈ S.C, ∑ B ∈ S.C, ∑ T ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0) := sum_comm
  rw [hswap, mvTutte_def]
  refine sum_congr rfl fun A _ ↦ ?_
  have hinner :
      ∑ B ∈ A.powerset,
          ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, x e) *
            ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e) *
            ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card =
        ((lam⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, x e) *
          ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e) := by
    have hcongr :
        ∑ B ∈ A.powerset,
            ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, x e) *
              ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e) *
              ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card =
          ∑ B ∈ A.powerset,
            if B = A then
              ((lam⁻¹ : Rˣ) : R) ^ S.rk B * (∏ e ∈ B, x e) *
                ((xi⁻¹ : Rˣ) : R) ^ S.rk A * (∏ e ∈ A, y e)
            else 0 := by
      refine sum_congr rfl fun B hB ↦ ?_
      rw [sum_Icc_neg_one_pow (mem_powerset.mp hB)]
      split_ifs <;> ring
    rw [hcongr, sum_ite_eq' A.powerset A]
    simp
  rw [hinner, mul_inv, Units.val_mul, mul_pow, prod_mul_distrib]
  ring

/-- Theorem `\label{Mul-Convolution-Formula}` (second identity): specializing `ξ = 1` and
`x_e = 1` yields
`Z(C; λ, y) = ∑_{T ∈ C} (-y)^T Z(C | T; λ, -1) Z(C / T; 1, y)`. -/
theorem mvTutte_convolution_one (S : Semimatroid α) (lam : Rˣ) (y : α → R) :
    mvTutte S lam y =
      ∑ T ∈ S.C.attach,
        (∏ e ∈ T.1, -y e) *
          dichromatic (S.restrict T.1) lam (-1) *
          mvTutte (S.contract T.1 T.2) 1 y := by
  have h := mvTutte_convolution S lam 1 (fun _ ↦ 1) y
  simp only [mul_one, one_mul, inv_one, Units.val_one, one_pow] at h
  rw [h]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [mvTutte_const]

/-- Corollary `\label{Mul-Convolution-Formula1}` (first identity): for units `lam, xi : Rˣ` and
scalars `x, y : R`,
`Z(C; λ ξ, x y) = ∑_{T ∈ C} ξ^{-r_C(T)} (-y)^{|T|} Z(C | T; λ, -x) Z(C / T; ξ, y)`. -/
theorem dichromatic_convolution (S : Semimatroid α) (lam xi : Rˣ) (x y : R) :
    dichromatic S (lam * xi) (x * y) =
      ∑ T ∈ S.C.attach,
        ((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 * (-y) ^ T.1.card *
          dichromatic (S.restrict T.1) lam (-x) *
          dichromatic (S.contract T.1 T.2) xi y := by
  have h := mvTutte_convolution S lam xi (fun _ ↦ x) (fun _ ↦ y)
  simp only [mvTutte_const, prod_const] at h
  exact h

/-- Corollary `\label{Mul-Convolution-Formula1}` (second identity):
`Z(C; λ, y) = ∑_{T ∈ C} (-y)^{|T|} Z(C | T; λ, -1) Z(C / T; 1, y)`. -/
theorem dichromatic_convolution_one (S : Semimatroid α) (lam : Rˣ) (y : R) :
    dichromatic S lam y =
      ∑ T ∈ S.C.attach,
        (-y) ^ T.1.card *
          dichromatic (S.restrict T.1) lam (-1) *
          dichromatic (S.contract T.1 T.2) 1 y := by
  have h := dichromatic_convolution S lam 1 1 y
  simp only [mul_one, one_mul, inv_one, Units.val_one, one_pow] at h
  exact h

/-- If a semimatroid has a loop, its characteristic polynomial vanishes identically. -/
theorem charPoly_eq_zero_of_isLoop (S : Semimatroid α) (lam : R) {e : α} (he : S.IsLoop e) :
    charPoly S lam = 0 := by
  rw [charPoly_eq_tuttePoly, tuttePoly_deleteElem_of_isLoop S (1 - lam) 0 he, zero_mul, mul_zero]

/-- Corollary `\label{Characteristic-Convolution-Formula}` (unconditional over any `CommRing R`!):
`χ(C; λ ξ) = ∑_{T ∈ C} λ^{r(C) - r_C(T)} χ(C | T; λ) χ(C / T; ξ)`. -/
theorem charPoly_convolution (S : Semimatroid α) (lam xi : R) :
    charPoly S (lam * xi) =
      ∑ T ∈ S.C.attach,
        lam ^ (S.totalRank - S.rk T.1) *
          charPoly (S.restrict T.1) lam *
          charPoly (S.contract T.1 T.2) xi := by
  -- Prove directly via Möbius inversion over `B ⊆ T ⊆ A` so it holds for all `lam, xi : R`
  -- without requiring units.
  have hrhs :
      ∑ T ∈ S.C.attach,
          lam ^ (S.totalRank - S.rk T.1) *
            charPoly (S.restrict T.1) lam *
            charPoly (S.contract T.1 T.2) xi =
        ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A),
          (-1 : R) ^ A.card * lam ^ (S.totalRank - S.rk B) *
            xi ^ (S.totalRank - S.rk A) * (-1 : R) ^ (T \ B).card := by
    rw [← sum_attach S.C]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [charPoly_def, charPoly_def, S.restrict_C_eq_powerset T.2,
      S.restrict_totalRank_of_mem T.2]
    have hcon :
        ∑ Y ∈ (S.contract T.1 T.2).C,
            (-1 : R) ^ Y.card * xi ^ ((S.contract T.1 T.2).totalRank - (S.contract T.1 T.2).rk Y) =
          ∑ A ∈ S.C.filter (fun A ↦ T.1 ⊆ A),
            (-1 : R) ^ (A \ T.1).card * xi ^ (S.totalRank - S.rk A) := by
      refine sum_nbij (fun Y ↦ Y ∪ T.1) ?_ ?_ ?_ ?_
      · intro Y hY
        rw [Semimatroid.mem_contract_C_iff] at hY
        exact mem_filter.mpr ⟨hY.2, subset_union_right⟩
      · intro Y₁ hY₁ Y₂ hY₂ heq
        dsimp only at heq
        rw [mem_coe, Semimatroid.mem_contract_C_iff] at hY₁ hY₂
        rw [← union_sdiff_cancel_right hY₁.1, ← union_sdiff_cancel_right hY₂.1, heq]
      · intro A hA
        rw [mem_coe, mem_filter] at hA
        refine ⟨A \ T.1, mem_coe.mpr (Semimatroid.mem_contract_C_iff.mpr
          ⟨sdiff_disjoint, by rw [sdiff_union_of_subset hA.2]; exact hA.1⟩),
          sdiff_union_of_subset hA.2⟩
      · intro Y hY
        have hY' := Semimatroid.mem_contract_C_iff.mp hY
        have htr := S.totalRank_contract_add T.2
        have hrk := S.contract_rk_of_mem hY
        have hm := S.rk_mono T.2 hY'.2 subset_union_right
        have hexp : (S.contract T.1 T.2).totalRank - (S.contract T.1 T.2).rk Y =
            S.totalRank - S.rk (Y ∪ T.1) := by omega
        rw [union_sdiff_cancel_right hY'.1, hexp]
    rw [hcon, mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun B hB ↦ ?_
    have hBT : B ⊆ T.1 := mem_powerset.mp hB
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    rw [mem_filter] at hA
    rw [S.restrict_rk_of_subset hBT]
    have hr1 : S.rk B ≤ S.rk T.1 := S.rk_mono (S.lower_C T.2 hBT) T.2 hBT
    have hr2 : S.rk T.1 ≤ S.totalRank := S.rk_le_totalRank T.1
    have hlam : lam ^ (S.totalRank - S.rk T.1) * lam ^ (S.rk T.1 - S.rk B) =
        lam ^ (S.totalRank - S.rk B) := by
      rw [← pow_add]; congr 1; omega
    have hsign : (-1 : R) ^ B.card * (-1 : R) ^ (A \ T.1).card =
        (-1 : R) ^ A.card * (-1 : R) ^ (T.1 \ B).card := by
      have hcardA : A.card = (A \ T.1).card + T.1.card := (card_sdiff_add_card_eq_card hA.2).symm
      have hcardT : T.1.card = (T.1 \ B).card + B.card := (card_sdiff_add_card_eq_card hBT).symm
      have hexp : A.card + (T.1 \ B).card = B.card + (A \ T.1).card + 2 * (T.1 \ B).card := by omega
      calc (-1 : R) ^ B.card * (-1 : R) ^ (A \ T.1).card
          = (-1 : R) ^ (B.card + (A \ T.1).card) * ((-1 : R) ^ 2) ^ (T.1 \ B).card := by
            rw [pow_add]; norm_num
        _ = (-1 : R) ^ (B.card + (A \ T.1).card + 2 * (T.1 \ B).card) := by
            rw [← pow_mul, ← pow_add]
        _ = (-1 : R) ^ (A.card + (T.1 \ B).card) := by rw [← hexp]
        _ = (-1 : R) ^ A.card * (-1 : R) ^ (T.1 \ B).card := pow_add _ _ _
    calc lam ^ (S.totalRank - S.rk T.1) * (((-1 : R) ^ B.card * lam ^ (S.rk T.1 - S.rk B)) *
            ((-1 : R) ^ (A \ T.1).card * xi ^ (S.totalRank - S.rk A)))
        = ((-1 : R) ^ B.card * (-1 : R) ^ (A \ T.1).card) *
            (lam ^ (S.totalRank - S.rk T.1) * lam ^ (S.rk T.1 - S.rk B)) *
            xi ^ (S.totalRank - S.rk A) := by ring
      _ = ((-1 : R) ^ A.card * (-1 : R) ^ (T.1 \ B).card) *
            lam ^ (S.totalRank - S.rk B) * xi ^ (S.totalRank - S.rk A) := by rw [hsign, hlam]
      _ = _ := by ring
  rw [hrhs]
  let g : Finset α → Finset α → Finset α → R := fun B T A ↦
    (-1 : R) ^ A.card * lam ^ (S.totalRank - S.rk B) *
      xi ^ (S.totalRank - S.rk A) * (-1 : R) ^ (T \ B).card
  have hlhs :
      ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A), g B T A =
        ∑ T ∈ S.C, ∑ B ∈ S.C, ∑ A ∈ S.C, if B ⊆ T ∧ T ⊆ A then g B T A else 0 := by
    refine sum_congr rfl fun T hT ↦ ?_
    have hpow : T.powerset = S.C.filter (fun B ↦ B ⊆ T) := by
      ext B; simp only [mem_powerset, mem_filter]
      exact ⟨fun hBT ↦ ⟨S.lower_C hT hBT, hBT⟩, fun h ↦ h.2⟩
    rw [hpow, sum_filter]
    refine sum_congr rfl fun B _ ↦ ?_
    rw [sum_filter]
    by_cases hBT : B ⊆ T <;> simp [hBT]
  have hrhs' :
      ∑ A ∈ S.C, ∑ B ∈ A.powerset,
          (-1 : R) ^ A.card * lam ^ (S.totalRank - S.rk B) *
            xi ^ (S.totalRank - S.rk A) *
            ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card =
        ∑ A ∈ S.C, ∑ B ∈ S.C, ∑ T ∈ S.C, if B ⊆ T ∧ T ⊆ A then g B T A else 0 := by
    refine sum_congr rfl fun A hA ↦ ?_
    have hpowA : A.powerset = S.C.filter (fun B ↦ B ⊆ A) := by
      ext B; simp only [mem_powerset, mem_filter]
      exact ⟨fun hBA ↦ ⟨S.lower_C hA hBA, hBA⟩, fun h ↦ h.2⟩
    rw [hpowA, sum_filter]
    refine sum_congr rfl fun B _ ↦ ?_
    by_cases hBA : B ⊆ A
    · rw [ite_eq_left hBA, mul_sum]
      have hflt : (S.C.filter (fun B ↦ B ⊆ A)).filter (fun T ↦ B ⊆ T) =
          S.C.filter (fun T ↦ B ⊆ T ∧ T ⊆ A) := by
        ext T; simp only [mem_filter]
        exact ⟨fun ⟨⟨hTC, hTA⟩, hBT⟩ ↦ ⟨hTC, hBT, hTA⟩, fun ⟨hTC, hBT, hTA⟩ ↦ ⟨⟨hTC, hTA⟩, hBT⟩⟩
      rw [hflt, sum_filter]
    · rw [ite_eq_right (fun h ↦ (hBA h).elim)]
      symm
      refine sum_eq_zero fun T _ ↦ ?_
      rw [ite_eq_right (fun ⟨hBT, hTA⟩ ↦ (hBA (hBT.trans hTA)).elim)]
  have hswap :
      ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A), g B T A =
        ∑ A ∈ S.C, ∑ B ∈ A.powerset,
          (-1 : R) ^ A.card * lam ^ (S.totalRank - S.rk B) *
            xi ^ (S.totalRank - S.rk A) *
            ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card := by
    rw [hlhs, hrhs']
    calc ∑ T ∈ S.C, ∑ B ∈ S.C, ∑ A ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0)
        = ∑ B ∈ S.C, ∑ T ∈ S.C, ∑ A ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0) := sum_comm
      _ = ∑ B ∈ S.C, ∑ A ∈ S.C, ∑ T ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0) :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ A ∈ S.C, ∑ B ∈ S.C, ∑ T ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0) := sum_comm
  change _ = ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A), g B T A
  rw [hswap, charPoly_def]
  refine sum_congr rfl fun A _ ↦ ?_
  have hcongr :
      ∑ B ∈ A.powerset,
          (-1 : R) ^ A.card * lam ^ (S.totalRank - S.rk B) *
            xi ^ (S.totalRank - S.rk A) *
            ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card =
        ∑ B ∈ A.powerset,
          if B = A then
            (-1 : R) ^ A.card * lam ^ (S.totalRank - S.rk B) * xi ^ (S.totalRank - S.rk A)
          else 0 := by
    refine sum_congr rfl fun B hB ↦ ?_
    rw [sum_Icc_neg_one_pow (mem_powerset.mp hB)]
    split_ifs <;> ring
  rw [hcongr, sum_ite_eq' A.powerset A]
  simp only [mem_powerset, Subset.rfl, ↓reduceIte, mul_pow]
  ring

/-- Helper: restrict a sum over `S.C.attach` to `S.flats.attach` whenever the summand vanishes on
non-flats (proof-irrelevant in the `T ∈ S.C` proof). -/
lemma sum_central_attach_eq_sum_flats_attach (S : Semimatroid α)
    (f : (T : Finset α) → T ∈ S.C → R)
    (hvanish : ∀ (T : Finset α) (hT : T ∈ S.C), ¬ S.IsFlat T → f T hT = 0) :
    ∑ T ∈ S.C.attach, f T.1 T.2 =
      ∑ T ∈ S.flats.attach, f T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C := by
  classical
  have hfl_sub : S.flats ⊆ S.C := fun T hT ↦ (Semimatroid.mem_flats_iff.mp hT).mem_C
  let g : Finset α → R := fun T ↦ if h : T ∈ S.C then f T h else 0
  have h1 : ∑ T ∈ S.C.attach, f T.1 T.2 = ∑ T ∈ S.C, g T := by
    rw [← sum_attach S.C g]
    refine sum_congr rfl fun T _ ↦ ?_
    simp only [g, dite_eq_left T.2]
  have h2 : ∑ T ∈ S.flats.attach, f T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C =
      ∑ T ∈ S.flats, g T := by
    rw [← sum_attach S.flats g]
    refine sum_congr rfl fun T _ ↦ ?_
    have hT : T.1 ∈ S.C := (Semimatroid.mem_flats_iff.mp T.2).mem_C
    simp only [g, dite_eq_left hT]
  rw [h1, h2]
  symm
  refine sum_subset hfl_sub fun T hTC hTnf ↦ ?_
  simp only [g, dite_eq_left hTC]
  exact hvanish T hTC (fun hfl ↦ hTnf (Semimatroid.mem_flats_iff.mpr hfl))

/-- Remark after `\label{Characteristic-Convolution-Formula}` (Fu 2025, Theorem 3.4): restricting
the sum in `charPoly_convolution` to flats `T ∈ S.flats`, since `χ(C / T; ξ) = 0` whenever `T` is
not a flat. -/
theorem charPoly_convolution_flats (S : Semimatroid α) (lam xi : R) :
    charPoly S (lam * xi) =
      ∑ T ∈ S.flats.attach,
        lam ^ (S.totalRank - S.rk T.1) *
          charPoly (S.restrict T.1) lam *
          charPoly (S.contract T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C) xi := by
  rw [charPoly_convolution]
  refine sum_central_attach_eq_sum_flats_attach S
    (fun T hT ↦ lam ^ (S.totalRank - S.rk T) * charPoly (S.restrict T) lam *
      charPoly (S.contract T hT) xi)
    fun T hT hnf ↦ ?_
  rw [S.isFlat_iff_contract_loopless hT] at hnf
  push Not at hnf
  obtain ⟨e, he⟩ := hnf
  rw [charPoly_eq_zero_of_isLoop _ xi he, mul_zero]

end Convolution

/-! ### Section 2.3: Weighted Sums of Polynomials -/

section WeightedSums

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

/-- Lemma `\label{Key-Property}`: for any `A ∈ S.C`, `Z(C | A; 1, x) = ∏_{e ∈ A} (x_e + 1)`. -/
theorem mvTutte_restrict_one (S : Semimatroid α) {A : Finset α} (hA : A ∈ S.C) (x : α → R) :
    mvTutte (S.restrict A) 1 x = ∏ e ∈ A, (x e + 1) := by
  rw [mvTutte_def, S.restrict_C_eq_powerset hA]
  simp only [inv_one, Units.val_one, one_pow, one_mul]
  exact sum_powerset_prod A x

/-- Theorem `\label{Weighted-Polynomial}`:
`Z(C; ξ, x y) = ∑_{T ∈ C} ξ^{-r_C(T)} y^T (x + 1)^T Z(C / T; ξ, -y)`. -/
theorem mvTutte_weighted_sum (S : Semimatroid α) (xi : Rˣ) (x y : α → R) :
    mvTutte S xi (fun e ↦ x e * y e) =
      ∑ T ∈ S.C.attach,
        ((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 * (∏ e ∈ T.1, y e) * (∏ e ∈ T.1, (x e + 1)) *
          mvTutte (S.contract T.1 T.2) xi (fun e ↦ -y e) := by
  have h := mvTutte_convolution S 1 xi (fun e ↦ -x e) (fun e ↦ -y e)
  have hxy : (fun e ↦ -x e * -y e) = (fun e ↦ x e * y e) := by funext e; ring
  have hnegx : (fun e ↦ - -x e) = x := by funext e; ring
  have hnegy : (fun e ↦ - -y e) = y := by funext e; ring
  rw [one_mul, hxy, hnegx] at h
  rw [h]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [mvTutte_restrict_one S T.2 x]
  simp only [hnegy]

/-- Corollary `\label{Weighted-Polynomial1}`, part (1):
`Z(C; ξ, x) = ξ^{-r(C)} ∑_{T ∈ L(C)} (x + 1)^T χ(C / T; ξ)`. -/
theorem mvTutte_eq_sum_flats_charPoly (S : Semimatroid α) (xi : Rˣ) (x : α → R) :
    mvTutte S xi x =
      ((xi⁻¹ : Rˣ) : R) ^ S.totalRank *
        ∑ T ∈ S.flats.attach,
          (∏ e ∈ T.1, (x e + 1)) *
            charPoly (S.contract T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C) (xi : R) := by
  have h := mvTutte_weighted_sum S xi x (fun _ ↦ 1)
  have hx1 : (fun e ↦ x e * (1 : R)) = x := by funext e; ring
  rw [hx1] at h
  rw [h, mul_sum]
  have h1 :
      ∑ T ∈ S.C.attach,
          ((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 * (∏ _e ∈ T.1, (1 : R)) * (∏ e ∈ T.1, (x e + 1)) *
            mvTutte (S.contract T.1 T.2) xi (fun _ ↦ (-1 : R)) =
        ∑ T ∈ S.C.attach,
          ((xi⁻¹ : Rˣ) : R) ^ S.totalRank *
            ((∏ e ∈ T.1, (x e + 1)) * charPoly (S.contract T.1 T.2) (xi : R)) := by
    refine sum_congr rfl fun T _ ↦ ?_
    rw [prod_const_one, mul_one, mvTutte_const, dichromatic_neg_one_eq_charPoly]
    have htr := S.totalRank_contract_add T.2
    have hpow : ((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 *
        ((xi⁻¹ : Rˣ) : R) ^ (S.contract T.1 T.2).totalRank =
        ((xi⁻¹ : Rˣ) : R) ^ S.totalRank := by
      rw [← pow_add, htr]
    calc ((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 * (∏ e ∈ T.1, (x e + 1)) *
            (((xi⁻¹ : Rˣ) : R) ^ (S.contract T.1 T.2).totalRank *
              charPoly (S.contract T.1 T.2) (xi : R))
        = (((xi⁻¹ : Rˣ) : R) ^ S.rk T.1 *
            ((xi⁻¹ : Rˣ) : R) ^ (S.contract T.1 T.2).totalRank) *
            ((∏ e ∈ T.1, (x e + 1)) * charPoly (S.contract T.1 T.2) (xi : R)) := by ring
      _ = _ := by rw [hpow]
  rw [h1]
  refine sum_central_attach_eq_sum_flats_attach S
    (fun T hT ↦ ((xi⁻¹ : Rˣ) : R) ^ S.totalRank *
      ((∏ e ∈ T, (x e + 1)) * charPoly (S.contract T hT) (xi : R)))
    fun T hT hnf ↦ ?_
  rw [S.isFlat_iff_contract_loopless hT] at hnf
  push Not at hnf
  obtain ⟨e, he⟩ := hnf
  rw [charPoly_eq_zero_of_isLoop _ (xi : R) he, mul_zero, mul_zero]

/-- Corollary `\label{Weighted-Polynomial1}`, part (2):
`Z(C; ξ, x) = ξ^{-r(C)} ∑_{T ∈ L(C)} (x + 1)^{|T|} χ(C / T; ξ)`. -/
theorem dichromatic_eq_sum_flats_charPoly (S : Semimatroid α) (xi : Rˣ) (x : R) :
    dichromatic S xi x =
      ((xi⁻¹ : Rˣ) : R) ^ S.totalRank *
        ∑ T ∈ S.flats.attach,
          (x + 1) ^ T.1.card *
            charPoly (S.contract T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C) (xi : R) := by
  have h := mvTutte_eq_sum_flats_charPoly S xi (fun _ ↦ x)
  simpa [mvTutte_const, prod_const] using h

end WeightedSums

end Papers.arxiv_2508_00561
