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

public import Papers.arxiv_2508_00561.MultivariateTutte

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Applications: Subset-Corank, Size-Corank, and Rank Generating Polynomials

Formalizes Section 3 of Houshan Fu, *Multivariate Tutte polynomials of semimatroids*
(`arXiv:2508.00561`):
- Corollary `\label{Pro-Subset-corank-Polynomial}`: deletion-contraction formula (1), basis
  activities expansion (2), convolution formulae (3), and weighted sums (4) for the subset-corank
  polynomial `SC(C; λ, x)`;
- Corollary `\label{Pro-Size-corank-Polynomial}`: deletion-contraction formula (1), basis
  activities expansion (2), convolution formulae (3), and weighted sum (4) for the size-corank
  polynomial `SC(C; λ, x)`;
- Corollary `\label{Prop-Rank-Polynomial}`: deletion-contraction formula (1), basis activities
  expansion (2), and three convolution formulae (3) (including `\label{Semi-RGPCF}`) for the rank
  generating polynomial `R(C; λ, x)`;
- Corollary `\label{Semi-RGPCF1}`: restriction of `\label{Semi-RGPCF}` to flats and to cyclic
  flats, together with loop/isthmus vanishing of `R`;
- Concrete intended-domain sanity checks on the non-matroid affine-line semimatroid
  `Semimatroid.affineLineExample`.

## Main declarations

- `Papers.arxiv_2508_00561.subsetCorank_deleteElem_of_isLoop`,
  `Papers.arxiv_2508_00561.subsetCorank_deleteElem_of_isIsthmus`,
  `Papers.arxiv_2508_00561.subsetCorank_delete_contract`,
  `Papers.arxiv_2508_00561.subsetCorank_deleteElem_of_notMem`,
  `Papers.arxiv_2508_00561.subsetCorank_basis_activities`,
  `Papers.arxiv_2508_00561.subsetCorank_convolution`,
  `Papers.arxiv_2508_00561.subsetCorank_convolution_one`,
  `Papers.arxiv_2508_00561.subsetCorank_weighted_sum`,
  `Papers.arxiv_2508_00561.subsetCorank_eq_sum_flats_charPoly`:
  Corollary `\label{Pro-Subset-corank-Polynomial}` (1)–(4).
- `Papers.arxiv_2508_00561.sizeCorank_deleteElem_of_isLoop`,
  `Papers.arxiv_2508_00561.sizeCorank_deleteElem_of_isIsthmus`,
  `Papers.arxiv_2508_00561.sizeCorank_delete_contract`,
  `Papers.arxiv_2508_00561.sizeCorank_deleteElem_of_notMem`,
  `Papers.arxiv_2508_00561.sizeCorank_basis_activities`,
  `Papers.arxiv_2508_00561.sizeCorank_convolution`,
  `Papers.arxiv_2508_00561.sizeCorank_convolution_one`,
  `Papers.arxiv_2508_00561.sizeCorank_eq_sum_flats_charPoly`:
  Corollary `\label{Pro-Size-corank-Polynomial}` (1)–(4).
- `Papers.arxiv_2508_00561.rankGen_deleteElem_of_isLoop`,
  `Papers.arxiv_2508_00561.rankGen_deleteElem_of_isIsthmus`,
  `Papers.arxiv_2508_00561.rankGen_delete_contract`,
  `Papers.arxiv_2508_00561.rankGen_deleteElem_of_notMem`,
  `Papers.arxiv_2508_00561.rankGen_basis_activities`,
  `Papers.arxiv_2508_00561.rankGen_convolution`,
  `Papers.arxiv_2508_00561.rankGen_convolution_neg_one`,
  `Papers.arxiv_2508_00561.rankGen_convolution_krs`:
  Corollary `\label{Prop-Rank-Polynomial}` (1)–(3).
- `Papers.arxiv_2508_00561.rankGen_eq_zero_of_isLoop`,
  `Papers.arxiv_2508_00561.rankGen_eq_zero_of_isIsthmus`,
  `Papers.arxiv_2508_00561.rankGen_convolution_flats`,
  `Papers.arxiv_2508_00561.rankGen_convolution_cyclicFlats`:
  Corollary `\label{Semi-RGPCF1}`.
- `Papers.arxiv_2508_00561.tuttePoly_convolution`,
  `Papers.arxiv_2508_00561.tuttePoly_convolution_flats`,
  `Papers.arxiv_2508_00561.tuttePoly_convolution_cyclicFlats`: convolution formulae for the
  standard Tutte polynomial deduced via `T(C; λ, x) = R(C; λ - 1, x - 1)`.

## Source correspondence

From `Manuscript.tex` (`arXiv:2508.00561`, Section 3):
- `\label{Pro-Subset-corank-Polynomial}` (`Manuscript.tex:656-690`):
  `subsetCorank_deleteElem_of_isLoop`, `subsetCorank_deleteElem_of_isIsthmus`,
  `subsetCorank_delete_contract`, `subsetCorank_deleteElem_of_notMem`,
  `subsetCorank_basis_activities`, `subsetCorank_convolution`, `subsetCorank_convolution_one`,
  `subsetCorank_weighted_sum`, `subsetCorank_eq_sum_flats_charPoly`.
- `\label{Pro-Size-corank-Polynomial}` (`Manuscript.tex:699-729`):
  `sizeCorank_deleteElem_of_isLoop`, `sizeCorank_deleteElem_of_isIsthmus`,
  `sizeCorank_delete_contract`, `sizeCorank_deleteElem_of_notMem`,
  `sizeCorank_basis_activities`, `sizeCorank_convolution`, `sizeCorank_convolution_one`,
  `sizeCorank_eq_sum_flats_charPoly`.
- `\label{Prop-Rank-Polynomial}`, `\label{Semi-RGPCF}` (`Manuscript.tex:749-780`):
  `rankGen_deleteElem_of_isLoop`, `rankGen_deleteElem_of_isIsthmus`, `rankGen_delete_contract`,
  `rankGen_deleteElem_of_notMem`, `rankGen_basis_activities`, `rankGen_convolution`,
  `rankGen_convolution_neg_one`, `rankGen_convolution_krs`.
- `\label{Semi-RGPCF1}` (`Manuscript.tex:784-794`):
  `rankGen_eq_zero_of_isLoop`, `rankGen_eq_zero_of_isIsthmus`, `rankGen_convolution_flats`,
  `rankGen_convolution_cyclicFlats`.
- Tutte polynomial convolution remark (`Manuscript.tex:796-800`):
  `tuttePoly_convolution`, `tuttePoly_convolution_flats`, `tuttePoly_convolution_cyclicFlats`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00561

open Finset Matroid

/-! ### Private Helpers -/

section Helpers

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

private lemma sum_central_split' (S : Semimatroid α) (e : α) (f : Finset α → R) :
    ∑ A ∈ S.C, f A =
      ∑ A ∈ S.C.filter (fun A ↦ e ∈ A), f A + ∑ A ∈ (S.deleteElem e).C, f A := by
  have hpart := (Finset.sum_filter_add_sum_filter_not S.C (fun A ↦ e ∈ A) f).symm
  rw [hpart]
  congr 1
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext A
  simp only [mem_filter, Semimatroid.mem_deleteElem_C_iff]

private lemma sum_central_mem_eq_deleteElem' (S : Semimatroid α) (e : α)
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

private lemma sum_central_mem_eq_contractElem' (S : Semimatroid α) (e : α) (he : {e} ∈ S.C)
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

private lemma sum_Icc_neg_one_pow' {B A : Finset α} (hBA : B ⊆ A) :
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
  have hsum_pow :
      ∀ U : Finset α, ∑ V ∈ U.powerset, (-1 : R) ^ V.card = ∏ _e ∈ U, ((-1 : R) + 1) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [powerset_insert, sum_union, prod_insert has]
      · rw [sum_image]
        · have h1 : ∑ x ∈ s.powerset, (-1 : R) ^ (insert a x).card =
              (-1 : R) * ∑ x ∈ s.powerset, (-1 : R) ^ x.card := by
            rw [mul_sum]
            refine sum_congr rfl fun X hX ↦ ?_
            have haX : a ∉ X := fun h ↦ has (mem_powerset.mp hX h)
            rw [card_insert_of_notMem haX, pow_succ]
            ring
          rw [h1, ih]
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
  rw [hsum_pow]
  by_cases hEq : B = A
  · subst hEq; simp
  · rw [ite_eq_right (fun h ↦ (hEq h).elim)]
    have hne : (A \ B).Nonempty := by
      rw [nonempty_iff_ne_empty, ne_eq, sdiff_eq_empty_iff_subset]
      exact fun hAB ↦ hEq (Subset.antisymm hBA hAB)
    obtain ⟨e, he⟩ := hne
    exact prod_eq_zero he (by ring)

private lemma sum_triple_swap (S : Semimatroid α) (f : Finset α → Finset α → R) :
    ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A),
        f B A * (-1 : R) ^ (T \ B).card =
      ∑ A ∈ S.C, f A A := by
  let g : Finset α → Finset α → Finset α → R := fun B T A ↦ f B A * (-1 : R) ^ (T \ B).card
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
  have hrhs :
      ∑ A ∈ S.C, ∑ B ∈ A.powerset,
          f B A * ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card =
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
          f B A * ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card := by
    rw [hlhs, hrhs]
    calc ∑ T ∈ S.C, ∑ B ∈ S.C, ∑ A ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0)
        = ∑ B ∈ S.C, ∑ T ∈ S.C, ∑ A ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0) := sum_comm
      _ = ∑ B ∈ S.C, ∑ A ∈ S.C, ∑ T ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0) :=
          sum_congr rfl fun _ _ ↦ sum_comm
      _ = ∑ A ∈ S.C, ∑ B ∈ S.C, ∑ T ∈ S.C, (if B ⊆ T ∧ T ⊆ A then g B T A else 0) := sum_comm
  change ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A), g B T A = _
  rw [hswap]
  refine sum_congr rfl fun A _ ↦ ?_
  have hcongr :
      ∑ B ∈ A.powerset,
          f B A * ∑ T ∈ A.powerset.filter (fun T ↦ B ⊆ T), (-1 : R) ^ (T \ B).card =
        ∑ B ∈ A.powerset, if B = A then f B A else 0 := by
    refine sum_congr rfl fun B hB ↦ ?_
    rw [sum_Icc_neg_one_pow' (mem_powerset.mp hB)]
    split_ifs <;> ring
  rw [hcongr, sum_ite_eq' A.powerset A]
  simp

end Helpers

/-! ### Corollary 3.1: Subset-Corank Polynomial -/

section SubsetCorank

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

/-- Corollary `\label{Pro-Subset-corank-Polynomial}` (1), Case 1 (loop):
`SC(C; λ, x) = (x_e + 1) SC(C \ e; λ, x)`. -/
theorem subsetCorank_deleteElem_of_isLoop (S : Semimatroid α) (lam : R) (x : α → R)
    {e : α} (he : S.IsLoop e) :
    subsetCorank S lam x = (x e + 1) * subsetCorank (S.deleteElem e) lam x := by
  rw [subsetCorank_def, subsetCorank_def, sum_central_split' S e]
  rw [sum_central_mem_eq_deleteElem' S e (fun A hA ↦
    (he.insert_mem_and_rk_eq (Semimatroid.mem_deleteElem_C_iff.mp hA).1).1)]
  rw [← sum_add_distrib, mul_sum]
  have htr : (S.deleteElem e).totalRank = S.totalRank :=
    S.totalRank_deleteElem_of_not_isIsthmus (fun his ↦ his.not_isLoop he)
  refine sum_congr rfl fun A hA ↦ ?_
  have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
  rw [(he.insert_mem_and_rk_eq hA'.1).2, htr, S.deleteElem_rk_of_notMem hA'.2 hA'.1,
    prod_insert hA'.2]
  ring

/-- Corollary `\label{Pro-Subset-corank-Polynomial}` (1), Case 2 (isthmus):
`SC(C; λ, x) = (x_e + λ) SC(C \ e; λ, x)`. -/
theorem subsetCorank_deleteElem_of_isIsthmus (S : Semimatroid α) (lam : R) (x : α → R)
    {e : α} (he : S.IsIsthmus e) :
    subsetCorank S lam x = (x e + lam) * subsetCorank (S.deleteElem e) lam x := by
  rw [subsetCorank_def, subsetCorank_def, sum_central_split' S e]
  rw [sum_central_mem_eq_deleteElem' S e (fun A hA ↦ by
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
  rw [hrk, hexp1, hexp2, pow_succ, prod_insert hA'.2]
  ring

/-- Corollary `\label{Pro-Subset-corank-Polynomial}` (1), Case 3 (neither loop nor isthmus):
`SC(C; λ, x) = SC(C \ e; λ, x) + x_e SC(C / e; λ, x)`. -/
theorem subsetCorank_delete_contract (S : Semimatroid α) (lam : R) (x : α → R)
    {e : α} (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) (hni : ¬ S.IsIsthmus e) :
    subsetCorank S lam x =
      subsetCorank (S.deleteElem e) lam x + x e * subsetCorank (S.contractElem e he) lam x := by
  rw [subsetCorank_def, subsetCorank_def, subsetCorank_def, sum_central_split' S e, add_comm]
  rw [sum_central_mem_eq_contractElem' S e he, mul_sum]
  have htr_del : (S.deleteElem e).totalRank = S.totalRank :=
    S.totalRank_deleteElem_of_not_isIsthmus hni
  have htr_con : (S.contractElem e he).totalRank + 1 = S.totalRank :=
    S.totalRank_contractElem_of_not_isLoop he hnl
  have hr1 : S.rk {e} = 1 := S.rk_singleton_of_not_isLoop he hnl
  congr 1
  · refine sum_congr rfl fun A hA ↦ ?_
    have hA' := Semimatroid.mem_deleteElem_C_iff.mp hA
    rw [htr_del, S.deleteElem_rk_of_notMem hA'.2 hA'.1]
  · refine sum_congr rfl fun A hA ↦ ?_
    have hA' := Semimatroid.mem_contractElem_C_iff.mp hA
    have hrk : (S.contractElem e he).rk A = S.rk (insert e A) - 1 := by
      rw [S.contractElem_rk_of_mem hA, hr1]
    have hge : 1 ≤ S.rk (insert e A) := by
      have hm := S.rk_mono he hA'.2 (singleton_subset_iff.mpr (mem_insert_self e A))
      omega
    have hexp : S.totalRank - S.rk (insert e A) =
        (S.contractElem e he).totalRank - (S.contractElem e he).rk A := by omega
    rw [hexp, prod_insert hA'.1]
    ring

/-- Corollary `\label{Pro-Subset-corank-Polynomial}` (1), Case 4 (`e ∉ C`):
`SC(C; λ, x) = SC(C \ e; λ, x)`. -/
theorem subsetCorank_deleteElem_of_notMem (S : Semimatroid α) (lam : R) (x : α → R)
    {e : α} (he : {e} ∉ S.C) :
    subsetCorank S lam x = subsetCorank (S.deleteElem e) lam x := by
  rw [subsetCorank_def, subsetCorank_def, sum_central_split' S e]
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

/-- Corollary `\label{Pro-Subset-corank-Polynomial}` (2): basis activities expansion for
`SC(C; λ, x)` with invertible weights `x : α → Rˣ`:
`SC(C; λ, x) = ∑_{B ∈ B(C)} (∏_{b ∈ B} x_b) (∏_{e ∈ EA(B)} (x_e + 1))
  (∏_{i ∈ IA(B)} (λ x_i⁻¹ + 1))`. -/
theorem subsetCorank_basis_activities [LinearOrder α] (S : Semimatroid α) (lam : R) (x : α → Rˣ) :
    subsetCorank S lam (fun e ↦ (x e : R)) =
      ∑ B ∈ S.bases,
        (∏ b ∈ B, (x b : R)) *
          (∏ e ∈ S.externallyActive B, ((x e : R) + 1)) *
          (∏ i ∈ S.internallyActive B, (lam * (((x i)⁻¹ : Rˣ) : R) + 1)) := by
  rw [subsetCorank_basis_activities_poly]
  refine sum_congr rfl fun B _ ↦ ?_
  have hIAsub : S.internallyActive B ⊆ B := S.internallyActive_subset B
  have hprodB : ∏ b ∈ B, (x b : R) =
      (∏ b ∈ B \ S.internallyActive B, (x b : R)) *
        ∏ i ∈ S.internallyActive B, (x i : R) := by
    rw [← prod_union sdiff_disjoint, sdiff_union_of_subset hIAsub]
  have hprodIA :
      (∏ i ∈ S.internallyActive B, (x i : R)) *
        (∏ i ∈ S.internallyActive B, (lam * (((x i)⁻¹ : Rˣ) : R) + 1)) =
      ∏ i ∈ S.internallyActive B, (lam + (x i : R)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have hxi : (x i : R) * (((x i)⁻¹ : Rˣ) : R) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc (x i : R) * (lam * (((x i)⁻¹ : Rˣ) : R) + 1)
        = lam * ((x i : R) * (((x i)⁻¹ : Rˣ) : R)) + (x i : R) := by ring
      _ = lam + (x i : R) := by rw [hxi, mul_one]
  rw [hprodB]
  calc (∏ b ∈ B \ S.internallyActive B, (x b : R)) *
        (∏ e ∈ S.externallyActive B, ((x e : R) + 1)) *
        (∏ i ∈ S.internallyActive B, (lam + (x i : R)))
      = (∏ b ∈ B \ S.internallyActive B, (x b : R)) *
          (∏ e ∈ S.externallyActive B, ((x e : R) + 1)) *
          ((∏ i ∈ S.internallyActive B, (x i : R)) *
            (∏ i ∈ S.internallyActive B, (lam * (((x i)⁻¹ : Rˣ) : R) + 1))) := by rw [hprodIA]
    _ = _ := by ring

/-- Corollary `\label{Pro-Subset-corank-Polynomial}` (3), first convolution identity (holding
over any commutative ring `R`, without invertibility assumptions):
`SC(C; λ ξ, x y) = ∑_{T ∈ C} λ^{r(C) - r_C(T)} (-y)^T SC(C | T; λ, -x) SC(C / T; ξ, y)`. -/
theorem subsetCorank_convolution (S : Semimatroid α) (lam xi : R) (x y : α → R) :
    subsetCorank S (lam * xi) (fun e ↦ x e * y e) =
      ∑ T ∈ S.C.attach,
        lam ^ (S.totalRank - S.rk T.1) * (∏ e ∈ T.1, -y e) *
          subsetCorank (S.restrict T.1) lam (fun e ↦ -x e) *
          subsetCorank (S.contract T.1 T.2) xi y := by
  have hrhs :
      ∑ T ∈ S.C.attach,
          lam ^ (S.totalRank - S.rk T.1) * (∏ e ∈ T.1, -y e) *
            subsetCorank (S.restrict T.1) lam (fun e ↦ -x e) *
            subsetCorank (S.contract T.1 T.2) xi y =
        ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A),
          (lam ^ (S.totalRank - S.rk B) * (∏ e ∈ B, x e) *
            xi ^ (S.totalRank - S.rk A) * (∏ e ∈ A, y e)) * (-1 : R) ^ (T \ B).card := by
    rw [← sum_attach S.C]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [subsetCorank_def, subsetCorank_def, S.restrict_C_eq_powerset T.2,
      S.restrict_totalRank_of_mem T.2]
    have hcon :
        ∑ Y ∈ (S.contract T.1 T.2).C,
            xi ^ ((S.contract T.1 T.2).totalRank - (S.contract T.1 T.2).rk Y) * ∏ e ∈ Y, y e =
          ∑ A ∈ S.C.filter (fun A ↦ T.1 ⊆ A),
            xi ^ (S.totalRank - S.rk A) * ∏ e ∈ A \ T.1, y e := by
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
    have hy_prod : (∏ e ∈ T.1, -y e) * (∏ e ∈ A \ T.1, y e) =
        (-1 : R) ^ T.1.card * ∏ e ∈ A, y e := by
      have h1 : ∏ e ∈ T.1, -y e = (-1 : R) ^ T.1.card * ∏ e ∈ T.1, y e := by simp [prod_neg]
      rw [h1, mul_assoc, ← prod_union sdiff_disjoint.symm, union_sdiff_of_subset hA.2]
    have hx_prod : ∏ e ∈ B, -x e = (-1 : R) ^ B.card * ∏ e ∈ B, x e := by simp [prod_neg]
    have hsign : (-1 : R) ^ T.1.card * (-1 : R) ^ B.card = (-1 : R) ^ (T.1 \ B).card := by
      have hcard : T.1.card = (T.1 \ B).card + B.card := (card_sdiff_add_card_eq_card hBT).symm
      rw [hcard, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    calc lam ^ (S.totalRank - S.rk T.1) * (∏ e ∈ T.1, -y e) *
            ((lam ^ (S.rk T.1 - S.rk B) * ∏ e ∈ B, -x e) *
              (xi ^ (S.totalRank - S.rk A) * ∏ e ∈ A \ T.1, y e))
        = (lam ^ (S.totalRank - S.rk T.1) * lam ^ (S.rk T.1 - S.rk B)) *
            ((∏ e ∈ T.1, -y e) * (∏ e ∈ A \ T.1, y e)) *
            (∏ e ∈ B, -x e) * xi ^ (S.totalRank - S.rk A) := by ring
      _ = lam ^ (S.totalRank - S.rk B) * ((-1 : R) ^ T.1.card * ∏ e ∈ A, y e) *
            ((-1 : R) ^ B.card * ∏ e ∈ B, x e) * xi ^ (S.totalRank - S.rk A) := by
          rw [hlam, hy_prod, hx_prod]
      _ = (lam ^ (S.totalRank - S.rk B) * (∏ e ∈ B, x e) *
            xi ^ (S.totalRank - S.rk A) * (∏ e ∈ A, y e)) *
            ((-1 : R) ^ T.1.card * (-1 : R) ^ B.card) := by ring
      _ = _ := by rw [hsign]
  rw [hrhs, sum_triple_swap, subsetCorank_def]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [mul_pow, prod_mul_distrib]
  ring

/-- Corollary `\label{Pro-Subset-corank-Polynomial}` (3), second convolution identity:
`SC(C; λ, y) = ∑_{T ∈ C} λ^{r(C) - r_C(T)} (-y)^T SC(C | T; λ, -1) SC(C / T; 1, y)`. -/
theorem subsetCorank_convolution_one (S : Semimatroid α) (lam : R) (y : α → R) :
    subsetCorank S lam y =
      ∑ T ∈ S.C.attach,
        lam ^ (S.totalRank - S.rk T.1) * (∏ e ∈ T.1, -y e) *
          sizeCorank (S.restrict T.1) lam (-1) *
          subsetCorank (S.contract T.1 T.2) 1 y := by
  have h := subsetCorank_convolution S lam 1 (fun _ ↦ 1) y
  simp only [mul_one, one_mul, subsetCorank_const] at h
  exact h

/-- Corollary `\label{Pro-Subset-corank-Polynomial}` (4), first weighted sum:
`SC(C; ξ, x y) = ∑_{T ∈ C} y^T (x + 1)^T SC(C / T; ξ, -y)`. -/
theorem subsetCorank_weighted_sum (S : Semimatroid α) (xi : R) (x y : α → R) :
    subsetCorank S xi (fun e ↦ x e * y e) =
      ∑ T ∈ S.C.attach,
        (∏ e ∈ T.1, y e) * (∏ e ∈ T.1, (x e + 1)) *
          subsetCorank (S.contract T.1 T.2) xi (fun e ↦ -y e) := by
  have h := subsetCorank_convolution S 1 xi (fun e ↦ -x e) (fun e ↦ -y e)
  have hxy : (fun e ↦ -x e * -y e) = (fun e ↦ x e * y e) := by funext e; ring
  have hnegx : (fun e ↦ - -x e) = x := by funext e; ring
  have hnegy : (fun e ↦ - -y e) = y := by funext e; ring
  rw [one_mul, hxy, hnegx] at h
  rw [h]
  refine sum_congr rfl fun T _ ↦ ?_
  have hres : subsetCorank (S.restrict T.1) 1 x = ∏ e ∈ T.1, (x e + 1) := by
    have h1 := subsetCorank_eq_mvTutte (S.restrict T.1) (1 : Rˣ) x
    simp only [Units.val_one, one_pow, one_mul] at h1
    rw [h1, mvTutte_restrict_one S T.2 x]
  rw [one_pow, one_mul, hres]
  simp only [hnegy]

/-- Corollary `\label{Pro-Subset-corank-Polynomial}` (4), second weighted sum over flats:
`SC(C; ξ, x) = ∑_{T ∈ L(C)} (x + 1)^T χ(C / T; ξ)`. -/
theorem subsetCorank_eq_sum_flats_charPoly (S : Semimatroid α) (xi : R) (x : α → R) :
    subsetCorank S xi x =
      ∑ T ∈ S.flats.attach,
        (∏ e ∈ T.1, (x e + 1)) *
          charPoly (S.contract T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C) xi := by
  have h := subsetCorank_weighted_sum S xi x (fun _ ↦ 1)
  have hx1 : (fun e ↦ x e * (1 : R)) = x := by funext e; ring
  rw [hx1] at h
  rw [h]
  have h1 :
      ∑ T ∈ S.C.attach,
          (∏ _e ∈ T.1, (1 : R)) * (∏ e ∈ T.1, (x e + 1)) *
            subsetCorank (S.contract T.1 T.2) xi (fun _ ↦ (-1 : R)) =
        ∑ T ∈ S.C.attach,
          (∏ e ∈ T.1, (x e + 1)) * charPoly (S.contract T.1 T.2) xi := by
    refine sum_congr rfl fun T _ ↦ ?_
    rw [prod_const_one, one_mul, subsetCorank_const, sizeCorank_neg_one]
  rw [h1]
  refine sum_central_attach_eq_sum_flats_attach S
    (fun T hT ↦ (∏ e ∈ T, (x e + 1)) * charPoly (S.contract T hT) xi)
    fun T hT hnf ↦ ?_
  rw [S.isFlat_iff_contract_loopless hT] at hnf
  push Not at hnf
  obtain ⟨e, he⟩ := hnf
  rw [charPoly_eq_zero_of_isLoop _ xi he, mul_zero]

end SubsetCorank

/-! ### Corollary 3.2: Size-Corank Polynomial -/

section SizeCorank

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

/-- Corollary `\label{Pro-Size-corank-Polynomial}` (1), Cases 1–4. -/
theorem sizeCorank_deleteElem_of_isLoop (S : Semimatroid α) (lam x : R)
    {e : α} (he : S.IsLoop e) :
    sizeCorank S lam x = (x + 1) * sizeCorank (S.deleteElem e) lam x := by
  rw [← subsetCorank_const, ← subsetCorank_const]
  exact subsetCorank_deleteElem_of_isLoop S lam (fun _ ↦ x) he

theorem sizeCorank_deleteElem_of_isIsthmus (S : Semimatroid α) (lam x : R)
    {e : α} (he : S.IsIsthmus e) :
    sizeCorank S lam x = (x + lam) * sizeCorank (S.deleteElem e) lam x := by
  rw [← subsetCorank_const, ← subsetCorank_const]
  exact subsetCorank_deleteElem_of_isIsthmus S lam (fun _ ↦ x) he

theorem sizeCorank_delete_contract (S : Semimatroid α) (lam x : R)
    {e : α} (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) (hni : ¬ S.IsIsthmus e) :
    sizeCorank S lam x =
      sizeCorank (S.deleteElem e) lam x + x * sizeCorank (S.contractElem e he) lam x := by
  rw [← subsetCorank_const, ← subsetCorank_const, ← subsetCorank_const]
  exact subsetCorank_delete_contract S lam (fun _ ↦ x) he hnl hni

theorem sizeCorank_deleteElem_of_notMem (S : Semimatroid α) (lam x : R)
    {e : α} (he : {e} ∉ S.C) :
    sizeCorank S lam x = sizeCorank (S.deleteElem e) lam x := by
  rw [← subsetCorank_const, ← subsetCorank_const]
  exact subsetCorank_deleteElem_of_notMem S lam (fun _ ↦ x) he

/-- Corollary `\label{Pro-Size-corank-Polynomial}` (2): basis activities expansion for
`SC(C; λ, x)` with `x : Rˣ`:
`SC(C; λ, x) = x^{r(C)} ∑_{B ∈ B(C)} (λ x⁻¹ + 1)^{|IA(B)|} (x + 1)^{|EA(B)|}`. -/
theorem sizeCorank_basis_activities [LinearOrder α] (S : Semimatroid α) (lam : R) (x : Rˣ) :
    sizeCorank S lam (x : R) =
      (x : R) ^ S.totalRank *
        ∑ B ∈ S.bases,
          (lam * ((x⁻¹ : Rˣ) : R) + 1) ^ (S.internallyActive B).card *
            ((x : R) + 1) ^ (S.externallyActive B).card := by
  rw [← subsetCorank_const, subsetCorank_basis_activities S lam (fun _ ↦ x), mul_sum]
  refine sum_congr rfl fun B hB ↦ ?_
  have hB' : S.IsBase B := Semimatroid.mem_bases_iff.mp hB
  simp only [prod_const, hB'.card_eq_totalRank]
  ring

/-- Corollary `\label{Pro-Size-corank-Polynomial}` (3), first convolution identity:
`SC(C; λ ξ, x y) = ∑_{T ∈ C} λ^{r(C) - r_C(T)} (-y)^{|T|} SC(C | T; λ, -x) SC(C / T; ξ, y)`. -/
theorem sizeCorank_convolution (S : Semimatroid α) (lam xi x y : R) :
    sizeCorank S (lam * xi) (x * y) =
      ∑ T ∈ S.C.attach,
        lam ^ (S.totalRank - S.rk T.1) * (-y) ^ T.1.card *
          sizeCorank (S.restrict T.1) lam (-x) *
          sizeCorank (S.contract T.1 T.2) xi y := by
  have h := subsetCorank_convolution S lam xi (fun _ ↦ x) (fun _ ↦ y)
  simp only [subsetCorank_const, prod_const] at h
  exact h

/-- Corollary `\label{Pro-Size-corank-Polynomial}` (3), second convolution identity:
`SC(C; λ, y) = ∑_{T ∈ C} λ^{r(C) - r_C(T)} (-y)^{|T|} SC(C | T; λ, -1) SC(C / T; 1, y)`. -/
theorem sizeCorank_convolution_one (S : Semimatroid α) (lam y : R) :
    sizeCorank S lam y =
      ∑ T ∈ S.C.attach,
        lam ^ (S.totalRank - S.rk T.1) * (-y) ^ T.1.card *
          sizeCorank (S.restrict T.1) lam (-1) *
          sizeCorank (S.contract T.1 T.2) 1 y := by
  have h := sizeCorank_convolution S lam 1 1 y
  simp only [mul_one, one_mul] at h
  exact h

/-- Corollary `\label{Pro-Size-corank-Polynomial}` (4): weighted sum over flats:
`SC(C; ξ, x) = ∑_{T ∈ L(C)} (x + 1)^{|T|} χ(C / T; ξ)`. -/
theorem sizeCorank_eq_sum_flats_charPoly (S : Semimatroid α) (xi x : R) :
    sizeCorank S xi x =
      ∑ T ∈ S.flats.attach,
        (x + 1) ^ T.1.card *
          charPoly (S.contract T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C) xi := by
  have h := subsetCorank_eq_sum_flats_charPoly S xi (fun _ ↦ x)
  simpa [subsetCorank_const, prod_const] using h

end SizeCorank

/-! ### Corollaries 3.3 & 3.4 -/

section RankGenerating

variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]

/-- Corollary `\label{Prop-Rank-Polynomial}` (1), Cases 1–4: deletion-contraction formula for
the rank generating polynomial `R(C; λ, x)`. -/
theorem rankGen_deleteElem_of_isLoop (S : Semimatroid α) (lam x : R)
    {e : α} (he : S.IsLoop e) :
    rankGen S lam x = (x + 1) * rankGen (S.deleteElem e) lam x := by
  have h := tuttePoly_deleteElem_of_isLoop S (lam + 1) (x + 1) he
  simpa [tuttePoly_eq_rankGen] using h

theorem rankGen_deleteElem_of_isIsthmus (S : Semimatroid α) (lam x : R)
    {e : α} (he : S.IsIsthmus e) :
    rankGen S lam x = (lam + 1) * rankGen (S.deleteElem e) lam x := by
  have h := tuttePoly_deleteElem_of_isIsthmus S (lam + 1) (x + 1) he
  simpa [tuttePoly_eq_rankGen] using h

theorem rankGen_delete_contract (S : Semimatroid α) (lam x : R)
    {e : α} (he : {e} ∈ S.C) (hnl : ¬ S.IsLoop e) (hni : ¬ S.IsIsthmus e) :
    rankGen S lam x =
      rankGen (S.contractElem e he) lam x + rankGen (S.deleteElem e) lam x := by
  have h := tuttePoly_delete_contract S (lam + 1) (x + 1) he hnl hni
  simpa [tuttePoly_eq_rankGen] using h

theorem rankGen_deleteElem_of_notMem (S : Semimatroid α) (lam x : R)
    {e : α} (he : {e} ∉ S.C) :
    rankGen S lam x = rankGen (S.deleteElem e) lam x := by
  have h := tuttePoly_deleteElem_of_notMem S (lam + 1) (x + 1) he
  simpa [tuttePoly_eq_rankGen] using h

/-- Corollary `\label{Prop-Rank-Polynomial}` (2): basis activities expansion for `R(C; λ, x)`:
`R(C; λ, x) = ∑_{B ∈ B(C)} (λ + 1)^{|IA(B)|} (x + 1)^{|EA(B)|}`. -/
theorem rankGen_basis_activities [LinearOrder α] (S : Semimatroid α) (lam x : R) :
    rankGen S lam x =
      ∑ B ∈ S.bases,
        (lam + 1) ^ (S.internallyActive B).card * (x + 1) ^ (S.externallyActive B).card := by
  have h := tuttePoly_basis_activities S (lam + 1) (x + 1)
  simpa [tuttePoly_eq_rankGen] using h

/-- Corollary `\label{Prop-Rank-Polynomial}` (3), first convolution identity (unconditional over
any commutative ring `R`!):
`R(C; λ ξ, x y) = ∑_{T ∈ C} λ^{r(C) - r_C(T)} (-y)^{|T| - r_C(T)} R(C | T; -λ, -x) R(C / T; ξ, y)`.
-/
theorem rankGen_convolution (S : Semimatroid α) (lam xi x y : R) :
    rankGen S (lam * xi) (x * y) =
      ∑ T ∈ S.C.attach,
        lam ^ (S.totalRank - S.rk T.1) * (-y) ^ (T.1.card - S.rk T.1) *
          rankGen (S.restrict T.1) (-lam) (-x) *
          rankGen (S.contract T.1 T.2) xi y := by
  have hrhs :
      ∑ T ∈ S.C.attach,
          lam ^ (S.totalRank - S.rk T.1) * (-y) ^ (T.1.card - S.rk T.1) *
            rankGen (S.restrict T.1) (-lam) (-x) *
            rankGen (S.contract T.1 T.2) xi y =
        ∑ T ∈ S.C, ∑ B ∈ T.powerset, ∑ A ∈ S.C.filter (fun A ↦ T ⊆ A),
          (lam ^ (S.totalRank - S.rk B) * x ^ (B.card - S.rk B) *
            xi ^ (S.totalRank - S.rk A) * y ^ (A.card - S.rk A)) * (-1 : R) ^ (T \ B).card := by
    rw [← sum_attach S.C]
    refine sum_congr rfl fun T _ ↦ ?_
    rw [rankGen_def, rankGen_def, S.restrict_C_eq_powerset T.2, S.restrict_totalRank_of_mem T.2]
    have hcon :
        ∑ Y ∈ (S.contract T.1 T.2).C,
            xi ^ ((S.contract T.1 T.2).totalRank - (S.contract T.1 T.2).rk Y) *
              y ^ (Y.card - (S.contract T.1 T.2).rk Y) =
          ∑ A ∈ S.C.filter (fun A ↦ T.1 ⊆ A),
            xi ^ (S.totalRank - S.rk A) * y ^ ((A \ T.1).card - (S.rk A - S.rk T.1)) := by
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
        rw [union_sdiff_cancel_right hY'.1, hexp, hrk]
    rw [hcon, mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun B hB ↦ ?_
    have hBT : B ⊆ T.1 := mem_powerset.mp hB
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun A hA ↦ ?_
    rw [mem_filter] at hA
    rw [S.restrict_rk_of_subset hBT]
    have hBC : B ∈ S.C := S.lower_C T.2 hBT
    have hrBT : S.rk B ≤ S.rk T.1 := S.rk_mono hBC T.2 hBT
    have hrTA : S.rk T.1 ≤ S.rk A := S.rk_mono T.2 hA.1 hA.2
    have hrT_tot : S.rk T.1 ≤ S.totalRank := S.rk_le_totalRank T.1
    have hrB_card : S.rk B ≤ B.card := S.rk_le_card B
    have hrT_card : S.rk T.1 ≤ T.1.card := S.rk_le_card T.1
    have hAT_card : (A \ T.1).card + T.1.card = A.card := card_sdiff_add_card_eq_card hA.2
    have hTB_card : (T.1 \ B).card + B.card = T.1.card := card_sdiff_add_card_eq_card hBT
    -- Also `rk A - rk T ≤ (A \ T).card` since `A \ T ∈ (S.contract T).C`!
    have hAT_rk : S.rk A - S.rk T.1 ≤ (A \ T.1).card := by
      have hAT_mem : A \ T.1 ∈ (S.contract T.1 T.2).C :=
        Semimatroid.mem_contract_C_iff.mpr
          ⟨sdiff_disjoint, by rw [sdiff_union_of_subset hA.2]; exact hA.1⟩
      have h1 := (S.contract T.1 T.2).rk_le_card (A \ T.1)
      rw [S.contract_rk_of_mem hAT_mem, sdiff_union_of_subset hA.2] at h1
      exact h1
    have hneg_lam : (-lam) ^ (S.rk T.1 - S.rk B) =
        (-1 : R) ^ (S.rk T.1 - S.rk B) * lam ^ (S.rk T.1 - S.rk B) := by
      rw [← mul_pow]; congr 1; ring
    have hneg_x : (-x) ^ (B.card - S.rk B) =
        (-1 : R) ^ (B.card - S.rk B) * x ^ (B.card - S.rk B) := by
      rw [← mul_pow]; congr 1; ring
    have hneg_y : (-y) ^ (T.1.card - S.rk T.1) =
        (-1 : R) ^ (T.1.card - S.rk T.1) * y ^ (T.1.card - S.rk T.1) := by
      rw [← mul_pow]; congr 1; ring
    have hlam_pow : lam ^ (S.totalRank - S.rk T.1) * lam ^ (S.rk T.1 - S.rk B) =
        lam ^ (S.totalRank - S.rk B) := by
      rw [← pow_add]; congr 1; omega
    have hy_pow : y ^ (T.1.card - S.rk T.1) * y ^ ((A \ T.1).card - (S.rk A - S.rk T.1)) =
        y ^ (A.card - S.rk A) := by
      rw [← pow_add]; congr 1; omega
    have hsign : (-1 : R) ^ (T.1.card - S.rk T.1) * (-1 : R) ^ (S.rk T.1 - S.rk B) *
        (-1 : R) ^ (B.card - S.rk B) = (-1 : R) ^ (T.1 \ B).card := by
      rw [← pow_add, ← pow_add]
      have hexp : (T.1.card - S.rk T.1) + (S.rk T.1 - S.rk B) + (B.card - S.rk B) =
          (T.1 \ B).card + 2 * (B.card - S.rk B) := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    rw [hneg_lam, hneg_x, hneg_y]
    calc lam ^ (S.totalRank - S.rk T.1) *
            ((-1 : R) ^ (T.1.card - S.rk T.1) * y ^ (T.1.card - S.rk T.1)) *
            (((-1 : R) ^ (S.rk T.1 - S.rk B) * lam ^ (S.rk T.1 - S.rk B) *
              ((-1 : R) ^ (B.card - S.rk B) * x ^ (B.card - S.rk B))) *
            (xi ^ (S.totalRank - S.rk A) * y ^ ((A \ T.1).card - (S.rk A - S.rk T.1))))
        = (lam ^ (S.totalRank - S.rk T.1) * lam ^ (S.rk T.1 - S.rk B)) *
            x ^ (B.card - S.rk B) * xi ^ (S.totalRank - S.rk A) *
            (y ^ (T.1.card - S.rk T.1) * y ^ ((A \ T.1).card - (S.rk A - S.rk T.1))) *
            ((-1 : R) ^ (T.1.card - S.rk T.1) * (-1 : R) ^ (S.rk T.1 - S.rk B) *
              (-1 : R) ^ (B.card - S.rk B)) := by ring
      _ = _ := by rw [hlam_pow, hy_pow, hsign]
  rw [hrhs, sum_triple_swap, rankGen_def]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [mul_pow, mul_pow]
  ring

/-- Corollary `\label{Prop-Rank-Polynomial}` (3), second convolution identity:
`R(C; λ, y) = ∑_{T ∈ C} (-λ)^{r(C) - r_C(T)} (-y)^{|T| - r_C(T)} R(C | T; λ, -1) R(C / T; -1, y)`.
-/
theorem rankGen_convolution_neg_one (S : Semimatroid α) (lam y : R) :
    rankGen S lam y =
      ∑ T ∈ S.C.attach,
        (-lam) ^ (S.totalRank - S.rk T.1) * (-y) ^ (T.1.card - S.rk T.1) *
          rankGen (S.restrict T.1) lam (-1) *
          rankGen (S.contract T.1 T.2) (-1) y := by
  have h := rankGen_convolution S (-lam) (-1) 1 y
  have h1 : (-lam : R) * (-1) = lam := by ring
  have h2 : (- -lam : R) = lam := by ring
  rw [h1, one_mul, h2] at h
  exact h

/-- Corollary `\label{Prop-Rank-Polynomial}` (3), third convolution identity:
`R(C; ξ, x) = ∑_{T ∈ C} R(C | T; -1, x) R(C / T; ξ, -1)`. -/
theorem rankGen_convolution_krs (S : Semimatroid α) (xi x : R) :
    rankGen S xi x =
      ∑ T ∈ S.C.attach,
        rankGen (S.restrict T.1) (-1) x *
          rankGen (S.contract T.1 T.2) xi (-1) := by
  have h := rankGen_convolution S 1 xi (-x) (-1)
  have h1 : (-x : R) * (-1) = x := by ring
  have h2 : (- -x : R) = x := by ring
  have h3 : (-(-1 : R)) = 1 := by ring
  rw [one_mul, h1, h2, h3] at h
  simp only [one_pow, one_mul] at h
  exact h

/-- Vanishing of `R(C; ξ, -1)` when `S` has a loop (used in proof of `\label{Semi-RGPCF1}`). -/
theorem rankGen_eq_zero_of_isLoop (S : Semimatroid α) (xi : R) {e : α} (he : S.IsLoop e) :
    rankGen S xi (-1) = 0 := by
  rw [rankGen_deleteElem_of_isLoop S xi (-1) he]
  ring

/-- Vanishing of `R(C; -1, x)` when `S` has an isthmus (used in proof of `\label{Semi-RGPCF1}`). -/
theorem rankGen_eq_zero_of_isIsthmus (S : Semimatroid α) (x : R) {e : α} (he : S.IsIsthmus e) :
    rankGen S (-1) x = 0 := by
  rw [rankGen_deleteElem_of_isIsthmus S (-1) x he]
  ring

/-- Corollary `\label{Semi-RGPCF1}`, first identity (sum over flats):
`R(C; ξ, x) = ∑_{T ∈ L(C)} R(C | T; -1, x) R(C / T; ξ, -1)`. -/
theorem rankGen_convolution_flats (S : Semimatroid α) (xi x : R) :
    rankGen S xi x =
      ∑ T ∈ S.flats.attach,
        rankGen (S.restrict T.1) (-1) x *
          rankGen (S.contract T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C) xi (-1) := by
  rw [rankGen_convolution_krs]
  refine sum_central_attach_eq_sum_flats_attach S
    (fun T hT ↦ rankGen (S.restrict T) (-1) x * rankGen (S.contract T hT) xi (-1))
    fun T hT hnf ↦ ?_
  rw [S.isFlat_iff_contract_loopless hT] at hnf
  push Not at hnf
  obtain ⟨e, he⟩ := hnf
  rw [rankGen_eq_zero_of_isLoop _ xi he, mul_zero]

/-- Corollary `\label{Semi-RGPCF1}`, second identity (sum over cyclic flats):
`R(C; ξ, x) = ∑_{T cyclic flat} R(C | T; -1, x) R(C / T; ξ, -1)`. -/
theorem rankGen_convolution_cyclicFlats (S : Semimatroid α) (xi x : R) :
    rankGen S xi x =
      ∑ T ∈ S.cyclicFlats.attach,
        rankGen (S.restrict T.1) (-1) x *
          rankGen (S.contract T.1 (Semimatroid.mem_cyclicFlats_iff.mp T.2).mem_C) xi (-1) := by
  classical
  rw [rankGen_convolution_flats]
  have hcf_sub : S.cyclicFlats ⊆ S.flats := fun T hT ↦
    Semimatroid.mem_flats_iff.mpr (Semimatroid.mem_cyclicFlats_iff.mp hT).isFlat
  let g : Finset α → R := fun T ↦
    if h : T ∈ S.C then rankGen (S.restrict T) (-1) x * rankGen (S.contract T h) xi (-1) else 0
  have h1 :
      ∑ T ∈ S.flats.attach,
          rankGen (S.restrict T.1) (-1) x *
            rankGen (S.contract T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C) xi (-1) =
        ∑ T ∈ S.flats, g T := by
    rw [← sum_attach S.flats g]
    refine sum_congr rfl fun T _ ↦ ?_
    have hTC : T.1 ∈ S.C := (Semimatroid.mem_flats_iff.mp T.2).mem_C
    simp only [g, dite_eq_left hTC]
  have h2 :
      ∑ T ∈ S.cyclicFlats.attach,
          rankGen (S.restrict T.1) (-1) x *
            rankGen (S.contract T.1 (Semimatroid.mem_cyclicFlats_iff.mp T.2).mem_C) xi (-1) =
        ∑ T ∈ S.cyclicFlats, g T := by
    rw [← sum_attach S.cyclicFlats g]
    refine sum_congr rfl fun T _ ↦ ?_
    have hTC : T.1 ∈ S.C := (Semimatroid.mem_cyclicFlats_iff.mp T.2).mem_C
    simp only [g, dite_eq_left hTC]
  rw [h1, h2]
  symm
  refine sum_subset hcf_sub fun T hTfl hTncf ↦ ?_
  have hTfl' : S.IsFlat T := Semimatroid.mem_flats_iff.mp hTfl
  simp only [g, dite_eq_left hTfl'.mem_C]
  have hnot : ¬ S.IsCyclicFlat T := fun h ↦ hTncf (Semimatroid.mem_cyclicFlats_iff.mpr h)
  rw [Semimatroid.isCyclicFlat_def, not_and] at hnot
  have hhas := hnot hTfl'
  push Not at hhas
  obtain ⟨e, he⟩ := hhas
  rw [rankGen_eq_zero_of_isIsthmus _ x he, zero_mul]

/-- Convolution formula for the standard Tutte polynomial (Fu 2025, Theorem 3.5; extending
Kook–Reiner–Stanton / Etienne–Las Vergnas `\label{Convolution-Formula}` to semimatroids), deduced
from `\label{Semi-RGPCF}` via `T(C; λ, x) = R(C; λ - 1, x - 1)` (`Manuscript.tex:796-800`):
`T(C; λ, x) = ∑_{T ∈ C} T(C | T; 0, x) T(C / T; λ, 0)`. -/
theorem tuttePoly_convolution (S : Semimatroid α) (lam x : R) :
    tuttePoly S lam x =
      ∑ T ∈ S.C.attach,
        tuttePoly (S.restrict T.1) 0 x *
          tuttePoly (S.contract T.1 T.2) lam 0 := by
  rw [tuttePoly_eq_rankGen, rankGen_convolution_krs]
  refine sum_congr rfl fun T _ ↦ ?_
  simp only [tuttePoly_eq_rankGen, zero_sub]

/-- Convolution formula for `T(C; λ, x)` restricted to flats (Fu 2025, Corollary 3.7;
`Manuscript.tex:796-800`). -/
theorem tuttePoly_convolution_flats (S : Semimatroid α) (lam x : R) :
    tuttePoly S lam x =
      ∑ T ∈ S.flats.attach,
        tuttePoly (S.restrict T.1) 0 x *
          tuttePoly (S.contract T.1 (Semimatroid.mem_flats_iff.mp T.2).mem_C) lam 0 := by
  rw [tuttePoly_eq_rankGen, rankGen_convolution_flats]
  refine sum_congr rfl fun T _ ↦ ?_
  simp only [tuttePoly_eq_rankGen, zero_sub]

/-- Convolution formula for `T(C; λ, x)` restricted to cyclic flats (Fu 2025, Corollary 3.7;
`Manuscript.tex:796-800`). -/
theorem tuttePoly_convolution_cyclicFlats (S : Semimatroid α) (lam x : R) :
    tuttePoly S lam x =
      ∑ T ∈ S.cyclicFlats.attach,
        tuttePoly (S.restrict T.1) 0 x *
          tuttePoly (S.contract T.1 (Semimatroid.mem_cyclicFlats_iff.mp T.2).mem_C) lam 0 := by
  rw [tuttePoly_eq_rankGen, rankGen_convolution_cyclicFlats]
  refine sum_congr rfl fun T _ ↦ ?_
  simp only [tuttePoly_eq_rankGen, zero_sub]

/-! ### Non-Vacuity Check on a Genuine Non-Matroid Semimatroid -/

/-- Non-vacuity check: on the non-matroid affine-line semimatroid `Semimatroid.affineLineExample`
(ground set `Fin 3`, two parallel lines `{0, 1}` not central, rank `2`), the standard Tutte
polynomial evaluates at `(2, 2)` to `6` (the number of central sets) and the characteristic
polynomial `χ(t) = t^2 - 3 t + 2` evaluates at `3` to `2` (and at `2` to `0`). -/
theorem affineLineExample_tuttePoly_two_two :
    tuttePoly Semimatroid.affineLineExample (2 : ℤ) 2 = 6 := by
  rw [tuttePoly_def, Semimatroid.affineLineExample_C, Semimatroid.affineLineExample_totalRank]
  simp only [Semimatroid.affineLineExample_rk]
  decide

theorem affineLineExample_charPoly_three :
    charPoly Semimatroid.affineLineExample (3 : ℤ) = 2 := by
  rw [charPoly_def, Semimatroid.affineLineExample_C, Semimatroid.affineLineExample_totalRank]
  simp only [Semimatroid.affineLineExample_rk]
  decide

end RankGenerating

end Papers.arxiv_2508_00561
