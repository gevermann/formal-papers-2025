module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Guessing
   sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
   convex sets", arXiv:2507.18434v1, https://arxiv.org/abs/2507.18434. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2507_18434.DescentTopCounting

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Inclusion-Exclusion Formulas and Small-Set Counts for Exact Descent Tops

Formalization of the complement and deletion inclusion-exclusion formulas for the exact descent-top
cardinalities $|R(m, X)|$, gap tuples $\alpha(J)$, hat-factorials $\beta\hat{!}$, and explicit
closed-form counts for subsets of size $1$, $2$, and $3$ (together with the resulting multiaffine
monomial coefficients of `eulerianMultivariate n`) from Section 6 of Alejandro González Nevado,
*Guessing sequences of eigenvectors for LMPs defining spectrahedral relaxations of Eulerian rigidly
convex sets* (`arXiv:2507.18434v1`), under standard Lean axioms.

## Main declarations

* **Complement inclusion-exclusion**: `card_filter_subset_descentTopSet`,
  `card_exactDescentTopSet_eq_sum_compl`, `card_exactDescentTopSet_eq_sum_compl_orderEmb`.
* **Gap tuples, hat-factorials, and deletion inclusion-exclusion**: `gapTuple`, `gapTuple_def`,
  `gapTuple_empty`, `length_gapTuple`, `hatFactorial`, `hatFactorial_nil`, `hatFactorial_cons`,
  `card_filter_descentTopSet_subset`, `card_exactDescentTopSet_eq_sum_powerset`.
* **Small-set counts and Eulerian monomial coefficients**: `card_exactDescentTopSet_singleton`,
  `card_exactDescentTopSet_singleton_nat`, `card_exactDescentTopSet_pair`,
  `card_exactDescentTopSet_triple`, `coeff_eulerianMultivariate_of_two_le`,
  `coeff_eulerianMultivariate_single`, `coeff_eulerianMultivariate_pair`,
  `coeff_eulerianMultivariate_triple`.

## Source correspondence

* `main.tex:380–389` (Corollary 6.2):
  `card_exactDescentTopSet_eq_sum_compl`, `card_exactDescentTopSet_eq_sum_compl_orderEmb`,
  `gapTuple`, `hatFactorial`, `card_exactDescentTopSet_eq_sum_powerset`.
* `main.tex:393–400` (Computation 6.3): `card_exactDescentTopSet_singleton`,
  `card_exactDescentTopSet_singleton_nat`, `card_exactDescentTopSet_pair`,
  `card_exactDescentTopSet_triple`, `coeff_eulerianMultivariate_single`,
  `coeff_eulerianMultivariate_pair`, `coeff_eulerianMultivariate_triple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_18434

/-! ### Boolean Inclusion-Exclusion and Minimum-Value Insertion -/

section InclusionExclusion

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (T : Finset α) :
    (∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card) = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hdisj : Disjoint T.powerset (T.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (T.powerset : Set (Finset α)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      have ha₁ : a ∉ U₁ := fun h ↦ ha (Finset.mem_powerset.mp hU₁ h)
      have ha₂ : a ∉ U₂ := fun h ↦ ha (Finset.mem_powerset.mp hU₂ h)
      rw [← Finset.erase_insert ha₁, heq, Finset.erase_insert ha₂]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.insert_ne_empty a T))]
    have himg : (∑ U ∈ T.powerset, (-1 : ℤ) ^ (insert a U).card) =
        -(∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
      rw [Finset.card_insert_of_notMem haU, pow_succ, mul_neg_one]
    rw [himg, add_neg_cancel]

private lemma card_filter_eq_sum_compl_powerset {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (D : α → Finset β) (X : Finset β) :
    ((Finset.univ.filter fun σ : α ↦ D σ = X).card : ℤ) =
      ∑ S ∈ (Finset.univ \ X).powerset,
        (-1 : ℤ) ^ S.card * ((Finset.univ.filter fun σ : α ↦ X ∪ S ⊆ D σ).card : ℤ) := by
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hX : X ⊆ D σ
  · have hsub : ∀ S ∈ (Finset.univ \ X).powerset, (X ∪ S ⊆ D σ ↔ S ∈ (D σ \ X).powerset) := by
      intro S hS
      have hdisj : S ⊆ Finset.univ \ X := Finset.mem_powerset.mp hS
      rw [Finset.mem_powerset, Finset.union_subset_iff, and_iff_right hX, Finset.subset_sdiff]
      exact ⟨fun h ↦ ⟨h, Finset.disjoint_left.mpr fun x hxS hxX ↦
        (Finset.mem_sdiff.mp (hdisj hxS)).2 hxX⟩, fun h ↦ h.1⟩
    have hpow_sub : (D σ \ X).powerset ⊆ (Finset.univ \ X).powerset :=
      Finset.powerset_mono.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl)
    have hsum : (∑ S ∈ (Finset.univ \ X).powerset,
        if X ∪ S ⊆ D σ then (-1 : ℤ) ^ S.card else 0) =
        ∑ S ∈ (D σ \ X).powerset, (-1 : ℤ) ^ S.card := by
      rw [← Finset.sum_subset hpow_sub]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd ((hsub S (hpow_sub hS)).mpr hS) hnot
      · intro S hS hnot
        exact ite_eq_right_iff.mpr fun h ↦ absurd ((hsub S hS).mp h) hnot
    rw [hsum, sum_powerset_neg_one_pow]
    by_cases hDX : D σ ⊆ X
    · simp [Finset.Subset.antisymm hDX hX]
    · have hne : D σ ≠ X := fun h ↦ hDX h.le
      have hsne : D σ \ X ≠ ∅ := mt Finset.sdiff_eq_empty_iff_subset.mp hDX
      simp [hne, hsne]
  · have hne : D σ ≠ X := fun h ↦ hX h.symm.le
    simp only [hne, ↓reduceIte]
    symm
    exact Finset.sum_eq_zero fun S _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Finset.subset_union_left.trans h) hX

private lemma card_filter_eq_sum_powerset {α β : Type*} [Fintype α] [DecidableEq β]
    (D : α → Finset β) (X : Finset β) :
    ((Finset.univ.filter fun σ : α ↦ D σ = X).card : ℤ) =
      ∑ J ∈ X.powerset,
        (-1 : ℤ) ^ (X \ J).card * ((Finset.univ.filter fun σ : α ↦ D σ ⊆ J).card : ℤ) := by
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hDX : D σ ⊆ X
  · have hbij : (∑ J ∈ X.powerset, if D σ ⊆ J then (-1 : ℤ) ^ (X \ J).card else 0) =
        ∑ S ∈ (X \ D σ).powerset, (-1 : ℤ) ^ S.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun J _ ↦ X \ J) ?_ ?_ ?_ ?_
      · intro J hJ
        obtain ⟨_, hDJ⟩ := Finset.mem_filter.mp hJ
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Finset.Subset.rfl hDJ)
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have h1 : J₁ ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₁).1
        have h2 : J₂ ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ₂).1
        rw [← Finset.sdiff_sdiff_eq_self h1, heq, Finset.sdiff_sdiff_eq_self h2]
      · intro S hS
        have hSX : S ⊆ X := (Finset.mem_powerset.mp hS).trans Finset.sdiff_subset
        refine ⟨X \ S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩,
          Finset.sdiff_sdiff_eq_self hSX⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨hDX hx, fun hxS ↦
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS hxS)).2 hx⟩
      · intros; rfl
    rw [hbij, sum_powerset_neg_one_pow]
    by_cases hXD : X ⊆ D σ
    · simp [Finset.Subset.antisymm hDX hXD]
    · have hne : D σ ≠ X := fun h ↦ hXD h.symm.le
      have hsne : X \ D σ ≠ ∅ := mt Finset.sdiff_eq_empty_iff_subset.mp hXD
      simp [hne, hsne]
  · have hne : D σ ≠ X := fun h ↦ hDX h.le
    simp only [hne, ↓reduceIte]
    symm
    exact Finset.sum_eq_zero fun J hJ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h.trans (Finset.mem_powerset.mp hJ)) hDX

private noncomputable def insertZeroPerm {m : ℕ} (p : Fin (m + 2))
    (τ : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) :=
  insertValPerm 0 (Fin.succEmb (m + 1)) (fun x ↦ Fin.succ_ne_zero x) p τ

private lemma insertZeroPerm_apply_same {m : ℕ} (p : Fin (m + 2))
    (τ : Equiv.Perm (Fin (m + 1))) : insertZeroPerm p τ p = 0 :=
  insertValPerm_apply_same _ _ _ _ _

private lemma insertZeroPerm_apply_castSucc_of_lt {m : ℕ} {p : Fin (m + 2)}
    (τ : Equiv.Perm (Fin (m + 1))) {r : Fin (m + 1)} (hr : r.castSucc < p) :
    insertZeroPerm p τ r.castSucc = (τ r).succ :=
  insertValPerm_apply_castSucc_of_lt _ _ _ _ hr

private lemma insertZeroPerm_apply_succ_of_le {m : ℕ} {p : Fin (m + 2)}
    (τ : Equiv.Perm (Fin (m + 1))) {r : Fin (m + 1)} (hr : p ≤ r.castSucc) :
    insertZeroPerm p τ r.succ = (τ r).succ :=
  insertValPerm_apply_succ_of_le _ _ _ _ hr

private lemma descentTopSet_insertZeroPerm_zero {m : ℕ} (τ : Equiv.Perm (Fin (m + 1))) :
    (insertZeroPerm 0 τ).descentTopSet = τ.descentTopSet.map (Fin.succEmb (m + 1)) := by
  ext v
  rw [mem_descentTopSet_succ_iff, Finset.mem_map]
  refine ⟨fun ⟨j, hv, hlt⟩ ↦ ?_, fun ⟨u, hu, huv⟩ ↦ ?_⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · have h0 : insertZeroPerm 0 τ (0 : Fin (m + 1)).castSucc = 0 :=
        insertZeroPerm_apply_same 0 τ
      rw [h0] at hlt
      exact absurd hlt (Fin.not_lt_zero _)
    · have h1 : insertZeroPerm 0 τ i.succ.castSucc = (τ i.castSucc).succ := by
        rw [Fin.castSucc_succ]; exact insertZeroPerm_apply_succ_of_le τ (Fin.zero_le _)
      have h2 : insertZeroPerm 0 τ i.succ.succ = (τ i.succ).succ :=
        insertZeroPerm_apply_succ_of_le τ (Fin.zero_le _)
      rw [h1, h2, Fin.succ_lt_succ_iff] at hlt
      refine ⟨τ i.castSucc, ?_, hv.symm.trans h1 |>.symm⟩
      exact mem_descentTopSet_succ_iff τ _ |>.mpr ⟨i, rfl, hlt⟩
  · obtain ⟨i, rfl, hlt⟩ := mem_descentTopSet_succ_iff τ u |>.mp hu
    refine ⟨i.succ, ?_, ?_⟩
    · rw [Fin.castSucc_succ, insertZeroPerm_apply_succ_of_le τ (Fin.zero_le _)]; exact huv
    · rw [Fin.castSucc_succ, insertZeroPerm_apply_succ_of_le τ (Fin.zero_le _),
        insertZeroPerm_apply_succ_of_le τ (Fin.zero_le _)]
      exact Fin.succ_lt_succ_iff.mpr hlt

private lemma descentTopSet_insertZeroPerm_succ {m : ℕ} (k : Fin (m + 1))
    (τ : Equiv.Perm (Fin (m + 1))) :
    (insertZeroPerm k.succ τ).descentTopSet =
      insert (τ k).succ (τ.descentTopSet.map (Fin.succEmb (m + 1))) := by
  ext v
  rw [mem_descentTopSet_succ_iff, Finset.mem_insert, Finset.mem_map]
  refine ⟨fun ⟨j, hv, hlt⟩ ↦ ?_, ?_⟩
  · rcases lt_trichotomy j.val k.val with hjlt | hjeq | hjgt
    · right
      obtain ⟨i, rfl⟩ : ∃ i : Fin m, j = i.castSucc := ⟨⟨j.val, by omega⟩, by ext; rfl⟩
      have h1 : insertZeroPerm k.succ τ i.castSucc.castSucc = (τ i.castSucc).succ :=
        insertZeroPerm_apply_castSucc_of_lt τ (by simp [Fin.lt_def] at hjlt ⊢; omega)
      have h2 : insertZeroPerm k.succ τ i.castSucc.succ = (τ i.succ).succ := by
        rw [← Fin.castSucc_succ]
        exact insertZeroPerm_apply_castSucc_of_lt τ (by simp [Fin.lt_def] at hjlt ⊢; omega)
      rw [h1, h2, Fin.succ_lt_succ_iff] at hlt
      exact ⟨τ i.castSucc, mem_descentTopSet_succ_iff τ _ |>.mpr ⟨i, rfl, hlt⟩,
        (hv.symm.trans h1).symm⟩
    · left
      have hjk : j = k := Fin.ext hjeq
      subst hjk
      have h1 : insertZeroPerm j.succ τ j.castSucc = (τ j).succ :=
        insertZeroPerm_apply_castSucc_of_lt τ Fin.castSucc_lt_succ
      exact hv.symm.trans h1
    · by_cases hjeq1 : j.val = k.val + 1
      · have hjk1 : j.castSucc = k.succ := by ext; exact hjeq1
        have h0 : insertZeroPerm k.succ τ j.castSucc = 0 := by
          rw [hjk1]; exact insertZeroPerm_apply_same _ _
        rw [h0] at hlt
        exact absurd hlt (Fin.not_lt_zero _)
      · right
        obtain ⟨i, rfl⟩ : ∃ i : Fin m, j = i.succ := ⟨⟨j.val - 1, by omega⟩, by ext; simp; omega⟩
        have h1 : insertZeroPerm k.succ τ i.succ.castSucc = (τ i.castSucc).succ := by
          rw [Fin.castSucc_succ]
          exact insertZeroPerm_apply_succ_of_le τ (by simp [Fin.le_def] at hjgt hjeq1 ⊢; omega)
        have h2 : insertZeroPerm k.succ τ i.succ.succ = (τ i.succ).succ :=
          insertZeroPerm_apply_succ_of_le τ (by simp [Fin.le_def] at hjgt hjeq1 ⊢; omega)
        rw [h1, h2, Fin.succ_lt_succ_iff] at hlt
        exact ⟨τ i.castSucc, mem_descentTopSet_succ_iff τ _ |>.mpr ⟨i, rfl, hlt⟩,
          (hv.symm.trans h1).symm⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · refine ⟨k, insertZeroPerm_apply_castSucc_of_lt τ Fin.castSucc_lt_succ, ?_⟩
      rw [insertZeroPerm_apply_same, insertZeroPerm_apply_castSucc_of_lt τ Fin.castSucc_lt_succ]
      exact Fin.succ_pos _
    · obtain ⟨i, rfl, hlt⟩ := mem_descentTopSet_succ_iff τ u |>.mp hu
      rcases lt_trichotomy i.val k.val with hilt | hieq | higt
      · refine ⟨i.castSucc, ?_, ?_⟩
        · exact insertZeroPerm_apply_castSucc_of_lt τ (by simp [Fin.lt_def]; omega)
        · rw [insertZeroPerm_apply_castSucc_of_lt τ (by simp [Fin.lt_def]; omega),
            ← Fin.castSucc_succ,
            insertZeroPerm_apply_castSucc_of_lt τ (by simp [Fin.lt_def]; omega)]
          exact Fin.succ_lt_succ_iff.mpr hlt
      · have hik : i.castSucc = k := Fin.ext hieq
        rw [hik]
        refine ⟨k, insertZeroPerm_apply_castSucc_of_lt τ Fin.castSucc_lt_succ, ?_⟩
        rw [insertZeroPerm_apply_same, insertZeroPerm_apply_castSucc_of_lt τ Fin.castSucc_lt_succ]
        exact Fin.succ_pos _
      · refine ⟨i.succ, ?_, ?_⟩
        · rw [Fin.castSucc_succ]
          exact insertZeroPerm_apply_succ_of_le τ (by simp [Fin.le_def]; omega)
        · rw [Fin.castSucc_succ,
            insertZeroPerm_apply_succ_of_le τ (by simp [Fin.le_def]; omega),
            insertZeroPerm_apply_succ_of_le τ (by simp [Fin.le_def]; omega)]
          exact Fin.succ_lt_succ_iff.mpr hlt

private lemma telescoping_prod_diff : ∀ {s : ℕ} (A B : Fin s → ℤ),
    (∏ i : Fin s, A i) +
      (∑ r : Fin s,
        (∏ i ∈ Finset.univ.filter (· < r), A i) * (B r - A r) *
          (∏ i ∈ Finset.univ.filter (r < ·), B i)) =
      ∏ i : Fin s, B i
  | 0, _, _ => by simp
  | k + 1, A, B => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc (n := k) A,
      Fin.prod_univ_castSucc (n := k) B]
    have hlast_lt : (Finset.univ.filter fun i : Fin (k + 1) ↦ i < Fin.last k) =
        Finset.univ.map Fin.castSuccEmb := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castSuccEmb]
      exact ⟨fun h ↦ ⟨i.castPred h.ne, Fin.castSucc_castPred i h.ne⟩,
        by rintro ⟨j, rfl⟩; exact Fin.castSucc_lt_last j⟩
    have hlast_gt : (Finset.univ.filter fun i : Fin (k + 1) ↦ Fin.last k < i) = ∅ := by
      ext i; simp [not_lt_of_ge (Fin.le_last i)]
    rw [hlast_lt, hlast_gt, Finset.prod_map, Finset.prod_empty, mul_one]
    simp only [Fin.coe_castSuccEmb]
    have hinit : (∑ r : Fin k,
        (∏ i ∈ Finset.univ.filter (· < r.castSucc), A i) * (B r.castSucc - A r.castSucc) *
          (∏ i ∈ Finset.univ.filter (r.castSucc < ·), B i)) =
        (∑ r : Fin k,
          (∏ j ∈ Finset.univ.filter (· < r), A j.castSucc) *
            (B r.castSucc - A r.castSucc) *
            (∏ j ∈ Finset.univ.filter (r < ·), B j.castSucc)) * B (Fin.last k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hlt_eq : (Finset.univ.filter fun i : Fin (k + 1) ↦ i < r.castSucc) =
          (Finset.univ.filter fun j : Fin k ↦ j < r).map Fin.castSuccEmb := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [not_lt_of_ge (Fin.le_last _)]
        · simp
      have hgt_eq : (Finset.univ.filter fun i : Fin (k + 1) ↦ r.castSucc < i) =
          insert (Fin.last k)
            ((Finset.univ.filter fun j : Fin k ↦ r < j).map Fin.castSuccEmb) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [Fin.castSucc_lt_last]
        · simp [(Fin.castSucc_lt_last j).ne]
      have hnotmem : Fin.last k ∉
          (Finset.univ.filter fun j : Fin k ↦ r < j).map Fin.castSuccEmb := by
        simp
      rw [hlt_eq, hgt_eq, Finset.prod_map, Finset.prod_insert hnotmem, Finset.prod_map]
      simp only [Fin.coe_castSuccEmb]
      ring
    rw [hinit]
    have ih := telescoping_prod_diff (fun j : Fin k ↦ A j.castSucc) (fun j : Fin k ↦ B j.castSucc)
    linear_combination ih * B (Fin.last k)

/-- Exact count of permutations in `Perm (Fin (m + 1))` whose descent-top set contains $Z$. -/
theorem card_filter_subset_descentTopSet (m : ℕ) (Z : Finset (Fin (m + 1))) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦ Z ⊆ σ.descentTopSet).card : ℤ) =
      ((m + 1 - Z.card).factorial : ℤ) *
        ∏ idx : Fin Z.card,
          ((((Z.sort (· ≤ ·))[idx.val]'(by rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) -
            (idx.val : ℤ)) := by
  classical
  induction m with
  | zero =>
    by_cases h0 : (0 : Fin 1) ∈ Z
    · have hZ : Z = {0} := by
        ext x; fin_cases x; simpa using h0
      subst hZ
      have hempty : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) ↦
          ({0} : Finset (Fin 1)) ⊆ σ.descentTopSet) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ h; exact zero_not_mem_descentTopSet σ (h (Finset.mem_singleton_self 0))
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      symm
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_univ (⟨0, by simp⟩ : Fin ({0} : Finset (Fin 1)).card)) ?_)
      simp [Finset.sort_singleton]
    · have hZ : Z = ∅ := by
        ext x; fin_cases x; simpa using h0
      subst hZ
      simp only [Finset.empty_subset, Finset.filter_true, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, Finset.card_empty, Nat.sub_zero]
      rw [Nat.factorial_one, Nat.cast_one, one_mul]
      exact (Finset.prod_eq_one fun (idx : Fin (∅ : Finset (Fin 1)).card) _ ↦
        Fin.elim0 (Fin.cast Finset.card_empty idx)).symm
  | succ m ih =>
    by_cases h0 : (0 : Fin (m + 2)) ∈ Z
    · have hempty : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) ↦
          Z ⊆ σ.descentTopSet) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro σ _ h; exact zero_not_mem_descentTopSet σ (h h0)
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have hne : Z.Nonempty := ⟨0, h0⟩
      have hpos : 0 < Z.card := Finset.card_pos.mpr hne
      have hmin : Z.min' hne = 0 := le_antisymm (Finset.min'_le Z 0 h0) (Fin.zero_le _)
      have hsort0 : (Z.sort (· ≤ ·))[0]'(by rw [Finset.length_sort]; exact hpos) = 0 := by
        rw [← Finset.min'_eq_sorted_zero (h := hne), hmin]
      symm
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩) ?_)
      simp [hsort0]
    · let Z' : Finset (Fin (m + 1)) :=
        Z.preimage Fin.succ (Fin.succ_injective (m + 1)).injOn
      have hZ_eq : Z = Z'.map (Fin.succEmb (m + 1)) := by
        ext v
        refine Fin.cases ?_ (fun u ↦ ?_) v
        · simp [h0]
        · simp [Z']
      let eqv := insertValPermEquiv (0 : Fin (m + 2)) (Fin.succEmb (m + 1))
        (fun x ↦ Fin.succ_ne_zero x)
      have hcount :
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) ↦
            Z ⊆ σ.descentTopSet).card : ℤ) =
          (m + 2 - Z'.card : ℤ) *
            ((Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
              Z' ⊆ τ.descentTopSet).card : ℤ) +
          ∑ u ∈ Z',
            ((Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
              Z'.erase u ⊆ τ.descentTopSet).card : ℤ) := by
        have hlhs : ((Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) ↦
            Z ⊆ σ.descentTopSet).card : ℤ) =
            ∑ τ : Equiv.Perm (Fin (m + 1)),
              ∑ p : Fin (m + 2),
                if Z ⊆ (insertZeroPerm p τ).descentTopSet then (1 : ℤ) else 0 := by
          rw [Finset.card_filter, Nat.cast_sum, ← eqv.sum_comp, Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
          have happly : eqv (p, τ) = insertZeroPerm p τ :=
            insertValPermEquiv_apply (0 : Fin (m + 2)) (Fin.succEmb (m + 1))
              (fun x ↦ Fin.succ_ne_zero x) (p, τ)
          rw [happly]
          split_ifs <;> simp
        have hrhs : (m + 2 - Z'.card : ℤ) *
              ((Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
                Z' ⊆ τ.descentTopSet).card : ℤ) +
            (∑ u ∈ Z',
              ((Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
                Z'.erase u ⊆ τ.descentTopSet).card : ℤ)) =
            ∑ τ : Equiv.Perm (Fin (m + 1)),
              ((if Z' ⊆ τ.descentTopSet then (m + 2 - Z'.card : ℤ) else 0) +
                ∑ u ∈ Z', if Z'.erase u ⊆ τ.descentTopSet then (1 : ℤ) else 0) := by
          simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
            Finset.mul_sum]
          rw [Finset.sum_comm (s := Z'), ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          congr 1
          split_ifs <;> simp
        rw [hlhs, hrhs]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Fin.sum_univ_succ, descentTopSet_insertZeroPerm_zero]
        simp_rw [descentTopSet_insertZeroPerm_succ]
        have h0_sub : (Z ⊆ τ.descentTopSet.map (Fin.succEmb (m + 1))) ↔ Z' ⊆ τ.descentTopSet := by
          rw [hZ_eq, Finset.map_subset_map]
        have hk_sub : ∀ k : Fin (m + 1),
            (Z ⊆ insert (τ k).succ (τ.descentTopSet.map (Fin.succEmb (m + 1)))) ↔
              Z'.erase (τ k) ⊆ τ.descentTopSet := by
          intro k
          rw [hZ_eq]
          refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
          · obtain ⟨hxk, hxZ⟩ := Finset.mem_erase.mp hx
            have hmem := h (Finset.mem_map.mpr ⟨x, hxZ, rfl⟩)
            rcases Finset.mem_insert.mp hmem with heq | hmap
            · exact absurd (Fin.succ_injective _ heq) hxk
            · exact Finset.mem_map.mp hmap |>.choose_spec.1 |> fun hm ↦ by
                have := Fin.succ_injective _ (Finset.mem_map.mp hmap).choose_spec.2
                rwa [← this]
          · obtain ⟨x, hxZ, rfl⟩ := Finset.mem_map.mp hy
            by_cases hxk : x = τ k
            · subst hxk; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
                ⟨x, h (Finset.mem_erase.mpr ⟨hxk, hxZ⟩), rfl⟩)
        rw [if_congr h0_sub rfl rfl]
        simp_rw [hk_sub]
        rw [Equiv.sum_comp τ (fun u : Fin (m + 1) ↦
          if Z'.erase u ⊆ τ.descentTopSet then (1 : ℤ) else 0)]
        have hsplit : (∑ u : Fin (m + 1),
            if Z'.erase u ⊆ τ.descentTopSet then (1 : ℤ) else 0) =
            (∑ u ∈ Z', if Z'.erase u ⊆ τ.descentTopSet then (1 : ℤ) else 0) +
              ∑ u ∈ Finset.univ \ Z', if Z'.erase u ⊆ τ.descentTopSet then (1 : ℤ) else 0 := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ Z')]
        rw [hsplit]
        have hcompl_sum : (∑ u ∈ Finset.univ \ Z',
            if Z'.erase u ⊆ τ.descentTopSet then (1 : ℤ) else 0) =
            if Z' ⊆ τ.descentTopSet then ((Finset.univ \ Z').card : ℤ) else 0 := by
          have hcongr : ∀ u ∈ Finset.univ \ Z',
              (if Z'.erase u ⊆ τ.descentTopSet then (1 : ℤ) else 0) =
                if Z' ⊆ τ.descentTopSet then 1 else 0 := by
            intro u hu
            rw [Finset.erase_eq_of_notMem (Finset.mem_sdiff.mp hu).2]
          rw [Finset.sum_congr rfl hcongr]
          split_ifs <;> simp
        rw [hcompl_sum]
        have hcard_le : Z'.card ≤ m + 1 :=
          (Finset.card_le_univ Z').trans_eq (Fintype.card_fin (m + 1))
        have hcard_sdiff : ((Finset.univ \ Z').card : ℤ) = (m + 1 : ℤ) - (Z'.card : ℤ) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ Z'), Finset.card_univ,
            Fintype.card_fin]
          omega
        rw [hcard_sdiff]
        split_ifs <;> ring
      by_cases hZ'_ne : Z'.Nonempty
      · obtain ⟨k, hk⟩ : ∃ k, Z'.card = k + 1 :=
          ⟨Z'.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr hZ'_ne)).symm⟩
        have hk_le : k + 1 ≤ m + 1 :=
          hk ▸ (Finset.card_le_univ Z').trans_eq (Fintype.card_fin (m + 1))
        have hcard_Z : Z.card = k + 1 := by rw [hZ_eq, Finset.card_map, hk]
        let emb : Fin (k + 1) ↪o Fin (m + 1) := Z'.orderEmbOfFin hk
        rw [hcount, ih Z']
        have hsum_emb : (∑ u ∈ Z',
            ((Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
              Z'.erase u ⊆ τ.descentTopSet).card : ℤ)) =
            ∑ r : Fin (k + 1),
              ((Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
                Z'.erase (emb r) ⊆ τ.descentTopSet).card : ℤ) := by
          rw [← Finset.map_orderEmbOfFin_univ Z' hk, Finset.sum_map]
          rfl
        rw [hsum_emb]
        simp_rw [ih]
        have hfac1 : (m + 2 - (Z'.card : ℤ)) * (((m + 1 - Z'.card).factorial : ℤ) *
            ∏ idx : Fin Z'.card,
              ((((Z'.sort (· ≤ ·))[idx.val]'(by
                  rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) -
                (idx.val : ℤ))) =
            ((m + 2 - (k + 1)).factorial : ℤ) *
              ∏ idx : Fin (k + 1), (((emb idx).val : ℤ) - (idx.val : ℤ)) := by
          have hprod_emb : (∏ idx : Fin Z'.card,
              ((((Z'.sort (· ≤ ·))[idx.val]'(by
                  rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) -
                (idx.val : ℤ))) =
              ∏ idx : Fin (k + 1), (((emb idx).val : ℤ) - (idx.val : ℤ)) := by
            refine (Fin.prod_congr' (fun idx : Fin Z'.card ↦
              ((((Z'.sort (· ≤ ·))[idx.val]'(by
                  rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) -
                (idx.val : ℤ))) hk.symm).symm.trans ?_
            refine Finset.prod_congr rfl fun idx _ ↦ ?_
            simp [emb, Finset.orderEmbOfFin_apply]
          rw [hprod_emb, hk]
          have hsub_succ : m + 2 - (k + 1) = (m + 1 - (k + 1)) + 1 := by omega
          have hcast : ((m : ℤ) + 2 - ((k + 1 : ℕ) : ℤ)) = ((m + 1 - (k + 1) + 1 : ℕ) : ℤ) := by
            omega
          rw [hsub_succ, Nat.factorial_succ, Nat.cast_mul, hcast, ← mul_assoc]
        have herase_term : ∀ r : Fin (k + 1),
            (((m + 1 - (Z'.erase (emb r)).card).factorial : ℤ) *
              ∏ idx : Fin (Z'.erase (emb r)).card,
                (((((Z'.erase (emb r)).sort (· ≤ ·))[idx.val]'(by
                    rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) -
                  (idx.val : ℤ))) =
            ((m + 2 - (k + 1)).factorial : ℤ) *
              ((∏ i ∈ Finset.univ.filter (· < r), (((emb i).val : ℤ) - (i.val : ℤ))) *
                ((((emb r).val : ℤ) + 1 - (r.val : ℤ)) - (((emb r).val : ℤ) - (r.val : ℤ))) *
                (∏ i ∈ Finset.univ.filter (r < ·), ((((emb i).val : ℤ) + 1) - (i.val : ℤ)))) := by
          intro r
          have hmem_r : emb r ∈ Z' := Finset.orderEmbOfFin_mem Z' hk r
          have hcard_er : (Z'.erase (emb r)).card = k := by
            rw [Finset.card_erase_of_mem hmem_r, hk]
            omega
          have hfac_eq : m + 1 - (Z'.erase (emb r)).card = m + 2 - (k + 1) := by
            rw [hcard_er]; omega
          rw [hfac_eq]
          congr 1
          have hsub1 : ((((emb r).val : ℤ) + 1 - (r.val : ℤ)) -
              (((emb r).val : ℤ) - (r.val : ℤ))) = 1 := by ring
          rw [hsub1, mul_one]
          have hemb_er : (fun j : Fin k ↦ emb (r.succAbove j)) =
              (Z'.erase (emb r)).orderEmbOfFin hcard_er := by
            refine Finset.orderEmbOfFin_unique hcard_er (fun j ↦ ?_) ?_
            · refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.orderEmbOfFin_mem Z' hk _⟩
              exact Fin.succAbove_ne r j (emb.injective h)
            · exact emb.strictMono.comp (Fin.succAboveOrderEmb r).strictMono
          have hprod_cast : (∏ idx : Fin (Z'.erase (emb r)).card,
              (((((Z'.erase (emb r)).sort (· ≤ ·))[idx.val]'(by
                  rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) - (idx.val : ℤ))) =
              ∏ j : Fin k, (((emb (r.succAbove j)).val : ℤ) - (j.val : ℤ)) := by
            refine Fin.prod_congr' (fun j ↦ (((((Z'.erase (emb r)).sort (· ≤ ·))[j.val]'(by
                rw [Finset.length_sort]; exact j.isLt)).val : ℤ) - (j.val : ℤ))) hcard_er.symm
                |>.symm.trans ?_
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hj := congrFun hemb_er j
            simp only [Fin.val_cast, hj, Finset.orderEmbOfFin_apply]
            rfl
          rw [hprod_cast]
          have hpart : (Finset.univ : Finset (Fin k)) =
              (Finset.univ.filter fun j : Fin k ↦ j.castSucc < r) ∪
                (Finset.univ.filter fun j : Fin k ↦ r ≤ j.castSucc) := by
            ext j; simp [lt_or_ge]
          have hdisj : Disjoint
              (Finset.univ.filter fun j : Fin k ↦ j.castSucc < r)
              (Finset.univ.filter fun j : Fin k ↦ r ≤ j.castSucc) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            exact not_lt_of_ge (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [show (∏ j : Fin k, (((emb (r.succAbove j)).val : ℤ) - (j.val : ℤ))) =
              ∏ j ∈ (Finset.univ : Finset (Fin k)),
                (((emb (r.succAbove j)).val : ℤ) - (j.val : ℤ)) by rfl,
            hpart, Finset.prod_union hdisj]
          congr 1
          · refine Finset.prod_bij (fun j _ ↦ j.castSucc) ?_ ?_ ?_ ?_
            · intro j hj; simpa using (Finset.mem_filter.mp hj).2
            · intro j1 _ j2 _ h; exact Fin.castSucc_injective k h
            · intro i hi
              have hir : i < r := (Finset.mem_filter.mp hi).2
              have hilt : i.val < k := lt_of_lt_of_le hir (Nat.lt_succ_iff.mp r.isLt)
              exact ⟨⟨i.val, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩, Fin.ext rfl⟩
            · intro j hj
              rw [Fin.succAbove_of_castSucc_lt r j (Finset.mem_filter.mp hj).2, Fin.val_castSucc]
          · refine Finset.prod_bij (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_
            · intro j hj
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                lt_of_le_of_lt (Finset.mem_filter.mp hj).2 Fin.castSucc_lt_succ⟩
            · intro j1 _ j2 _ h; exact Fin.succ_injective k h
            · intro i hi
              have hri : r < i := (Finset.mem_filter.mp hi).2
              refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simp [Fin.le_def]; omega
              · ext; simp; omega
            · intro j hj
              rw [Fin.succAbove_of_le_castSucc r j (Finset.mem_filter.mp hj).2, Fin.val_succ]
              push_cast; ring
        rw [hfac1, Finset.sum_congr rfl fun r _ ↦ herase_term r, ← Finset.mul_sum, ← mul_add,
          telescoping_prod_diff]
        have hfac_Z : m + 1 + 1 - Z.card = m + 2 - (k + 1) := by rw [hcard_Z]
        rw [hfac_Z]
        congr 1
        have hsort_map : Z.sort (· ≤ ·) = (Z'.sort (· ≤ ·)).map Fin.succ := by
          rw [hZ_eq, ← Finset.map_sort (Fin.succEmb (m + 1)) Z' (· ≤ ·) (· ≤ ·)
            (fun _ _ _ _ ↦ Fin.succ_le_succ_iff.symm)]
          rfl
        refine (Fin.prod_congr'
          (fun idx : Fin Z.card ↦
            ((((Z.sort (· ≤ ·))[idx.val]'(by
                rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) -
              (idx.val : ℤ))) hcard_Z.symm).symm.trans ?_ |> Eq.symm
        refine Finset.prod_congr rfl fun idx _ ↦ ?_
        simp only [emb, Finset.orderEmbOfFin_apply, Fin.val_cast]
        have hget : (Z.sort (· ≤ ·))[idx.val]'(by
            rw [Finset.length_sort, hcard_Z]; exact idx.isLt) =
            ((Z'.sort (· ≤ ·))[idx.val]'(by rw [Finset.length_sort, hk]; exact idx.isLt)).succ := by
          simp [hsort_map]
        rw [hget, Fin.val_succ]
        push_cast; rfl
      · have hZ'0 : Z' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZ'_ne
        have hZ0 : Z = ∅ := by rw [hZ_eq, hZ'0, Finset.map_empty]
        rw [hZ0] at hcount
        rw [hZ0, hcount, hZ'0, ih ∅]
        have hprod0 : (∏ idx : Fin (∅ : Finset (Fin (m + 1))).card,
            (((((∅ : Finset (Fin (m + 1))).sort (· ≤ ·))[idx.val]'(by
                rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) - (idx.val : ℤ))) = 1 :=
          Finset.prod_eq_one fun idx _ ↦ Fin.elim0 (Fin.cast Finset.card_empty idx)
        have hprod0' : (∏ idx : Fin (∅ : Finset (Fin (m + 2))).card,
            (((((∅ : Finset (Fin (m + 2))).sort (· ≤ ·))[idx.val]'(by
                rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) - (idx.val : ℤ))) = 1 :=
          Finset.prod_eq_one fun idx _ ↦ Fin.elim0 (Fin.cast Finset.card_empty idx)
        rw [hprod0, hprod0']
        simp only [Finset.card_empty, CharP.cast_eq_zero, sub_zero, Nat.sub_zero, mul_one,
          Finset.sum_empty, add_zero]
        rw [Nat.factorial_succ (m + 1), Nat.cast_mul]
        push_cast
        ring

/-- **First inclusion-exclusion formula for $|R(m, X)|$** (complement summation):
$|R(m, X)| = \sum_{S \subseteq [m+1] \setminus X} (-1)^{|S|} (m + 1 - |X \cup S|)!
\prod_{i=0}^{|X \cup S|-1} (x_{S,i} - i)$. -/
theorem card_exactDescentTopSet_eq_sum_compl (m : ℕ) (X : Finset (Fin (m + 1))) :
    ((exactDescentTopSet m X).card : ℤ) =
      ∑ S ∈ (Finset.univ \ X).powerset,
        (-1 : ℤ) ^ S.card * ((m + 1 - (X ∪ S).card).factorial : ℤ) *
          ∏ idx : Fin (X ∪ S).card,
            (((((X ∪ S).sort (· ≤ ·))[idx.val]'(by
                rw [Finset.length_sort]; exact idx.isLt)).val : ℤ) - (idx.val : ℤ)) := by
  rw [exactDescentTopSet_def, card_filter_eq_sum_compl_powerset]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [card_filter_subset_descentTopSet, mul_assoc]

/-- Order-embedding formulation of `card_exactDescentTopSet_eq_sum_compl`. -/
theorem card_exactDescentTopSet_eq_sum_compl_orderEmb (m : ℕ) (X : Finset (Fin (m + 1))) :
    ((exactDescentTopSet m X).card : ℤ) =
      ∑ S ∈ (Finset.univ \ X).powerset,
        (-1 : ℤ) ^ S.card * ((m + 1 - (X ∪ S).card).factorial : ℤ) *
          ∏ idx : Fin (X ∪ S).card,
            (((((X ∪ S).orderEmbOfFin rfl idx).val : ℤ)) - (idx.val : ℤ)) := by
  rw [card_exactDescentTopSet_eq_sum_compl]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg _ (Finset.prod_congr rfl fun idx _ ↦ ?_)
  rw [Finset.orderEmbOfFin_apply]
  rfl

/-! ### Gap Tuples, Hat-Factorials, and Deletion Inclusion-Exclusion -/

/-- The gap tuple $\alpha(J) = (x_1 - 1, x_2 - x_1, \dots, x_k - x_{k-1})$ of a sorted finset
$J \subseteq \mathrm{Fin}\ n$ (expressed in $0$-based coordinates as
$(x_0, x_1 - x_0, \dots, x_{k-1} - x_{k-2})$). -/
def gapTuple {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  let L := (J.sort (· ≤ ·)).map Fin.val
  List.zipWith (· - ·) L (0 :: L)

/-- Definitional expansion of `gapTuple` via `List.zipWith` on the sorted `Fin.val` list. -/
theorem gapTuple_def {n : ℕ} (J : Finset (Fin n)) :
    gapTuple J =
      List.zipWith (· - ·) ((J.sort (· ≤ ·)).map Fin.val)
        (0 :: (J.sort (· ≤ ·)).map Fin.val) := by rfl

/-- The gap tuple of the empty finset is the empty list. -/
@[simp, grind =]
theorem gapTuple_empty {n : ℕ} : gapTuple (∅ : Finset (Fin n)) = [] := by
  simp [gapTuple_def]

/-- The length of `gapTuple J` equals `J.card`. -/
@[simp, grind =]
theorem length_gapTuple {n : ℕ} (J : Finset (Fin n)) : (gapTuple J).length = J.card := by
  simp [gapTuple_def]

/-- The hat-factorial operator $\beta\hat{!} = (k + 1)^{\beta_1} k^{\beta_2} \cdots 2^{\beta_k}$
on a list $\beta = [\beta_1, \dots, \beta_k]$ of natural exponents. -/
def hatFactorial : List ℕ → ℕ
  | [] => 1
  | b :: bs => (bs.length + 2) ^ b * hatFactorial bs

/-- The hat-factorial of the empty tuple is $1$. -/
@[simp, grind =]
theorem hatFactorial_nil : hatFactorial [] = 1 := by rfl

/-- Step recurrence for `hatFactorial` on a non-empty list `b :: bs`. -/
@[simp, grind =]
theorem hatFactorial_cons (b : ℕ) (bs : List ℕ) :
    hatFactorial (b :: bs) = (bs.length + 2) ^ b * hatFactorial bs := by rfl

private lemma zipWith_sub_succ_list : ∀ (a : ℕ) (as : List ℕ),
    List.zipWith (· - ·) ((a :: as).map Nat.succ) (0 :: (a :: as).map Nat.succ) =
      (a + 1) :: List.zipWith (· - ·) (a :: as).tail (a :: (a :: as).tail)
  | a, [] => rfl
  | a, b :: bs => by
    simp only [List.map_cons, List.zipWith_cons_cons, Nat.sub_zero, Nat.succ_eq_add_one,
      Nat.add_sub_add_right, List.tail_cons]
    congr 2
    clear a
    induction bs generalizing b with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons, List.zipWith_cons_cons, Nat.succ_eq_add_one,
        Nat.add_sub_add_right]
      exact congrArg ((c - b) :: ·) (ih c)

private lemma gapTuple_insert_zero {m : ℕ} {J : Finset (Fin (m + 1))}
    (h0 : (0 : Fin (m + 1)) ∉ J) :
    gapTuple (insert 0 J) = 0 :: gapTuple J := by
  have hsort : (insert 0 J).sort (· ≤ ·) = 0 :: J.sort (· ≤ ·) :=
    Finset.sort_insert (· ≤ ·) (fun b _ ↦ Fin.zero_le b) h0
  rw [gapTuple_def, gapTuple_def, hsort]
  simp

private lemma hatFactorial_gapTuple_map_succ {m : ℕ} (J' : Finset (Fin (m + 1))) :
    hatFactorial (gapTuple (J'.map (Fin.succEmb (m + 1)))) =
      (J'.card + 1) * hatFactorial (gapTuple J') := by
  have hsort : (J'.map (Fin.succEmb (m + 1))).sort (· ≤ ·) = (J'.sort (· ≤ ·)).map Fin.succ := by
    rw [← Finset.map_sort (Fin.succEmb (m + 1)) J' (· ≤ ·) (· ≤ ·)
      (fun _ _ _ _ ↦ Fin.succ_le_succ_iff.symm)]
    rfl
  have hmap_val : ((J'.map (Fin.succEmb (m + 1))).sort (· ≤ ·)).map Fin.val =
      ((J'.sort (· ≤ ·)).map Fin.val).map Nat.succ := by
    rw [hsort, List.map_map, List.map_map]
    rfl
  rw [gapTuple_def, gapTuple_def, hmap_val]
  have hlen : ((J'.sort (· ≤ ·)).map Fin.val).length = J'.card := by simp
  rcases hL : (J'.sort (· ≤ ·)).map Fin.val with _ | ⟨a, as⟩
  · rw [hL] at hlen; simp [← hlen]
  · rw [hL] at hlen
    have hcard : J'.card = as.length + 1 := by simpa using hlen.symm
    have h1 := zipWith_sub_succ_list a as
    simp only [List.tail_cons] at h1
    have h2 : List.zipWith (· - ·) (a :: as) (0 :: a :: as) =
        a :: List.zipWith (· - ·) as (a :: as) := rfl
    rw [h1, h2, hatFactorial_cons, hatFactorial_cons, hcard]
    have hlen_zip : (List.zipWith (· - ·) as (a :: as)).length = as.length := by simp
    rw [hlen_zip, pow_succ']
    ring

/-- Exact count of permutations in `Perm (Fin (m + 1))` whose descent-top set is contained in $J$:
$|\{\sigma \in \mathfrak{S}_{m+1} \mid \mathcal{DT}(\sigma) \subseteq J\}| = \alpha(J)\hat{!}$. -/
theorem card_filter_descentTopSet_subset (m : ℕ) (J : Finset (Fin (m + 1))) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ.descentTopSet ⊆ J).card =
      hatFactorial (gapTuple J) := by
  classical
  induction m with
  | zero =>
    by_cases h0 : (0 : Fin 1) ∈ J
    · have hJ : J = {0} := by ext x; fin_cases x; simpa using h0
      subst hJ
      have h1 : insert (0 : Fin 1) ∅ = ({0} : Finset (Fin 1)) := rfl
      rw [← h1, gapTuple_insert_zero (Finset.notMem_empty 0)]
      simp [Finset.univ_unique]
    · have hJ : J = ∅ := by ext x; fin_cases x; simpa using h0
      subst hJ
      simp [Finset.univ_unique]
  | succ m ih =>
    suffices hno0 : ∀ K : Finset (Fin (m + 2)), (0 : Fin (m + 2)) ∉ K →
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) ↦ σ.descentTopSet ⊆ K).card =
          hatFactorial (gapTuple K) by
      by_cases h0 : (0 : Fin (m + 2)) ∈ J
      · have hins : J = insert 0 (J.erase 0) := (Finset.insert_erase h0).symm
        have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) ↦
            σ.descentTopSet ⊆ J) =
            Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 2)) ↦
              σ.descentTopSet ⊆ J.erase 0 := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h x hx ↦ Finset.mem_erase.mpr
            ⟨fun hx0 ↦ zero_not_mem_descentTopSet σ (hx0 ▸ hx), h hx⟩,
            fun h ↦ h.trans (Finset.erase_subset 0 J)⟩
        rw [hfilt, hno0 (J.erase 0) (Finset.notMem_erase 0 J)]
        conv_rhs => rw [hins, gapTuple_insert_zero (Finset.notMem_erase 0 J), hatFactorial_cons,
          pow_zero, one_mul]
      · exact hno0 J h0
    intro K h0
    let J' : Finset (Fin (m + 1)) := K.preimage Fin.succ (Fin.succ_injective (m + 1)).injOn
    have hK_eq : K = J'.map (Fin.succEmb (m + 1)) := by
      ext v
      refine Fin.cases ?_ (fun u ↦ ?_) v
      · simp [h0]
      · simp [J']
    rw [hK_eq, hatFactorial_gapTuple_map_succ, ← ih J']
    let eqv := insertValPermEquiv (0 : Fin (m + 2)) (Fin.succEmb (m + 1))
      (fun x ↦ Fin.succ_ne_zero x)
    rw [Finset.card_filter, Finset.card_filter, ← eqv.sum_comp, Fintype.sum_prod_type_right,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have heqv_rw : (∑ p : Fin (m + 2),
        if (eqv (p, τ)).descentTopSet ⊆ J'.map (Fin.succEmb (m + 1)) then 1 else 0) =
        ∑ p : Fin (m + 2),
          if (insertZeroPerm p τ).descentTopSet ⊆ J'.map (Fin.succEmb (m + 1)) then 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have happly : eqv (p, τ) = insertZeroPerm p τ :=
        insertValPermEquiv_apply (0 : Fin (m + 2)) (Fin.succEmb (m + 1))
          (fun x ↦ Fin.succ_ne_zero x) (p, τ)
      rw [happly]
    rw [heqv_rw, Fin.sum_univ_succ, descentTopSet_insertZeroPerm_zero]
    have h0_iff : (τ.descentTopSet.map (Fin.succEmb (m + 1)) ⊆
        J'.map (Fin.succEmb (m + 1))) ↔ τ.descentTopSet ⊆ J' :=
      Finset.map_subset_map
    rw [if_congr h0_iff rfl rfl]
    simp_rw [descentTopSet_insertZeroPerm_succ, Finset.insert_subset_iff, Finset.mem_map,
      Fin.coe_succEmb, Fin.succ_inj, exists_eq_right, Finset.map_subset_map]
    by_cases hsub : τ.descentTopSet ⊆ J'
    · simp only [hsub, and_true, ↓reduceIte, mul_one]
      have hcard_k : (∑ k : Fin (m + 1), if τ k ∈ J' then 1 else 0) = J'.card := by
        rw [Equiv.sum_comp τ (fun u : Fin (m + 1) ↦ if u ∈ J' then 1 else 0)]
        simp
      rw [hcard_k, add_comm]
    · simp [hsub]

/-- **Second inclusion-exclusion formula for $|R(m, X)|$** (subset deletion):
$|R(m, X)| = \sum_{J \subseteq X} (-1)^{|X \setminus J|} \alpha(J)\hat{!}$. -/
theorem card_exactDescentTopSet_eq_sum_powerset (m : ℕ) (X : Finset (Fin (m + 1))) :
    ((exactDescentTopSet m X).card : ℤ) =
      ∑ J ∈ X.powerset, (-1 : ℤ) ^ (X \ J).card * (hatFactorial (gapTuple J) : ℤ) := by
  rw [exactDescentTopSet_def, card_filter_eq_sum_powerset]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [card_filter_descentTopSet_subset]

end InclusionExclusion

/-! ### Explicit Cardinalities for $|X| \in \{1, 2, 3\}$ and Eulerian Monomial Coefficients -/

section ExplicitSmallSets

private lemma powerset_singleton_eq {α : Type*} [DecidableEq α] (x : α) :
    ({x} : Finset α).powerset = {∅, {x}} := by
  ext S
  simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
    Finset.mem_singleton]

private lemma sort_pair_of_lt {n : ℕ} {x₁ x₂ : Fin n} (h₁₂ : x₁ < x₂) :
    ({x₁, x₂} : Finset (Fin n)).sort (· ≤ ·) = [x₁, x₂] := by
  rw [Finset.sort_insert (· ≤ ·) (fun b hb ↦ Finset.mem_singleton.mp hb ▸ h₁₂.le)
      (by simp [h₁₂.ne]),
    Finset.sort_singleton]

private lemma sort_triple_of_lt {n : ℕ} {x₁ x₂ x₃ : Fin n} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) :
    ({x₁, x₂, x₃} : Finset (Fin n)).sort (· ≤ ·) = [x₁, x₂, x₃] := by
  have h₁₃ : x₁ < x₃ := lt_trans h₁₂ h₂₃
  rw [Finset.sort_insert (· ≤ ·)
      (fun b hb ↦ by
        rcases Finset.mem_insert.mp hb with rfl | hb2
        · exact h₁₂.le
        · exact Finset.mem_singleton.mp hb2 ▸ h₁₃.le)
      (by simp [h₁₂.ne, h₁₃.ne]),
    sort_pair_of_lt h₂₃]

private lemma hatFactorial_gapTuple_singleton {n : ℕ} (x₁ : Fin n) :
    hatFactorial (gapTuple {x₁}) = 2 ^ x₁.val := by
  simp [gapTuple_def, Finset.sort_singleton]

private lemma hatFactorial_gapTuple_pair {n : ℕ} {x₁ x₂ : Fin n} (h₁₂ : x₁ < x₂) :
    hatFactorial (gapTuple {x₁, x₂}) = 3 ^ x₁.val * 2 ^ (x₂.val - x₁.val) := by
  simp [gapTuple_def, sort_pair_of_lt h₁₂]

private lemma hatFactorial_gapTuple_triple {n : ℕ} {x₁ x₂ x₃ : Fin n} (h₁₂ : x₁ < x₂)
    (h₂₃ : x₂ < x₃) :
    hatFactorial (gapTuple {x₁, x₂, x₃}) =
      4 ^ x₁.val * 3 ^ (x₂.val - x₁.val) * 2 ^ (x₃.val - x₂.val) := by
  simp [gapTuple_def, sort_triple_of_lt h₁₂ h₂₃, mul_assoc]

/-- For any singleton $X = \{x_1\} \subseteq \mathrm{Fin}\ (n + 1)$,
$|R(n, \{x_1\})| = 2^{x_1} - 1$ in $\mathbb{Z}$. -/
theorem card_exactDescentTopSet_singleton (n : ℕ) (x₁ : Fin (n + 1)) :
    ((exactDescentTopSet n {x₁}).card : ℤ) = 2 ^ x₁.val - 1 := by
  rw [card_exactDescentTopSet_eq_sum_powerset, powerset_singleton_eq,
    Finset.sum_pair (Finset.singleton_ne_empty x₁).symm]
  simp [hatFactorial_gapTuple_singleton]
  ring

/-- Natural-number form of `card_exactDescentTopSet_singleton`:
$|R(n, \{x_1\})| = 2^{x_1} - 1$. -/
theorem card_exactDescentTopSet_singleton_nat (n : ℕ) (x₁ : Fin (n + 1)) :
    (exactDescentTopSet n {x₁}).card = 2 ^ x₁.val - 1 := by
  have h := card_exactDescentTopSet_singleton n x₁
  have hge : 1 ≤ 2 ^ x₁.val := Nat.one_le_pow x₁.val 2 (by omega)
  have hcast : ((2 ^ x₁.val - 1 : ℕ) : ℤ) = (2 : ℤ) ^ x₁.val - 1 := by
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact Nat.cast_injective (R := ℤ) (h.trans hcast.symm)

/-- For any ordered pair $X = \{x_1 < x_2\} \subseteq \mathrm{Fin}\ (n + 1)$,
$|R(n, \{x_1, x_2\})| = 3^{x_1} 2^{x_2 - x_1} - (2^{x_1} + 2^{x_2}) + 1$. -/
theorem card_exactDescentTopSet_pair (n : ℕ) {x₁ x₂ : Fin (n + 1)} (h₁₂ : x₁ < x₂) :
    ((exactDescentTopSet n {x₁, x₂}).card : ℤ) =
      3 ^ x₁.val * 2 ^ (x₂.val - x₁.val) - (2 ^ x₁.val + 2 ^ x₂.val) + 1 := by
  rw [card_exactDescentTopSet_eq_sum_powerset]
  have hdisj : Disjoint ({x₂} : Finset (Fin (n + 1))).powerset
      (({x₂} : Finset (Fin (n + 1))).powerset.image (insert x₁)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS2 with ⟨U, _, rfl⟩
    have hx := Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x₁ U)
    exact h₁₂.ne (Finset.mem_singleton.mp hx)
  have hinj : Set.InjOn (insert x₁)
      (({x₂} : Finset (Fin (n + 1))).powerset : Set (Finset (Fin (n + 1)))) := by
    intro U₁ hU₁ U₂ hU₂ heq
    have ha₁ : x₁ ∉ U₁ := fun h ↦
      h₁₂.ne (Finset.mem_singleton.mp (Finset.mem_powerset.mp hU₁ h))
    have ha₂ : x₁ ∉ U₂ := fun h ↦
      h₁₂.ne (Finset.mem_singleton.mp (Finset.mem_powerset.mp hU₂ h))
    rw [← Finset.erase_insert ha₁, heq, Finset.erase_insert ha₂]
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
    powerset_singleton_eq, Finset.sum_pair (Finset.singleton_ne_empty x₂).symm,
    Finset.sum_pair (Finset.singleton_ne_empty x₂).symm]
  have hs0 : ({x₁, x₂} \ ∅ : Finset (Fin (n + 1))).card = 2 := by
    simp [Finset.card_pair h₁₂.ne]
  have hs2 : ({x₁, x₂} \ {x₂} : Finset (Fin (n + 1))).card = 1 := by
    have : ({x₁, x₂} \ {x₂} : Finset (Fin (n + 1))) = {x₁} := by
      ext z; simp [h₁₂.ne]
    rw [this, Finset.card_singleton]
  have hs1 : ({x₁, x₂} \ insert x₁ ∅ : Finset (Fin (n + 1))).card = 1 := by
    have : ({x₁, x₂} \ insert x₁ ∅ : Finset (Fin (n + 1))) = {x₂} := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        or_false]
      exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne, fun hz ↦ ⟨Or.inr hz, hz ▸ h₁₂.ne.symm⟩⟩
    rw [this, Finset.card_singleton]
  have hs12 : ({x₁, x₂} \ insert x₁ {x₂} : Finset (Fin (n + 1))).card = 0 := by simp
  rw [hs0, hs2, hs1, hs12, Finset.insert_empty]
  simp only [pow_zero, pow_one, even_two, Even.neg_one_pow, one_mul,
    gapTuple_empty, hatFactorial_nil, Nat.cast_one, hatFactorial_gapTuple_singleton,
    hatFactorial_gapTuple_pair h₁₂]
  push_cast
  ring

/-- For any ordered triple $X = \{x_1 < x_2 < x_3\} \subseteq \mathrm{Fin}\ (n + 1)$,
$|R(n, \{x_1, x_2, x_3\})| = 4^{x_1} 3^{x_2 - x_1} 2^{x_3 - x_2}
- (3^{x_1} 2^{x_2 - x_1} + 3^{x_2} 2^{x_3 - x_2} + 3^{x_1} 2^{x_3 - x_1})
+ (2^{x_1} + 2^{x_2} + 2^{x_3}) - 1$. -/
theorem card_exactDescentTopSet_triple (n : ℕ) {x₁ x₂ x₃ : Fin (n + 1)} (h₁₂ : x₁ < x₂)
    (h₂₃ : x₂ < x₃) :
    ((exactDescentTopSet n {x₁, x₂, x₃}).card : ℤ) =
      4 ^ x₁.val * 3 ^ (x₂.val - x₁.val) * 2 ^ (x₃.val - x₂.val) -
        (3 ^ x₁.val * 2 ^ (x₂.val - x₁.val) + 3 ^ x₂.val * 2 ^ (x₃.val - x₂.val) +
          3 ^ x₁.val * 2 ^ (x₃.val - x₁.val)) +
        (2 ^ x₁.val + 2 ^ x₂.val + 2 ^ x₃.val) - 1 := by
  have h₁₃ : x₁ < x₃ := lt_trans h₁₂ h₂₃
  have hx₁_not : x₁ ∉ ({x₂, x₃} : Finset (Fin (n + 1))) := by simp [h₁₂.ne, h₁₃.ne]
  have hx₂_not : x₂ ∉ ({x₃} : Finset (Fin (n + 1))) := by simp [h₂₃.ne]
  rw [card_exactDescentTopSet_eq_sum_powerset]
  have hpow2 : ({x₂, x₃} : Finset (Fin (n + 1))).powerset =
      {∅, {x₃}, {x₂}, {x₂, x₃}} := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases h2 : x₂ ∈ S <;> by_cases h3 : x₃ ∈ S
      · right; right; right; ext z
        refine ⟨fun hz ↦ h hz, fun hz ↦ ?_⟩
        rcases Finset.mem_insert.mp hz with rfl | hz3
        · exact h2
        · exact Finset.mem_singleton.mp hz3 ▸ h3
      · right; right; left; ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ Finset.mem_singleton.mp hz ▸ h2⟩
        rcases Finset.mem_insert.mp (h hz) with rfl | hz3
        · exact Finset.mem_singleton_self _
        · exact absurd (Finset.mem_singleton.mp hz3 ▸ hz) h3
      · right; left; ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ Finset.mem_singleton.mp hz ▸ h3⟩
        rcases Finset.mem_insert.mp (h hz) with rfl | hz3
        · exact absurd hz h2
        · exact hz3
      · left; ext z
        simp only [Finset.notMem_empty, iff_false]
        intro hz
        rcases Finset.mem_insert.mp (h hz) with rfl | hz3
        · exact h2 hz
        · exact h3 (Finset.mem_singleton.mp hz3 ▸ hz)
    · rintro (rfl | rfl | rfl | rfl)
      · exact Finset.empty_subset _
      · intro z hz; simp [Finset.mem_singleton.mp hz]
      · intro z hz; simp [Finset.mem_singleton.mp hz]
      · exact Finset.Subset.rfl
  have hdisj : Disjoint ({x₂, x₃} : Finset (Fin (n + 1))).powerset
      (({x₂, x₃} : Finset (Fin (n + 1))).powerset.image (insert x₁)) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS2 with ⟨U, _, rfl⟩
    exact hx₁_not (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x₁ U))
  have hinj : Set.InjOn (insert x₁)
      (({x₂, x₃} : Finset (Fin (n + 1))).powerset : Set (Finset (Fin (n + 1)))) := by
    intro U₁ hU₁ U₂ hU₂ heq
    have ha₁ : x₁ ∉ U₁ := fun h ↦ hx₁_not (Finset.mem_powerset.mp hU₁ h)
    have ha₂ : x₁ ∉ U₂ := fun h ↦ hx₁_not (Finset.mem_powerset.mp hU₂ h)
    rw [← Finset.erase_insert ha₁, heq, Finset.erase_insert ha₂]
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj, hpow2]
  have hne_0 : (∅ : Finset (Fin (n + 1))) ∉
      ({({x₃} : Finset _), {x₂}, {x₂, x₃}} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty x₃).symm, (Finset.singleton_ne_empty x₂).symm,
      (Finset.insert_ne_empty x₂ {x₃}).symm⟩
  have hne_3 : ({x₃} : Finset (Fin (n + 1))) ∉ ({{x₂}, {x₂, x₃}} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ h₂₃.ne' (Finset.singleton_injective h), fun h ↦ ?_⟩
    have : x₂ ∈ ({x₃} : Finset _) := h.symm ▸ Finset.mem_insert_self x₂ _
    exact h₂₃.ne (Finset.mem_singleton.mp this)
  have hne_2 : ({x₂} : Finset (Fin (n + 1))) ≠ {x₂, x₃} := by
    intro h
    have : x₃ ∈ ({x₂} : Finset _) :=
      h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₃)
    exact h₂₃.ne' (Finset.mem_singleton.mp this)
  rw [Finset.sum_insert hne_0, Finset.sum_insert hne_3, Finset.sum_pair hne_2,
    Finset.sum_insert hne_0, Finset.sum_insert hne_3, Finset.sum_pair hne_2]
  have hc3 : ({x₁, x₂, x₃} : Finset (Fin (n + 1))).card = 3 := by
    rw [Finset.card_insert_of_notMem hx₁_not, Finset.card_insert_of_notMem hx₂_not,
      Finset.card_singleton]
  have hsdiff : ∀ J ⊆ ({x₁, x₂, x₃} : Finset (Fin (n + 1))),
      ({x₁, x₂, x₃} \ J).card = 3 - J.card := fun J hJ ↦ by
    rw [Finset.card_sdiff_of_subset hJ, hc3]
  have hc_x1x2 : ({x₁, x₂} : Finset (Fin (n + 1))).card = 2 := Finset.card_pair h₁₂.ne
  have hc_x2x3 : ({x₂, x₃} : Finset (Fin (n + 1))).card = 2 := Finset.card_pair h₂₃.ne
  have hc_x1x3 : ({x₁, x₃} : Finset (Fin (n + 1))).card = 2 := Finset.card_pair h₁₃.ne
  simp only [Finset.insert_empty]
  rw [hsdiff ∅ (Finset.empty_subset _),
    hsdiff {x₃} (by intro z hz; simp [Finset.mem_singleton.mp hz]),
    hsdiff {x₂} (by intro z hz; simp [Finset.mem_singleton.mp hz]),
    hsdiff {x₂, x₃} (Finset.subset_insert x₁ _),
    hsdiff {x₁} (by intro z hz; simp [Finset.mem_singleton.mp hz]),
    hsdiff {x₁, x₃} (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz3
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz3)),
    hsdiff {x₁, x₂} (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mp hz2 ▸ Finset.mem_insert_self _ _)),
    hsdiff {x₁, x₂, x₃} Finset.Subset.rfl,
    Finset.card_empty, Finset.card_singleton, Finset.card_singleton, Finset.card_singleton,
    hc_x2x3, hc_x1x3, hc_x1x2, hc3,
    gapTuple_empty, hatFactorial_nil,
    hatFactorial_gapTuple_singleton x₁, hatFactorial_gapTuple_singleton x₂,
    hatFactorial_gapTuple_singleton x₃,
    hatFactorial_gapTuple_pair h₁₂, hatFactorial_gapTuple_pair h₂₃,
    hatFactorial_gapTuple_pair h₁₃, hatFactorial_gapTuple_triple h₁₂ h₂₃]
  push_cast
  ring

/-- Multiaffinity vanishing of coefficients: `(eulerianMultivariate n).coeff α = 0` whenever some
variable has exponent at least $2$ in $\alpha$. -/
@[simp]
theorem coeff_eulerianMultivariate_of_two_le (n : ℕ) {α : Fin n →₀ ℕ}
    (hα : ∃ i, 2 ≤ α i) : (eulerianMultivariate n).coeff α = 0 := by
  rcases hα with ⟨i, hi⟩
  by_contra hne
  have hle := (MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr hne)).trans
    (degreeOf_eulerianMultivariate_le_one n i)
  omega

/-- Linear monomial coefficient of `eulerianMultivariate n`: the coefficient of $X_i$ equals
$2^{i+1} - 1$ (in $0$-based coordinates `i : Fin n`). -/
theorem coeff_eulerianMultivariate_single (n : ℕ) (i : Fin n) :
    (eulerianMultivariate n).coeff (Finsupp.single i 1) = (2 : ℝ) ^ (i.val + 1) - 1 := by
  have hind := coeff_eulerianMultivariate_indicator n {i}
  rw [Finset.sum_singleton, Finset.map_singleton, Fin.coe_succEmb] at hind
  have hcard := congrArg (Int.cast (R := ℝ)) (card_exactDescentTopSet_singleton n i.succ)
  simp only [Int.cast_natCast, Fin.val_succ] at hcard
  rw [hind, hcard]
  push_cast
  rfl

/-- Quadratic squarefree monomial coefficient of `eulerianMultivariate n` for `i < j`. -/
theorem coeff_eulerianMultivariate_pair (n : ℕ) {i j : Fin n} (hij : i < j) :
    (eulerianMultivariate n).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      (3 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val - i.val) -
        ((2 : ℝ) ^ (i.val + 1) + (2 : ℝ) ^ (j.val + 1)) + 1 := by
  have hind := coeff_eulerianMultivariate_indicator n {i, j}
  have hmap : ({i, j} : Finset (Fin n)).map (Fin.succEmb n) = {i.succ, j.succ} := by simp
  rw [Finset.sum_pair hij.ne, hmap] at hind
  have hcard := congrArg (Int.cast (R := ℝ))
    (card_exactDescentTopSet_pair n (Fin.succ_lt_succ_iff.mpr hij))
  simp only [Int.cast_natCast, Fin.val_succ, Nat.add_sub_add_right] at hcard
  rw [hind, hcard]
  push_cast
  rfl

/-- Cubic squarefree monomial coefficient of `eulerianMultivariate n` for `i < j < k`. -/
theorem coeff_eulerianMultivariate_triple (n : ℕ) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    (eulerianMultivariate n).coeff
        (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) =
      (4 : ℝ) ^ (i.val + 1) * (3 : ℝ) ^ (j.val - i.val) * (2 : ℝ) ^ (k.val - j.val) -
        ((3 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (j.val - i.val) +
          (3 : ℝ) ^ (j.val + 1) * (2 : ℝ) ^ (k.val - j.val) +
          (3 : ℝ) ^ (i.val + 1) * (2 : ℝ) ^ (k.val - i.val)) +
        ((2 : ℝ) ^ (i.val + 1) + (2 : ℝ) ^ (j.val + 1) + (2 : ℝ) ^ (k.val + 1)) - 1 := by
  have hik : i < k := lt_trans hij hjk
  have hi_not : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij.ne, hik.ne]
  have hind := coeff_eulerianMultivariate_indicator n {i, j, k}
  have hmap : ({i, j, k} : Finset (Fin n)).map (Fin.succEmb n) = {i.succ, j.succ, k.succ} := by
    simp
  rw [Finset.sum_insert hi_not, Finset.sum_pair hjk.ne, ← add_assoc, hmap] at hind
  have hcard := congrArg (Int.cast (R := ℝ))
    (card_exactDescentTopSet_triple n (Fin.succ_lt_succ_iff.mpr hij)
      (Fin.succ_lt_succ_iff.mpr hjk))
  simp only [Int.cast_natCast, Fin.val_succ, Nat.add_sub_add_right] at hcard
  rw [hind, hcard]
  push_cast
  rfl

end ExplicitSmallSets

end Papers.arxiv_2507_18434
