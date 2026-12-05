module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.PipeOrganSigma

import Mathlib.Tactic.FinCases

/-!
# Cone Lower Bounds and Maximizing Spine Permutations for $\sigma$-Irregularity

This module formalizes under standard Lean axioms the lower-bound cone inequalities on
`subsetConeCoeff` and proves that the explicit permutations `sigmaMaxPerm3`, `sigmaMaxPerm4`,
`sigmaMaxPerm5`, and `sigmaMaxPerm6` universally maximize
`(caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity` over all spine permutations
`π : Equiv.Perm (Fin r)` for every non-decreasing spine-degree sequence `d : Fin r → ℕ` with
`2 ≤ d 0` and `r ∈ {3, 4, 5, 6}`.

## Main declarations

- **Maximizing spine permutations (`r = 3, 4, 5, 6`)**:
  `sigmaMaxPerm3`, `sigmaMaxPerm3_apply`, `sigmaMaxPerm3_coe_eq`,
  `sigmaMaxPerm4`, `sigmaMaxPerm4_apply`, `sigmaMaxPerm4_coe_eq`,
  `sigmaMaxPerm5`, `sigmaMaxPerm5_apply`, `sigmaMaxPerm5_coe_eq`,
  `sigmaMaxPerm6`, `sigmaMaxPerm6_apply`, `sigmaMaxPerm6_coe_eq`.
- **Universal spine-permutation maximization (`r = 3, 4, 5, 6`)**:
  `sigmaIrregularity_le_sigmaMaxPerm3`, `sigmaIrregularity_le_sigmaMaxPerm4`,
  `sigmaIrregularity_le_sigmaMaxPerm5`, `sigmaIrregularity_le_sigmaMaxPerm6`.

## Source correspondence

Corresponds to Section 3.2 (`main.tex` L464–659), establishing the
universal spine-permutation maxima underlying the $\sigma_{\max}$ branches of Lemmas 3.7–3.8 and
Hypothesizes 2–3.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### 1. Lower-Bound Cone Inequalities on Path Subsets -/

section ConeLowerBounds

private lemma subsetConeCoeff_univ_ge {r : ℕ} (hr : 2 ≤ r) (A : Finset (Fin r)) :
    2 * #A - min 2 #A ≤ subsetConeCoeff r A Finset.univ := by
  let E : Finset (Fin r) := {⟨0, by omega⟩, ⟨r - 1, by omega⟩}
  have hdeg_pt : ∀ u ∈ A, 2 ≤ pathDegIn r Finset.univ u + (if u ∈ E then 1 else 0) := by
    intro u _
    have hu := u.isLt
    by_cases huE : u ∈ E
    · have hw : ∃ w : Fin r, (SimpleGraph.pathGraph r).Adj u w := by
        by_cases h0 : u.val = 0
        · exact ⟨⟨1, by omega⟩, SimpleGraph.pathGraph_adj.mpr (Or.inl (by simp [h0]))⟩
        · exact ⟨⟨u.val - 1, by omega⟩, SimpleGraph.pathGraph_adj.mpr (Or.inr (by simp; omega))⟩
      obtain ⟨w, hw⟩ := hw
      have hpos : 1 ≤ pathDegIn r Finset.univ u := by
        rw [pathDegIn_def]
        exact Finset.one_le_card.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      simp only [huE, ↓reduceIte]; omega
    · have h0 : u.val ≠ 0 := fun h ↦ huE (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have hr' : u.val ≠ r - 1 := fun h ↦
        huE (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h)))
      let w1 : Fin r := ⟨u.val - 1, by omega⟩
      let w2 : Fin r := ⟨u.val + 1, by omega⟩
      have hne : w1 ≠ w2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [w1, w2] at hv; omega
      have hge2 : 2 ≤ pathDegIn r Finset.univ u := by
        rw [pathDegIn_def, ← Finset.card_pair hne]
        refine Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨?_,
          Finset.singleton_subset_iff.mpr ?_⟩) <;>
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.pathGraph_adj.mpr ?_⟩
        · exact Or.inr (by dsimp [w1]; omega)
        · exact Or.inl (by dsimp [w2])
      omega
  have hsum : 2 * #A ≤
      (∑ u ∈ A, pathDegIn r Finset.univ u) + ∑ u ∈ A, (if u ∈ E then 1 else 0) :=
    calc 2 * #A = ∑ _u ∈ A, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ A, (pathDegIn r Finset.univ u + if u ∈ E then 1 else 0) :=
        Finset.sum_le_sum hdeg_pt
      _ = _ := Finset.sum_add_distrib
  have hAE : ∑ u ∈ A, (if u ∈ E then 1 else 0) = #(A ∩ E) := by
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
  have hmin : #(A ∩ E) ≤ min 2 #A :=
    le_min ((Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two)
      (Finset.card_le_card Finset.inter_subset_left)
  rw [subsetConeCoeff_eq_sum_pathDegIn (by omega) A Finset.univ]; omega

private lemma subsetConeCoeff_erase_ge {r : ℕ} (hr : 2 ≤ r) (A : Finset (Fin r)) (v : Fin r) :
    2 * #A - min 2 #A - 2 ≤ subsetConeCoeff r A (Finset.univ.erase v) := by
  have hpt : ∀ u ∈ A, pathDegIn r Finset.univ u ≤
      pathDegIn r (Finset.univ.erase v) u +
        (if (SimpleGraph.pathGraph r).Adj v u then 1 else 0) := fun u _ ↦ by
    rw [pathDegIn_def, pathDegIn_def]
    have heq : (Finset.univ.erase v).filter (fun w ↦ (SimpleGraph.pathGraph r).Adj u w) =
        (Finset.univ.filter (fun w ↦ (SimpleGraph.pathGraph r).Adj u w)).erase v := by
      ext w; simp [and_comm]
    rw [heq]
    by_cases hvu : (SimpleGraph.pathGraph r).Adj v u
    · have huv : v ∈ Finset.univ.filter fun w ↦ (SimpleGraph.pathGraph r).Adj u w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu.symm⟩
      simp [hvu, Finset.card_erase_add_one huv]
    · have huv : v ∉ Finset.univ.filter fun w ↦ (SimpleGraph.pathGraph r).Adj u w := fun h ↦
        hvu (Finset.mem_filter.mp h).2.symm
      simp [hvu, Finset.erase_eq_of_notMem huv]
  have hsum : ∑ u ∈ A, pathDegIn r Finset.univ u ≤
      (∑ u ∈ A, pathDegIn r (Finset.univ.erase v) u) +
        ∑ u ∈ A, (if (SimpleGraph.pathGraph r).Adj v u then 1 else 0) :=
    (Finset.sum_le_sum hpt).trans_eq Finset.sum_add_distrib
  have hrem : ∑ u ∈ A, (if (SimpleGraph.pathGraph r).Adj v u then 1 else 0) ≤ 2 := by
    rw [Finset.sum_boole, Nat.cast_id, ← pathDegIn_def]; exact pathDegIn_le_two r A v
  have huniv := subsetConeCoeff_univ_ge hr A
  rw [subsetConeCoeff_eq_sum_pathDegIn (by omega) A Finset.univ] at huniv
  rw [subsetConeCoeff_eq_sum_pathDegIn (by omega) A (Finset.univ.erase v)]; omega

private lemma subsetConeCoeff_erase_pair_pos {r : ℕ} (hr : 4 ≤ r) (v : Fin r)
    {A : Finset (Fin r)} (hA_card : #A = 2) :
    1 ≤ subsetConeCoeff r A (Finset.univ.erase v) := by
  by_contra h0
  have hzero : subsetConeCoeff r A (Finset.univ.erase v) = 0 := by omega
  rw [subsetConeCoeff_eq_sum_pathDegIn (by omega) A (Finset.univ.erase v),
    Finset.sum_eq_zero_iff] at hzero
  have hno : ∀ u ∈ A, ∀ w : Fin r, w ≠ v → ¬ (SimpleGraph.pathGraph r).Adj u w := by
    intro u hu w hwv hadj
    have hd := hzero u hu
    rw [pathDegIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hd
    exact hd w (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩, hadj⟩)
  have hbd : ∀ u ∈ A, u.val = 0 ∨ u.val = r - 1 := fun u hu ↦ by
    by_contra hmid
    have hu_lt := u.isLt
    let u1 : Fin r := ⟨u.val - 1, by omega⟩
    let u2 : Fin r := ⟨u.val + 1, by omega⟩
    have h1 : u1 = v := by_contra fun h1ne ↦
      hno u hu u1 h1ne (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [u1]; omega)))
    have h2 : u2 = v := by_contra fun h2ne ↦
      hno u hu u2 h2ne (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [u2])))
    have heq := congrArg Fin.val (h1.trans h2.symm); dsimp [u1, u2] at heq; omega
  have hsubE : A ⊆ ({⟨0, by omega⟩, ⟨r - 1, by omega⟩} : Finset (Fin r)) := fun u hu ↦ by
    rcases hbd u hu with h0' | hr'
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0'))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext hr'))
  have h0_mem : (⟨0, by omega⟩ : Fin r) ∈ A := by
    by_contra h0n
    have hsub1 : A ⊆ ({⟨r - 1, by omega⟩} : Finset (Fin r)) := fun u hu ↦ by
      rcases Finset.mem_insert.mp (hsubE hu) with hm' | hm'
      · exact False.elim (h0n (hm' ▸ hu))
      · exact hm'
    have hle1 := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _); omega
  have hr_mem : (⟨r - 1, by omega⟩ : Fin r) ∈ A := by
    by_contra hrn
    have hsub1 : A ⊆ ({⟨0, by omega⟩} : Finset (Fin r)) := fun u hu ↦ by
      rcases Finset.mem_insert.mp (hsubE hu) with hm' | hm'
      · exact Finset.mem_singleton.mpr hm'
      · rw [Finset.mem_singleton] at hm'; exact False.elim (hrn (hm' ▸ hu))
    have hle1 := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _); omega
  have hv1 : (⟨1, by omega⟩ : Fin r) = v := by_contra fun h1ne ↦
    hno ⟨0, by omega⟩ h0_mem ⟨1, by omega⟩ h1ne (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  have hv2 : (⟨r - 2, by omega⟩ : Fin r) = v := by_contra fun h2ne ↦
    hno ⟨r - 1, by omega⟩ hr_mem ⟨r - 2, by omega⟩ h2ne
      (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp; omega)))
  have heq := congrArg Fin.val (hv1.trans hv2.symm); dsimp at heq; omega

private lemma two_mul_pathEdgeCount_erase_two_ge {r : ℕ} (hr : 2 ≤ r) (B : Finset (Fin r)) :
    2 * ((r - 1) - 2 * #(Finset.univ \ B)) ≤ subsetConeCoeff r B B := by
  rw [subsetConeCoeff_self]; refine Nat.mul_le_mul_left 2 ?_
  let T := Finset.univ.filter fun i : Fin (r - 1) ↦
    (⟨i.val, by omega⟩ : Fin r) ∈ B ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ B
  let M := Finset.univ \ T
  let M₁ := Finset.univ.filter fun i : Fin (r - 1) ↦ (⟨i.val, by omega⟩ : Fin r) ∈ Finset.univ \ B
  let M₂ :=
    Finset.univ.filter fun i : Fin (r - 1) ↦ (⟨i.val + 1, by omega⟩ : Fin r) ∈ Finset.univ \ B
  have hM_sub : M ⊆ M₁ ∪ M₂ := fun i hi ↦ by
    have hnot : ¬ ((⟨i.val, by omega⟩ : Fin r) ∈ B ∧ (⟨i.val + 1, by omega⟩ : Fin r) ∈ B) := by
      intro h; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩)
  have hM₁_le : #M₁ ≤ #(Finset.univ \ B) := Finset.card_le_card_of_injOn
    (fun i ↦ ⟨i.val, by omega⟩) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; exact hv))
  have hM₂_le : #M₂ ≤ #(Finset.univ \ B) := Finset.card_le_card_of_injOn
    (fun i ↦ ⟨i.val + 1, by omega⟩) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
  have hM_le : #M ≤ 2 * #(Finset.univ \ B) :=
    (Finset.card_le_card hM_sub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hT_eq : pathEdgeCount r B = #T := by rw [pathEdgeCount_def, Finset.sum_boole, Nat.cast_id]
  have hsum : #M + #T = r - 1 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
  omega

private lemma subsetConeCoeff_six_three_four_pos {A B : Finset (Fin 6)}
    (hA : #A = 3) (hB : #B = 4) : 1 ≤ subsetConeCoeff 6 A B := by
  let C := Finset.univ \ B
  have hC_card : #C = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hB]
  by_contra h0
  have hzero : subsetConeCoeff 6 A B = 0 := by omega
  rw [subsetConeCoeff_eq_sum_pathDegIn (by decide) A B, Finset.sum_eq_zero_iff] at hzero
  have htoC : ∀ u ∈ A, ∀ w : Fin 6, (SimpleGraph.pathGraph 6).Adj u w → w ∈ C := by
    intro u hu w hadj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwB ↦ ?_⟩
    have hd := hzero u hu
    rw [pathDegIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hd
    exact hd w (Finset.mem_filter.mpr ⟨hwB, hadj⟩)
  have hmid : ∃ u ∈ A, ¬ (u.val = 0 ∨ u.val = 5) := by
    by_contra hno; push Not at hno
    have hsub : A ⊆ ({0, 5} : Finset (Fin 6)) := fun u hu ↦ by
      rcases hno u hu with h0' | h5'
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0'))
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h5'))
    have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  obtain ⟨u, huA, hu05⟩ := hmid
  have hu_lt := u.isLt
  let u1 : Fin 6 := ⟨u.val - 1, by omega⟩
  let u2 : Fin 6 := ⟨u.val + 1, by omega⟩
  have hu1_C : u1 ∈ C :=
    htoC u huA u1 (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [u1]; omega)))
  have hu2_C : u2 ∈ C :=
    htoC u huA u2 (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [u2])))
  have hne : u1 ≠ u2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [u1, u2] at hv; omega
  have hC_eq : C = {u1, u2} := by
    symm
    refine Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hu1_C, Finset.singleton_subset_iff.mpr hu2_C⟩) ?_
    rw [Finset.card_pair hne, hC_card]
  have h05 : A.erase u ⊆ ({0, 5} : Finset (Fin 6)) := fun w hw ↦ by
    have hwA := Finset.mem_of_mem_erase hw
    have hwu := (Finset.mem_erase.mp hw).1
    by_contra hnot
    have hw0 : w.val ≠ 0 := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
    have hw5 : w.val ≠ 5 := fun h ↦
      hnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h)))
    have hw_lt := w.isLt
    let w1 : Fin 6 := ⟨w.val - 1, by omega⟩
    let w2 : Fin 6 := ⟨w.val + 1, by omega⟩
    have hw1_C : w1 ∈ ({u1, u2} : Finset (Fin 6)) :=
      hC_eq ▸ htoC w hwA w1 (SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp [w1]; omega)))
    have hw2_C : w2 ∈ ({u1, u2} : Finset (Fin 6)) :=
      hC_eq ▸ htoC w hwA w2 (SimpleGraph.pathGraph_adj.mpr (Or.inl (by dsimp [w2])))
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, w1, w2, u1, u2]
      at hw1_C hw2_C
    exact hwu (Fin.ext (by omega))
  have hcard_erase : #(A.erase u) = 2 := by rw [Finset.card_erase_of_mem huA, hA]
  have h0_mem : (0 : Fin 6) ∈ A := by
    by_contra h0n
    have hsub1 : A.erase u ⊆ ({5} : Finset (Fin 6)) := fun w hw ↦ by
      rcases Finset.mem_insert.mp (h05 hw) with rfl | h5'
      · exact False.elim (h0n (Finset.mem_of_mem_erase hw))
      · exact h5'
    have hle1 := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _); omega
  have h5_mem : (5 : Fin 6) ∈ A := by
    by_contra h5n
    have hsub1 : A.erase u ⊆ ({0} : Finset (Fin 6)) := fun w hw ↦ by
      rcases Finset.mem_insert.mp (h05 hw) with h0' | h5'
      · exact Finset.mem_singleton.mpr h0'
      · rw [Finset.mem_singleton] at h5'
        exact False.elim (h5n (h5' ▸ Finset.mem_of_mem_erase hw))
    have hle1 := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _); omega
  have h1_C : (1 : Fin 6) ∈ ({u1, u2} : Finset (Fin 6)) :=
    hC_eq ▸ htoC 0 h0_mem 1 (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
  have h4_C : (4 : Fin 6) ∈ ({u1, u2} : Finset (Fin 6)) :=
    hC_eq ▸ htoC 5 h5_mem 4 (SimpleGraph.pathGraph_adj.mpr (Or.inr rfl))
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, u1, u2] at h1_C h4_C; omega

private lemma eq_erase_of_card_sub_one {r : ℕ} {B : Finset (Fin r)} (hB : #B = r - 1)
    (hr : 1 ≤ r) : ∃ v : Fin r, B = Finset.univ.erase v := by
  have hcard : #(Finset.univ \ B) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hB]
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  refine ⟨v, ?_⟩
  ext w; constructor
  · intro hw
    exact Finset.mem_erase.mpr ⟨fun hweq ↦
      (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)).2 (hweq ▸ hw), Finset.mem_univ _⟩
  · intro hw
    by_contra hwB
    exact (Finset.mem_erase.mp hw).1 (Finset.mem_singleton.mp
      (hv ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwB⟩))

end ConeLowerBounds

/-! ### 2. Maximizing Permutations (`r = 3, 4, 5, 6`) -/

section SigmaMaxPermutations

/-- Spine permutation maximizing $\sigma$-irregularity for `r = 3`: `(d_1, d_0, d_2)`. -/
def sigmaMaxPerm3 : Equiv.Perm (Fin 3) where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Spine permutation maximizing $\sigma$-irregularity for `r = 4`: `(d_2, d_1, d_0, d_3)`. -/
def sigmaMaxPerm4 : Equiv.Perm (Fin 4) where
  toFun := ![2, 1, 0, 3]
  invFun := ![2, 1, 0, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Spine permutation maximizing $\sigma$-irregularity for `r = 5`: `(d_3, d_1, d_2, d_0, d_4)`. -/
def sigmaMaxPerm5 : Equiv.Perm (Fin 5) where
  toFun := ![3, 1, 2, 0, 4]
  invFun := ![3, 1, 2, 0, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Spine permutation maximizing $\sigma$-irregularity for `r = 6`:
`(d_4, d_1, d_2, d_3, d_0, d_5)`. -/
def sigmaMaxPerm6 : Equiv.Perm (Fin 6) where
  toFun := ![4, 1, 2, 3, 0, 5]
  invFun := ![4, 1, 2, 3, 0, 5]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem sigmaMaxPerm3_apply (i : Fin 3) : sigmaMaxPerm3 i = ![1, 0, 2] i := by rfl

@[simp] theorem sigmaMaxPerm4_apply (i : Fin 4) : sigmaMaxPerm4 i = ![2, 1, 0, 3] i := by rfl

@[simp] theorem sigmaMaxPerm5_apply (i : Fin 5) : sigmaMaxPerm5 i = ![3, 1, 2, 0, 4] i := by rfl

@[simp] theorem sigmaMaxPerm6_apply (i : Fin 6) : sigmaMaxPerm6 i = ![4, 1, 2, 3, 0, 5] i := by rfl

/-- Explicit function table of `sigmaMaxPerm3`: `![1, 0, 2]`. -/
theorem sigmaMaxPerm3_coe_eq : (sigmaMaxPerm3 : Fin 3 → Fin 3) = ![1, 0, 2] := by
  ext i; fin_cases i <;> rfl

/-- Explicit function table of `sigmaMaxPerm4`: `![2, 1, 0, 3]`. -/
theorem sigmaMaxPerm4_coe_eq : (sigmaMaxPerm4 : Fin 4 → Fin 4) = ![2, 1, 0, 3] := by
  ext i; fin_cases i <;> rfl

/-- Explicit function table of `sigmaMaxPerm5`: `![3, 1, 2, 0, 4]`. -/
theorem sigmaMaxPerm5_coe_eq : (sigmaMaxPerm5 : Fin 5 → Fin 5) = ![3, 1, 2, 0, 4] := by
  ext i; fin_cases i <;> rfl

/-- Explicit function table of `sigmaMaxPerm6`: `![4, 1, 2, 3, 0, 5]`. -/
theorem sigmaMaxPerm6_coe_eq : (sigmaMaxPerm6 : Fin 6 → Fin 6) = ![4, 1, 2, 3, 0, 5] := by
  ext i; fin_cases i <;> rfl

private lemma coneCoeff_b0_helper {r : ℕ} (hr : 2 ≤ r) (π₀ π : Equiv.Perm (Fin r)) (a : Fin r)
    (hval : coneCoeff π₀ a ⟨0, by omega⟩ ≤ 2 * (r - a.val) - min 2 (r - a.val)) :
    coneCoeff π₀ a ⟨0, by omega⟩ ≤ coneCoeff π a ⟨0, by omega⟩ := by
  rw [coneCoeff_eq_subsetConeCoeff π]
  let A := Finset.univ.filter fun i : Fin r ↦ a ≤ π i
  have hA : #A = r - a.val := card_filter_le_perm π a
  have hB : (Finset.univ.filter fun i : Fin r ↦ (⟨0, by omega⟩ : Fin r) ≤ π i) = Finset.univ := by
    ext i; simp [Fin.le_def]
  rw [hB]
  have hle := subsetConeCoeff_univ_ge hr A
  change coneCoeff π₀ a ⟨0, by omega⟩ ≤ subsetConeCoeff r A Finset.univ; omega

private lemma coneCoeff_b1_helper {r : ℕ} (hr : 2 ≤ r) (π₀ π : Equiv.Perm (Fin r)) (a : Fin r)
    (hval : coneCoeff π₀ a ⟨1, by omega⟩ ≤ 2 * (r - a.val) - min 2 (r - a.val) - 2) :
    coneCoeff π₀ a ⟨1, by omega⟩ ≤ coneCoeff π a ⟨1, by omega⟩ := by
  rw [coneCoeff_eq_subsetConeCoeff π]
  let A := Finset.univ.filter fun i : Fin r ↦ a ≤ π i
  let B := Finset.univ.filter fun i : Fin r ↦ (⟨1, by omega⟩ : Fin r) ≤ π i
  have hA : #A = r - a.val := card_filter_le_perm π a
  have hB : #B = r - 1 := card_filter_le_perm π ⟨1, by omega⟩
  obtain ⟨v, hv⟩ := eq_erase_of_card_sub_one hB (by omega)
  change coneCoeff π₀ a ⟨1, by omega⟩ ≤ subsetConeCoeff r A B; rw [hv]
  have hle := subsetConeCoeff_erase_ge hr A v; omega

private lemma coneCoeff_b1_pair_helper {r : ℕ} (hr : 4 ≤ r) (π₀ π : Equiv.Perm (Fin r)) (a : Fin r)
    (ha : a.val = r - 2) (hval : coneCoeff π₀ a ⟨1, by omega⟩ ≤ 1) :
    coneCoeff π₀ a ⟨1, by omega⟩ ≤ coneCoeff π a ⟨1, by omega⟩ := by
  rw [coneCoeff_eq_subsetConeCoeff π]
  let A := Finset.univ.filter fun i : Fin r ↦ a ≤ π i
  let B := Finset.univ.filter fun i : Fin r ↦ (⟨1, by omega⟩ : Fin r) ≤ π i
  have hA : #A = 2 := (card_filter_le_perm π a).trans (by have := a.isLt; omega)
  have hB : #B = r - 1 := card_filter_le_perm π ⟨1, by omega⟩
  obtain ⟨v, hv⟩ := eq_erase_of_card_sub_one hB (by omega)
  change coneCoeff π₀ a ⟨1, by omega⟩ ≤ subsetConeCoeff r A B; rw [hv]
  exact hval.trans (subsetConeCoeff_erase_pair_pos hr v hA)

private lemma coneCoeff_sigmaMaxPerm3_le (π : Equiv.Perm (Fin 3)) (a b : Fin 3) :
    coneCoeff sigmaMaxPerm3 a b ≤ coneCoeff π a b := by
  suffices h : ∀ a b : Fin 3, b ≤ a → coneCoeff sigmaMaxPerm3 a b ≤ coneCoeff π a b by
    rcases le_total b a with hba | hab
    · exact h a b hba
    · rw [coneCoeff_comm sigmaMaxPerm3 a b, coneCoeff_comm π a b]; exact h b a hab
  intro a b hba
  fin_cases a <;> fin_cases b <;> dsimp <;> first
    | exact absurd hba (by decide)
    | exact Nat.le_trans (by rw [coneCoeff_def]; decide) (Nat.zero_le _)
    | exact coneCoeff_b0_helper (by decide) sigmaMaxPerm3 π _ (by rw [coneCoeff_def]; decide)

private lemma coneCoeff_sigmaMaxPerm4_le (π : Equiv.Perm (Fin 4)) (a b : Fin 4) :
    coneCoeff sigmaMaxPerm4 a b ≤ coneCoeff π a b := by
  suffices h : ∀ a b : Fin 4, b ≤ a → coneCoeff sigmaMaxPerm4 a b ≤ coneCoeff π a b by
    rcases le_total b a with hba | hab
    · exact h a b hba
    · rw [coneCoeff_comm sigmaMaxPerm4 a b, coneCoeff_comm π a b]; exact h b a hab
  intro a b hba
  fin_cases a <;> fin_cases b <;> dsimp <;> first
    | exact absurd hba (by decide)
    | exact Nat.le_trans (by rw [coneCoeff_def]; decide) (Nat.zero_le _)
    | exact coneCoeff_b0_helper (by decide) sigmaMaxPerm4 π _ (by rw [coneCoeff_def]; decide)
    | exact coneCoeff_b1_helper (by decide) sigmaMaxPerm4 π _ (by rw [coneCoeff_def]; decide)
    | exact coneCoeff_b1_pair_helper (by decide) sigmaMaxPerm4 π _ rfl
        (by rw [coneCoeff_def]; decide)

private lemma coneCoeff_sigmaMaxPerm5_le (π : Equiv.Perm (Fin 5)) (a b : Fin 5) :
    coneCoeff sigmaMaxPerm5 a b ≤ coneCoeff π a b := by
  suffices h : ∀ a b : Fin 5, b ≤ a → coneCoeff sigmaMaxPerm5 a b ≤ coneCoeff π a b by
    rcases le_total b a with hba | hab
    · exact h a b hba
    · rw [coneCoeff_comm sigmaMaxPerm5 a b, coneCoeff_comm π a b]; exact h b a hab
  intro a b hba
  fin_cases a <;> fin_cases b <;> dsimp <;> first
    | exact absurd hba (by decide)
    | exact Nat.le_trans (by rw [coneCoeff_def]; decide) (Nat.zero_le _)
    | exact coneCoeff_b0_helper (by decide) sigmaMaxPerm5 π _ (by rw [coneCoeff_def]; decide)
    | exact coneCoeff_b1_helper (by decide) sigmaMaxPerm5 π _ (by rw [coneCoeff_def]; decide)
    | exact coneCoeff_b1_pair_helper (by decide) sigmaMaxPerm5 π _ rfl
        (by rw [coneCoeff_def]; decide)

private lemma coneCoeff_sigmaMaxPerm6_le (π : Equiv.Perm (Fin 6)) (a b : Fin 6) :
    coneCoeff sigmaMaxPerm6 a b ≤ coneCoeff π a b := by
  suffices h : ∀ a b : Fin 6, b ≤ a → coneCoeff sigmaMaxPerm6 a b ≤ coneCoeff π a b by
    rcases le_total b a with hba | hab
    · exact h a b hba
    · rw [coneCoeff_comm sigmaMaxPerm6 a b, coneCoeff_comm π a b]; exact h b a hab
  intro a b hba
  fin_cases a <;> fin_cases b <;> dsimp <;> first
    | exact absurd hba (by decide)
    | exact Nat.le_trans (by rw [coneCoeff_def]; decide) (Nat.zero_le _)
    | exact coneCoeff_b0_helper (by decide) sigmaMaxPerm6 π _ (by rw [coneCoeff_def]; decide)
    | exact coneCoeff_b1_helper (by decide) sigmaMaxPerm6 π _ (by rw [coneCoeff_def]; decide)
    | exact coneCoeff_b1_pair_helper (by decide) sigmaMaxPerm6 π _ rfl
        (by rw [coneCoeff_def]; decide)
    | (rw [coneCoeff_eq_subsetConeCoeff π 2 2]
       let B := Finset.univ.filter fun i : Fin 6 ↦ (2 : Fin 6) ≤ π i
       have hB : #B = 4 := card_filter_le_perm π 2
       have hle := two_mul_pathEdgeCount_erase_two_ge (by decide : 2 ≤ 6) B
       have hC : #(Finset.univ \ B) = 2 := by
         rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
           Fintype.card_fin]; omega
       have hval : coneCoeff sigmaMaxPerm6 2 2 = 2 := by rw [coneCoeff_def]; decide
       change coneCoeff sigmaMaxPerm6 2 2 ≤ subsetConeCoeff 6 B B; omega)
    | (rw [coneCoeff_eq_subsetConeCoeff π 3 2]
       have hval : coneCoeff sigmaMaxPerm6 3 2 = 1 := by rw [coneCoeff_def]; decide
       change coneCoeff sigmaMaxPerm6 3 2 ≤ _
       rw [hval]
       exact subsetConeCoeff_six_three_four_pos (card_filter_le_perm π 3)
         (card_filter_le_perm π 2))

private lemma sigmaIrregularity_le_of_cone {r : ℕ} (hr : 2 ≤ r) {d : Fin r → ℕ}
    (hmono : Monotone d) (hd0 : 2 ≤ d ⟨0, by omega⟩) (π₀ : Equiv.Perm (Fin r))
    (hcone : ∀ (π : Equiv.Perm (Fin r)) (a b : Fin r), coneCoeff π₀ a b ≤ coneCoeff π a b)
    (π : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ π₀)).sigmaIrregularity := by
  have hd : ∀ i : Fin r, 2 ≤ d i := fun i ↦ hd0.trans (hmono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  rw [sigmaIrregularity_caterpillarOfSpineDeg_perm_le_iff hr hd π π₀]
  let x : Fin r → ℝ := fun i ↦ (d i : ℝ) - 1
  have hx_mono : Monotone x := fun i j hij ↦ by
    dsimp [x]; linarith [show (d i : ℝ) ≤ (d j : ℝ) from Nat.cast_le.mpr (hmono hij)]
  have hx0 : ∀ i : Fin r, 0 ≤ x i := fun i ↦ by
    have : (2 : ℝ) ≤ (d i : ℝ) := Nat.cast_le.mpr (hd i)
    dsimp [x]; linarith
  have h2 : 2 * sigmaPathBilinear (x ∘ π₀) ≤ 2 * sigmaPathBilinear (x ∘ π) := by
    rw [two_mul_sigmaPathBilinear_eq_cone_sum x π₀, two_mul_sigmaPathBilinear_eq_cone_sum x π]
    refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcone π a b))
      (mul_nonneg (monoInc_nonneg hx_mono hx0 a) (monoInc_nonneg hx_mono hx0 b))
  linarith

/-- For `r = 3`, `sigmaMaxPerm3` maximizes `(caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity`
over all `π : Equiv.Perm (Fin 3)` for any monotone `d` with `2 ≤ d 0`. -/
theorem sigmaIrregularity_le_sigmaMaxPerm3 {d : Fin 3 → ℕ} (hmono : Monotone d) (hd0 : 2 ≤ d 0)
    (π : Equiv.Perm (Fin 3)) :
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm3)).sigmaIrregularity :=
  sigmaIrregularity_le_of_cone (by decide) hmono hd0 sigmaMaxPerm3 coneCoeff_sigmaMaxPerm3_le π

/-- For `r = 4`, `sigmaMaxPerm4` maximizes `(caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity`
over all `π : Equiv.Perm (Fin 4)` for any monotone `d` with `2 ≤ d 0`. -/
theorem sigmaIrregularity_le_sigmaMaxPerm4 {d : Fin 4 → ℕ} (hmono : Monotone d) (hd0 : 2 ≤ d 0)
    (π : Equiv.Perm (Fin 4)) :
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm4)).sigmaIrregularity :=
  sigmaIrregularity_le_of_cone (by decide) hmono hd0 sigmaMaxPerm4 coneCoeff_sigmaMaxPerm4_le π

/-- For `r = 5`, `sigmaMaxPerm5` maximizes `(caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity`
over all `π : Equiv.Perm (Fin 5)` for any monotone `d` with `2 ≤ d 0`. -/
theorem sigmaIrregularity_le_sigmaMaxPerm5 {d : Fin 5 → ℕ} (hmono : Monotone d) (hd0 : 2 ≤ d 0)
    (π : Equiv.Perm (Fin 5)) :
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm5)).sigmaIrregularity :=
  sigmaIrregularity_le_of_cone (by decide) hmono hd0 sigmaMaxPerm5 coneCoeff_sigmaMaxPerm5_le π

/-- For `r = 6`, `sigmaMaxPerm6` maximizes `(caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity`
over all `π : Equiv.Perm (Fin 6)` for any monotone `d` with `2 ≤ d 0`. -/
theorem sigmaIrregularity_le_sigmaMaxPerm6 {d : Fin 6 → ℕ} (hmono : Monotone d) (hd0 : 2 ≤ d 0)
    (π : Equiv.Perm (Fin 6)) :
    (caterpillarOfSpineDeg (d ∘ π)).sigmaIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ sigmaMaxPerm6)).sigmaIrregularity :=
  sigmaIrregularity_le_of_cone (by decide) hmono hd0 sigmaMaxPerm6 coneCoeff_sigmaMaxPerm6_le π

end SigmaMaxPermutations

end Papers.arxiv_2503_12909
