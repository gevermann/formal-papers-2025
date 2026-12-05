module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philipp Heering,
"On the Erdős-Ko-Rado problem of flags with type {1, n-3} of finite sets",
arXiv:2506.20556 (v1), https://arxiv.org/abs/2506.20556v1.
Original paper copyright (c) 2025 Philipp Heering, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2506_20556.SmallCases

/-!
# Main Theorems for Flags of Type `{1, n - 3}` and `{1, n - 2}`

Complete formalization of the main theorem (`Theorem 1.3`) and Metsch's theorem (`Theorem 1.2`)
from Philipp Heering, *"On the Erdős–Ko–Rado problem of flags with type `{1, n - 3}` of finite
sets"*, `arXiv:2506.20556v1`:

1. **Main Theorem (`Theorem 1.3`, `indepNum_twoFlagGraph_one_sub_three` and
   `indepNum_setFlagGraph_one_sub_three`)**: for every finite ground type `V` with
   `9 ≤ Fintype.card V`,
   `α(Γ(V, 1, |V| - 3)) = α(Γ(V, {1, |V| - 3})) = (Fintype.card V).choose 4 + 42`.
2. **Metsch's Theorem (`Theorem 1.2`, `indepNum_twoFlagGraph_one_sub_two` and
   `indepNum_setFlagGraph_one_sub_two`)**: for every finite ground type `V` with
   `5 ≤ Fintype.card V`,
   `α(Γ(V, 1, |V| - 2)) = α(Γ(V, {1, |V| - 2})) = (Fintype.card V).choose 3 + 2`.

## Main declarations

- **Main Theorem (`Theorem 1.3`)**: `indepNum_twoFlagGraph_one_sub_three`,
  `indepNum_setFlagGraph_one_sub_three`, `exists_two_distinct_max_indepSet_one_sub_three`.
- **Metsch's Theorem (`Theorem 1.2`)**: `indepNum_twoFlagGraph_one_sub_two`,
  `indepNum_setFlagGraph_one_sub_two`.

## Source correspondence

Corresponds to `EKR_flags_1,n-3_Heering.tex` (arXiv:2506.20556v1):
- Section 1, Theorem 1.2 (`\label{T: metsch 1,n-2}`, lines 145–147):
  `indepNum_twoFlagGraph_one_sub_two` and `indepNum_setFlagGraph_one_sub_two`.
- Section 1, Theorem 1.3 (`\label{T: main theorem}`, lines 157–159) and Section 5 (line 656):
  `indepNum_twoFlagGraph_one_sub_three` and `indepNum_setFlagGraph_one_sub_three`.
- Section 3, Remark 3.3 (`\label{E: example s=3}`, lines 413–417):
  `exists_two_distinct_max_indepSet_one_sub_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_20556

open Finset Function SimpleGraph

/-! ### 1. Main Theorem: `α(Γ(V, 1, |V| - 3)) = |V|.choose 4 + 42` for `|V| ≥ 9` (`Theorem 1.3`) -/

section MainTheorem

/-- **Theorem 1.3 (2-flag form)**: for every finite type `V` with `9 ≤ Fintype.card V`,
the independence number of `twoFlagGraph V 1 (Fintype.card V - 3)` is
`(Fintype.card V).choose 4 + 42`. -/
theorem indepNum_twoFlagGraph_one_sub_three {V : Type*} [Fintype V] (h9 : 9 ≤ Fintype.card V) :
    (twoFlagGraph V 1 (Fintype.card V - 3)).indepNum = (Fintype.card V).choose 4 + 42 := by
  rw [indepNum_eq_of_iso (twoFlagGraphIso (Fintype.equivFin V) 1 (Fintype.card V - 3))]
  set n := Fintype.card V
  rcases eq_or_lt_of_le (show 9 ≤ n from h9) with hn9 | h10
  · rw [← hn9, show (9 : ℕ) - 3 = 6 from rfl, indepNum_twoFlagGraph_fin_nine_one_six]; decide
  · refine le_antisymm ?_ (TwoFlag.le_indepNum_twoFlagGraph_one_sub_three (by omega))
    have h10_base : (twoFlagGraph (Fin 10) 1 (10 - 3)).indepNum ≤ (10 : ℕ).choose 4 + 42 := by
      rw [show (10 : ℕ) - 3 = 7 from rfl, indepNum_twoFlagGraph_fin_ten_one_seven]; decide
    exact indepNum_twoFlagGraph_one_sub_three_le_of_ten_le h10_base (by omega)

/-- **Theorem 1.3 (set-flag form)**: for every finite type `V` with `9 ≤ Fintype.card V`,
the independence number of `setFlagGraph V {1, Fintype.card V - 3}` is
`(Fintype.card V).choose 4 + 42`. -/
theorem indepNum_setFlagGraph_one_sub_three {V : Type*} [Fintype V] (h9 : 9 ≤ Fintype.card V) :
    (setFlagGraph V {1, Fintype.card V - 3}).indepNum = (Fintype.card V).choose 4 + 42 := by
  rw [indepNum_setFlagGraph_pair (by omega), indepNum_twoFlagGraph_one_sub_three h9]

/-- For every `10 ≤ n`, `twoFlagGraph (Fin n) 1 (n - 3)` admits two distinct maximum independent
sets of cardinality `n.choose 4 + 42`. -/
theorem exists_two_distinct_max_indepSet_one_sub_three {n : ℕ} (h10 : 10 ≤ n) :
    ∃ ℱ₁ ℱ₂ : Finset (TwoFlag (Fin n) 1 (n - 3)),
      ℱ₁ ≠ ℱ₂ ∧
      (twoFlagGraph (Fin n) 1 (n - 3)).IsNIndepSet
        (twoFlagGraph (Fin n) 1 (n - 3)).indepNum ℱ₁ ∧
      (twoFlagGraph (Fin n) 1 (n - 3)).IsNIndepSet
        (twoFlagGraph (Fin n) 1 (n - 3)).indepNum ℱ₂ := by
  have hindNum : (twoFlagGraph (Fin n) 1 (n - 3)).indepNum = n.choose 4 + 42 := by
    have h := indepNum_twoFlagGraph_one_sub_three (V := Fin n) (by rw [Fintype.card_fin]; omega)
    rw [Fintype.card_fin] at h
    exact h
  refine ⟨TwoFlag.metschExample n 1 (n - 3) (n - 9),
    TwoFlag.metschExample n 1 (n - 3) (n - 10),
    TwoFlag.metschExample_sub_nine_ne_sub_ten h10,
    ⟨TwoFlag.isIndepSet_metschExample (by omega) (by omega) (n - 9),
      (TwoFlag.card_metschExample_sub_nine (by omega)).trans hindNum.symm⟩,
    ⟨TwoFlag.isIndepSet_metschExample (by omega) (by omega) (n - 10),
      (TwoFlag.card_metschExample_sub_ten h10).trans hindNum.symm⟩⟩

end MainTheorem

/-! ### 2. Metsch's Theorem (`Theorem 1.2`): `α(Γ(V, 1, |V| - 2)) = |V|.choose 3 + 2` -/

section MetschTheorem

private lemma upper_eq_of_zero_notMem_one_sub_two {n : ℕ} [NeZero n] (h6 : 6 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 2))}
    (hind : (twoFlagGraph (Fin n) 1 (n - 2)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 2))))
    (hls : TwoFlag.IsLeftShifted ℱ)
    {f₀ f₁ : TwoFlag (Fin n) 1 (n - 2)}
    (hf₀ : f₀ ∈ ℱ) (hf₀0 : (0 : Fin n) ∉ f₀.upper)
    (hf₁ : f₁ ∈ ℱ) (hf₁0 : (0 : Fin n) ∉ f₁.upper) :
    f₁.upper = f₀.upper := by
  by_contra hne
  have h12 : 1 + (n - 2) < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have h22 : Fintype.card (Fin n) < 2 * (n - 2) := by rw [Fintype.card_fin]; omega
  have hunion : f₀.upper ∪ f₁.upper = Finset.univ.erase 0 := by
    have hsub : f₀.upper ∪ f₁.upper ⊆ Finset.univ.erase 0 :=
      Finset.union_subset
        (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hf₀0⟩)
        (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hf₁0⟩)
    refine Finset.eq_of_subset_of_card_le hsub ?_
    have hlt_u : #(f₀.upper) < #(f₀.upper ∪ f₁.upper) := by
      refine Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦ hne ?_⟩)
      have hsub21 : f₁.upper ⊆ f₀.upper := by rw [h]; exact Finset.subset_union_right
      exact Finset.eq_of_subset_of_card_le hsub21 (by rw [f₀.card_upper, f₁.card_upper])
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [f₀.card_upper] at hlt_u
    omega
  obtain ⟨i, hfl₀⟩ := Finset.card_eq_one.mp f₀.card_lower
  obtain ⟨j, hfl₁⟩ := Finset.card_eq_one.mp f₁.card_lower
  have hi_u0 : i ∈ f₀.upper := f₀.lower_subset_upper (hfl₀ ▸ Finset.mem_singleton_self i)
  have hj_u1 : j ∈ f₁.upper := f₁.lower_subset_upper (hfl₁ ▸ Finset.mem_singleton_self j)
  have hi0 : i ≠ 0 := fun h ↦ hf₀0 (h ▸ hi_u0)
  have hj0 : j ≠ 0 := fun h ↦ hf₁0 (h ▸ hj_u1)
  have hshift_mem : ∀ (g : TwoFlag (Fin n) 1 (n - 2)) (x : Fin n),
      g ∈ ℱ → g.shift x 0 ∈ ℱ := fun g x hg ↦
    TwoFlag.mem_of_isLeftShifted hls hg (Fin.zero_le x)
  have hadj_of_shift : ∀ (g₁ g₂ : TwoFlag (Fin n) 1 (n - 2)) (a b : Fin n),
      g₁.lower = {a} → g₂.lower = {b} → (0 : Fin n) ∉ g₁.upper → (0 : Fin n) ∉ g₂.upper →
      g₁.upper ∪ g₂.upper = Finset.univ.erase 0 →
      b ∈ g₁.upper → a ∉ g₂.upper →
      (twoFlagGraph (Fin n) 1 (n - 2)).Adj g₁ (g₂.shift b 0) := by
    intro g₁ g₂ a b hl₁ hl₂ hg₁0 hg₂0 hu hb1 ha2
    have hb2 : b ∈ g₂.upper := g₂.lower_subset_upper (hl₂ ▸ Finset.mem_singleton_self b)
    have ha1 : a ∈ g₁.upper := g₁.lower_subset_upper (hl₁ ▸ Finset.mem_singleton_self a)
    have ha0 : a ≠ 0 := fun h ↦ hg₁0 (h ▸ ha1)
    have hb0 : b ≠ 0 := fun h ↦ hg₂0 (h ▸ hb2)
    have hsu : (g₂.shift b 0).upper = insert 0 (g₂.upper.erase b) := by
      simp only [TwoFlag.shift_upper]; exact shiftSet_of_mem_of_notMem hb2 hg₂0
    have hsl : (g₂.shift b 0).lower = {0} := by
      simp only [TwoFlag.shift_lower, hl₂]
      rw [shiftSet_of_mem_of_notMem (Finset.mem_singleton_self b) (by simp [hb0.symm])]
      ext z; simp
    refine (twoFlagGraph_adj_iff_of_standing h12 h22 g₁ (g₂.shift b 0)).mpr ⟨?_, ?_, ?_⟩
    · ext z
      simp only [hsu, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
        iff_true]
      rcases eq_or_ne z 0 with rfl | hz0
      · exact Or.inr (Or.inl rfl)
      · rcases eq_or_ne z b with rfl | hzb
        · exact Or.inl hb1
        · have hm := Finset.ext_iff.mp hu z
          rw [Finset.mem_union, Finset.mem_erase] at hm
          rcases hm.mpr ⟨hz0, Finset.mem_univ z⟩ with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨hzb, h2⟩)
    · rw [hl₁, hsu, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨ha0, fun h ↦ ha2 h.2⟩
    · rw [hsl, Finset.disjoint_singleton_left]
      exact hg₁0
  by_cases hj0' : j ∈ f₀.upper <;> by_cases hi1' : i ∈ f₁.upper
  · rcases eq_or_ne j i with rfl | hne_ji
    · have hsu : (f₁.shift j 0).upper = insert 0 (f₁.upper.erase j) := by
        simp only [TwoFlag.shift_upper]; exact shiftSet_of_mem_of_notMem hj_u1 hf₁0
      have hsl : (f₁.shift j 0).lower = {0} := by
        simp only [TwoFlag.shift_lower, hfl₁]
        rw [shiftSet_of_mem_of_notMem (Finset.mem_singleton_self j) (by simp [hj0.symm])]
        ext z; simp
      have hadj' : (twoFlagGraph (Fin n) 1 (n - 2)).Adj f₀ (f₁.shift j 0) := by
        refine (twoFlagGraph_adj_iff_of_standing h12 h22 f₀ (f₁.shift j 0)).mpr ⟨?_, ?_, ?_⟩
        · ext z
          simp only [hsu, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
            iff_true]
          rcases eq_or_ne z 0 with rfl | hz0
          · exact Or.inr (Or.inl rfl)
          · rcases eq_or_ne z j with rfl | hzj
            · exact Or.inl hj0'
            · have hm := Finset.ext_iff.mp hunion z
              rw [Finset.mem_union, Finset.mem_erase] at hm
              rcases hm.mpr ⟨hz0, Finset.mem_univ z⟩ with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inr ⟨hzj, h2⟩)
        · rw [hfl₀, hsu, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_erase,
            not_or]
          exact ⟨hj0, fun h ↦ h.1 rfl⟩
        · rw [hsl, Finset.disjoint_singleton_left]
          exact hf₀0
      exact hind hf₀ (hshift_mem f₁ j hf₁)
        ((twoFlagGraph (Fin n) 1 (n - 2)).ne_of_adj hadj') hadj'
    · rcases le_total j i with hji | hij
      · let g := (f₁.shift j 0).shift i j
        have hg_mem : g ∈ ℱ := TwoFlag.mem_of_isLeftShifted hls (hshift_mem f₁ j hf₁) hji
        have hsu1 : (f₁.shift j 0).upper = insert 0 (f₁.upper.erase j) := by
          simp only [TwoFlag.shift_upper]; exact shiftSet_of_mem_of_notMem hj_u1 hf₁0
        have hsl1 : (f₁.shift j 0).lower = {0} := by
          simp only [TwoFlag.shift_lower, hfl₁]
          rw [shiftSet_of_mem_of_notMem (Finset.mem_singleton_self j) (by simp [hj0.symm])]
          ext z; simp
        have hsu2 : g.upper = insert j ((insert 0 (f₁.upper.erase j)).erase i) := by
          change shiftSet i j (f₁.shift j 0).upper = _
          rw [hsu1]
          refine shiftSet_of_mem_of_notMem ?_ ?_
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_ji.symm, hi1'⟩)
          · simp [hj0]
        have hsl2 : g.lower = {0} := by
          change shiftSet i j (f₁.shift j 0).lower = _
          rw [hsl1]
          exact shiftSet_of_not fun h ↦ hi0 (Finset.mem_singleton.mp h.1)
        have hadj' : (twoFlagGraph (Fin n) 1 (n - 2)).Adj f₀ g := by
          refine (twoFlagGraph_adj_iff_of_standing h12 h22 f₀ g).mpr ⟨?_, ?_, ?_⟩
          · ext z
            simp only [hsu2, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
              iff_true]
            rcases eq_or_ne z 0 with rfl | hz0
            · exact Or.inr (Or.inr ⟨hi0.symm, Or.inl rfl⟩)
            · rcases eq_or_ne z i with rfl | hzi
              · exact Or.inl hi_u0
              · rcases eq_or_ne z j with rfl | hzj
                · exact Or.inl hj0'
                · have hm := Finset.ext_iff.mp hunion z
                  rw [Finset.mem_union, Finset.mem_erase] at hm
                  rcases hm.mpr ⟨hz0, Finset.mem_univ z⟩ with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (Or.inr ⟨hzi, Or.inr ⟨hzj, h2⟩⟩)
          · rw [hfl₀, hsu2, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_erase,
              not_or]
            exact ⟨hne_ji.symm, fun h ↦ h.1 rfl⟩
          · rw [hsl2, Finset.disjoint_singleton_left]
            exact hf₀0
        exact hind hf₀ hg_mem ((twoFlagGraph (Fin n) 1 (n - 2)).ne_of_adj hadj') hadj'
      · have hne_ij : i ≠ j := hne_ji.symm
        let g := (f₀.shift i 0).shift j i
        have hg_mem : g ∈ ℱ := TwoFlag.mem_of_isLeftShifted hls (hshift_mem f₀ i hf₀) hij
        have hsu1 : (f₀.shift i 0).upper = insert 0 (f₀.upper.erase i) := by
          simp only [TwoFlag.shift_upper]; exact shiftSet_of_mem_of_notMem hi_u0 hf₀0
        have hsl1 : (f₀.shift i 0).lower = {0} := by
          simp only [TwoFlag.shift_lower, hfl₀]
          rw [shiftSet_of_mem_of_notMem (Finset.mem_singleton_self i) (by simp [hi0.symm])]
          ext z; simp
        have hsu2 : g.upper = insert i ((insert 0 (f₀.upper.erase i)).erase j) := by
          change shiftSet j i (f₀.shift i 0).upper = _
          rw [hsu1]
          refine shiftSet_of_mem_of_notMem ?_ ?_
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_ij.symm, hj0'⟩)
          · simp [hi0]
        have hsl2 : g.lower = {0} := by
          change shiftSet j i (f₀.shift i 0).lower = _
          rw [hsl1]
          exact shiftSet_of_not fun h ↦ hj0 (Finset.mem_singleton.mp h.1)
        have hunion' : f₁.upper ∪ f₀.upper = Finset.univ.erase 0 := by
          rw [Finset.union_comm]; exact hunion
        have hadj' : (twoFlagGraph (Fin n) 1 (n - 2)).Adj f₁ g := by
          refine (twoFlagGraph_adj_iff_of_standing h12 h22 f₁ g).mpr ⟨?_, ?_, ?_⟩
          · ext z
            simp only [hsu2, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
              iff_true]
            rcases eq_or_ne z 0 with rfl | hz0
            · exact Or.inr (Or.inr ⟨hj0.symm, Or.inl rfl⟩)
            · rcases eq_or_ne z j with rfl | hzj
              · exact Or.inl hj_u1
              · rcases eq_or_ne z i with rfl | hzi
                · exact Or.inl hi1'
                · have hm := Finset.ext_iff.mp hunion' z
                  rw [Finset.mem_union, Finset.mem_erase] at hm
                  rcases hm.mpr ⟨hz0, Finset.mem_univ z⟩ with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (Or.inr ⟨hzj, Or.inr ⟨hzi, h2⟩⟩)
          · rw [hfl₁, hsu2, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_erase,
              not_or]
            exact ⟨hne_ij.symm, fun h ↦ h.1 rfl⟩
          · rw [hsl2, Finset.disjoint_singleton_left]
            exact hf₁0
        exact hind hf₁ hg_mem ((twoFlagGraph (Fin n) 1 (n - 2)).ne_of_adj hadj') hadj'
  · have hadj' := hadj_of_shift f₀ f₁ i j hfl₀ hfl₁ hf₀0 hf₁0 hunion hj0' hi1'
    exact hind hf₀ (hshift_mem f₁ j hf₁)
      ((twoFlagGraph (Fin n) 1 (n - 2)).ne_of_adj hadj') hadj'
  · have hunion' : f₁.upper ∪ f₀.upper = Finset.univ.erase 0 := by
      rw [Finset.union_comm]; exact hunion
    have hadj' := hadj_of_shift f₁ f₀ j i hfl₁ hfl₀ hf₁0 hf₀0 hunion' hi1' hj0'
    exact hind hf₁ (hshift_mem f₀ i hf₀)
      ((twoFlagGraph (Fin n) 1 (n - 2)).ne_of_adj hadj') hadj'
  · have hinter_card : #(f₀.upper ∩ f₁.upper) = n - 3 := by
      have hsum := Finset.card_union_add_card_inter f₀.upper f₁.upper
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        f₀.card_upper, f₁.card_upper] at hsum
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < #(f₀.upper ∩ f₁.upper))
    obtain ⟨hk0, hk1⟩ := Finset.mem_inter.mp hk
    have hkj : k ≠ j := fun h ↦ hj0' (h ▸ hk0)
    have hsu : (f₁.shift k 0).upper = insert 0 (f₁.upper.erase k) := by
      simp only [TwoFlag.shift_upper]; exact shiftSet_of_mem_of_notMem hk1 hf₁0
    have hsl : (f₁.shift k 0).lower = {j} := by
      simp only [TwoFlag.shift_lower, hfl₁]
      exact shiftSet_of_not fun h ↦ hkj (Finset.mem_singleton.mp h.1)
    have hadj' : (twoFlagGraph (Fin n) 1 (n - 2)).Adj f₀ (f₁.shift k 0) := by
      refine (twoFlagGraph_adj_iff_of_standing h12 h22 f₀ (f₁.shift k 0)).mpr ⟨?_, ?_, ?_⟩
      · ext z
        simp only [hsu, Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ,
          iff_true]
        rcases eq_or_ne z 0 with rfl | hz0
        · exact Or.inr (Or.inl rfl)
        · rcases eq_or_ne z k with rfl | hzk
          · exact Or.inl hk0
          · have hm := Finset.ext_iff.mp hunion z
            rw [Finset.mem_union, Finset.mem_erase] at hm
            rcases hm.mpr ⟨hz0, Finset.mem_univ z⟩ with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inr ⟨hzk, h2⟩)
      · rw [hfl₀, hsu, Finset.disjoint_singleton_left, Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨hi0, fun h ↦ hi1' h.2⟩
      · rw [hsl, Finset.disjoint_singleton_left]
        exact hj0'
    exact hind hf₀ (hshift_mem f₁ k hf₁)
      ((twoFlagGraph (Fin n) 1 (n - 2)).ne_of_adj hadj') hadj'

private lemma card_filter_zero_le_choose_sub_two {n : ℕ} [NeZero n] (h6 : 6 ≤ n)
    {ℱ : Finset (TwoFlag (Fin n) 1 (n - 2))}
    (hind : (twoFlagGraph (Fin n) 1 (n - 2)).IsIndepSet
      (ℱ : Set (TwoFlag (Fin n) 1 (n - 2))))
    (hls : TwoFlag.IsLeftShifted ℱ) :
    #(ℱ.filter fun f ↦ f.lower = {(0 : Fin n)} ∨ (0 : Fin n) ∉ f.upper) ≤
      (n - 1).choose 2 := by
  let ℱ_eq := ℱ.filter fun f ↦ f.lower = {(0 : Fin n)}
  let ℱ_out := ℱ.filter fun f ↦ (0 : Fin n) ∉ f.upper
  have hdisj : Disjoint ℱ_eq ℱ_out := Finset.disjoint_left.mpr fun f hf1 hf2 ↦
    (Finset.mem_filter.mp hf2).2
      (f.lower_subset_upper
        (by rw [(Finset.mem_filter.mp hf1).2]; exact Finset.mem_singleton_self 0))
  have hunion_eq : (ℱ.filter fun f ↦ f.lower = {(0 : Fin n)} ∨ (0 : Fin n) ∉ f.upper) =
      ℱ_eq ∪ ℱ_out := by
    ext f; simp only [ℱ_eq, ℱ_out, Finset.mem_filter, Finset.mem_union]; tauto
  rw [hunion_eq, Finset.card_union_of_disjoint hdisj]
  rcases ℱ_out.eq_empty_or_nonempty with hemp | ⟨f₀, hf₀_out⟩
  · rw [hemp, Finset.card_empty, add_zero, ← TwoFlag.lowerWeight_def]
    have hle := TwoFlag.lowerWeight_le_choose
      (by omega : 1 ≤ n - 2) ℱ ({(0 : Fin n)} : Finset (Fin n))
    rw [Fintype.card_fin] at hle
    have hsub : n - 2 - 1 = n - 1 - 2 := by omega
    rwa [hsub, Nat.choose_symm (by omega : 2 ≤ n - 1)] at hle
  · obtain ⟨hf₀ℱ, hf₀0⟩ := Finset.mem_filter.mp hf₀_out
    have hout_sub : ℱ_out ⊆ ℱ.filter fun f ↦ f.upper = f₀.upper := fun f hf ↦ by
      obtain ⟨hfℱ, hf0⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr
        ⟨hfℱ, upper_eq_of_zero_notMem_one_sub_two h6 hind hls hf₀ℱ hf₀0 hfℱ hf0⟩
    have hout_le : #ℱ_out ≤ n - 2 := by
      calc #ℱ_out
        _ ≤ TwoFlag.upperWeight ℱ f₀.upper := Finset.card_le_card hout_sub
        _ ≤ (n - 2).choose 1 := TwoFlag.upperWeight_le_choose ℱ f₀.upper
        _ = n - 2 := Nat.choose_one_right _
    have hcompl_card : #(Finset.univ \ f₀.upper) = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        f₀.card_upper]
      omega
    obtain ⟨x₀, hfl₀⟩ := Finset.card_eq_one.mp f₀.card_lower
    have hx₀_u : x₀ ∈ f₀.upper := f₀.lower_subset_upper (hfl₀ ▸ Finset.mem_singleton_self x₀)
    have h12 : 1 + (n - 2) < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have h22 : Fintype.card (Fin n) < 2 * (n - 2) := by rw [Fintype.card_fin]; omega
    let M := Finset.univ.filter fun f : TwoFlag (Fin n) 1 (n - 2) ↦
      f.lower = {(0 : Fin n)} ∧ f ∉ ℱ
    have hadd_m : #ℱ_eq + #M = (n - 1).choose 2 := by
      have h := TwoFlag.lowerWeight_add_card_notMem ℱ (Finset.card_singleton (0 : Fin n))
        (by omega : 1 ≤ n - 2)
      rw [Fintype.card_fin] at h
      have hsub : n - 2 - 1 = n - 1 - 2 := by omega
      rw [hsub, Nat.choose_symm (by omega : 2 ≤ n - 1)] at h
      simpa [ℱ_eq, M, TwoFlag.lowerWeight_def] using h
    let mkFlag : Finset (Fin n) → TwoFlag (Fin n) 1 (n - 2) := fun D ↦
      if h : D ⊆ f₀.upper ∧ D.card = n - 4 then
        { lower := {(0 : Fin n)}
          upper := (Finset.univ \ f₀.upper) ∪ D
          card_lower := Finset.card_singleton 0
          card_upper := by
            have hdisj_d : Disjoint (Finset.univ \ f₀.upper) D :=
              Finset.disjoint_left.mpr fun z hz1 hz2 ↦
                (Finset.mem_sdiff.mp hz1).2 (h.1 hz2)
            rw [Finset.card_union_of_disjoint hdisj_d, hcompl_card, h.2]
            omega
          lower_subset_upper := Finset.singleton_subset_iff.mpr
            (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf₀0⟩)) }
      else
        f₀
    have hinj_mk : Set.InjOn mkFlag {D : Finset (Fin n) | D ⊆ f₀.upper ∧ D.card = n - 4} := by
      intro D₁ hD₁ D₂ hD₂ heq
      have hD₁' : D₁ ⊆ f₀.upper ∧ D₁.card = n - 4 := hD₁
      have hD₂' : D₂ ⊆ f₀.upper ∧ D₂.card = n - 4 := hD₂
      have hu_eq := congrArg TwoFlag.upper heq
      dsimp only [mkFlag] at hu_eq
      rw [dite_eq_left_of_eq_true (eq_true hD₁'),
        dite_eq_left_of_eq_true (eq_true hD₂')] at hu_eq
      ext z
      constructor
      · intro hz
        have hz' : z ∈ (Finset.univ \ f₀.upper) ∪ D₂ :=
          (Finset.ext_iff.mp hu_eq z).mp (Finset.mem_union_right _ hz)
        rcases Finset.mem_union.mp hz' with hs | hd
        · exact False.elim ((Finset.mem_sdiff.mp hs).2 (hD₁.1 hz))
        · exact hd
      · intro hz
        have hz' : z ∈ (Finset.univ \ f₀.upper) ∪ D₁ :=
          (Finset.ext_iff.mp hu_eq z).mpr (Finset.mem_union_right _ hz)
        rcases Finset.mem_union.mp hz' with hs | hd
        · exact False.elim ((Finset.mem_sdiff.mp hs).2 (hD₂.1 hz))
        · exact hd
    have hblock_of : ∀ (g : TwoFlag (Fin n) 1 (n - 2)) (x : Fin n),
        g ∈ ℱ_out → g.lower = {x} →
        ∀ D ∈ (f₀.upper.erase x).powersetCard (n - 4), mkFlag D ∈ M := by
      intro g x hg_out hgl D hD
      obtain ⟨hgℱ, hg0⟩ := Finset.mem_filter.mp hg_out
      have hgu : g.upper = f₀.upper := (Finset.mem_filter.mp (hout_sub hg_out)).2
      obtain ⟨hDU, hDc⟩ := Finset.mem_powersetCard.mp hD
      have hDf : D ⊆ f₀.upper := hDU.trans (Finset.erase_subset _ _)
      have hcond : D ⊆ f₀.upper ∧ D.card = n - 4 := ⟨hDf, hDc⟩
      dsimp only [mkFlag]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      dsimp only [M]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, rfl, fun hmem ↦ ?_⟩
      have hx_u : x ∈ f₀.upper := by
        rw [← hgu]; exact g.lower_subset_upper (hgl ▸ Finset.mem_singleton_self x)
      have hadj : (twoFlagGraph (Fin n) 1 (n - 2)).Adj
          { lower := {(0 : Fin n)}
            upper := (Finset.univ \ f₀.upper) ∪ D
            card_lower := Finset.card_singleton 0
            card_upper := by
              have hdisj_d : Disjoint (Finset.univ \ f₀.upper) D :=
                Finset.disjoint_left.mpr fun z hz1 hz2 ↦ (Finset.mem_sdiff.mp hz1).2 (hDf hz2)
              rw [Finset.card_union_of_disjoint hdisj_d, hcompl_card, hDc]
              omega
            lower_subset_upper := Finset.singleton_subset_iff.mpr
              (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf₀0⟩)) }
          g := by
        refine (twoFlagGraph_adj_iff_of_standing h12 h22 _ g).mpr ⟨?_, ?_, ?_⟩
        · ext z
          simp only [hgu, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
          by_cases hz : z ∈ f₀.upper
          · exact Or.inr hz
          · exact Or.inl (Or.inl hz)
        · rw [Finset.disjoint_singleton_left]; exact hg0
        · rw [hgl, Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_sdiff, not_or]
          exact ⟨fun h ↦ h.2 hx_u, fun h ↦ (Finset.mem_erase.mp (hDU h)).1 rfl⟩
      exact hind hmem hgℱ ((twoFlagGraph (Fin n) 1 (n - 2)).ne_of_adj hadj) hadj
    by_cases hout1 : #ℱ_out ≤ 1
    · have hm_ge : n - 3 ≤ #M := by
        calc n - 3
          _ = (n - 3).choose (n - 4) := by
              have hs := Nat.choose_symm (by omega : n - 4 ≤ n - 3)
              have h1 : n - 3 - (n - 4) = 1 := by omega
              rw [h1, Nat.choose_one_right] at hs
              exact hs
          _ = #((f₀.upper.erase x₀).powersetCard (n - 4)) := by
              rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx₀_u, f₀.card_upper]
              have hsub : n - 2 - 1 = n - 3 := by omega
              rw [hsub]
          _ ≤ #M := Finset.card_le_card_of_injOn mkFlag
              (hblock_of f₀ x₀ hf₀_out hfl₀)
              (hinj_mk.mono fun D hD ↦ by
                obtain ⟨hDU, hDc⟩ := Finset.mem_powersetCard.mp hD
                exact ⟨hDU.trans (Finset.erase_subset _ _), hDc⟩)
      omega
    · have hout2 : 1 < #ℱ_out := by omega
      obtain ⟨f₁, hf₁_out, hne₁₀⟩ := Finset.exists_mem_ne hout2 f₀
      obtain ⟨x₁, hfl₁⟩ := Finset.card_eq_one.mp f₁.card_lower
      have hx₁₀ : x₁ ≠ x₀ := by
        intro heq
        apply hne₁₀
        ext z
        · rw [hfl₁, hfl₀, heq]
        · exact Finset.ext_iff.mp (Finset.mem_filter.mp (hout_sub hf₁_out)).2 z
      have hx₁_u : x₁ ∈ f₀.upper := by
        rw [← (Finset.mem_filter.mp (hout_sub hf₁_out)).2]
        exact f₁.lower_subset_upper (hfl₁ ▸ Finset.mem_singleton_self x₁)
      let 𝒜₀ := (f₀.upper.erase x₀).powersetCard (n - 4)
      let 𝒜₁ := (f₀.upper.erase x₁).powersetCard (n - 4)
      have hc₀ : #𝒜₀ = n - 3 := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx₀_u, f₀.card_upper]
        have hs := Nat.choose_symm (by omega : n - 4 ≤ n - 3)
        have h1 : n - 3 - (n - 4) = 1 := by omega
        rw [h1, Nat.choose_one_right] at hs
        have hsub : n - 2 - 1 = n - 3 := by omega
        rw [hsub, ← hs]
      have hc₁ : #𝒜₁ = n - 3 := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx₁_u, f₀.card_upper]
        have hs := Nat.choose_symm (by omega : n - 4 ≤ n - 3)
        have h1 : n - 3 - (n - 4) = 1 := by omega
        rw [h1, Nat.choose_one_right] at hs
        have hsub : n - 2 - 1 = n - 3 := by omega
        rw [hsub, ← hs]
      have hc_int : #(𝒜₀ ∩ 𝒜₁) = 1 := by
        have hinter_eq : 𝒜₀ ∩ 𝒜₁ = ((f₀.upper.erase x₀).erase x₁).powersetCard (n - 4) := by
          ext D
          simp only [𝒜₀, 𝒜₁, Finset.mem_inter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hD₀, hDc⟩, ⟨hD₁, _⟩⟩
            refine ⟨fun z hz ↦ Finset.mem_erase.mpr ⟨?_, hD₀ hz⟩, hDc⟩
            exact (Finset.mem_erase.mp (hD₁ hz)).1
          · rintro ⟨hD, hDc⟩
            exact ⟨⟨hD.trans (Finset.erase_subset _ _), hDc⟩,
              ⟨fun z hz ↦ Finset.mem_erase.mpr
                ⟨(Finset.mem_erase.mp (hD hz)).1,
                 (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hD hz))).2⟩, hDc⟩⟩
        rw [hinter_eq, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx₁₀, hx₁_u⟩),
          Finset.card_erase_of_mem hx₀_u, f₀.card_upper]
        have hsub : n - 2 - 1 - 1 = n - 4 := by omega
        rw [hsub, Nat.choose_self]
      have hsum := Finset.card_union_add_card_inter 𝒜₀ 𝒜₁
      have hm_ge : 2 * n - 7 ≤ #M := by
        calc 2 * n - 7
          _ ≤ #(𝒜₀ ∪ 𝒜₁) := by omega
          _ ≤ #M := Finset.card_le_card_of_injOn mkFlag
              (fun D hD ↦ by
                rcases Finset.mem_union.mp hD with h0 | h1
                · exact hblock_of f₀ x₀ hf₀_out hfl₀ D h0
                · exact hblock_of f₁ x₁ hf₁_out hfl₁ D h1)
              (hinj_mk.mono fun D hD ↦ by
                rcases Finset.mem_union.mp hD with h0 | h1
                · obtain ⟨hDU, hDc⟩ := Finset.mem_powersetCard.mp h0
                  exact ⟨hDU.trans (Finset.erase_subset _ _), hDc⟩
                · obtain ⟨hDU, hDc⟩ := Finset.mem_powersetCard.mp h1
                  exact ⟨hDU.trans (Finset.erase_subset _ _), hDc⟩)
      omega

private lemma indepNum_twoFlagGraph_one_sub_two_step {n : ℕ} (h6 : 6 ≤ n) :
    (twoFlagGraph (Fin n) 1 (n - 2)).indepNum ≤
      (n - 1).choose 2 + (twoFlagGraph (Fin (n - 1)) 1 (n - 3)).indepNum := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ℱ, hℱ, hls⟩ := TwoFlag.exists_isLeftShifted_isNIndepSet_indepNum n 1 (n - 2)
  let ℱ_side := ℱ.filter fun f ↦ f.lower = {(0 : Fin n)} ∨ (0 : Fin n) ∉ f.upper
  let ℱ_mid := ℱ.filter fun f ↦ ¬ (f.lower = {(0 : Fin n)} ∨ (0 : Fin n) ∉ f.upper)
  have hpart : #ℱ = #ℱ_side + #ℱ_mid :=
    (Finset.card_filter_add_card_filter_not
      (fun f : TwoFlag (Fin n) 1 (n - 2) ↦ f.lower = {(0 : Fin n)} ∨ (0 : Fin n) ∉ f.upper)).symm
  have hside_le : #ℱ_side ≤ (n - 1).choose 2 :=
    card_filter_zero_le_choose_sub_two h6 hℱ.isIndepSet hls
  have h13_nat : 1 + (n - 3) < n - 1 := by have : 6 ≤ n := h6; omega
  have h23_nat : n - 1 < 2 * (n - 3) := by have : 6 ≤ n := h6; omega
  let V' := {x : Fin n // x ≠ 0}
  have hV'_card : Fintype.card V' = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  obtain ⟨B₀, _, hB₀⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset V')) (by rw [Finset.card_univ, hV'_card]; omega : n - 3 ≤ _)
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < B₀.card)
  let dummy : TwoFlag V' 1 (n - 3) :=
    ⟨{x₀}, B₀, Finset.card_singleton x₀, hB₀, Finset.singleton_subset_iff.mpr hx₀⟩
  let proj : TwoFlag (Fin n) 1 (n - 2) → TwoFlag V' 1 (n - 3) := fun f ↦
    if h : (0 : Fin n) ∈ f.upper ∧ f.lower ≠ {(0 : Fin n)} then
      { lower := f.lower.subtype (· ≠ 0)
        upper := f.upper.subtype (· ≠ 0)
        card_lower := by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp f.card_lower
          have hx0 : x ≠ 0 := fun h0x ↦ h.2 (by rw [hx, h0x])
          rw [hx, Finset.card_subtype, Finset.filter_true_of_mem (by simp [hx0]),
            Finset.card_singleton]
        card_upper := by
          rw [Finset.card_subtype, Finset.filter_ne']
          have h0_mem : (0 : Fin n) ∈ f.upper := h.1
          rw [Finset.card_erase_of_mem h0_mem, f.card_upper]
          omega
        lower_subset_upper := fun y hy ↦ Finset.mem_subtype.mpr
          (f.lower_subset_upper (Finset.mem_subtype.mp hy)) }
    else
      dummy
  have hproj_spec : ∀ f ∈ ℱ_mid,
      (proj f).lower = f.lower.subtype (· ≠ 0) ∧ (proj f).upper = f.upper.subtype (· ≠ 0) := by
    intro f hf
    obtain ⟨_, hnot⟩ := Finset.mem_filter.mp hf
    rw [not_or, not_not] at hnot
    have hcond : (0 : Fin n) ∈ f.upper ∧ f.lower ≠ {(0 : Fin n)} := ⟨hnot.2, hnot.1⟩
    dsimp only [proj]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    exact ⟨rfl, rfl⟩
  have hinj : Set.InjOn proj (ℱ_mid : Set (TwoFlag (Fin n) 1 (n - 2))) := by
    intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨_, hnot₁⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨_, hnot₂⟩ := Finset.mem_filter.mp hf₂
    rw [not_or, not_not] at hnot₁ hnot₂
    obtain ⟨hl₁, hu₁⟩ := hproj_spec f₁ hf₁
    obtain ⟨hl₂, hu₂⟩ := hproj_spec f₂ hf₂
    have hl_eq : f₁.lower.subtype (· ≠ 0) = f₂.lower.subtype (· ≠ 0) :=
      hl₁.symm.trans ((congrArg TwoFlag.lower heq).trans hl₂)
    have hu_eq : f₁.upper.subtype (· ≠ 0) = f₂.upper.subtype (· ≠ 0) :=
      hu₁.symm.trans ((congrArg TwoFlag.upper heq).trans hu₂)
    obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp f₁.card_lower
    obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp f₂.card_lower
    have hx₁0 : x₁ ≠ 0 := fun h ↦ hnot₁.1 (by rw [hx₁, h])
    have hx₂0 : x₂ ≠ 0 := fun h ↦ hnot₂.1 (by rw [hx₂, h])
    ext z
    · rcases eq_or_ne z 0 with rfl | hz0
      · simp [hx₁, hx₂, hx₁0.symm, hx₂0.symm]
      · have hm := Finset.ext_iff.mp hl_eq ⟨z, hz0⟩
        simpa using hm
    · rcases eq_or_ne z 0 with rfl | hz0
      · simp [hnot₁.2, hnot₂.2]
      · have hm := Finset.ext_iff.mp hu_eq ⟨z, hz0⟩
        simpa using hm
  have hind' : (twoFlagGraph V' 1 (n - 3)).IsIndepSet
      ((ℱ_mid.image proj : Finset (TwoFlag V' 1 (n - 3))) : Set _) := by
    intro g₁ hg₁ g₂ hg₂ hne12 hadj
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₁)
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₂)
    obtain ⟨hf₁ℱ, hnot₁⟩ := Finset.mem_filter.mp hf₁
    obtain ⟨hf₂ℱ, hnot₂⟩ := Finset.mem_filter.mp hf₂
    rw [not_or, not_not] at hnot₁ hnot₂
    obtain ⟨hl₁, hu₁⟩ := hproj_spec f₁ hf₁
    obtain ⟨hl₂, hu₂⟩ := hproj_spec f₂ hf₂
    have h13 : 1 + (n - 3) < Fintype.card V' := hV'_card ▸ h13_nat
    have h23 : Fintype.card V' < 2 * (n - 3) := hV'_card ▸ h23_nat
    obtain ⟨hunion', hdisj_l1', hdisj_l2'⟩ :=
      (twoFlagGraph_adj_iff_of_standing h13 h23 (proj f₁) (proj f₂)).mp hadj
    have hf₁₂ : f₁ ≠ f₂ := fun heq ↦ hne12 (congrArg proj heq)
    have hadj_orig : (twoFlagGraph (Fin n) 1 (n - 2)).Adj f₁ f₂ := by
      refine (twoFlagGraph_adj_iff_of_standing
        (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega) f₁ f₂).mpr ⟨?_, ?_, ?_⟩
      · ext z
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        rcases eq_or_ne z 0 with rfl | hz0
        · exact Or.inl hnot₁.2
        · have hm := (Finset.ext_iff.mp hunion' ⟨z, hz0⟩).mpr (Finset.mem_univ _)
          rw [hu₁, hu₂] at hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact Or.inl (Finset.mem_subtype.mp h1)
          · exact Or.inr (Finset.mem_subtype.mp h2)
      · rw [Finset.disjoint_left]
        intro z hzl hzu
        obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp f₁.card_lower
        have hx₁0 : x₁ ≠ 0 := fun h ↦ hnot₁.1 (by rw [hx₁, h])
        have hz0 : z ≠ 0 := by
          rw [hx₁] at hzl; rw [Finset.mem_singleton.mp hzl]; exact hx₁0
        have hz_l' : ⟨z, hz0⟩ ∈ (proj f₁).lower := by rw [hl₁]; exact Finset.mem_subtype.mpr hzl
        have hz_u' : ⟨z, hz0⟩ ∈ (proj f₂).upper := by rw [hu₂]; exact Finset.mem_subtype.mpr hzu
        exact Finset.disjoint_left.mp hdisj_l1' hz_l' hz_u'
      · rw [Finset.disjoint_left]
        intro z hzl hzu
        obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp f₂.card_lower
        have hx₂0 : x₂ ≠ 0 := fun h ↦ hnot₂.1 (by rw [hx₂, h])
        have hz0 : z ≠ 0 := by
          rw [hx₂] at hzl; rw [Finset.mem_singleton.mp hzl]; exact hx₂0
        have hz_l' : ⟨z, hz0⟩ ∈ (proj f₂).lower := by rw [hl₂]; exact Finset.mem_subtype.mpr hzl
        have hz_u' : ⟨z, hz0⟩ ∈ (proj f₁).upper := by rw [hu₁]; exact Finset.mem_subtype.mpr hzu
        exact Finset.disjoint_left.mp hdisj_l2' hz_l' hz_u'
    exact hℱ.isIndepSet hf₁ℱ hf₂ℱ hf₁₂ hadj_orig
  have hmid_le : #ℱ_mid ≤ (twoFlagGraph (Fin (n - 1)) 1 (n - 3)).indepNum := by
    calc #ℱ_mid
      _ = #(ℱ_mid.image proj) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (twoFlagGraph V' 1 (n - 3)).indepNum := hind'.card_le_indepNum
      _ = (twoFlagGraph (Fin (n - 1)) 1 (n - 3)).indepNum :=
          indepNum_eq_of_iso (twoFlagGraphIso (Fintype.equivFinOfCardEq hV'_card) 1 (n - 3))
  rw [← hℱ.card_eq]
  omega

/-- **Metsch's Theorem (`Theorem 1.2`, 2-flag form)**: for every finite type `V` with
`5 ≤ Fintype.card V`, the independence number of `twoFlagGraph V 1 (Fintype.card V - 2)` is
`(Fintype.card V).choose 3 + 2`. -/
theorem indepNum_twoFlagGraph_one_sub_two {V : Type*} [Fintype V] (h5 : 5 ≤ Fintype.card V) :
    (twoFlagGraph V 1 (Fintype.card V - 2)).indepNum = (Fintype.card V).choose 3 + 2 := by
  rw [indepNum_eq_of_iso (twoFlagGraphIso (Fintype.equivFin V) 1 (Fintype.card V - 2))]
  set n := Fintype.card V
  refine le_antisymm ?_ (TwoFlag.le_indepNum_twoFlagGraph_one_sub_two (by omega))
  have hn5 : 5 ≤ n := h5
  clear_value n
  induction n, hn5 using Nat.le_induction with
  | base =>
    rw [show (5 : ℕ) - 2 = 3 from rfl, indepNum_twoFlagGraph_fin_five_one_three]; decide
  | succ m hm ih =>
    have hstep := indepNum_twoFlagGraph_one_sub_two_step (by omega : 6 ≤ m + 1)
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m + 1 - 2 = m - 1 := by omega
    have hsub3 : m + 1 - 3 = m - 2 := by omega
    rw [hsub1, hsub2, hsub3] at hstep
    have hpascal : (m + 1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ m 2
    rw [hsub2, hpascal]
    omega

/-- **Metsch's Theorem (`Theorem 1.2`, set-flag form)**: for every finite type `V` with
`5 ≤ Fintype.card V`, the independence number of `setFlagGraph V {1, Fintype.card V - 2}` is
`(Fintype.card V).choose 3 + 2`. -/
theorem indepNum_setFlagGraph_one_sub_two {V : Type*} [Fintype V] (h5 : 5 ≤ Fintype.card V) :
    (setFlagGraph V {1, Fintype.card V - 2}).indepNum = (Fintype.card V).choose 3 + 2 := by
  rw [indepNum_setFlagGraph_pair (by omega), indepNum_twoFlagGraph_one_sub_two h5]

end MetschTheorem

end Papers.arxiv_2506_20556
