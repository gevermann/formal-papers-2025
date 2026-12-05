module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, "Stack-sorting preimages and
   0-1-trees", arXiv:2505.18295, https://arxiv.org/abs/2505.18295, DOI:
   https://doi.org/10.46298/dmtcs.16393. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarBinaryTree.ZeroOneTree
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Papers.arxiv_2505_18295.LayeredPermutations

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stack-Sorting Preimages of $\{231, 312\}$-Avoiding Permutations

Formalization of Section 4 of Miklós Bóna, *Stack-sorting preimages and 0-1 trees*
(`arXiv:2505.18295`, DMTCS vol. 28:1, 2026), determining the cardinality
$f_n = |s^{-1}(\mathrm{Av}_n(231, 312))|$ via layered permutations and the two-way gluing
decomposition.

## Main declarations

- `Papers.arxiv_2505_18295.stackPreimage231And312`, `Papers.arxiv_2505_18295.fSeq`:
  the West stack-sorting preimage $s^{-1}(\mathrm{Av}_n(231, 312))$ and its counting sequence
  $f_n$ (with $f_0 = 0$).
- `Papers.arxiv_2505_18295.lowSubset`, `Papers.arxiv_2505_18295.interleavedSubset`:
  the two valid value-set choices in the gluing decomposition (Figure 5).
- `Papers.arxiv_2505_18295.fSeq_recurrence`, `Papers.arxiv_2505_18295.fSeq_eq_booleanCatalan`:
  the recurrence $f_n = 2 f_{n-1} + 2 \sum_{i=2}^{n-1} f_{i-1} f_{n-i}$ ($n \ge 2$)
  and equality $f_n = a_n$ with the Boolean-Catalan numbers for all $n \ge 0$.
- `Papers.arxiv_2505_18295.example42_perm1`, `Papers.arxiv_2505_18295.example42_perm2`,
  `Papers.arxiv_2505_18295.example42_preimage1`,
  `Papers.arxiv_2505_18295.example42_preimage2`,
  `Papers.arxiv_2505_18295.example42_witnesses`:
  concrete witnesses for the two gluing choices and their $S_{10}$ preimages in Example 4.2.

## Source correspondence

Corresponds to Section 4 of `0-1-trees_final.tex`:
- Figure 4: `IsLayered`, `mem_avoids231And312_iff_isLayered`,
  `card_avoids231And312` (exported via `Papers.arxiv_2505_18295.LayeredPermutations`).
- Theorem 4.1: `fSeq_recurrence`, `fSeq_eq_booleanCatalan`, `fSeq_zero`,
  `fSeq_one`, `fSeq_two`, `fSeq_three`.
- Example 4.2 and Figure 5:
  `lowSubset`, `interleavedSubset`, `example42_perm1`, `example42_perm2`,
  `example42_preimage1`, `example42_preimage2`, `example42_witnesses`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_18295

section Definitions

/-- The counting sequence $f_n = |s^{-1}(\mathrm{Av}_n(231, 312))|$ for $n \ge 1$, with
$f_0 = 0$. -/
def fSeq : ℕ → ℕ
  | 0 => 0
  | n + 1 => (stackPreimage231And312 (n + 1)).card

@[simp, grind =]
theorem fSeq_zero : fSeq 0 = 0 := rfl

@[simp, grind =]
theorem fSeq_succ (n : ℕ) : fSeq (n + 1) = (stackPreimage231And312 (n + 1)).card := rfl

theorem fSeq_eq_card {n : ℕ} (hn : 1 ≤ n) : fSeq n = (stackPreimage231And312 n).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm]; rfl

end Definitions

section GluingDecomposition

attribute [local irreducible] layeredGluePerm

/-- Choice 1 for the value subset `S` of `L` (Figure 5): `{0, ..., k - 1}` (all entries of `L`
are smaller than all entries of `R`). -/
def lowSubset (k m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun y : Fin m ↦ y.val < k

/-- Choice 2 for the value subset `S` of `L` (Figure 5):
`{0, ..., k - ℓ₁ - 1} ∪ {k - ℓ₁ + r₁, ..., k + r₁ - 1}`, uniting the last layer of `s(L)` of
length `ℓ₁` with the first layer of `s(R)` of length `r₁`. -/
def interleavedSubset (k m ℓ₁ r₁ : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun y : Fin m ↦
    y.val < k - ℓ₁ ∨ (k - ℓ₁ + r₁ ≤ y.val ∧ y.val < k + r₁)

theorem lowSubset_card {k m : ℕ} (hk : k ≤ m) : (lowSubset k m).card = k :=
  card_fin_filter_lt hk

theorem interleavedSubset_card {k m ℓ₁ r₁ : ℕ} (hk : k ≤ m) (hℓ₁ : ℓ₁ ≤ k)
    (hr₁ : r₁ ≤ m - k) : (interleavedSubset k m ℓ₁ r₁).card = k := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  have himg : (interleavedSubset k m ℓ₁ r₁).image Fin.val =
      Finset.range (k - ℓ₁) ∪ Finset.Ico (k - ℓ₁ + r₁) (k + r₁) := by
    ext x; simp only [interleavedSubset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; have hxm : x < m := by rcases hx with h | ⟨_, h⟩ <;> omega
      exact ⟨⟨x, hxm⟩, hx, rfl⟩
  rw [himg, Finset.card_union_of_disjoint]
  · rw [Finset.card_range, Nat.card_Ico]; omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2; simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega

private theorem interleavedSubset_add_card {k r ℓ₁ r₁ : ℕ} (hℓ₁ : ℓ₁ ≤ k) (hr₁ : r₁ ≤ r) :
    (interleavedSubset k (k + r) ℓ₁ r₁).card = k :=
  interleavedSubset_card (m := k + r) (Nat.le_add_right k r) hℓ₁
    (by have hsub : k + r - k = r := Nat.add_sub_cancel_left k r; omega)

theorem lowSubset_ne_interleavedSubset {k m ℓ₁ r₁ : ℕ} (hℓ₁_pos : 1 ≤ ℓ₁) (hℓ₁ : ℓ₁ ≤ k)
    (hr₁_pos : 1 ≤ r₁) (hk : k ≤ m) :
    lowSubset k m ≠ interleavedSubset k m ℓ₁ r₁ := by
  intro h
  have hy : (⟨k - ℓ₁, by omega⟩ : Fin m) ∈ lowSubset k m := by
    simp only [lowSubset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h] at hy; simp only [interleavedSubset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  omega

private theorem orderEmbOfFin_lowSubset {k r : ℕ} (u : Fin k) :
    ((lowSubset k (k + r)).orderEmbOfFin
      (lowSubset_card (Nat.le_add_right k r)) u).val = u.val := by
  let g : Fin k → Fin (k + r) := fun w ↦ ⟨w.val, by omega⟩
  have hg_mono : StrictMono g := fun _ _ hw ↦ hw
  have hg_img : Finset.univ.image g = lowSubset k (k + r) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [lowSubset, Finset.mem_filter, Finset.mem_univ, true_and, g]; exact w.isLt
    · rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin,
        lowSubset_card (Nat.le_add_right k r)]
  exact congrArg Fin.val (congrFun (strictMono_eq_of_image_eq
    ((lowSubset k (k + r)).orderEmbOfFin (lowSubset_card (Nat.le_add_right k r))).strictMono
    hg_mono ((Finset.image_orderEmbOfFin_univ _ _).trans hg_img.symm)) u)

private theorem orderEmbOfFin_compl_lowSubset {k r : ℕ} (v : Fin r) :
    ((lowSubset k (k + r))ᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, lowSubset_card (Nat.le_add_right k r),
        Nat.add_sub_cancel_left]) v).val = k + v.val := by
  set hSc : (lowSubset k (k + r))ᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, lowSubset_card (Nat.le_add_right k r),
      Nat.add_sub_cancel_left]
  let g : Fin r → Fin (k + r) := fun w ↦ ⟨k + w.val, by omega⟩
  have hg_mono : StrictMono g := fun _ _ hw ↦ by
    rw [Fin.lt_def]; dsimp [g]; exact Nat.add_lt_add_left hw k
  have hg_img : Finset.univ.image g = (lowSubset k (k + r))ᶜ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [lowSubset, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, g]
      omega
    · rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin,
        hSc]
  exact congrArg Fin.val (congrFun (strictMono_eq_of_image_eq
    ((lowSubset k (k + r))ᶜ.orderEmbOfFin hSc).strictMono hg_mono
    ((Finset.image_orderEmbOfFin_univ _ _).trans hg_img.symm)) v)

private theorem joinBySubset_lowSubset_mem {k r : ℕ}
    {α : Equiv.Perm (Fin k)} {β : Equiv.Perm (Fin r)}
    (hα : α ∈ avoids231And312 k) (hβ : β ∈ avoids231And312 r) :
    joinBySubset (lowSubset_card (Nat.le_add_right k r)) α β ∈ avoids231And312 (k + r) := by
  rw [mem_avoids231And312_iff_isLayered] at hα hβ ⊢
  set σ := joinBySubset (lowSubset_card (Nat.le_add_right k r)) α β
  have hlt : ∀ (x : Fin (k + r)) (hx : x.val < k),
      (σ x).val = (α ⟨x.val, hx⟩).val ∧ (σ x).val < k := fun x hx ↦ by
    rw [joinBySubset_apply_lt (lowSubset_card (Nat.le_add_right k r)) α β hx,
      orderEmbOfFin_lowSubset]
    exact ⟨rfl, (α ⟨x.val, hx⟩).isLt⟩
  have hge : ∀ (x : Fin (k + r)) (hx : k ≤ x.val),
      (σ x).val = k + (β ⟨x.val - k, by omega⟩).val ∧ k ≤ (σ x).val := fun x hx ↦ by
    rw [joinBySubset_apply_ge (lowSubset_card (Nat.le_add_right k r)) α β hx,
      orderEmbOfFin_compl_lowSubset]
    exact ⟨rfl, Nat.le_add_right k _⟩
  intro a b hab hba
  by_cases hbk : b.val < k
  · have hak : a.val < k := (Fin.lt_def.mp hab).trans hbk
    have h1 := hα ⟨a.val, hak⟩ ⟨b.val, hbk⟩ hab
      (Fin.lt_def.mpr (by rw [← (hlt b hbk).1, ← (hlt a hak).1]; exact hba))
    refine ⟨fun c hac hcb ↦ ?_, fun d hbd ↦ ?_⟩
    · have hck : c.val < k := (Fin.le_def.mp hcb).trans_lt hbk
      have hc := h1.1 ⟨c.val, hck⟩ hac hcb
      rw [Fin.le_def, Fin.le_def, (hlt b hbk).1, (hlt c hck).1, (hlt a hak).1]; exact hc
    · by_cases hdk : d.val < k
      · rcases h1.2 ⟨d.val, hdk⟩ hbd with hd1 | hd2
        · left; rw [Fin.lt_def, (hlt d hdk).1, (hlt b hbk).1]; exact hd1
        · right; rw [Fin.lt_def, (hlt a hak).1, (hlt d hdk).1]; exact hd2
      · right; rw [Fin.lt_def]; have := (hlt a hak).2; have := (hge d (Nat.not_lt.mp hdk)).2; omega
  · have hb_ge : k ≤ b.val := Nat.not_lt.mp hbk
    have ha_ge : k ≤ a.val := by
      by_contra ha_lt
      have := (hlt a (Nat.not_le.mp ha_lt)).2; have := (hge b hb_ge).2
      rw [Fin.lt_def] at hba; omega
    have h1 := hβ ⟨a.val - k, by omega⟩ ⟨b.val - k, by omega⟩
      (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.lt_def.mpr (by
        have hba' : (σ b).val < (σ a).val := hba; rw [(hge b hb_ge).1, (hge a ha_ge).1] at hba'
        exact Nat.lt_of_add_lt_add_left hba'))
    refine ⟨fun c hac hcb ↦ ?_, fun d hbd ↦ ?_⟩
    · have hc_ge : k ≤ c.val := ha_ge.trans (Fin.le_def.mp hac)
      have hc := h1.1 ⟨c.val - k, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr (by dsimp; omega))
      rw [Fin.le_def, Fin.le_def, (hge b hb_ge).1, (hge c hc_ge).1, (hge a ha_ge).1]
      exact ⟨Nat.add_le_add_left hc.1 k, Nat.add_le_add_left hc.2 k⟩
    · have hd_ge : k ≤ d.val := hb_ge.trans (Fin.le_def.mp hbd.le)
      rcases h1.2 ⟨d.val - k, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)) with hd1 | hd2
      · left; rw [Fin.lt_def, (hge d hd_ge).1, (hge b hb_ge).1]; exact Nat.add_lt_add_left hd1 k
      · right; rw [Fin.lt_def, (hge a ha_ge).1, (hge d hd_ge).1]; exact Nat.add_lt_add_left hd2 k

private theorem orderEmbOfFin_interleavedSubset {k r ℓ₁ r₁ : ℕ}
    (hℓ₁ : ℓ₁ ≤ k) (hr₁ : r₁ ≤ r) (u : Fin k) :
    ((interleavedSubset k (k + r) ℓ₁ r₁).orderEmbOfFin
      (interleavedSubset_add_card hℓ₁ hr₁) u).val =
      if u.val < k - ℓ₁ then u.val else u.val + r₁ := by
  let hS := interleavedSubset_add_card hℓ₁ hr₁
  let g : Fin k → Fin (k + r) := fun w ↦
    ⟨if w.val < k - ℓ₁ then w.val else w.val + r₁, by split_ifs <;> omega⟩
  have hg_mono : StrictMono g := fun _ _ hw ↦ by
    rw [Fin.lt_def]; dsimp only [g]; split_ifs <;> omega
  have hg_img : Finset.univ.image g = interleavedSubset k (k + r) ℓ₁ r₁ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [interleavedSubset, Finset.mem_filter, Finset.mem_univ, true_and, g]
      split_ifs <;> omega
    · rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin,
        hS]
  exact congrArg Fin.val (congrFun (strictMono_eq_of_image_eq
    ((interleavedSubset k (k + r) ℓ₁ r₁).orderEmbOfFin hS).strictMono hg_mono
    ((Finset.image_orderEmbOfFin_univ _ _).trans hg_img.symm)) u)

private theorem orderEmbOfFin_compl_interleavedSubset {k r ℓ₁ r₁ : ℕ}
    (hℓ₁ : ℓ₁ ≤ k) (hr₁ : r₁ ≤ r) (v : Fin r) :
    ((interleavedSubset k (k + r) ℓ₁ r₁)ᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, interleavedSubset_add_card hℓ₁ hr₁,
        Nat.add_sub_cancel_left]) v).val =
      if v.val < r₁ then k - ℓ₁ + v.val else k + v.val := by
  let hS := interleavedSubset_add_card hℓ₁ hr₁
  have hSc : (interleavedSubset k (k + r) ℓ₁ r₁)ᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
  let g : Fin r → Fin (k + r) := fun w ↦
    ⟨if w.val < r₁ then k - ℓ₁ + w.val else k + w.val, by split_ifs <;> omega⟩
  have hg_mono : StrictMono g := fun _ _ hw ↦ by
    rw [Fin.lt_def]; dsimp only [g]; split_ifs <;> omega
  have hg_img : Finset.univ.image g = (interleavedSubset k (k + r) ℓ₁ r₁)ᶜ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
      simp only [interleavedSubset, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        g]
      split_ifs <;> omega
    · rw [Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin,
        hSc]
  exact congrArg Fin.val (congrFun (strictMono_eq_of_image_eq
    ((interleavedSubset k (k + r) ℓ₁ r₁)ᶜ.orderEmbOfFin hSc).strictMono hg_mono
    ((Finset.image_orderEmbOfFin_univ _ _).trans hg_img.symm)) v)

private theorem joinBySubset_interleavedSubset_mem {k' r' : ℕ}
    {α : Equiv.Perm (Fin (k' + 1))} {β : Equiv.Perm (Fin (r' + 1))}
    (hα : α ∈ avoids231And312 (k' + 1)) (hβ : β ∈ avoids231And312 (r' + 1)) :
    joinBySubset (interleavedSubset_add_card (lastLayerLen_le α) (firstLayerLen_le β)) α β ∈
      avoids231And312 (k' + 1 + (r' + 1)) := by
  obtain ⟨ℓ₁, hℓ₁_eq⟩ : ∃ n, n = lastLayerLen α := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁_eq⟩ : ∃ n, n = firstLayerLen β := ⟨_, rfl⟩
  have hℓ₁_pos : 1 ≤ ℓ₁ := hℓ₁_eq ▸ lastLayerLen_pos α
  have hℓ₁_le : ℓ₁ ≤ k' + 1 := hℓ₁_eq ▸ lastLayerLen_le α
  have hr₁_pos : 1 ≤ r₁ := hr₁_eq ▸ firstLayerLen_pos β
  have hr₁_le : r₁ ≤ r' + 1 := hr₁_eq ▸ firstLayerLen_le β
  have hS : (interleavedSubset (k' + 1) (k' + 1 + (r' + 1)) ℓ₁ r₁).card = k' + 1 :=
    interleavedSubset_add_card hℓ₁_le hr₁_le
  let σ := joinBySubset hS α β
  have hσ_eq : joinBySubset
      (interleavedSubset_add_card (lastLayerLen_le α) (firstLayerLen_le β)) α β = σ := by
    subst hℓ₁_eq hr₁_eq; rfl
  rw [hσ_eq, mem_avoids231And312_iff_isLayered]
  have hA : ∀ (x : Fin (k' + 1 + (r' + 1))) (hx : x.val < k' + 1 - ℓ₁),
      (σ x).val = (α ⟨x.val, by omega⟩).val ∧ (σ x).val < k' + 1 - ℓ₁ := by
    intro x hx; have hx' : x.val < k' + 1 := by omega
    rw [joinBySubset_apply_lt hS α β hx', orderEmbOfFin_interleavedSubset hℓ₁_le hr₁_le]
    have hα_lt : (α ⟨x.val, hx'⟩).val < k' + 1 - ℓ₁ := by
      by_contra hge
      have hmem := (lastLayer_val_ge_iff hα ⟨x.val, hx'⟩).mp (by rw [← hℓ₁_eq]; omega)
      rw [← hℓ₁_eq] at hmem; dsimp only at hmem; omega
    simp only [hα_lt, ↓reduceIte, and_self]
  have hB : ∀ (x : Fin (k' + 1 + (r' + 1))) (hx1 : k' + 1 - ℓ₁ ≤ x.val) (hx2 : x.val < k' + 1),
      (σ x).val = (α ⟨x.val, hx2⟩).val + r₁ ∧
        k' + 1 - ℓ₁ + r₁ ≤ (σ x).val ∧ (σ x).val < k' + 1 + r₁ := by
    intro x hx1 hx2
    rw [joinBySubset_apply_lt hS α β hx2, orderEmbOfFin_interleavedSubset hℓ₁_le hr₁_le]
    have hα_ge : k' + 1 - ℓ₁ ≤ (α ⟨x.val, hx2⟩).val := by
      have hmem := (lastLayer_val_ge_iff hα ⟨x.val, hx2⟩).mpr (by rw [← hℓ₁_eq]; exact hx1)
      rwa [← hℓ₁_eq] at hmem
    simp only [not_lt.mpr hα_ge, ↓reduceIte]
    exact ⟨trivial, Nat.add_le_add_right hα_ge r₁, Nat.add_lt_add_right (α _).isLt r₁⟩
  have hC : ∀ (x : Fin (k' + 1 + (r' + 1))) (hx1 : k' + 1 ≤ x.val)
      (hx2 : x.val < k' + 1 + r₁),
      (σ x).val = k' + 1 - ℓ₁ + (β ⟨x.val - (k' + 1), by omega⟩).val ∧
        k' + 1 - ℓ₁ ≤ (σ x).val ∧ (σ x).val < k' + 1 - ℓ₁ + r₁ := by
    intro x hx1 hx2
    rw [joinBySubset_apply_ge hS α β hx1,
      orderEmbOfFin_compl_interleavedSubset hℓ₁_le hr₁_le]
    have hβ_lt : (β ⟨x.val - (k' + 1), by omega⟩).val < r₁ := by
      have hmem := (firstLayer_val_lt_iff hβ ⟨x.val - (k' + 1), by omega⟩).mpr (by dsimp; omega)
      rwa [← hr₁_eq] at hmem
    simp only [hβ_lt, ↓reduceIte]
    exact ⟨trivial, Nat.le_add_right _ _, Nat.add_lt_add_left hβ_lt _⟩
  have hD : ∀ (x : Fin (k' + 1 + (r' + 1))) (hx : k' + 1 + r₁ ≤ x.val),
      (σ x).val = k' + 1 + (β ⟨x.val - (k' + 1), by omega⟩).val ∧ k' + 1 + r₁ ≤ (σ x).val := by
    intro x hx
    rw [joinBySubset_apply_ge hS α β (by omega),
      orderEmbOfFin_compl_interleavedSubset hℓ₁_le hr₁_le]
    have hβ_ge : r₁ ≤ (β ⟨x.val - (k' + 1), by omega⟩).val := by
      by_contra hlt
      have hidx := (firstLayer_val_lt_iff hβ ⟨x.val - (k' + 1), by omega⟩).mp
        (by rw [← hr₁_eq]; omega)
      rw [← hr₁_eq] at hidx; dsimp only at hidx; omega
    simp only [not_lt.mpr hβ_ge, ↓reduceIte]; exact ⟨trivial, Nat.add_le_add_left hβ_ge _⟩
  have hBC_anti : ∀ (x y : Fin (k' + 1 + (r' + 1))),
      k' + 1 - ℓ₁ ≤ x.val → x < y → y.val < k' + 1 + r₁ → σ y < σ x := by
    intro x y hx1 hxy hy2
    by_cases hyk : y.val < k' + 1
    · have hxk : x.val < k' + 1 := (Fin.lt_def.mp hxy).trans hyk
      rw [Fin.lt_def, (hB x hx1 hxk).1, (hB y (hx1.trans (Fin.le_def.mp hxy.le)) hyk).1]
      exact Nat.add_lt_add_right
        (lastLayer_anti hα (i := ⟨x.val, hxk⟩) (j := ⟨y.val, hyk⟩) (Fin.lt_def.mpr hxy)
          (by rw [← hℓ₁_eq]; exact hx1)) r₁
    · by_cases hxk : x.val < k' + 1
      · have h1 := (hB x hx1 hxk).2.1; have h2 := (hC y (Nat.not_lt.mp hyk) hy2).2.2
        rw [Fin.lt_def]; omega
      · have hx_ge : k' + 1 ≤ x.val := Nat.not_lt.mp hxk
        rw [Fin.lt_def, (hC x hx_ge ((Fin.lt_def.mp hxy).trans hy2)).1,
          (hC y (hx_ge.trans (Fin.le_def.mp hxy.le)) hy2).1]
        have hanti := firstLayer_anti hβ (i := ⟨x.val - (k' + 1), by omega⟩)
          (j := ⟨y.val - (k' + 1), by omega⟩) (Fin.lt_def.mpr (by dsimp; omega))
          (by rw [← hr₁_eq]; dsimp; omega)
        omega
  have hval_lt : ∀ x y : Fin (k' + 1 + (r' + 1)),
      (x.val < k' + 1 - ℓ₁ ∧ k' + 1 - ℓ₁ ≤ y.val) ∨
        (x.val < k' + 1 + r₁ ∧ k' + 1 + r₁ ≤ y.val) →
      (σ x).val < (σ y).val := by
    rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩)
    · have hx_b := (hA x hx).2
      by_cases hy1 : y.val < k' + 1
      · have hy_b := (hB y hy hy1).2.1; omega
      · by_cases hy2 : y.val < k' + 1 + r₁
        · have hy_b := (hC y (Nat.not_lt.mp hy1) hy2).2.1; omega
        · have hy_b := (hD y (Nat.not_lt.mp hy2)).2; omega
    · have hy_b := (hD y hy).2
      by_cases hx1 : x.val < k' + 1 - ℓ₁
      · have hx_b := (hA x hx1).2; omega
      · by_cases hx2 : x.val < k' + 1
        · have hx_b := (hB x (Nat.not_lt.mp hx1) hx2).2.2; omega
        · have hx_b := (hC x (Nat.not_lt.mp hx2) hx).2.2; omega
  have hlayα := (mem_avoids231And312_iff_isLayered α).mp hα
  have hlayβ := (mem_avoids231And312_iff_isLayered β).mp hβ
  intro a b hab hba
  by_cases hbA : b.val < k' + 1 - ℓ₁
  · have haA : a.val < k' + 1 - ℓ₁ := (Fin.lt_def.mp hab).trans hbA
    have h1 := hlayα ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
      (Fin.lt_def.mpr (by rw [← (hA b hbA).1, ← (hA a haA).1]; exact hba))
    refine ⟨fun c hac hcb ↦ ?_, fun d hbd ↦ ?_⟩
    · have hcA : c.val < k' + 1 - ℓ₁ := (Fin.le_def.mp hcb).trans_lt hbA
      have hc := h1.1 ⟨c.val, by omega⟩ hac hcb
      rw [Fin.le_def, Fin.le_def, (hA b hbA).1, (hA c hcA).1, (hA a haA).1]; exact hc
    · by_cases hdA : d.val < k' + 1 - ℓ₁
      · rcases h1.2 ⟨d.val, by omega⟩ hbd with hd1 | hd2
        · left; rw [Fin.lt_def, (hA d hdA).1, (hA b hbA).1]; exact hd1
        · right; rw [Fin.lt_def, (hA a haA).1, (hA d hdA).1]; exact hd2
      · right; exact hval_lt a d (Or.inl ⟨haA, Nat.not_lt.mp hdA⟩)
  · have ha_geA : k' + 1 - ℓ₁ ≤ a.val := by
      by_contra haA
      exact not_lt_of_gt (hval_lt a b (Or.inl ⟨Nat.not_le.mp haA, Nat.not_lt.mp hbA⟩)) hba
    by_cases haD : k' + 1 + r₁ ≤ a.val
    · have hbD : k' + 1 + r₁ ≤ b.val := haD.trans (Fin.le_def.mp hab.le)
      have h1 := hlayβ ⟨a.val - (k' + 1), by omega⟩ ⟨b.val - (k' + 1), by omega⟩
        (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by
          have hba' : (σ b).val < (σ a).val := hba
          rw [(hD b hbD).1, (hD a haD).1] at hba'; exact Nat.lt_of_add_lt_add_left hba'))
      refine ⟨fun c hac hcb ↦ ?_, fun d hbd ↦ ?_⟩
      · have hcD : k' + 1 + r₁ ≤ c.val := haD.trans (Fin.le_def.mp hac)
        have hc := h1.1 ⟨c.val - (k' + 1), by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
          (Fin.le_def.mpr (by dsimp; omega))
        rw [Fin.le_def, Fin.le_def, (hD b hbD).1, (hD c hcD).1, (hD a haD).1]
        exact ⟨Nat.add_le_add_left hc.1 _, Nat.add_le_add_left hc.2 _⟩
      · have hdD : k' + 1 + r₁ ≤ d.val := hbD.trans (Fin.le_def.mp hbd.le)
        rcases h1.2 ⟨d.val - (k' + 1), by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)) with hd1 | hd2
        · left; rw [Fin.lt_def, (hD d hdD).1, (hD b hbD).1]; exact Nat.add_lt_add_left hd1 _
        · right; rw [Fin.lt_def, (hD a haD).1, (hD d hdD).1]; exact Nat.add_lt_add_left hd2 _
    · have hb_ltD : b.val < k' + 1 + r₁ := by
        by_contra hbD
        exact not_lt_of_gt (hval_lt a b (Or.inr ⟨Nat.not_le.mp haD, Nat.not_lt.mp hbD⟩)) hba
      refine ⟨fun c hac hcb ↦ ⟨?_, ?_⟩, fun d hbd ↦ ?_⟩
      · rcases eq_or_lt_of_le hcb with rfl | hcb'
        · exact le_rfl
        · exact le_of_lt (hBC_anti c b (ha_geA.trans (Fin.le_def.mp hac)) hcb' hb_ltD)
      · rcases eq_or_lt_of_le hac with rfl | hac'
        · exact le_rfl
        · exact le_of_lt (hBC_anti a c ha_geA hac' ((Fin.le_def.mp hcb).trans_lt hb_ltD))
      · by_cases hdD : d.val < k' + 1 + r₁
        · left; exact hBC_anti b d (Nat.not_lt.mp hbA) hbd hdD
        · right; exact hval_lt a d (Or.inr ⟨Nat.not_le.mp haD, Nat.not_lt.mp hdD⟩)

private theorem subset_eq_lowSubset_of_lt {k m : ℕ} (hk : k ≤ m) {S : Finset (Fin m)}
    (hS : S.card = k) (hlt : ∀ y ∈ S, ∀ z ∈ Sᶜ, y < z) : S = lowSubset k m := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [lowSubset_card hk, hS])
  intro y hy; simp only [lowSubset, Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hge
  have hnot_sub : ¬ Finset.Iic y ⊆ S := fun hsub ↦ by
    have hc := Finset.card_le_card hsub; rw [Fin.card_Iic, hS] at hc; omega
  obtain ⟨z, hz_le, hz_not⟩ := Finset.not_subset.mp hnot_sub
  exact not_lt_of_ge (Finset.mem_Iic.mp hz_le) (hlt y hy z (Finset.mem_compl.mpr hz_not))



private theorem joinBySubset_mem_avoids231And312_iff {k' r' : ℕ}
    {S : Finset (Fin (k' + 1 + (r' + 1)))} (hS : S.card = k' + 1)
    {α : Equiv.Perm (Fin (k' + 1))} {β : Equiv.Perm (Fin (r' + 1))}
    (hα : α ∈ avoids231And312 (k' + 1)) (hβ : β ∈ avoids231And312 (r' + 1)) :
    joinBySubset hS α β ∈ avoids231And312 (k' + 1 + (r' + 1)) ↔
      S = lowSubset (k' + 1) (k' + 1 + (r' + 1)) ∨
        S = interleavedSubset (k' + 1) (k' + 1 + (r' + 1))
          (lastLayerLen α) (firstLayerLen β) := by
  have hk_le : k' + 1 ≤ k' + 1 + (r' + 1) := Nat.le_add_right _ _
  set σ := joinBySubset hS α β
  have hSc : Sᶜ.card = r' + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
  have hσ_mem_S : ∀ (x : Fin (k' + 1 + (r' + 1))) (hx : x.val < k' + 1), σ x ∈ S := fun x hx ↦ by
    rw [joinBySubset_apply_lt hS α β hx]; exact Finset.orderEmbOfFin_mem S hS _
  have hσ_mem_Sc : ∀ (x : Fin (k' + 1 + (r' + 1))) (hx : k' + 1 ≤ x.val), σ x ∈ Sᶜ := fun x hx ↦ by
    rw [joinBySubset_apply_ge hS α β hx]; exact Finset.orderEmbOfFin_mem Sᶜ hSc _
  have hα_order : ∀ (x y : Fin (k' + 1 + (r' + 1))) (hx : x.val < k' + 1) (hy : y.val < k' + 1),
      σ x < σ y ↔ α ⟨x.val, hx⟩ < α ⟨y.val, hy⟩ := fun x y hx hy ↦ by
    rw [joinBySubset_apply_lt hS α β hx, joinBySubset_apply_lt hS α β hy]
    exact (S.orderEmbOfFin hS).lt_iff_lt
  have hβ_order : ∀ (x y : Fin (k' + 1 + (r' + 1))) (hx : k' + 1 ≤ x.val) (hy : k' + 1 ≤ y.val),
      σ x < σ y ↔ β ⟨x.val - (k' + 1), by omega⟩ < β ⟨y.val - (k' + 1), by omega⟩ :=
    fun x y hx hy ↦ by
      rw [joinBySubset_apply_ge hS α β hx, joinBySubset_apply_ge hS α β hy]
      exact (Sᶜ.orderEmbOfFin hSc).lt_iff_lt
  constructor
  · intro hσ
    have h231 := (Equiv.Perm.avoidsPattern_perm231_iff σ).mp (mem_avoids231And312.mp hσ).1
    have h312 := (Equiv.Perm.avoidsPattern_perm312_iff σ).mp (mem_avoids231And312.mp hσ).2
    let xL : Fin (k' + 1 + (r' + 1)) := ⟨k', by omega⟩
    let xR : Fin (k' + 1 + (r' + 1)) := ⟨k' + 1, by omega⟩
    have hxLR : xL < xR := Fin.lt_def.mpr (by dsimp [xL, xR]; omega)
    have hneLR : σ xL ≠ σ xR := fun h ↦ hxLR.ne (σ.injective h)
    rcases lt_or_gt_of_ne hneLR with hltLR | hgtLR
    · left
      have hcross : ∀ (x y : Fin (k' + 1 + (r' + 1))),
          x.val < k' + 1 → k' + 1 ≤ y.val → σ x < σ y := by
        intro x y hx hy; by_contra hnot
        have hyx : σ y < σ x := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦
          (by omega : x.val ≠ y.val) (congrArg Fin.val (σ.injective h.symm))
        have hxk_lt : ∀ z : Fin (k' + 1 + (r' + 1)), z.val < k' + 1 → σ z < σ xR := by
          intro z hz
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hz) with hzeq | hzlt
          · have hz_eq : z = xL := Fin.ext hzeq; rw [hz_eq]; exact hltLR
          · by_contra hnot_z
            have hz_gt : σ xR < σ z := lt_of_le_of_ne (not_lt.mp hnot_z) fun h ↦
              (by dsimp [xR]; omega : z.val ≠ xR.val) (congrArg Fin.val (σ.injective h.symm))
            exact h312 z xL xR (Fin.lt_def.mpr (by dsimp [xL]; omega)) hxLR ⟨hltLR, hz_gt⟩
        have hLy_lt : ∀ w : Fin (k' + 1 + (r' + 1)), k' + 1 ≤ w.val → σ xL < σ w := by
          intro w hw
          rcases eq_or_lt_of_le hw with hweq | hwgt
          · have hw_eq : w = xR := Fin.ext hweq.symm; rw [hw_eq]; exact hltLR
          · by_contra hnot_w
            have hw_lt : σ w < σ xL := lt_of_le_of_ne (not_lt.mp hnot_w) fun h ↦
              (by dsimp [xL]; omega : w.val ≠ xL.val) (congrArg Fin.val (σ.injective h))
            exact h231 xL xR w hxLR (Fin.lt_def.mpr (by dsimp [xR]; omega)) ⟨hw_lt, hltLR⟩
        have hxL_lt_y : σ xL < σ y := hLy_lt y hy
        have hx_ne_xL : x ≠ xL := fun h ↦ by subst h; exact not_lt_of_gt hxL_lt_y hyx
        have hx_lt_xL : x < xL := Fin.lt_def.mpr (by
          have : x.val ≠ k' := fun h ↦ hx_ne_xL (Fin.ext h); dsimp [xL]; omega)
        exact h312 x xL y hx_lt_xL (hxLR.trans_le (Fin.le_def.mpr (by dsimp [xR]; omega)))
          ⟨hxL_lt_y, hyx⟩
      refine subset_eq_lowSubset_of_lt hk_le hS fun u hu v hv ↦ ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ((Finset.image_orderEmbOfFin_univ S hS).symm ▸ hu)
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ((Finset.image_orderEmbOfFin_univ Sᶜ hSc).symm ▸ hv)
      let x : Fin (k' + 1 + (r' + 1)) := ⟨(α.symm a).val, by have := (α.symm a).isLt; omega⟩
      let y : Fin (k' + 1 + (r' + 1)) := ⟨k' + 1 + (β.symm b).val, by omega⟩
      have hx_eq : σ x = S.orderEmbOfFin hS a := by
        rw [joinBySubset_apply_lt hS α β (α.symm a).isLt]; simp [x]
      have hy_eq : σ y = Sᶜ.orderEmbOfFin hSc b := by
        rw [joinBySubset_apply_ge hS α β (by dsimp [y]; omega)]
        have hb_idx : (⟨y.val - (k' + 1), by omega⟩ : Fin (r' + 1)) = β.symm b :=
          Fin.ext (by dsimp [y]; omega)
        rw [hb_idx, β.apply_symm_apply]
      rw [← hx_eq, ← hy_eq]; exact hcross x y (α.symm a).isLt (by dsimp [y]; omega)
    · right
      obtain ⟨ℓ₁, hℓ₁_eq⟩ : ∃ n, n = lastLayerLen α := ⟨_, rfl⟩
      obtain ⟨r₁, hr₁_eq⟩ : ∃ n, n = firstLayerLen β := ⟨_, rfl⟩
      have hℓ₁_pos : 1 ≤ ℓ₁ := hℓ₁_eq ▸ lastLayerLen_pos α
      have hℓ₁_le : ℓ₁ ≤ k' + 1 := hℓ₁_eq ▸ lastLayerLen_le α
      have hr₁_pos : 1 ≤ r₁ := hr₁_eq ▸ firstLayerLen_pos β
      have hr₁_le : r₁ ≤ r' + 1 := hr₁_eq ▸ firstLayerLen_le β
      have hA_cross : ∀ x y : Fin (k' + 1 + (r' + 1)),
          x.val < k' + 1 - ℓ₁ → k' + 1 - ℓ₁ ≤ y.val → σ x < σ y := by
        intro x y hx hy
        have hx_lt_xL : σ x < σ xL := by
          rw [hα_order x xL (by omega) (by dsimp [xL]; omega)]; by_contra hnot
          have hge : α (Fin.last k') ≤ α ⟨x.val, by omega⟩ := not_lt.mp hnot
          have hx_in := (lastLayer_mem_iff hα ⟨x.val, by omega⟩).mp hge
          rw [← hℓ₁_eq] at hx_in; dsimp only at hx_in; omega
        by_cases hyk : y.val < k' + 1
        · rw [hα_order x y (by omega) hyk]
          have hy_ge : α (Fin.last k') ≤ α ⟨y.val, hyk⟩ :=
            (lastLayer_mem_iff hα ⟨y.val, hyk⟩).mpr (by rw [← hℓ₁_eq]; dsimp; omega)
          have hx_lt : α ⟨x.val, by omega⟩ < α (Fin.last k') := by
            by_contra hnot'
            have hx_in := (lastLayer_mem_iff hα ⟨x.val, by omega⟩).mp (not_lt.mp hnot')
            rw [← hℓ₁_eq] at hx_in; dsimp only at hx_in; omega
          exact hx_lt.trans_le hy_ge
        · have hy_ge_k : k' + 1 ≤ y.val := Nat.not_lt.mp hyk
          have hx_lt_xR : σ x < σ xR := by
            by_contra hnot
            have hgt : σ xR < σ x := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦
              (by dsimp [xR]; omega : xR.val ≠ x.val) (congrArg Fin.val (σ.injective h))
            exact h231 x xL xR (Fin.lt_def.mpr (by dsimp [xL]; omega)) hxLR ⟨hgt, hx_lt_xL⟩
          rcases eq_or_lt_of_le hy_ge_k with hyeq | hygt
          · have hy_eq : y = xR := Fin.ext hyeq.symm; rw [hy_eq]; exact hx_lt_xR
          · by_contra hnot
            have hy_lt_x : σ y < σ x := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦
              (by omega : y.val ≠ x.val) (congrArg Fin.val (σ.injective h))
            exact h231 x xR y (Fin.lt_def.mpr (by dsimp [xR]; omega))
              (Fin.lt_def.mpr (by dsimp [xR]; omega)) ⟨hy_lt_x, hx_lt_xR⟩
      have hD_cross : ∀ x y : Fin (k' + 1 + (r' + 1)),
          x.val < k' + 1 + r₁ → k' + 1 + r₁ ≤ y.val → σ x < σ y := by
        intro x y hx hy
        have hxR_lt_y : σ xR < σ y := by
          rw [hβ_order xR y (by dsimp [xR]; omega) (by omega)]; by_contra hnot
          have h0_eq : (⟨xR.val - (k' + 1), by dsimp [xR]; omega⟩ : Fin (r' + 1)) = 0 :=
            Fin.ext (by dsimp [xR]; omega)
          have hle : β ⟨y.val - (k' + 1), by omega⟩ ≤ β 0 := h0_eq ▸ not_lt.mp hnot
          have hy_in := (firstLayer_mem_iff hβ ⟨y.val - (k' + 1), by omega⟩).mp hle
          rw [← hr₁_eq] at hy_in; dsimp only at hy_in; omega
        by_cases hxk : k' + 1 ≤ x.val
        · rw [hβ_order x y hxk (by omega)]
          have hx_le : β ⟨x.val - (k' + 1), by omega⟩ ≤ β 0 :=
            (firstLayer_mem_iff hβ ⟨x.val - (k' + 1), by omega⟩).mpr
              (by rw [← hr₁_eq]; dsimp; omega)
          have hy_gt : β 0 < β ⟨y.val - (k' + 1), by omega⟩ := by
            by_contra hnot'
            have hy_in := (firstLayer_mem_iff hβ ⟨y.val - (k' + 1), by omega⟩).mp (not_lt.mp hnot')
            rw [← hr₁_eq] at hy_in; dsimp only at hy_in; omega
          exact hx_le.trans_lt hy_gt
        · have hx_lt_k : x.val < k' + 1 := Nat.lt_of_not_ge hxk
          have hxL_lt_y : σ xL < σ y := by
            by_contra hnot
            have hlt : σ y < σ xL := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦
              (by dsimp [xL]; omega : y.val ≠ xL.val) (congrArg Fin.val (σ.injective h))
            exact h312 xL xR y hxLR (Fin.lt_def.mpr (by dsimp [xR]; omega)) ⟨hxR_lt_y, hlt⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hx_lt_k) with hxeq | hxlt
          · have hx_eq : x = xL := Fin.ext hxeq; rw [hx_eq]; exact hxL_lt_y
          · by_contra hnot
            have hy_lt_x : σ y < σ x := lt_of_le_of_ne (not_lt.mp hnot) fun h ↦
              (by omega : y.val ≠ x.val) (congrArg Fin.val (σ.injective h))
            exact h312 x xL y (Fin.lt_def.mpr (by dsimp [xL]; omega))
              (hxLR.trans (Fin.lt_def.mpr (by dsimp [xR]; omega))) ⟨hxL_lt_y, hy_lt_x⟩
      have hCB_cross : ∀ x y : Fin (k' + 1 + (r' + 1)),
          k' + 1 - ℓ₁ ≤ x.val → x.val < k' + 1 →
            k' + 1 ≤ y.val → y.val < k' + 1 + r₁ → σ y < σ x := by
        intro x y hx1 hx2 hy1 hy2
        have hxL_le_x : σ xL ≤ σ x := by
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hx2) with hxeq | hxlt
          · have hx_eq : x = xL := Fin.ext hxeq; rw [hx_eq]
          · exact le_of_lt ((hα_order xL x (by dsimp [xL]; omega) hx2).mpr
              (lastLayer_anti hα (Fin.lt_def.mpr (by dsimp [xL]; omega))
                (by rw [← hℓ₁_eq]; dsimp; omega)))
        have hy_le_xR : σ y ≤ σ xR := by
          rcases eq_or_lt_of_le hy1 with hyeq | hygt
          · have hy_eq : y = xR := Fin.ext hyeq.symm; rw [hy_eq]
          · exact le_of_lt ((hβ_order y xR hy1 (by dsimp [xR]; omega)).mpr
              (firstLayer_anti hβ (Fin.lt_def.mpr (by dsimp [xR]; omega))
                (by rw [← hr₁_eq]; dsimp [xR]; omega)))
        exact hy_le_xR.trans_lt (hgtLR.trans_le hxL_le_x)
      have hA_vals : ∀ x : Fin (k' + 1 + (r' + 1)),
          x.val < k' + 1 - ℓ₁ → (σ x).val < k' + 1 - ℓ₁ := by
        intro x hx
        have hsub : (Finset.Iic (σ x)).image σ.symm ⊆
            Finset.univ.filter fun u : Fin (k' + 1 + (r' + 1)) ↦ u.val < k' + 1 - ℓ₁ := by
          intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hpre
          have hvx : σ (σ.symm v) ≤ σ x := by rw [σ.apply_symm_apply]; exact Finset.mem_Iic.mp hv
          exact not_lt_of_ge hvx (hA_cross x (σ.symm v) hx (Nat.not_lt.mp hpre))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ σ.symm.injective, Fin.card_Iic] at hc
        have hc2 : (Finset.univ.filter fun u : Fin (k' + 1 + (r' + 1)) ↦
            u.val < k' + 1 - ℓ₁).card = k' + 1 - ℓ₁ :=
          card_fin_filter_lt (by omega)
        omega
      have hD_vals : ∀ y : Fin (k' + 1 + (r' + 1)),
          k' + 1 + r₁ ≤ y.val → k' + 1 + r₁ ≤ (σ y).val := by
        intro y hy
        have hsub : (Finset.Ici (σ y)).image σ.symm ⊆
            Finset.univ.filter fun u : Fin (k' + 1 + (r' + 1)) ↦ k' + 1 + r₁ ≤ u.val := by
          intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_contra hpre
          have hyv : σ y ≤ σ (σ.symm v) := by rw [σ.apply_symm_apply]; exact Finset.mem_Ici.mp hv
          exact not_lt_of_ge hyv (hD_cross (σ.symm v) y (Nat.not_le.mp hpre) hy)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ σ.symm.injective, Fin.card_Ici] at hc
        have hc2 : (Finset.univ.filter fun u : Fin (k' + 1 + (r' + 1)) ↦
            k' + 1 + r₁ ≤ u.val).card = k' + 1 + (r' + 1) - (k' + 1 + r₁) := by
          have : (Finset.univ.filter fun u : Fin (k' + 1 + (r' + 1)) ↦ k' + 1 + r₁ ≤ u.val) =
              Finset.univ.filter fun u : Fin (k' + 1 + (r' + 1)) ↦
                k' + 1 + r₁ ≤ u.val ∧ u.val < k' + 1 + (r' + 1) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, u.isLt, and_true]
          rw [this, card_fin_filter_Ico le_rfl]
        omega
      let fA := Finset.univ.filter fun x : Fin (k' + 1 + (r' + 1)) ↦ 0 ≤ x.val ∧ x.val < k' + 1 - ℓ₁
      let fD := Finset.univ.filter fun x : Fin (k' + 1 + (r' + 1)) ↦
        k' + 1 + r₁ ≤ x.val ∧ x.val < k' + 1 + (r' + 1)
      have hA_iff := perm_mem_iff_of_mapsTo σ fA fA rfl fun x hx ↦ by
        simp only [fA, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le] at hx ⊢
        exact hA_vals x hx
      have hD_iff := perm_mem_iff_of_mapsTo σ fD fD rfl fun x hx ↦ by
        simp only [fD, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hD_vals x hx.1, (σ x).isLt⟩
      have hC_vals : ∀ y : Fin (k' + 1 + (r' + 1)),
          k' + 1 ≤ y.val → y.val < k' + 1 + r₁ →
          k' + 1 - ℓ₁ ≤ (σ y).val ∧ (σ y).val < k' + 1 - ℓ₁ + r₁ := by
        intro y hy1 hy2
        have hge : k' + 1 - ℓ₁ ≤ (σ y).val := by
          by_contra hlt
          have hmem := (hA_iff y).mpr (by simp [fA, Nat.not_le.mp hlt])
          simp only [fA, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le] at hmem; omega
        refine ⟨hge, ?_⟩
        by_contra hge2
        have hlt_D : (σ y).val < k' + 1 + r₁ := by
          by_contra hgeD
          have hmem := (hD_iff y).mpr (by simp [fD, Nat.not_lt.mp hgeD])
          simp only [fD, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; omega
        have hsub : (Finset.univ.filter fun x : Fin (k' + 1 + (r' + 1)) ↦
            k' + 1 - ℓ₁ ≤ x.val ∧ x.val < k' + 1).image σ ⊆
            Finset.Ioc (σ y) (⟨k' + 1 + r₁ - 1, by omega⟩ : Fin (k' + 1 + (r' + 1))) := by
          intro v hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx; rw [Finset.mem_Ioc]
          refine ⟨hCB_cross x y hx.1 hx.2 hy1 hy2, ?_⟩
          have hnotA : ¬ (σ x).val < k' + 1 - ℓ₁ := fun hltA ↦ by
            have hmem := (hA_iff x).mpr (by simp [fA, hltA])
            simp only [fA, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le] at hmem; omega
          have hnotD : ¬ k' + 1 + r₁ ≤ (σ x).val := fun hgeD ↦ by
            have hmem := (hD_iff x).mpr (by simp [fD, hgeD])
            simp only [fD, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; omega
          rw [Fin.le_def]; dsimp only; omega
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Ioc,
          card_fin_filter_Ico (by omega)] at hc
        dsimp only at hc; omega
      have hC_iff := perm_mem_iff_of_mapsTo σ
        (Finset.univ.filter fun x : Fin (k' + 1 + (r' + 1)) ↦
          k' + 1 ≤ x.val ∧ x.val < k' + 1 + r₁)
        (Finset.univ.filter fun u : Fin (k' + 1 + (r' + 1)) ↦
          k' + 1 - ℓ₁ ≤ u.val ∧ u.val < k' + 1 - ℓ₁ + r₁)
        (by rw [card_fin_filter_Ico (by omega), card_fin_filter_Ico (by omega)]; omega)
        (fun x hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hC_vals x hx.1 hx.2)
      rw [← hℓ₁_eq, ← hr₁_eq]
      ext v
      simp only [interleavedSubset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hv_symm : σ (σ.symm v) = v := σ.apply_symm_apply v
      have hA_v : v.val < k' + 1 - ℓ₁ ↔ (σ.symm v).val < k' + 1 - ℓ₁ := by
        have h := (hA_iff (σ.symm v)).symm
        simp only [fA, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, hv_symm] at h
        exact h
      have hD_v : k' + 1 + r₁ ≤ v.val ↔ k' + 1 + r₁ ≤ (σ.symm v).val := by
        have h := (hD_iff (σ.symm v)).symm
        simp only [fD, Finset.mem_filter, Finset.mem_univ, true_and, hv_symm] at h
        exact ⟨fun h1 ↦ (h.mp ⟨h1, v.isLt⟩).1, fun h1 ↦ (h.mpr ⟨h1, (σ.symm v).isLt⟩).1⟩
      have hC_v : (k' + 1 - ℓ₁ ≤ v.val ∧ v.val < k' + 1 - ℓ₁ + r₁) ↔
          (k' + 1 ≤ (σ.symm v).val ∧ (σ.symm v).val < k' + 1 + r₁) := by
        have h := (hC_iff (σ.symm v)).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_symm] at h; exact h
      have hS_v : v ∈ S ↔ (σ.symm v).val < k' + 1 := by
        refine ⟨fun hv ↦ ?_, fun hx ↦ hv_symm ▸ hσ_mem_S (σ.symm v) hx⟩
        by_contra hge
        have hmem := hσ_mem_Sc (σ.symm v) (Nat.not_lt.mp hge)
        rw [hv_symm, Finset.mem_compl] at hmem; exact hmem hv
      rw [hS_v]; omega
  · rintro (rfl | rfl)
    · exact joinBySubset_lowSubset_mem hα hβ
    · exact joinBySubset_interleavedSubset_mem hα hβ

private def fiberAtPos (m : ℕ) (p : Fin (m + 1)) : Finset (Equiv.Perm (Fin (m + 1))) :=
  (stackPreimage231And312 (m + 1)).filter fun ω ↦ ω.symm (Fin.last m) = p

private theorem mem_fiberAtPos {m : ℕ} {p : Fin (m + 1)} {ω : Equiv.Perm (Fin (m + 1))} :
    ω ∈ fiberAtPos m p ↔ ω ∈ stackPreimage231And312 (m + 1) ∧ ω p = Fin.last m := by
  simp only [fiberAtPos, Finset.mem_filter, Equiv.symm_apply_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩

private noncomputable def extractLeftSet {k r : ℕ} (ω : Equiv.Perm (Fin (k + r + 1)))
    (hp : ω ⟨k, by omega⟩ = Fin.last (k + r)) : Finset (Fin (k + r)) :=
  (Finset.univ.filter fun x : Fin (k + r + 1) ↦ x.val < k).attach.image fun x ↦
    ⟨(ω x.1).val, by
      have hx_lt : x.1.val < k := (Finset.mem_filter.mp x.2).2
      have hne : ω x.1 ≠ Fin.last (k + r) := fun h ↦ by
        have hval := congrArg Fin.val (ω.injective (h.trans hp.symm))
        dsimp at hval; omega
      have hlt : (ω x.1).val < k + r + 1 := (ω x.1).isLt
      have hne' : (ω x.1).val ≠ k + r := fun h ↦ hne (Fin.ext h)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne'⟩

private theorem mem_extractLeftSet_of_lt {k r : ℕ} {ω : Equiv.Perm (Fin (k + r + 1))}
    (hp : ω ⟨k, by omega⟩ = Fin.last (k + r)) {x : Fin (k + r + 1)} (hx : x.val < k)
    (hlt : (ω x).val < k + r) :
    (⟨(ω x).val, hlt⟩ : Fin (k + r)) ∈ extractLeftSet ω hp :=
  Finset.mem_image.mpr ⟨⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩,
    Finset.mem_attach _ _, rfl⟩

private theorem extractLeftSet_congr {k r : ℕ} {ω₁ ω₂ : Equiv.Perm (Fin (k + r + 1))}
    (hω : ω₁ = ω₂) (hp₁ : ω₁ ⟨k, by omega⟩ = Fin.last (k + r))
    (hp₂ : ω₂ ⟨k, by omega⟩ = Fin.last (k + r)) :
    extractLeftSet ω₁ hp₁ = extractLeftSet ω₂ hp₂ := by
  subst hω; rfl

private theorem extractLeftSet_card {k r : ℕ} (ω : Equiv.Perm (Fin (k + r + 1)))
    (hp : ω ⟨k, by omega⟩ = Fin.last (k + r)) :
    (extractLeftSet ω hp).card = k := by
  rw [extractLeftSet, Finset.card_image_of_injective, Finset.card_attach,
    card_fin_filter_lt (by omega)]
  intro x y hxy
  exact Subtype.ext (ω.injective (Fin.ext (congrArg (fun z : Fin (k + r) ↦ z.val) hxy)))

private theorem extractLeftSet_layeredGluePerm {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) (ℓ : Equiv.Perm (Fin k)) (r' : Equiv.Perm (Fin r)) :
    extractLeftSet (layeredGluePerm hS ℓ r') (layeredGluePerm_apply_mid hS ℓ r') = S := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [extractLeftSet_card, hS])
  intro y hy
  obtain ⟨⟨x, hx_mem⟩, _, rfl⟩ := Finset.mem_image.mp hy
  have hx : x.val < k := (Finset.mem_filter.mp hx_mem).2
  have hval := congrArg Fin.val (layeredGluePerm_apply_lt hS ℓ r' hx)
  dsimp only [Fin.val_castSucc] at hval
  have hlt : (layeredGluePerm hS ℓ r' x).val < k + r := by omega
  have heq : (⟨(layeredGluePerm hS ℓ r' x).val, hlt⟩ : Fin (k + r)) =
      S.orderEmbOfFin hS (ℓ ⟨x.val, hx⟩) := Fin.ext hval
  exact heq ▸ Finset.orderEmbOfFin_mem S hS _

private noncomputable def toLeftFin {k r : ℕ} (ω : Equiv.Perm (Fin (k + r + 1)))
    (hp : ω ⟨k, by omega⟩ = Fin.last (k + r)) (z : ↥(extractLeftSet ω hp)) : Fin k :=
  ((extractLeftSet ω hp).orderIsoOfFin (extractLeftSet_card ω hp)).symm z

private theorem orderEmb_toLeftFin_val {k r : ℕ} (ω : Equiv.Perm (Fin (k + r + 1)))
    (hp : ω ⟨k, by omega⟩ = Fin.last (k + r)) (z : ↥(extractLeftSet ω hp)) :
    ((extractLeftSet ω hp).orderEmbOfFin (extractLeftSet_card ω hp)
      (toLeftFin ω hp z)).val = z.1.val := by
  unfold toLeftFin; rw [← Finset.coe_orderIsoOfFin_apply]
  exact congrArg (fun u : ↥(extractLeftSet ω hp) ↦ u.1.val)
    (((extractLeftSet ω hp).orderIsoOfFin (extractLeftSet_card ω hp)).apply_symm_apply z)

private noncomputable def toRightFin {k r : ℕ} (ω : Equiv.Perm (Fin (k + r + 1)))
    (hp : ω ⟨k, by omega⟩ = Fin.last (k + r))
    (z : ↥((extractLeftSet ω hp)ᶜ)) : Fin r :=
  ((extractLeftSet ω hp)ᶜ.orderIsoOfFin
    (by rw [Finset.card_compl, Fintype.card_fin, extractLeftSet_card ω hp,
      Nat.add_sub_cancel_left])).symm z

private theorem orderEmb_toRightFin_val {k r : ℕ} (ω : Equiv.Perm (Fin (k + r + 1)))
    (hp : ω ⟨k, by omega⟩ = Fin.last (k + r))
    (z : ↥((extractLeftSet ω hp)ᶜ)) :
    ((extractLeftSet ω hp)ᶜ.orderEmbOfFin
      (by rw [Finset.card_compl, Fintype.card_fin, extractLeftSet_card ω hp,
        Nat.add_sub_cancel_left]) (toRightFin ω hp z)).val = z.1.val := by
  unfold toRightFin; rw [← Finset.coe_orderIsoOfFin_apply]
  exact congrArg (fun u : ↥((extractLeftSet ω hp)ᶜ) ↦ u.1.val)
    (((extractLeftSet ω hp)ᶜ.orderIsoOfFin _).apply_symm_apply z)

private noncomputable def decomposeAtPos {k r : ℕ} (ω : Equiv.Perm (Fin (k + r + 1)))
    (hp : ω ⟨k, by omega⟩ = Fin.last (k + r)) :
    Equiv.Perm (Fin k) × Equiv.Perm (Fin r) :=
  let fL : Fin k → Fin k := fun i ↦
    toLeftFin ω hp ⟨⟨(ω ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_add_right r i.isLt)⟩).val, by
      have hne : ω ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_add_right r i.isLt)⟩ ≠
          Fin.last (k + r) := fun h ↦
        (by have := i.isLt; omega : i.val ≠ k)
          (congrArg Fin.val (ω.injective (h.trans hp.symm)))
      have hlt := (ω ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_add_right r i.isLt)⟩).isLt
      have hne' : (ω ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_add_right r i.isLt)⟩).val ≠
          k + r := fun h ↦ hne (Fin.ext h)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne'⟩,
      mem_extractLeftSet_of_lt hp i.isLt _⟩
  have hfL : Function.Injective fL := fun i j hij ↦ by
    have hval := congrArg (fun z : ↥(extractLeftSet ω hp) ↦ z.1.val)
      (((extractLeftSet ω hp).orderIsoOfFin (extractLeftSet_card ω hp)).symm.injective hij)
    dsimp only [fL] at hval
    have hidx := ω.injective (Fin.ext hval)
    exact Fin.ext (by have := congrArg Fin.val hidx; dsimp at this; exact this)
  let fR : Fin r → Fin r := fun j ↦
    toRightFin ω hp ⟨⟨(ω ⟨k + 1 + j.val, by omega⟩).val, by
      have hne : ω ⟨k + 1 + j.val, by omega⟩ ≠ Fin.last (k + r) := fun h ↦
        (by omega : k + 1 + j.val ≠ k)
          (congrArg Fin.val (ω.injective (h.trans hp.symm)))
      have hlt := (ω ⟨k + 1 + j.val, by omega⟩).isLt
      have hne' : (ω ⟨k + 1 + j.val, by omega⟩).val ≠ k + r := fun h ↦ hne (Fin.ext h)
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne'⟩, by
      rw [Finset.mem_compl]; intro hmem
      obtain ⟨⟨x, hx_mem⟩, _, hxeq⟩ := Finset.mem_image.mp hmem
      have hx : x.val < k := (Finset.mem_filter.mp hx_mem).2
      have hval : (ω x).val = (ω ⟨k + 1 + j.val, by omega⟩).val :=
        congrArg (fun z : Fin (k + r) ↦ z.val) hxeq
      have hidx := ω.injective (Fin.ext hval)
      have := congrArg Fin.val hidx; dsimp at this; omega⟩
  have hfR : Function.Injective fR := fun i j hij ↦ by
    have hval := congrArg (fun z : ↥((extractLeftSet ω hp)ᶜ) ↦ z.1.val)
      (((extractLeftSet ω hp)ᶜ.orderIsoOfFin _).symm.injective hij)
    dsimp only [fR] at hval
    have hidx := ω.injective (Fin.ext hval)
    have := congrArg Fin.val hidx; dsimp at this; exact Fin.ext (by omega)
  (Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL),
    Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR))

private theorem layeredGluePerm_decomposeAtPos {k r : ℕ} (ω : Equiv.Perm (Fin (k + r + 1)))
    (hp : ω ⟨k, by omega⟩ = Fin.last (k + r)) :
    layeredGluePerm (extractLeftSet_card ω hp)
      (decomposeAtPos ω hp).1 (decomposeAtPos ω hp).2 = ω := by
  ext x
  by_cases hx1 : x.val < k
  · rw [layeredGluePerm_apply_lt (extractLeftSet_card ω hp) _ _ hx1, Fin.val_castSucc]
    exact orderEmb_toLeftFin_val ω hp _
  · by_cases hx2 : x.val = k
    · have hxp : x = ⟨k, by omega⟩ := Fin.ext hx2; rw [hxp, layeredGluePerm_apply_mid, hp]
    · have hidx : (⟨k + 1 + (x.val - (k + 1)), by omega⟩ : Fin (k + r + 1)) = x :=
        Fin.ext (by dsimp; omega)
      rw [layeredGluePerm_apply_gt (extractLeftSet_card ω hp) _ _ (by omega), Fin.val_castSucc]
      change ((extractLeftSet ω hp)ᶜ.orderEmbOfFin _ (toRightFin ω hp _)).val = (ω x).val
      rw [orderEmb_toRightFin_val ω hp]; dsimp only; rw [hidx]

private theorem layeredGluePerm_right_inj {k r : ℕ} {S : Finset (Fin (k + r))}
    (hS : S.card = k) {ℓ₁ ℓ₂ : Equiv.Perm (Fin k)} {r₁ r₂ : Equiv.Perm (Fin r)}
    (h : layeredGluePerm hS ℓ₁ r₁ = layeredGluePerm hS ℓ₂ r₂) :
    ℓ₁ = ℓ₂ ∧ r₁ = r₂ := by
  have hSc : Sᶜ.card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hS, Nat.add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · ext i
    have hval := congrFun (congrArg DFunLike.coe h)
      ⟨i.val, Nat.lt_succ_of_lt (Nat.lt_add_right r i.isLt)⟩
    rw [layeredGluePerm_apply_lt hS ℓ₁ r₁ i.isLt, layeredGluePerm_apply_lt hS ℓ₂ r₂ i.isLt] at hval
    have h1 : ℓ₁ i = ℓ₂ i := (S.orderEmbOfFin hS).injective (Fin.castSucc_injective _ hval)
    exact congrArg Fin.val h1
  · ext j
    have hj_lt : k + 1 + j.val < k + r + 1 := by have := j.isLt; omega
    have hj_gt : k < (⟨k + 1 + j.val, hj_lt⟩ : Fin (k + r + 1)).val := by dsimp; omega
    have hval := congrFun (congrArg DFunLike.coe h) ⟨k + 1 + j.val, hj_lt⟩
    rw [layeredGluePerm_apply_gt hS ℓ₁ r₁ hj_gt, layeredGluePerm_apply_gt hS ℓ₂ r₂ hj_gt] at hval
    have hidx : (⟨k + 1 + j.val - (k + 1), by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
    rw [hidx] at hval
    have h1 : r₁ j = r₂ j := (Sᶜ.orderEmbOfFin hSc).injective (Fin.castSucc_injective _ hval)
    exact congrArg Fin.val h1

private noncomputable def fiberZeroEquiv (m : ℕ) :
    {r : Equiv.Perm (Fin m) // r ∈ stackPreimage231And312 m} ≃
      {ω : Equiv.Perm (Fin (0 + m + 1)) // ω ∈ fiberAtPos (0 + m) ⟨0, by omega⟩} where
  toFun r := by
    have hS : (∅ : Finset (Fin (0 + m))).card = 0 := by simp
    have hjoin : joinBySubset (k := 0) (r := m) hS 1 r.1.stackSort =
        Equiv.permCongr (Fin.castOrderIso (Nat.zero_add m).symm).toEquiv r.1.stackSort := by
      ext i; rw [joinBySubset_apply_ge (k := 0) (r := m) hS 1 r.1.stackSort (Nat.zero_le i.val)]
      have hSc : (∅ : Finset (Fin (0 + m)))ᶜ.card = m := by simp
      have he : (∅ : Finset (Fin (0 + m)))ᶜ.orderEmbOfFin hSc =
          (Fin.castOrderIso (Nat.zero_add m).symm).toOrderEmbedding := by
        refine RelEmbedding.ext fun w ↦ congrFun (strictMono_eq_of_image_eq
          ((∅ : Finset (Fin (0 + m)))ᶜ.orderEmbOfFin hSc).strictMono
          (Fin.castOrderIso (Nat.zero_add m).symm).strictMono
          (by
            ext x
            simp only [Finset.compl_empty, Finset.image_orderEmbOfFin_univ, Finset.mem_univ,
              Finset.mem_image, Fin.castOrderIso_apply, true_and, true_iff]
            exact ⟨⟨x.val, by omega⟩, by ext; simp⟩)) w
      rw [he]; rfl
    have hmem : Equiv.permCongr (Fin.castOrderIso (Nat.zero_add m).symm).toEquiv r.1.stackSort ∈
        avoids231And312 (0 + m) := by
      have h_aux : ∀ (n : ℕ) (h : n = m) (σ : Equiv.Perm (Fin m)), σ ∈ avoids231And312 m →
          Equiv.permCongr (Fin.castOrderIso h.symm).toEquiv σ ∈ avoids231And312 n := by
        intro n h σ hσ; subst h; convert hσ; ext x; simp
      exact h_aux (0 + m) (Nat.zero_add m) _ (mem_stackPreimage231And312.mp r.2)
    refine ⟨layeredGluePerm (k := 0) (r := m) hS 1 r.1,
      mem_fiberAtPos.mpr ⟨?_, layeredGluePerm_apply_mid (k := 0) (r := m) hS 1 r.1⟩⟩
    rw [layeredGluePerm_mem_stackPreimage_iff (k := 0) (r := m), Equiv.Perm.stackSort_zero, hjoin]
    exact hmem
  invFun ω := by
    have hp : ω.1 ⟨0, by omega⟩ = Fin.last (0 + m) := (mem_fiberAtPos.mp ω.2).2
    have hS := extractLeftSet_card (k := 0) (r := m) ω.1 hp
    have hglue : layeredGluePerm (k := 0) (r := m) hS
        (decomposeAtPos (k := 0) (r := m) ω.1 hp).1
        (decomposeAtPos (k := 0) (r := m) ω.1 hp).2 ∈ stackPreimage231And312 (0 + m + 1) := by
      rw [layeredGluePerm_decomposeAtPos (k := 0) (r := m)]; exact (mem_fiberAtPos.mp ω.2).1
    rw [layeredGluePerm_mem_stackPreimage_iff (k := 0) (r := m)] at hglue
    exact ⟨(decomposeAtPos (k := 0) (r := m) ω.1 hp).2,
      mem_stackPreimage231And312.mpr
        (joinBySubset_avoids_left_right (k := 0) (r := m) hS _ _ hglue).2⟩
  left_inv r := by
    obtain ⟨r, hr⟩ := r; apply Subtype.ext; dsimp only
    have hS : (∅ : Finset (Fin (0 + m))).card = 0 := by simp
    set ω := layeredGluePerm (k := 0) (r := m) hS 1 r
    have hp := layeredGluePerm_apply_mid (k := 0) (r := m) hS 1 r
    have hgl := (layeredGluePerm_congr_set hS (extractLeftSet_card (k := 0) (r := m) ω hp)
        (extractLeftSet_layeredGluePerm (k := 0) (r := m) hS 1 r).symm
        (Subsingleton.elim (1 : Equiv.Perm (Fin 0)) _) rfl).trans
      (layeredGluePerm_decomposeAtPos (k := 0) (r := m) ω hp)
    exact (layeredGluePerm_right_inj (k := 0) (r := m) hS hgl).2
  right_inv ω := by
    obtain ⟨ω, hω⟩ := ω; apply Subtype.ext; dsimp only
    have hp : ω ⟨0, by omega⟩ = Fin.last (0 + m) := (mem_fiberAtPos.mp hω).2
    have hS := extractLeftSet_card (k := 0) (r := m) ω hp
    rw [layeredGluePerm_congr_set (by simp) hS
      (Finset.card_eq_zero.mp hS).symm (Subsingleton.elim _ _) rfl]
    exact layeredGluePerm_decomposeAtPos (k := 0) (r := m) ω hp

private noncomputable def fiberLastEquiv (m : ℕ) :
    {ℓ : Equiv.Perm (Fin m) // ℓ ∈ stackPreimage231And312 m} ≃
      {ω : Equiv.Perm (Fin (m + 0 + 1)) // ω ∈ fiberAtPos (m + 0) ⟨m, by omega⟩} where
  toFun ℓ := by
    have hS : (Finset.univ : Finset (Fin (m + 0))).card = m := by simp
    have hjoin : joinBySubset (k := m) (r := 0) hS ℓ.1.stackSort
        (1 : Equiv.Perm (Fin 0)).stackSort = ℓ.1.stackSort := by
      ext i; rw [joinBySubset_apply_lt (k := m) (r := 0) hS ℓ.1.stackSort _ i.isLt,
        orderEmbOfFin_univ_val]; rfl
    refine ⟨layeredGluePerm (k := m) (r := 0) hS ℓ.1 1,
      mem_fiberAtPos.mpr ⟨?_, layeredGluePerm_apply_mid (k := m) (r := 0) hS ℓ.1 1⟩⟩
    rw [layeredGluePerm_mem_stackPreimage_iff (k := m) (r := 0), hjoin]
    exact mem_stackPreimage231And312.mp ℓ.2
  invFun ω := by
    have hp : ω.1 ⟨m, by omega⟩ = Fin.last (m + 0) := (mem_fiberAtPos.mp ω.2).2
    have hS := extractLeftSet_card (k := m) (r := 0) ω.1 hp
    have hglue : layeredGluePerm (k := m) (r := 0) hS
        (decomposeAtPos (k := m) (r := 0) ω.1 hp).1
        (decomposeAtPos (k := m) (r := 0) ω.1 hp).2 ∈ stackPreimage231And312 (m + 0 + 1) := by
      rw [layeredGluePerm_decomposeAtPos (k := m) (r := 0)]; exact (mem_fiberAtPos.mp ω.2).1
    rw [layeredGluePerm_mem_stackPreimage_iff (k := m) (r := 0)] at hglue
    exact ⟨(decomposeAtPos (k := m) (r := 0) ω.1 hp).1,
      mem_stackPreimage231And312.mpr
        (joinBySubset_avoids_left_right (k := m) (r := 0) hS _ _ hglue).1⟩
  left_inv ℓ := by
    obtain ⟨ℓ, hℓ⟩ := ℓ; apply Subtype.ext; dsimp only
    have hS : (Finset.univ : Finset (Fin (m + 0))).card = m := by simp
    set ω := layeredGluePerm (k := m) (r := 0) hS ℓ 1
    have hp := layeredGluePerm_apply_mid (k := m) (r := 0) hS ℓ 1
    have hgl := (layeredGluePerm_congr_set hS (extractLeftSet_card (k := m) (r := 0) ω hp)
        (extractLeftSet_layeredGluePerm (k := m) (r := 0) hS ℓ 1).symm rfl
        (Subsingleton.elim (1 : Equiv.Perm (Fin 0)) _)).trans
      (layeredGluePerm_decomposeAtPos (k := m) (r := 0) ω hp)
    exact (layeredGluePerm_right_inj (k := m) (r := 0) hS hgl).1
  right_inv ω := by
    obtain ⟨ω, hω⟩ := ω; apply Subtype.ext; dsimp only
    have hp : ω ⟨m, by omega⟩ = Fin.last (m + 0) := (mem_fiberAtPos.mp hω).2
    have hS := extractLeftSet_card (k := m) (r := 0) ω hp
    rw [layeredGluePerm_congr_set (by simp) hS
      (Finset.eq_univ_of_card _ (hS.trans (Fintype.card_fin (m + 0)).symm)).symm
      rfl (Subsingleton.elim _ _)]
    exact layeredGluePerm_decomposeAtPos (k := m) (r := 0) ω hp

private noncomputable def fiberInteriorToFun (k' r' : ℕ) (b : Bool)
    (ℓ : Equiv.Perm (Fin (k' + 1))) (r : Equiv.Perm (Fin (r' + 1))) :
    Equiv.Perm (Fin (k' + 1 + (r' + 1) + 1)) :=
  if b then
    layeredGluePerm (interleavedSubset_add_card (lastLayerLen_le ℓ.stackSort)
      (firstLayerLen_le r.stackSort)) ℓ r
  else
    layeredGluePerm (lowSubset_card (Nat.le_add_right (k' + 1) (r' + 1))) ℓ r

private theorem fiberInteriorToFun_true (k' r' : ℕ) {b : Bool} (hb : b = true)
    (ℓ : Equiv.Perm (Fin (k' + 1))) (r : Equiv.Perm (Fin (r' + 1))) :
    fiberInteriorToFun k' r' b ℓ r =
      layeredGluePerm (interleavedSubset_add_card (lastLayerLen_le ℓ.stackSort)
        (firstLayerLen_le r.stackSort)) ℓ r := by
  unfold fiberInteriorToFun; rw [ite_eq_left hb]

private theorem fiberInteriorToFun_false (k' r' : ℕ) {b : Bool} (hb : b = false)
    (ℓ : Equiv.Perm (Fin (k' + 1))) (r : Equiv.Perm (Fin (r' + 1))) :
    fiberInteriorToFun k' r' b ℓ r =
      layeredGluePerm (lowSubset_card (Nat.le_add_right (k' + 1) (r' + 1))) ℓ r := by
  unfold fiberInteriorToFun; rw [ite_eq_right (by simp [hb])]

private noncomputable def fiberInteriorInvFun (k' r' : ℕ)
    (ω : {ω : Equiv.Perm (Fin (k' + 1 + (r' + 1) + 1)) //
      ω ∈ fiberAtPos (k' + 1 + (r' + 1)) ⟨k' + 1, by omega⟩}) :
    Bool × {ℓ : Equiv.Perm (Fin (k' + 1)) // ℓ ∈ stackPreimage231And312 (k' + 1)} ×
      {r : Equiv.Perm (Fin (r' + 1)) // r ∈ stackPreimage231And312 (r' + 1)} := by
  have hp : ω.1 ⟨k' + 1, by omega⟩ = Fin.last (k' + 1 + (r' + 1)) := (mem_fiberAtPos.mp ω.2).2
  have hS := extractLeftSet_card ω.1 hp
  have hglue : layeredGluePerm hS (decomposeAtPos ω.1 hp).1 (decomposeAtPos ω.1 hp).2 ∈
      stackPreimage231And312 (k' + 1 + (r' + 1) + 1) := by
    rw [layeredGluePerm_decomposeAtPos]; exact (mem_fiberAtPos.mp ω.2).1
  rw [layeredGluePerm_mem_stackPreimage_iff] at hglue
  obtain ⟨hℓ_ss, hr_ss⟩ := joinBySubset_avoids_left_right hS _ _ hglue
  exact (decide (extractLeftSet ω.1 hp ≠ lowSubset (k' + 1) (k' + 1 + (r' + 1))),
    ⟨(decomposeAtPos ω.1 hp).1, mem_stackPreimage231And312.mpr hℓ_ss⟩,
    ⟨(decomposeAtPos ω.1 hp).2, mem_stackPreimage231And312.mpr hr_ss⟩)

private theorem fiberInteriorInvFun_spec (k' r' : ℕ)
    (ω : {ω : Equiv.Perm (Fin (k' + 1 + (r' + 1) + 1)) //
      ω ∈ fiberAtPos (k' + 1 + (r' + 1)) ⟨k' + 1, by omega⟩})
    (hp : ω.1 ⟨k' + 1, by omega⟩ = Fin.last (k' + 1 + (r' + 1))) :
    (fiberInteriorInvFun k' r' ω).1 =
      decide (extractLeftSet ω.1 hp ≠ lowSubset (k' + 1) (k' + 1 + (r' + 1))) ∧
    (fiberInteriorInvFun k' r' ω).2.1.1 = (decomposeAtPos ω.1 hp).1 ∧
    (fiberInteriorInvFun k' r' ω).2.2.1 = (decomposeAtPos ω.1 hp).2 := ⟨rfl, rfl, rfl⟩

private noncomputable def fiberInteriorEquiv (k' r' : ℕ) :
    (Bool × {ℓ : Equiv.Perm (Fin (k' + 1)) // ℓ ∈ stackPreimage231And312 (k' + 1)} ×
      {r : Equiv.Perm (Fin (r' + 1)) // r ∈ stackPreimage231And312 (r' + 1)}) ≃
      {ω : Equiv.Perm (Fin (k' + 1 + (r' + 1) + 1)) //
        ω ∈ fiberAtPos (k' + 1 + (r' + 1)) ⟨k' + 1, by omega⟩} where
  toFun x := by
    have hℓ_ss : x.2.1.1.stackSort ∈ avoids231And312 (k' + 1) :=
      mem_stackPreimage231And312.mp x.2.1.2
    have hr_ss : x.2.2.1.stackSort ∈ avoids231And312 (r' + 1) :=
      mem_stackPreimage231And312.mp x.2.2.2
    refine ⟨fiberInteriorToFun k' r' x.1 x.2.1.1 x.2.2.1, ?_⟩
    rcases hb : x.1 with _ | _
    · rw [fiberInteriorToFun_false k' r' rfl]
      have hS := lowSubset_card (Nat.le_add_right (k' + 1) (r' + 1))
      refine mem_fiberAtPos.mpr ⟨?_, layeredGluePerm_apply_mid hS x.2.1.1 x.2.2.1⟩
      rw [layeredGluePerm_mem_stackPreimage_iff]
      exact (joinBySubset_mem_avoids231And312_iff hS hℓ_ss hr_ss).mpr (Or.inl rfl)
    · rw [fiberInteriorToFun_true k' r' rfl]
      have hS := interleavedSubset_add_card (lastLayerLen_le x.2.1.1.stackSort)
        (firstLayerLen_le x.2.2.1.stackSort)
      refine mem_fiberAtPos.mpr ⟨?_, layeredGluePerm_apply_mid hS x.2.1.1 x.2.2.1⟩
      rw [layeredGluePerm_mem_stackPreimage_iff]
      exact (joinBySubset_mem_avoids231And312_iff hS hℓ_ss hr_ss).mpr (Or.inr rfl)
  invFun := fiberInteriorInvFun k' r'
  left_inv := by
    rintro ⟨b, ⟨ℓ, hℓ⟩, ⟨r, hr⟩⟩
    have hne_sets : lowSubset (k' + 1) (k' + 1 + (r' + 1)) ≠
        interleavedSubset (k' + 1) (k' + 1 + (r' + 1))
          (lastLayerLen ℓ.stackSort) (firstLayerLen r.stackSort) :=
      lowSubset_ne_interleavedSubset (lastLayerLen_pos _) (lastLayerLen_le _)
        (firstLayerLen_pos _) (Nat.le_add_right _ _)
    cases hb : b
    · have htf := fiberInteriorToFun_false k' r' rfl ℓ r
      let hS := lowSubset_card (Nat.le_add_right (k' + 1) (r' + 1))
      have hp0 := layeredGluePerm_apply_mid hS ℓ r
      have hp1 : (fiberInteriorToFun k' r' false ℓ r) ⟨k' + 1, by omega⟩ =
          Fin.last (k' + 1 + (r' + 1)) :=
        (congrFun (congrArg DFunLike.coe htf) ⟨k' + 1, by omega⟩).trans hp0
      have hset : extractLeftSet (fiberInteriorToFun k' r' false ℓ r) hp1 =
          lowSubset (k' + 1) (k' + 1 + (r' + 1)) :=
        (extractLeftSet_congr htf hp1 hp0).trans (extractLeftSet_layeredGluePerm hS ℓ r)
      have hgl :=
        ((layeredGluePerm_congr_set hS (extractLeftSet_card _ hp1) hset.symm rfl rfl).trans
        (layeredGluePerm_decomposeAtPos _ hp1)).trans htf
      obtain ⟨hℓ_eq, hr_eq⟩ := layeredGluePerm_right_inj hS hgl
      have hmem1 : fiberInteriorToFun k' r' false ℓ r ∈
          fiberAtPos (k' + 1 + (r' + 1)) ⟨k' + 1, by omega⟩ :=
        mem_fiberAtPos.mpr ⟨by
          rw [htf, layeredGluePerm_mem_stackPreimage_iff]
          exact (joinBySubset_mem_avoids231And312_iff hS (mem_stackPreimage231And312.mp hℓ)
            (mem_stackPreimage231And312.mp hr)).mpr (Or.inl rfl), hp1⟩
      obtain ⟨hsp1, hsp2, hsp3⟩ :=
        fiberInteriorInvFun_spec k' r' ⟨fiberInteriorToFun k' r' false ℓ r, hmem1⟩ hp1
      exact Prod.ext (hsp1.trans (decide_eq_false (not_not.mpr hset)))
        (Prod.ext (Subtype.ext (hsp2.trans hℓ_eq)) (Subtype.ext (hsp3.trans hr_eq)))
    · have htf := fiberInteriorToFun_true k' r' rfl ℓ r
      let hS := interleavedSubset_add_card (lastLayerLen_le ℓ.stackSort)
        (firstLayerLen_le r.stackSort)
      have hp0 := layeredGluePerm_apply_mid hS ℓ r
      have hp1 : (fiberInteriorToFun k' r' true ℓ r) ⟨k' + 1, by omega⟩ =
          Fin.last (k' + 1 + (r' + 1)) :=
        (congrFun (congrArg DFunLike.coe htf) ⟨k' + 1, by omega⟩).trans hp0
      have hset : extractLeftSet (fiberInteriorToFun k' r' true ℓ r) hp1 =
          interleavedSubset (k' + 1) (k' + 1 + (r' + 1))
            (lastLayerLen ℓ.stackSort) (firstLayerLen r.stackSort) :=
        (extractLeftSet_congr htf hp1 hp0).trans (extractLeftSet_layeredGluePerm hS ℓ r)
      have hgl :=
        ((layeredGluePerm_congr_set hS (extractLeftSet_card _ hp1) hset.symm rfl rfl).trans
        (layeredGluePerm_decomposeAtPos _ hp1)).trans htf
      obtain ⟨hℓ_eq, hr_eq⟩ := layeredGluePerm_right_inj hS hgl
      have hmem1 : fiberInteriorToFun k' r' true ℓ r ∈
          fiberAtPos (k' + 1 + (r' + 1)) ⟨k' + 1, by omega⟩ :=
        mem_fiberAtPos.mpr ⟨by
          rw [htf, layeredGluePerm_mem_stackPreimage_iff]
          exact (joinBySubset_mem_avoids231And312_iff hS (mem_stackPreimage231And312.mp hℓ)
            (mem_stackPreimage231And312.mp hr)).mpr (Or.inr rfl), hp1⟩
      obtain ⟨hsp1, hsp2, hsp3⟩ :=
        fiberInteriorInvFun_spec k' r' ⟨fiberInteriorToFun k' r' true ℓ r, hmem1⟩ hp1
      exact Prod.ext (hsp1.trans (by rw [hset]; exact decide_eq_true hne_sets.symm))
        (Prod.ext (Subtype.ext (hsp2.trans hℓ_eq)) (Subtype.ext (hsp3.trans hr_eq)))
  right_inv := by
    rintro ⟨ω, hω⟩
    apply Subtype.ext
    have hp : ω ⟨k' + 1, by omega⟩ = Fin.last (k' + 1 + (r' + 1)) := (mem_fiberAtPos.mp hω).2
    have hS := extractLeftSet_card ω hp
    have hglue : layeredGluePerm hS (decomposeAtPos ω hp).1 (decomposeAtPos ω hp).2 ∈
        stackPreimage231And312 (k' + 1 + (r' + 1) + 1) := by
      rw [layeredGluePerm_decomposeAtPos]; exact (mem_fiberAtPos.mp hω).1
    rw [layeredGluePerm_mem_stackPreimage_iff] at hglue
    obtain ⟨hℓ_ss, hr_ss⟩ := joinBySubset_avoids_left_right hS _ _ hglue
    have hcases := (joinBySubset_mem_avoids231And312_iff hS hℓ_ss hr_ss).mp hglue
    obtain ⟨hsp1, hsp2, hsp3⟩ := fiberInteriorInvFun_spec k' r' ⟨ω, hω⟩ hp
    change fiberInteriorToFun k' r' (fiberInteriorInvFun k' r' ⟨ω, hω⟩).1
      (fiberInteriorInvFun k' r' ⟨ω, hω⟩).2.1.1
      (fiberInteriorInvFun k' r' ⟨ω, hω⟩).2.2.1 = ω
    rw [hsp1, hsp2, hsp3]
    by_cases hlow : extractLeftSet ω hp = lowSubset (k' + 1) (k' + 1 + (r' + 1))
    · rw [fiberInteriorToFun_false k' r' (decide_eq_false (not_not.mpr hlow)),
        layeredGluePerm_eq_of_set_eq _ hS hlow.symm]
      exact layeredGluePerm_decomposeAtPos ω hp
    · rw [fiberInteriorToFun_true k' r' (decide_eq_true hlow),
        layeredGluePerm_eq_of_set_eq _ hS (hcases.resolve_left hlow).symm]
      exact layeredGluePerm_decomposeAtPos ω hp

private theorem fiberAtPos_zero_card (m : ℕ) :
    (fiberAtPos m 0).card = (stackPreimage231And312 m).card := by
  have heq : (fiberAtPos m 0).card = (fiberAtPos (0 + m) ⟨0, by omega⟩).card := by
    have hz : 0 + m = m := Nat.zero_add m
    have h_aux : ∀ (n : ℕ) (h : n = m),
        (fiberAtPos m 0).card = (fiberAtPos n ⟨0, by omega⟩).card := by
      intro n h; subst h; rfl
    exact h_aux (0 + m) hz
  rw [heq, ← Fintype.card_coe (fiberAtPos (0 + m) ⟨0, by omega⟩),
    ← Fintype.card_coe (stackPreimage231And312 m)]
  exact Fintype.card_congr (fiberZeroEquiv m).symm

private theorem fiberAtPos_last_card (m : ℕ) :
    (fiberAtPos m (Fin.last m)).card = (stackPreimage231And312 m).card := by
  have hlast : (fiberAtPos m (Fin.last m)).card = (fiberAtPos (m + 0) ⟨m, by omega⟩).card := rfl
  rw [hlast, ← Fintype.card_coe (fiberAtPos (m + 0) ⟨m, by omega⟩),
    ← Fintype.card_coe (stackPreimage231And312 m)]
  exact Fintype.card_congr (fiberLastEquiv m).symm

private theorem fiberAtPos_interior_card (k' r' : ℕ) :
    (fiberAtPos (k' + 1 + (r' + 1)) ⟨k' + 1, by omega⟩).card =
      2 * (stackPreimage231And312 (k' + 1)).card * (stackPreimage231And312 (r' + 1)).card := by
  rw [← Fintype.card_coe (fiberAtPos (k' + 1 + (r' + 1)) ⟨k' + 1, by omega⟩),
    ← Fintype.card_congr (fiberInteriorEquiv k' r'), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_coe, Fintype.card_coe, mul_assoc]

/-- **Theorem 4.1 (Recurrence)**: For every $n \ge 2$, the number
$f_n = |s^{-1}(\mathrm{Av}_n(231, 312))|$ satisfies the Boolean-Catalan recurrence
$$f_n = 2 f_{n-1} + 2 \sum_{i=2}^{n-1} f_{i-1} f_{n-i}.$$ -/
theorem fSeq_recurrence {n : ℕ} (hn : 2 ≤ n) :
    fSeq n =
      2 * fSeq (n - 1) +
        2 * ∑ i ∈ Finset.Icc 2 (n - 1), fSeq (i - 1) * fSeq (n - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm]
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  rw [hsub1, fSeq_succ (m + 1), fSeq_succ m]
  have hpart : stackPreimage231And312 (m + 2) =
      (Finset.univ : Finset (Fin (m + 2))).biUnion fun p ↦ fiberAtPos (m + 1) p := by
    ext ω; simp [fiberAtPos]
  rw [hpart, Finset.card_biUnion]
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, fiberAtPos_zero_card,
      fiberAtPos_last_card]
    have hsum_ico : ∑ x : Fin m, (fiberAtPos (m + 1) x.castSucc.succ).card =
        ∑ i ∈ Finset.Icc 2 (m + 1), fSeq (i - 1) * fSeq (m + 2 - i) * 2 := by
      have hsum_range : ∑ x : Fin m, (fiberAtPos (m + 1) x.castSucc.succ).card =
          ∑ k ∈ Finset.range m,
            if hk : k < m then (fiberAtPos (m + 1) ⟨k + 1, by omega⟩).card else 0 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [dite_eq_left x.isLt]; rfl
      rw [hsum_range]
      have hfin_eq : ∑ k ∈ Finset.range m,
          (if hk : k < m then (fiberAtPos (m + 1) ⟨k + 1, by omega⟩).card else 0) =
          ∑ k ∈ Finset.range m, 2 * fSeq (k + 1) * fSeq (m - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk; rw [dite_eq_left hkm]
        have hm_split : m + 1 = k + 1 + (m - 1 - k + 1) := by omega
        have h_aux : ∀ (n : ℕ) (h : n = m + 1),
            (fiberAtPos (m + 1) ⟨k + 1, by omega⟩).card =
              (fiberAtPos n ⟨k + 1, by omega⟩).card := by
          intro n h; subst h; rfl
        rw [h_aux (k + 1 + (m - 1 - k + 1)) hm_split.symm,
          fiberAtPos_interior_card k (m - 1 - k)]
        have hr_eq : m - 1 - k + 1 = m - k := by omega
        rw [hr_eq, fSeq_succ, fSeq_eq_card (by omega)]
      rw [hfin_eq]
      change ∑ k ∈ Finset.range m, 2 * fSeq (k + 1) * fSeq (m - k) =
        ∑ i ∈ Finset.Ico 2 (m + 2), fSeq (i - 1) * fSeq (m + 2 - i) * 2
      rw [Finset.sum_Ico_eq_sum_range]
      have hlen : m + 2 - 2 = m := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hi1 : 2 + k - 1 = k + 1 := by omega
      have hi2 : m + 2 - (2 + k) = m - k := by omega
      rw [hi1, hi2]; ring
    rw [hsum_ico, ← Finset.sum_mul]; ring
  · intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]; intro ω h1 h2
    simp only [fiberAtPos, Finset.mem_filter] at h1 h2; exact hpq (h1.2.symm.trans h2.2)

/-- **Theorem 4.1**: For every $n \ge 0$, $f_n = |s^{-1}(\mathrm{Av}_n(231, 312))|$ equals the
$n$-th Boolean-Catalan number $a_n$. -/
theorem fSeq_eq_booleanCatalan (n : ℕ) : fSeq n = Nat.booleanCatalan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [fSeq_zero, Nat.booleanCatalan_zero]
    · have h1 : fSeq 1 = 1 := by
        rw [fSeq_succ 0]
        have huniv : stackPreimage231And312 1 = Finset.univ := by
          ext ω
          simp only [mem_stackPreimage231And312, mem_avoids231And312, Finset.mem_univ, iff_true]
          exact ⟨Equiv.Perm.avoidsPattern_of_lt _ (by decide),
            Equiv.Perm.avoidsPattern_of_lt _ (by decide)⟩
        rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
      rw [h1, Nat.booleanCatalan_one]
    · rw [fSeq_recurrence (by omega), Nat.booleanCatalan_succ_succ]
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      rw [hsub1, ih (m + 1) (by omega)]; congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_mem := Finset.mem_Icc.mp hi; rw [ih (i - 1) (by omega), ih (m + 2 - i) (by omega)]

@[grind =]
theorem fSeq_one : fSeq 1 = 1 := by
  rw [fSeq_eq_booleanCatalan, Nat.booleanCatalan_one]

@[grind =]
theorem fSeq_two : fSeq 2 = 2 := by
  rw [fSeq_eq_booleanCatalan, Nat.booleanCatalan_two]

@[grind =]
theorem fSeq_three : fSeq 3 = 6 := by
  rw [fSeq_eq_booleanCatalan, Nat.booleanCatalan_three]

end GluingDecomposition

section Example42

/-- The 0-indexed layered permutation `[1, 0, 2, 3]` (`2134` in 1-indexed notation) from
Example 4.2. -/
def example42_alpha : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [2, 1, 3, 4] (by decide) (by decide) (by decide)).perm

/-- The 0-indexed layered permutation `[2, 1, 0, 3, 4]` (`32145` in 1-indexed notation) from
Example 4.2. -/
def example42_beta : Equiv.Perm (Fin 5) :=
  (PatternPerm.ofList [3, 2, 1, 4, 5] (by decide) (by decide) (by decide)).perm

/-- Choice 1 output permutation `[1, 0, 2, 3, 6, 5, 4, 7, 8, 9]` (`2 1 3 4 7 6 5 8 9 10`) in
Example 4.2, where all entries of `L` are smaller than all entries of `R`. -/
def example42_perm1 : Equiv.Perm (Fin 10) :=
  (PatternPerm.ofList [2, 1, 3, 4, 7, 6, 5, 8, 9, 10] (by decide) (by decide) (by decide)).perm

/-- Choice 2 output permutation `[1, 0, 2, 6, 5, 4, 3, 7, 8, 9]` (`2 1 3 7 6 5 4 8 9 10`) in
Example 4.2, where the last layer of `s(L)` unites with the first layer of `s(R)`. -/
def example42_perm2 : Equiv.Perm (Fin 10) :=
  (PatternPerm.ofList [2, 1, 3, 7, 6, 5, 4, 8, 9, 10] (by decide) (by decide) (by decide)).perm

/-- Preimage permutation `2314` (`[1, 2, 0, 3]`) whose stack-sort is `example42_alpha` (`2134`).
-/
def example42_ell : Equiv.Perm (Fin 4) :=
  (PatternPerm.ofList [2, 3, 1, 4] (by decide) (by decide) (by decide)).perm

/-- Preimage permutation `35241` (`[2, 4, 1, 3, 0]`) whose stack-sort is `example42_beta`
(`32145`). -/
def example42_r : Equiv.Perm (Fin 5) :=
  (PatternPerm.ofList [3, 5, 2, 4, 1] (by decide) (by decide) (by decide)).perm

/-- Choice 1 preimage permutation in $s^{-1}(\mathrm{Av}_{10}(231, 312))$ for Example 4.2, gluing
`example42_ell` and `example42_r` using `lowSubset 4 9` so that all entries of $L$ are smaller
than all entries of $R$. -/
noncomputable def example42_preimage1 : Equiv.Perm (Fin 10) :=
  layeredGluePerm (lowSubset_card (by decide : 4 ≤ 4 + 5)) example42_ell example42_r

/-- Choice 2 preimage permutation in $s^{-1}(\mathrm{Av}_{10}(231, 312))$ for Example 4.2, gluing
`example42_ell` and `example42_r` using `interleavedSubset 4 9 1 3` so that the last layer of
$s(L)$ has entries larger than the first layer of $s(R)$. -/
noncomputable def example42_preimage2 : Equiv.Perm (Fin 10) :=
  layeredGluePerm
    (interleavedSubset_card (k := 4) (m := 4 + 5) (ℓ₁ := 1) (r₁ := 3) (by decide)
      (by decide) (by decide))
    example42_ell example42_r

private theorem example42_ell_stackSort : example42_ell.stackSort = example42_alpha := by
  ext i
  fin_cases i <;> decide

private theorem example42_r_stackSort : example42_r.stackSort = example42_beta := by
  ext i
  fin_cases i <;> decide

private theorem example42_preimage1_stackSort :
    example42_preimage1.stackSort = example42_perm1 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · unfold example42_preimage1
    rw [layeredGluePerm_stackSort_apply_last]
    decide
  · have hrl := congrArg Fin.val (congrFun (congrArg DFunLike.coe
      (restrictLast_layeredGluePerm_stackSort (lowSubset_card (by decide : 4 ≤ 4 + 5))
        example42_ell example42_r)) j)
    have hval : (example42_preimage1.stackSort j.castSucc).val =
        (joinBySubset (lowSubset_card (by decide : 4 ≤ 4 + 5))
          example42_ell.stackSort example42_r.stackSort j).val := by
      unfold example42_preimage1
      exact hrl
    rw [hval, example42_ell_stackSort, example42_r_stackSort]
    fin_cases j
    · rw [joinBySubset_apply_lt _ _ _ (by decide), orderEmbOfFin_lowSubset]; decide
    · rw [joinBySubset_apply_lt _ _ _ (by decide), orderEmbOfFin_lowSubset]; decide
    · rw [joinBySubset_apply_lt _ _ _ (by decide), orderEmbOfFin_lowSubset]; decide
    · rw [joinBySubset_apply_lt _ _ _ (by decide), orderEmbOfFin_lowSubset]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide), orderEmbOfFin_compl_lowSubset]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide), orderEmbOfFin_compl_lowSubset]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide), orderEmbOfFin_compl_lowSubset]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide), orderEmbOfFin_compl_lowSubset]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide), orderEmbOfFin_compl_lowSubset]; decide

private theorem example42_preimage2_stackSort :
    example42_preimage2.stackSort = example42_perm2 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · unfold example42_preimage2
    rw [layeredGluePerm_stackSort_apply_last]
    decide
  · have hS := interleavedSubset_card (k := 4) (m := 4 + 5) (ℓ₁ := 1) (r₁ := 3)
      (by decide) (by decide) (by decide)
    have hrl := congrArg Fin.val (congrFun (congrArg DFunLike.coe
      (restrictLast_layeredGluePerm_stackSort hS example42_ell example42_r)) j)
    have hval : (example42_preimage2.stackSort j.castSucc).val =
        (joinBySubset hS example42_ell.stackSort example42_r.stackSort j).val := by
      unfold example42_preimage2
      exact hrl
    rw [hval, example42_ell_stackSort, example42_r_stackSort]
    fin_cases j
    · rw [joinBySubset_apply_lt _ _ _ (by decide),
        orderEmbOfFin_interleavedSubset (by decide) (by decide)]; decide
    · rw [joinBySubset_apply_lt _ _ _ (by decide),
        orderEmbOfFin_interleavedSubset (by decide) (by decide)]; decide
    · rw [joinBySubset_apply_lt _ _ _ (by decide),
        orderEmbOfFin_interleavedSubset (by decide) (by decide)]; decide
    · rw [joinBySubset_apply_lt _ _ _ (by decide),
        orderEmbOfFin_interleavedSubset (by decide) (by decide)]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide),
        orderEmbOfFin_compl_interleavedSubset (by decide) (by decide)]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide),
        orderEmbOfFin_compl_interleavedSubset (by decide) (by decide)]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide),
        orderEmbOfFin_compl_interleavedSubset (by decide) (by decide)]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide),
        orderEmbOfFin_compl_interleavedSubset (by decide) (by decide)]; decide
    · rw [joinBySubset_apply_ge _ _ _ (by decide),
        orderEmbOfFin_compl_interleavedSubset (by decide) (by decide)]; decide

/-- **Example 4.2**: Verification of the layered structure, glued preimages, stack-sorted images
`2 1 3 4 7 6 5 8 9 10` and `2 1 3 7 6 5 4 8 9 10`, and membership in
$\mathrm{Av}_{10}(231, 312)$ and $s^{-1}(\mathrm{Av}_{10}(231, 312))$ for Example 4.2. -/
theorem example42_witnesses :
    example42_alpha ∈ avoids231And312 4 ∧
      example42_beta ∈ avoids231And312 5 ∧
      lastLayerLen example42_alpha = 1 ∧
      firstLayerLen example42_beta = 3 ∧
      example42_preimage1.stackSort = example42_perm1 ∧
      example42_preimage2.stackSort = example42_perm2 ∧
      example42_preimage1 ≠ example42_preimage2 ∧
      List.ofFn example42_perm1 = [1, 0, 2, 3, 6, 5, 4, 7, 8, 9] ∧
      List.ofFn example42_perm2 = [1, 0, 2, 6, 5, 4, 3, 7, 8, 9] ∧
      example42_perm1 ∈ avoids231And312 10 ∧
      example42_perm2 ∈ avoids231And312 10 ∧
      example42_preimage1 ∈ stackPreimage231And312 10 ∧
      example42_preimage2 ∈ stackPreimage231And312 10 := by
  have ha : example42_alpha ∈ avoids231And312 4 := by rw [mem_avoids231And312]; decide
  have hb : example42_beta ∈ avoids231And312 5 := by rw [mem_avoids231And312]; decide
  have hl : lastLayerLen example42_alpha = 1 ∧
      firstLayerLen example42_beta = 3 ∧
      List.ofFn example42_perm1 = [1, 0, 2, 3, 6, 5, 4, 7, 8, 9] ∧
      List.ofFn example42_perm2 = [1, 0, 2, 6, 5, 4, 3, 7, 8, 9] := by decide
  have hp1 : example42_perm1 ∈ avoids231And312 10 := by rw [mem_avoids231And312]; decide
  have hp2 : example42_perm2 ∈ avoids231And312 10 := by rw [mem_avoids231And312]; decide
  have hne : example42_preimage1 ≠ example42_preimage2 := by
    intro h
    have hs := congrArg Equiv.Perm.stackSort h
    rw [example42_preimage1_stackSort, example42_preimage2_stackSort] at hs
    have h12 : example42_perm1 ≠ example42_perm2 := by decide
    exact h12 hs
  refine ⟨ha, hb, hl.1, hl.2.1, example42_preimage1_stackSort, example42_preimage2_stackSort,
    hne, hl.2.2.1, hl.2.2.2, hp1, hp2, ?_, ?_⟩
  · rw [mem_stackPreimage231And312, example42_preimage1_stackSort]; exact hp1
  · rw [mem_stackPreimage231And312, example42_preimage2_stackSort]; exact hp2

end Example42

end Papers.arxiv_2505_18295
