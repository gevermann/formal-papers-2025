module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302 (v2), https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.Defs
public import Papers.arxiv_2511_11302.PathAssemblyHelpers
public import Papers.arxiv_2511_11302.PathAssemblyPC

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction of `P_A` in the Small-`A` Regime (Lemma 4.6, Case 1)

Formalizes Case 1 (`|A₀| ≤ n / 50`) of Lemma 4.6 of *Ore-type condition for
antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`):

1. **`IsAltPath.join_even_with_dual`**: concatenates an even-length `IsAltPath D.reverse` with an
   `IsAltPath D` along a matching bridge arc.
2. **`exists_sourceSinkCover_altChain`**: inductively constructs an even-length alternating path
   `(X Y)^{#R - 1} X (R X)` covering a nonempty bad-vertex subset `R` using only one-sided pair
   common-neighborhood bounds (`(DD)`).
3. **`exists_exactCover_altChain`**: inductively builds an even-length alternating path
   `(R Y)^{#R - 1} R` covering `R ⊆ X` (`2 ≤ #R`) without using any vertices of `X \ R`.
4. **`exists_path_PA_case1`**: covers `ℬ_A` via `Q`, covers `A \ VP` via `P_AB` (`(AB)`), and
   connects `P₁`, `P*`, `Q`, `P_AB`, and `P₂` via `(DD)` and `(AD)` into an alternating path `P_A`
   whose endpoints in `D_clean` are sinks in `D`.

## Main declarations

- `Papers.arxiv_2511_11302.IsAltPath.join_even_with_dual`
- `Papers.arxiv_2511_11302.exists_sourceSinkCover_altChain`
- `Papers.arxiv_2511_11302.exists_exactCover_altChain`
- `Papers.arxiv_2511_11302.exists_path_PA_case1`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4 (Lemma 4.6, Case 1, lines 699–808): `exists_path_PA_case1`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

section DualJoinAndCover

variable {V : Type*} [DecidableEq V]

/-- Concatenate `P₁ : IsAltPath D.reverse k₁` (`Even k₁`) with `P₂ : IsAltPath D k₂` via
`D.Adj (P₂ 0) (P₁ (Fin.last k₁))` to obtain `IsAltPath D.reverse (k₁ + k₂ + 1)`. -/
theorem IsAltPath.join_even_with_dual {D : Digraph V} {k₁ k₂ : ℕ} (hk₁ : Even k₁)
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    (hP₁ : IsAltPath D.reverse k₁ P₁) (hP₂ : IsAltPath D k₂ P₂)
    (hdisj : Disjoint (univ.image P₁) (univ.image P₂))
    (hadj : D.Adj (P₂ 0) (P₁ (Fin.last k₁))) :
    IsAltPath D.reverse (k₁ + k₂ + 1) (joinAltPaths P₁ P₂) where
  injective i j hij := by
    by_cases hi : i.val ≤ k₁ <;> by_cases hj : j.val ≤ k₁
    · rw [joinAltPaths_of_le P₁ P₂ hi, joinAltPaths_of_le P₁ P₂ hj] at hij
      have h1 := congrArg Fin.val (hP₁.injective hij)
      dsimp at h1
      exact Fin.ext h1
    · exfalso
      rw [joinAltPaths_of_le P₁ P₂ hi, joinAltPaths_of_gt P₁ P₂ (by omega)] at hij
      exact disjoint_left.mp hdisj
        (mem_image_of_mem P₁ (mem_univ _)) (hij ▸ mem_image_of_mem P₂ (mem_univ _))
    · exfalso
      rw [joinAltPaths_of_gt P₁ P₂ (by omega), joinAltPaths_of_le P₁ P₂ hj] at hij
      exact disjoint_left.mp hdisj
        (hij ▸ mem_image_of_mem P₁ (mem_univ _)) (mem_image_of_mem P₂ (mem_univ _))
    · rw [joinAltPaths_of_gt P₁ P₂ (by omega), joinAltPaths_of_gt P₁ P₂ (by omega)] at hij
      have h1 := congrArg Fin.val (hP₂.injective hij)
      dsimp at h1
      exact Fin.ext (by omega)
  one_le_k := by omega
  step_adj i := by
    by_cases hlt : i.val < k₁
    · have h1 : i.castSucc.val ≤ k₁ := by simp; omega
      have h2 : i.succ.val ≤ k₁ := by simp; omega
      have hstep := hP₁.step_adj ⟨i.val, hlt⟩
      by_cases hev : Even i.val <;>
        · simp only [hev, ↓reduceIte] at hstep ⊢
          rw [joinAltPaths_of_le P₁ P₂ h1, joinAltPaths_of_le P₁ P₂ h2]
          exact hstep
    · by_cases heq : i.val = k₁
      · have hev : Even i.val := by rw [heq]; exact hk₁
        have h1 : i.castSucc.val ≤ k₁ := by simp; omega
        have h2 : k₁ < i.succ.val := by simp; omega
        simp only [hev, ↓reduceIte]
        rw [joinAltPaths_of_le P₁ P₂ h1, joinAltPaths_of_gt P₁ P₂ h2]
        have hidx1 : (⟨i.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by
          ext; simp [heq]
        have hidx2 : (⟨i.succ.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0 := by
          ext; simp [heq]
        rw [hidx1, hidx2, Digraph.reverse_adj]
        exact hadj
      · have hgt : k₁ + 1 ≤ i.val := by omega
        let j : Fin k₂ := ⟨i.val - (k₁ + 1), by omega⟩
        have hpar : Even i.val ↔ ¬ Even j.val := by
          rcases hk₁ with ⟨m, rfl⟩
          dsimp [j]; constructor
          · rintro ⟨r, hr⟩ ⟨s, hs⟩; omega
          · intro hodd
            obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp hodd
            refine ⟨m + s + 1, ?_⟩; omega
        have hstep := hP₂.step_adj j
        have hc1 : (⟨i.castSucc.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.castSucc := by
          ext; simp [j]
        have hc2 : (⟨i.succ.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.succ := by
          ext; simp [j]; omega
        by_cases hev : Even i.val
        · have hj_odd : ¬ Even j.val := hpar.mp hev
          simp only [hev, hj_odd, ↓reduceIte] at hstep ⊢
          rw [joinAltPaths_of_gt P₁ P₂ (by simp; omega),
            joinAltPaths_of_gt P₁ P₂ (by simp; omega), hc1, hc2, Digraph.reverse_adj]
          exact hstep
        · have hj_ev : Even j.val := not_not.mp (fun h ↦ hev (hpar.mpr h))
          simp only [hev, hj_ev, ↓reduceIte] at hstep ⊢
          rw [joinAltPaths_of_gt P₁ P₂ (by simp; omega),
            joinAltPaths_of_gt P₁ P₂ (by simp; omega), hc1, hc2, Digraph.reverse_adj]
          exact hstep

/-- Inductively build an alternating path `X R X (Y X R X)^{#R - 1}` of even length
`2 ≤ k ≤ 4 * #R` covering a nonempty set `R` using only `(X, Y)` common out-neighbors. -/
theorem exists_sourceSinkCover_altChain {D : Digraph V} {X Y R Used : Finset V}
    (hR_ne : R.Nonempty) (hR_XY : Disjoint R (X ∪ Y))
    (hUsed : Disjoint Used R)
    (hR_deg : ∀ r ∈ R, 4 * #R + #Used + 4 ≤ inDegreeIn D r X)
    (hXY_pair : ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      4 * #R + #Used + 4 ≤ #(outNeighborsIn D x₁ Y ∩ outNeighborsIn D x₂ Y)) :
    ∃ (k : ℕ) (P : Fin (k + 1) → V),
      Even k ∧ 2 ≤ k ∧ k ≤ 4 * #R ∧
      IsAltPath D k P ∧ P 0 ∈ X ∧ P (Fin.last k) ∈ X ∧
      R ⊆ univ.image P ∧ univ.image P ⊆ X ∪ Y ∪ R ∧
      Disjoint (univ.image P) Used := by
  induction hR_ne using Finset.Nonempty.cons_induction generalizing Used with
  | singleton r =>
    have hr_not_Used : r ∉ Used := disjoint_right.mp hUsed (mem_singleton_self r)
    have hx₁_ne : (inNeighborsIn D r X \ Used).Nonempty := by
      rw [← card_pos]
      have h1 : #(inNeighborsIn D r X) ≤ #(inNeighborsIn D r X \ Used) + #Used :=
        card_le_card_sdiff_add_card
      have h2 := hR_deg r (mem_singleton_self r)
      rw [inDegreeIn_def, card_singleton] at h2
      omega
    obtain ⟨x₁, hx₁⟩ := hx₁_ne
    rw [mem_sdiff, mem_inNeighborsIn_iff] at hx₁
    have hx₂_ne : (inNeighborsIn D r X \ insert x₁ Used).Nonempty := by
      rw [← card_pos]
      have h1 : #(inNeighborsIn D r X) ≤
          #(inNeighborsIn D r X \ insert x₁ Used) + #(insert x₁ Used) :=
        card_le_card_sdiff_add_card
      have h2 := hR_deg r (mem_singleton_self r)
      rw [inDegreeIn_def, card_singleton] at h2
      rw [card_insert_of_notMem hx₁.2] at h1
      omega
    obtain ⟨x₂, hx₂⟩ := hx₂_ne
    rw [mem_sdiff, mem_insert, not_or, mem_inNeighborsIn_iff] at hx₂
    let P : Fin 3 → V := ![x₁, r, x₂]
    have hrx₁ : r ≠ x₁ :=
      fun h ↦ disjoint_left.mp hR_XY (mem_singleton_self r) (mem_union_left _ (h ▸ hx₁.1.1))
    have hrx₂ : r ≠ x₂ :=
      fun h ↦ disjoint_left.mp hR_XY (mem_singleton_self r) (mem_union_left _ (h ▸ hx₂.1.1))
    refine ⟨2, P, ⟨1, rfl⟩, le_rfl, by simp, ⟨fun i j hij ↦ ?_, by omega, fun i ↦ ?_⟩,
      hx₁.1.1, hx₂.1.1, ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp [P] at hij
      exacts [rfl, absurd hij hrx₁.symm, absurd hij.symm hx₂.2.1,
        absurd hij hrx₁, rfl, absurd hij hrx₂,
        absurd hij hx₂.2.1, absurd hij hrx₂.symm, rfl]
    · fin_cases i
      · exact hx₁.1.2
      · exact hx₂.1.2
    · intro z hz; rw [mem_singleton.mp hz]; exact mem_image.mpr ⟨1, mem_univ _, rfl⟩
    · intro z hz
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp [P, hx₁.1.1, hx₂.1.1]
    · rw [disjoint_left]; intro z hz
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp [P, hx₁.2, hr_not_Used, hx₂.2.2]
  | cons r R' hr_not hR'_ne ih =>
    have hcard_cons : #(cons r R' hr_not) = #R' + 1 := card_cons hr_not
    have hr_not_Used : r ∉ Used := disjoint_right.mp hUsed (mem_cons_self r R')
    have hR'_XY : Disjoint R' (X ∪ Y) :=
      disjoint_of_subset_left (subset_cons hr_not) hR_XY
    have hUsed' : Disjoint (insert r Used) R' :=
      disjoint_insert_left.mpr ⟨hr_not, disjoint_of_subset_right (subset_cons hr_not) hUsed⟩
    obtain ⟨k', P', hk'_ev, hk'2, hk'_ub, hP', hP'0, hP'last, hR'_sub, hP'_sub, hP'_disj⟩ :=
      ih hR'_XY hUsed'
        (fun a ha ↦ by
          rw [card_insert_of_notMem hr_not_Used]
          have h := hR_deg a (mem_cons_of_mem ha)
          rw [hcard_cons] at h; omega)
        (fun x₁ hx₁ x₂ hx₂ ↦ by
          rw [card_insert_of_notMem hr_not_Used]
          have h := hXY_pair x₁ hx₁ x₂ hx₂
          rw [hcard_cons] at h; omega)
    have hcard_P' : #(univ.image P') ≤ 4 * #R' + 1 := by
      rw [card_image_of_injective univ hP'.injective, card_univ, Fintype.card_fin]; omega
    have hr_not_P' : r ∉ univ.image P' :=
      fun h ↦ disjoint_left.mp hP'_disj h (mem_insert_self r Used)
    let U₁ := univ.image P' ∪ insert r Used
    have hU₁_card : #U₁ ≤ 4 * #R' + #Used + 2 := by
      change #(univ.image P' ∪ insert r Used) ≤ 4 * #R' + #Used + 2
      have h1 := card_union_le (univ.image P') (insert r Used)
      rw [card_insert_of_notMem hr_not_Used] at h1
      omega
    have hx₁_ne : (inNeighborsIn D r X \ U₁).Nonempty := by
      rw [← card_pos]
      have h1 : #(inNeighborsIn D r X) ≤ #(inNeighborsIn D r X \ U₁) + #U₁ :=
        card_le_card_sdiff_add_card
      have h2 := hR_deg r (mem_cons_self r R')
      rw [inDegreeIn_def, hcard_cons] at h2
      omega
    obtain ⟨x₁, hx₁⟩ := hx₁_ne
    rw [mem_sdiff, mem_inNeighborsIn_iff] at hx₁
    have hx₂_ne : (inNeighborsIn D r X \ insert x₁ U₁).Nonempty := by
      rw [← card_pos]
      have h1 : #(inNeighborsIn D r X) ≤
          #(inNeighborsIn D r X \ insert x₁ U₁) + #(insert x₁ U₁) :=
        card_le_card_sdiff_add_card
      have h2 := hR_deg r (mem_cons_self r R')
      rw [inDegreeIn_def, hcard_cons] at h2
      rw [card_insert_of_notMem hx₁.2] at h1
      omega
    obtain ⟨x₂, hx₂⟩ := hx₂_ne
    rw [mem_sdiff, mem_insert, not_or, mem_inNeighborsIn_iff] at hx₂
    let x_end := P' (Fin.last k')
    let U₂ := insert x₂ (insert x₁ U₁)
    have hU₂_card : #U₂ ≤ 4 * #R' + #Used + 4 := by
      change #(insert x₂ (insert x₁ U₁)) ≤ 4 * #R' + #Used + 4
      rw [card_insert_of_notMem (by simp [hx₂.2.1, hx₂.2.2]),
        card_insert_of_notMem hx₁.2]
      omega
    have hy_ne : ((outNeighborsIn D x_end Y ∩ outNeighborsIn D x₁ Y) \ U₂).Nonempty := by
      rw [← card_pos]
      have h1 : #(outNeighborsIn D x_end Y ∩ outNeighborsIn D x₁ Y) ≤
          #((outNeighborsIn D x_end Y ∩ outNeighborsIn D x₁ Y) \ U₂) + #U₂ :=
        card_le_card_sdiff_add_card
      have h2 := hXY_pair x_end hP'last x₁ hx₁.1.1
      rw [hcard_cons] at h2
      omega
    obtain ⟨y, hy⟩ := hy_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hy
    obtain ⟨⟨⟨hyY, hxend_y⟩, ⟨_, hx₁_y⟩⟩, hy_notU₂⟩ := hy
    have hP1 : IsAltPath D (k' + 1) (appendVertex P' y) :=
      hP'.append_out_of_even hk'_ev
        (fun j h ↦ hy_notU₂ (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_left _ (h ▸ mem_image_of_mem P' (mem_univ j)))))) hxend_y
    have hP2 : IsAltPath D (k' + 2) (appendVertex (appendVertex P' y) x₁) :=
      hP1.append_in_of_odd hk'_ev.add_one
        (fun j h ↦ by
          have hm : appendVertex P' y j ∈ univ.image (appendVertex P' y) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, mem_insert] at hm
          rcases hm with hmy | hm'
          · exact hy_notU₂ ((hmy.symm.trans h) ▸ mem_insert_of_mem (mem_insert_self x₁ U₁))
          · exact hx₁.2 (mem_union_left _ (h ▸ hm')))
        (by simpa using hx₁_y)
    have hP3 : IsAltPath D (k' + 3) (appendVertex (appendVertex (appendVertex P' y) x₁) r) :=
      hP2.append_out_of_even hk'_ev.add_one.add_one
        (fun j h ↦ by
          have hm : appendVertex (appendVertex P' y) x₁ j ∈
              univ.image (appendVertex (appendVertex P' y) x₁) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, image_appendVertex, mem_insert, mem_insert] at hm
          rcases hm with hmx | hmy | hm'
          · exact disjoint_left.mp hR_XY (mem_cons_self r R')
              (mem_union_left _ ((hmx.symm.trans h) ▸ hx₁.1.1))
          · exact disjoint_left.mp hR_XY (mem_cons_self r R')
              (mem_union_right _ ((hmy.symm.trans h) ▸ hyY))
          · exact hr_not_P' (h ▸ hm'))
        (by simpa using hx₁.1.2)
    have hP4 : IsAltPath D (k' + 4)
        (appendVertex (appendVertex (appendVertex (appendVertex P' y) x₁) r) x₂) :=
      hP3.append_in_of_odd hk'_ev.add_one.add_one.add_one
        (fun j h ↦ by
          have hm : appendVertex (appendVertex (appendVertex P' y) x₁) r j ∈
              univ.image (appendVertex (appendVertex (appendVertex P' y) x₁) r) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, image_appendVertex, image_appendVertex,
            mem_insert, mem_insert, mem_insert] at hm
          rcases hm with hmr | hmx | hmy | hm'
          · exact disjoint_left.mp hR_XY (mem_cons_self r R')
              (mem_union_left _ ((h.symm.trans hmr) ▸ hx₂.1.1))
          · exact hx₂.2.1 (h.symm.trans hmx)
          · have hmem : y ∈ U₂ := by
              have hyeq : y = x₂ := hmy.symm.trans h
              rw [hyeq]; exact mem_insert_self x₂ _
            exact hy_notU₂ hmem
          · exact hx₂.2.2 (mem_union_left _ (h ▸ hm')))
        (by
          change D.Adj x₂ (appendVertex (appendVertex (appendVertex P' y) x₁) r
            (Fin.last (k' + 1 + 1 + 1)))
          rw [appendVertex_last]
          exact hx₂.1.2)
    have hQ4_img : univ.image
        (appendVertex (appendVertex (appendVertex (appendVertex P' y) x₁) r) x₂) =
        insert x₂ (insert r (insert x₁ (insert y (univ.image P')))) := by
      rw [image_appendVertex, image_appendVertex, image_appendVertex, image_appendVertex]
    refine ⟨k' + 4, _, ⟨hk'_ev.choose + 2, by have := hk'_ev.choose_spec; omega⟩,
      by omega, by rw [hcard_cons]; omega, hP4, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hP'0]
    · simp [hx₂.1.1]
    · simp only [hQ4_img]
      intro z hz
      rw [mem_insert, mem_insert, mem_insert, mem_insert]
      rcases mem_cons.mp hz with rfl | hz'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (hR'_sub hz'))))
    · simp only [hQ4_img]
      intro z hz
      rw [mem_insert, mem_insert, mem_insert, mem_insert] at hz
      rcases hz with rfl | rfl | rfl | rfl | hz'
      · exact mem_union_left _ (mem_union_left _ hx₂.1.1)
      · exact mem_union_right _ (mem_cons_self z R')
      · exact mem_union_left _ (mem_union_left _ hx₁.1.1)
      · exact mem_union_left _ (mem_union_right _ hyY)
      · exact union_subset_union_right (subset_cons hr_not) (hP'_sub hz')
    · simp only [hQ4_img]
      rw [disjoint_insert_left, disjoint_insert_left, disjoint_insert_left, disjoint_insert_left]
      exact ⟨fun h ↦ hx₂.2.2 (mem_union_right _ (mem_insert_of_mem h)), hr_not_Used,
        fun h ↦ hx₁.2 (mem_union_right _ (mem_insert_of_mem h)),
        fun h ↦ hy_notU₂ (mem_insert_of_mem (mem_insert_of_mem
          (mem_union_right _ (mem_insert_of_mem h)))),
        disjoint_of_subset_right (subset_insert r Used) hP'_disj⟩

/-- Inductively build an even-length alternating path `(R Y)^{#R - 1} R` of length
`2 ≤ k ≤ 2 * #R - 2` covering `R ⊆ X` (`2 ≤ #R`) without touching `X \ R` or `Used`. -/
theorem exists_exactCover_altChain {D : Digraph V} {X Y R Used : Finset V}
    (hXY : Disjoint X Y) (hRX : R ⊆ X) (hUsed : Disjoint Used R) (hR_ge2 : 2 ≤ #R)
    (hXY_pair : ∀ x₁ ∈ R, ∀ x₂ ∈ R,
      #R + #(Used ∩ Y) + 1 ≤ #(outNeighborsIn D x₁ Y ∩ outNeighborsIn D x₂ Y)) :
    ∃ (k : ℕ) (P : Fin (k + 1) → V),
      Even k ∧ 2 ≤ k ∧ k = 2 * #R - 2 ∧
      IsAltPath D k P ∧ P 0 ∈ R ∧ P (Fin.last k) ∈ R ∧
      R ⊆ univ.image P ∧ univ.image P ⊆ R ∪ Y ∧
      Disjoint (univ.image P) Used := by
  suffices h : ∀ (m : ℕ), 2 ≤ m → ∀ {R Used : Finset V},
      R ⊆ X → Disjoint Used R → #R = m →
      (∀ x₁ ∈ R, ∀ x₂ ∈ R,
        #R + #(Used ∩ Y) + 1 ≤ #(outNeighborsIn D x₁ Y ∩ outNeighborsIn D x₂ Y)) →
      ∃ (k : ℕ) (P : Fin (k + 1) → V),
        Even k ∧ 2 ≤ k ∧ k = 2 * #R - 2 ∧
        IsAltPath D k P ∧ P 0 ∈ R ∧ P (Fin.last k) ∈ R ∧
        R ⊆ univ.image P ∧ univ.image P ⊆ R ∪ Y ∧
        Disjoint (univ.image P) Used from
    h (#R) hR_ge2 hRX hUsed rfl hXY_pair
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro R Used hRX hUsed hm2 hpair
    obtain ⟨r₁, r₂, hr₁₂, rfl⟩ := card_eq_two.mp hm2
    have hr₁_R : r₁ ∈ ({r₁, r₂} : Finset V) := mem_insert_self _ _
    have hr₂_R : r₂ ∈ ({r₁, r₂} : Finset V) := mem_insert_of_mem (mem_singleton_self _)
    have hr₁_notU : r₁ ∉ Used := disjoint_right.mp hUsed hr₁_R
    have hr₂_notU : r₂ ∉ Used := disjoint_right.mp hUsed hr₂_R
    have hSY : outNeighborsIn D r₁ Y ∩ outNeighborsIn D r₂ Y ⊆ Y :=
      fun _ h ↦ (mem_outNeighborsIn_iff.mp (mem_inter.mp h).1).1
    have hsdiff_eq : (outNeighborsIn D r₁ Y ∩ outNeighborsIn D r₂ Y) \ Used =
        (outNeighborsIn D r₁ Y ∩ outNeighborsIn D r₂ Y) \ (Used ∩ Y) := by
      ext z; simp only [mem_sdiff, mem_inter]
      exact ⟨fun ⟨hS, hU⟩ ↦ ⟨hS, fun ⟨hu, _⟩ ↦ hU hu⟩,
        fun ⟨hS, hUY⟩ ↦ ⟨hS, fun hu ↦ hUY ⟨hu, hSY (mem_inter.mpr hS)⟩⟩⟩
    have hy_ne : ((outNeighborsIn D r₁ Y ∩ outNeighborsIn D r₂ Y) \ Used).Nonempty := by
      rw [← card_pos, hsdiff_eq]
      have h1 := card_le_card_sdiff_add_card
        (s := outNeighborsIn D r₁ Y ∩ outNeighborsIn D r₂ Y) (t := Used ∩ Y)
      have h2 := hpair r₁ hr₁_R r₂ hr₂_R
      rw [card_pair hr₁₂] at h2
      omega
    obtain ⟨y, hy⟩ := hy_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hy
    obtain ⟨⟨⟨hyY, hr₁y⟩, ⟨_, hr₂y⟩⟩, hy_notU⟩ := hy
    let P : Fin 3 → V := ![r₁, y, r₂]
    have hyr₁ : y ≠ r₁ := fun h ↦ disjoint_left.mp hXY (hRX hr₁_R) (h ▸ hyY)
    have hyr₂ : y ≠ r₂ := fun h ↦ disjoint_left.mp hXY (hRX hr₂_R) (h ▸ hyY)
    refine ⟨2, P, ⟨1, rfl⟩, le_rfl, by rw [card_pair hr₁₂],
      ⟨fun i j hij ↦ ?_, by omega, fun i ↦ ?_⟩, hr₁_R, hr₂_R, ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp [P] at hij
      exacts [rfl, absurd hij hyr₁.symm, absurd hij hr₁₂,
        absurd hij hyr₁, rfl, absurd hij hyr₂,
        absurd hij hr₁₂.symm, absurd hij hyr₂.symm, rfl]
    · fin_cases i
      · exact hr₁y
      · exact hr₂y
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
      · exact mem_image.mpr ⟨2, mem_univ _, rfl⟩
    · intro z hz
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp [P, hyY]
    · rw [disjoint_left]; intro z hz
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      fin_cases i <;> simp [P, hr₁_notU, hy_notU, hr₂_notU]
  | succ m hm2 ih =>
    intro R Used hRX hUsed hRcard hpair
    obtain ⟨r, hrR⟩ := card_pos.mp (by omega : 0 < #R)
    let R' := R.erase r
    have hR'_card : #R' = m := by rw [card_erase_of_mem hrR, hRcard]; omega
    have hrX : r ∈ X := hRX hrR
    have hr_not_Y : r ∉ Y := disjoint_left.mp hXY hrX
    have hr_not_U : r ∉ Used := disjoint_right.mp hUsed hrR
    have hUsed_inter : (insert r Used) ∩ Y = Used ∩ Y := by
      ext z; simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 hr_not_Y
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    have hR'_sub : R' ⊆ X := (erase_subset r R).trans hRX
    have hUsed' : Disjoint (insert r Used) R' :=
      disjoint_insert_left.mpr ⟨notMem_erase r R, disjoint_of_subset_right (erase_subset r R) hUsed⟩
    obtain ⟨k', P', hk'_ev, hk'2, hk'_ub, hP', hP'0, hP'last, hR'_cov, hP'_sub, hP'_disj⟩ :=
      ih hR'_sub hUsed' hR'_card (fun x₁ hx₁ x₂ hx₂ ↦ by
        rw [hUsed_inter, hR'_card]
        have h := hpair x₁ (erase_subset r R hx₁) x₂ (erase_subset r R hx₂)
        rw [hRcard] at h
        omega)
    have hr_not_P' : r ∉ univ.image P' :=
      fun h ↦ disjoint_left.mp hP'_disj h (mem_insert_self r Used)
    have hcard_P' : #(univ.image P') ≤ 2 * m - 1 := by
      rw [card_image_of_injective univ hP'.injective, card_univ, Fintype.card_fin]
      omega
    have hP'Y_card : #(univ.image P' ∩ Y) ≤ m - 1 := by
      have hsub : univ.image P' ∩ Y ⊆ univ.image P' \ R' := by
        intro z hz
        rw [mem_inter] at hz
        refine mem_sdiff.mpr ⟨hz.1, fun hzR ↦ ?_⟩
        exact disjoint_left.mp hXY (hR'_sub hzR) hz.2
      have h1 : #(univ.image P' ∩ Y) ≤ #(univ.image P' \ R') := card_le_card hsub
      have h2 : #(univ.image P' \ R') + #R' = #(univ.image P') := by
        rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_of_subset hR'_cov]
      omega
    let U := univ.image P' ∪ insert r Used
    have hUY : U ∩ Y = (univ.image P' ∩ Y) ∪ (Used ∩ Y) := by
      change (univ.image P' ∪ insert r Used) ∩ Y = (univ.image P' ∩ Y) ∪ (Used ∩ Y)
      rw [union_inter_distrib_right, hUsed_inter]
    have hUY_card : #(U ∩ Y) ≤ m - 1 + #(Used ∩ Y) := by
      rw [hUY]
      exact (card_union_le _ _).trans (Nat.add_le_add_right hP'Y_card _)
    have hSY : outNeighborsIn D (P' (Fin.last k')) Y ∩ outNeighborsIn D r Y ⊆ Y :=
      fun _ h ↦ (mem_outNeighborsIn_iff.mp (mem_inter.mp h).1).1
    have hsdiff_eq : (outNeighborsIn D (P' (Fin.last k')) Y ∩ outNeighborsIn D r Y) \ U =
        (outNeighborsIn D (P' (Fin.last k')) Y ∩ outNeighborsIn D r Y) \ (U ∩ Y) := by
      ext z; simp only [mem_sdiff, mem_inter]
      exact ⟨fun ⟨hS, hU⟩ ↦ ⟨hS, fun ⟨hu, _⟩ ↦ hU hu⟩,
        fun ⟨hS, hUY⟩ ↦ ⟨hS, fun hu ↦ hUY ⟨hu, hSY (mem_inter.mpr hS)⟩⟩⟩
    have hy_ne : ((outNeighborsIn D (P' (Fin.last k')) Y ∩ outNeighborsIn D r Y) \ U).Nonempty := by
      rw [← card_pos, hsdiff_eq]
      have h1 := card_le_card_sdiff_add_card
        (s := outNeighborsIn D (P' (Fin.last k')) Y ∩ outNeighborsIn D r Y) (t := U ∩ Y)
      have h2 := hpair (P' (Fin.last k')) (erase_subset r R hP'last) r hrR
      rw [hRcard] at h2
      omega
    obtain ⟨y, hy⟩ := hy_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hy
    obtain ⟨⟨⟨hyY, hP'y⟩, ⟨_, hry⟩⟩, hy_notU⟩ := hy
    have hP1 : IsAltPath D (k' + 1) (appendVertex P' y) :=
      hP'.append_out_of_even hk'_ev
        (fun j h ↦ hy_notU (mem_union_left _ (h ▸ mem_image_of_mem P' (mem_univ j)))) hP'y
    have hP2 : IsAltPath D (k' + 2) (appendVertex (appendVertex P' y) r) :=
      hP1.append_in_of_odd hk'_ev.add_one
        (fun j h ↦ by
          have hm : appendVertex P' y j ∈ univ.image (appendVertex P' y) :=
            mem_image_of_mem _ (mem_univ j)
          rw [image_appendVertex, mem_insert] at hm
          rcases hm with hmy | hm'
          · exact hr_not_Y ((h.symm.trans hmy) ▸ hyY)
          · exact hr_not_P' (h ▸ hm'))
        (by simpa using hry)
    have himg : univ.image (appendVertex (appendVertex P' y) r) =
        insert r (insert y (univ.image P')) := by
      rw [image_appendVertex, image_appendVertex]
    refine ⟨k' + 2, _, ⟨hk'_ev.choose + 1, by have := hk'_ev.choose_spec; omega⟩,
      by omega, by rw [hRcard]; omega, hP2, ?_, ?_, ?_, ?_, ?_⟩
    · simp [erase_subset r R hP'0]
    · simp [hrR]
    · rw [himg]
      intro z hz
      by_cases hzr : z = r
      · subst hzr; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem (hR'_cov (mem_erase.mpr ⟨hzr, hz⟩)))
    · rw [himg]
      intro z hz
      rw [mem_insert, mem_insert] at hz
      rcases hz with rfl | rfl | hz'
      · exact mem_union_left _ hrR
      · exact mem_union_right _ hyY
      · exact union_subset_union_left (erase_subset r R) (hP'_sub hz')
    · rw [himg, disjoint_insert_left, disjoint_insert_left]
      exact ⟨hr_not_U, fun h ↦ hy_notU (mem_union_right _ (mem_insert_of_mem h)),
        disjoint_of_subset_right (subset_insert r Used) hP'_disj⟩

/-- The alternating path produced by `exists_exactCover_altChain` meets `Y` in `#R - 1` vertices. -/
theorem card_inter_exactCover_altChain {D : Digraph V} {X Y R : Finset V}
    {k : ℕ} {P : Fin (k + 1) → V}
    (hXY : Disjoint X Y) (hRX : R ⊆ X) (hR_ge2 : 2 ≤ #R) (hk : k = 2 * #R - 2)
    (hP : IsAltPath D k P) (hR_cov : R ⊆ univ.image P) (hP_sub : univ.image P ⊆ R ∪ Y) :
    #(univ.image P ∩ Y) = #R - 1 := by
  have hdisj : Disjoint R (univ.image P ∩ Y) :=
    disjoint_left.mpr fun v hv hIY ↦ disjoint_left.mp hXY (hRX hv) (mem_inter.mp hIY).2
  have hunion : R ∪ (univ.image P ∩ Y) = univ.image P := by
    ext v; simp only [mem_union, mem_inter]
    exact ⟨by rintro (hvR | ⟨hvP, _⟩); exacts [hR_cov hvR, hvP],
      fun hvP ↦ by
        rcases mem_union.mp (hP_sub hvP) with hvR | hvY
        · exact Or.inl hvR
        · exact Or.inr ⟨hvP, hvY⟩⟩
  have hcardP : #(univ.image P) = k + 1 := by
    rw [card_image_of_injective univ hP.injective, card_univ, Fintype.card_fin]
  have hcardU := card_union_of_disjoint hdisj
  rw [hunion, hcardP] at hcardU
  omega

end DualJoinAndCover

section Case1SmallA

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma case1_attach_Q {D : Digraph V} {c₀ K ε δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}
    (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (hA₀_small : (#A₀ : ℝ) ≤ (Fintype.card V : ℝ) / 50)
    {k₁ k₂ k_star k_base k_C : ℕ}
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    {Pstar : Fin (k_star + 1) → V} {L_base : Fin (k_base + 1) → V}
    {P_C : Fin (k_C + 1) → V}
    {b₁ : V} (hb₁_B : b₁ ∈ B)
    (hL_base : IsAltPath D.reverse k_base L_base) (hL_base_odd : Odd k_base) (hk_base2 : 2 ≤ k_base)
    (hL_base0 : L_base 0 = P₁ (Fin.last k₁))
    (hL_baselast : L_base (Fin.last k_base) ∈ D_clean)
    (hL_base_cov : univ.image P₁ ∪ univ.image Pstar ⊆ univ.image L_base)
    (hL_base_disj : Disjoint (univ.image L_base) (univ.image P₂ ∪ univ.image P_C ∪ (A \ VP)))
    {Used₁ : Finset V} (hUsed₁_eq : Used₁ = insert b₁ (VP ∪ univ.image P_C))
    (hUsed₁_card :
      (#Used₁ : ℝ) ≤ (Fintype.card V : ℝ) / 230 + (5 / 10000) * (Fintype.card V : ℝ) + 16)
    (hL_base_sub_U : univ.image L_base ⊆ Used₁)
    (hP₂_sub_VP : univ.image P₂ ⊆ VP)
    (hPC_disj : Disjoint (univ.image P_C) (VP ∪ ℬ_A ∪ A))
    (hDD_large : ∀ d₁ ∈ D_clean, ∀ d₂ ∈ D_clean,
      (Fintype.card V : ℝ) / 5 ≤ (#(outNeighborsIn D d₁ B ∩ outNeighborsIn D d₂ B) : ℝ)) :
    ∃ (k_L1 : ℕ) (L₁ : Fin (k_L1 + 1) → V) (Used₂ : Finset V),
      Odd k_L1 ∧ 2 ≤ k_L1 ∧
      IsAltPath D.reverse k_L1 L₁ ∧
      L₁ 0 = P₁ (Fin.last k₁) ∧
      L₁ (Fin.last k_L1) ∈ D_clean ∧
      univ.image P₁ ∪ univ.image Pstar ∪ ℬ_A ⊆ univ.image L₁ ∧
      univ.image L₁ ⊆ Used₂ ∧
      Used₁ ⊆ Used₂ ∧
      Used₂ ⊆ VP ∪ univ.image P_C ∪ B ∪ D_clean ∪ ℬ_A ∧
      (#Used₂ : ℝ) ≤ (Fintype.card V : ℝ) / 230 + (10 / 10000) * (Fintype.card V : ℝ) + 20 ∧
      Disjoint (univ.image L₁) (univ.image P₂ ∪ univ.image P_C ∪ (A \ VP)) := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_big; omega)
  have hn_200k : (200000 : ℝ) ≤ n := Nat.cast_le.mpr ctx.hn_big
  obtain ⟨hAB, _, hAD, _, _, _⟩ := ctx.part_clean
  have hℬ_disj_clean := ctx.disj_ℬ_clean
  have hUsed₁_sub_parts : Used₁ ⊆ VP ∪ univ.image P_C ∪ B ∪ D_clean ∪ ℬ_A := by
    intro v hv
    rw [hUsed₁_eq, mem_insert] at hv
    rcases hv with rfl | hv'
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hb₁_B))
    · rcases mem_union.mp hv' with hvVP | hvPC
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hvVP)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hvPC)))
  by_cases hℬA_em : ℬ_A = ∅
  · refine ⟨k_base, L_base, Used₁, hL_base_odd, hk_base2, hL_base, hL_base0, hL_baselast, ?_,
      hL_base_sub_U, subset_rfl, hUsed₁_sub_parts, ?_, hL_base_disj⟩
    · rw [hℬA_em, union_empty]; exact hL_base_cov
    · rw [hn_eq] at hUsed₁_card ⊢; linarith
  · have hℬA_ne : ℬ_A.Nonempty := nonempty_iff_ne_empty.mpr hℬA_em
    have hℬ_le_n : (#(ℬ_A ∪ ℬ_C) : ℝ) ≤ (1 / 10000) * n := by
      have h := ctx.hℬ_card; rw [hn_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le)
    have hℬA_le : (#ℬ_A : ℝ) ≤ (1 / 10000) * n :=
      (Nat.cast_le.mpr (card_le_card subset_union_left)).trans hℬ_le_n
    have hR_XY : Disjoint ℬ_A (D_clean ∪ B) := by
      rw [disjoint_left]; intro v hv hDB
      refine disjoint_left.mp hℬ_disj_clean (mem_union_left _ hv) ?_
      rcases mem_union.mp hDB with hD | hB
      · exact mem_union_right _ hD
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hB))
    have hUsed₁_disj_ℬA : Disjoint Used₁ ℬ_A := by
      rw [hUsed₁_eq, disjoint_insert_left, disjoint_union_left]
      refine ⟨?_, disjoint_right.mpr fun v hv hvp ↦ (mem_sdiff.mp (ctx.hℬA_sub hv)).2 hvp, ?_⟩
      · exact fun h ↦ disjoint_left.mp hℬ_disj_clean (mem_union_left _ h)
          (mem_union_left _ (mem_union_left _ (mem_union_right _ hb₁_B)))
      · exact disjoint_of_subset_right (subset_union_right.trans subset_union_left) hPC_disj
    have hR_deg : ∀ r ∈ ℬ_A, 4 * #ℬ_A + #Used₁ + 4 ≤ inDegreeIn D r D_clean := by
      intro r hr
      have hspec := ctx.hℬA_spec r hr
      rw [hn_eq] at hspec hA₀_small
      have hr_inD₀ : n / 50 < (inDegreeIn D r D₀ : ℝ) := by
        rcases hspec with h1 | h2 | h3
        · exfalso
          have hle : (outDegreeIn D r A₀ : ℝ) ≤ (#A₀ : ℝ) :=
            Nat.cast_le.mpr (outDegreeIn_le_card D r A₀)
          linarith
        · exfalso
          have hle : (inDegreeIn D r A₀ : ℝ) ≤ (#A₀ : ℝ) :=
            Nat.cast_le.mpr (inDegreeIn_le_card D r A₀)
          linarith
        · exact h3
      have hsub := ctx.inDegreeIn_D₀_le r
      have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
      rw [hn_eq] at hUsed₁_card hsub
      exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
    have hXY_pair : ∀ d₁ ∈ D_clean, ∀ d₂ ∈ D_clean,
        4 * #ℬ_A + #Used₁ + 4 ≤ #(outNeighborsIn D d₁ B ∩ outNeighborsIn D d₂ B) := by
      intro d₁ hd₁ d₂ hd₂
      have h1 := hDD_large d₁ hd₁ d₂ hd₂
      rw [hn_eq] at h1 hUsed₁_card
      exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith)
    obtain ⟨k_Q, Q, hk_Q_ev, hk_Q_2, hk_Q_ub, hQ, hQ0, hQlast, hℬA_cov, hQ_sub, hQ_disj⟩ :=
      exists_sourceSinkCover_altChain (D := D) hℬA_ne hR_XY hUsed₁_disj_ℬA hR_deg hXY_pair
    let U_Q : Finset V := Used₁ ∪ univ.image Q
    have hQ_card : (#(univ.image Q) : ℝ) ≤ 4 * (#ℬ_A : ℝ) + 1 := by
      have : #(univ.image Q) ≤ 4 * #ℬ_A + 1 := by
        rw [card_image_of_injective univ hQ.injective, card_univ, Fintype.card_fin]; omega
      exact_mod_cast this
    have hUQ_card : (#U_Q : ℝ) ≤ n / 230 + (9 / 10000) * n + 17 := by
      have h1 : (#U_Q : ℝ) ≤ (#Used₁ : ℝ) + (#(univ.image Q) : ℝ) := by
        exact_mod_cast card_union_le Used₁ (univ.image Q)
      rw [hn_eq] at hUsed₁_card
      linarith
    have hbQ_ne :
        ((outNeighborsIn D (L_base (Fin.last k_base)) B ∩ outNeighborsIn D (Q 0) B) \
          U_Q).Nonempty := by
      rw [← card_pos]
      have h1 : #(outNeighborsIn D (L_base (Fin.last k_base)) B ∩ outNeighborsIn D (Q 0) B) ≤
          #((outNeighborsIn D (L_base (Fin.last k_base)) B ∩ outNeighborsIn D (Q 0) B) \ U_Q) +
            #U_Q :=
        card_le_card_sdiff_add_card
      have hc := hDD_large (L_base (Fin.last k_base)) hL_baselast (Q 0) hQ0
      rw [hn_eq] at hc
      exact Nat.cast_pos (α := ℝ).mp (by
        have h1r :
            (#(outNeighborsIn D (L_base (Fin.last k_base)) B ∩ outNeighborsIn D (Q 0) B) : ℝ) ≤
              (#((outNeighborsIn D (L_base (Fin.last k_base)) B ∩ outNeighborsIn D (Q 0) B) \
                U_Q) : ℝ) + (#U_Q : ℝ) := by exact_mod_cast h1
        linarith)
    obtain ⟨b_Q, hb_Q⟩ := hbQ_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hb_Q
    obtain ⟨⟨⟨hbQB, hLbQ⟩, ⟨_, hQbQ⟩⟩, hbQ_notUQ⟩ := hb_Q
    have hL_base_bQ_disj : ∀ j : Fin (k_base + 1), L_base j ≠ b_Q := fun j hj ↦
      hbQ_notUQ (mem_union_left _ (hL_base_sub_U (hj ▸ mem_image_of_mem L_base (mem_univ j))))
    let L_bQ := appendVertex L_base b_Q
    have hL_bQ : IsAltPath D.reverse (k_base + 1) L_bQ :=
      hL_base.append_in_of_odd hL_base_odd hL_base_bQ_disj hLbQ
    have hLbQ_Q_disj : Disjoint (univ.image L_bQ) (univ.image Q) := by
      rw [image_appendVertex, disjoint_insert_left]
      exact ⟨fun h ↦ hbQ_notUQ (mem_union_right _ h),
        disjoint_of_subset_left hL_base_sub_U hQ_disj.symm⟩
    let L₁ := joinAltPaths L_bQ Q
    have hL₁ : IsAltPath D.reverse ((k_base + 1) + k_Q + 1) L₁ :=
      hL_bQ.join_even_with_dual hL_base_odd.add_one hQ hLbQ_Q_disj (by simpa [L_bQ] using hQbQ)
    have hL₁_odd : Odd ((k_base + 1) + k_Q + 1) := by
      obtain ⟨a, ha⟩ := hL_base_odd
      obtain ⟨b, hb⟩ := hk_Q_ev
      refine ⟨a + b + 1, by omega⟩
    have hL₁_img : univ.image L₁ = insert b_Q (univ.image L_base) ∪ univ.image Q := by
      rw [image_joinAltPaths, image_appendVertex]
    let Used₂ : Finset V := insert b_Q U_Q
    refine ⟨(k_base + 1) + k_Q + 1, L₁, Used₂, hL₁_odd, by omega, hL₁,
      by simp [L₁, L_bQ, hL_base0], by simpa [L₁] using hQlast, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hL₁_img]
      intro v hv
      rcases mem_union.mp hv with hv1s | hvB
      · exact mem_union_left _ (mem_insert_of_mem (hL_base_cov hv1s))
      · exact mem_union_right _ (hℬA_cov hvB)
    · rw [hL₁_img]
      intro v hv
      rcases mem_union.mp hv with hv1 | hvQ
      · rcases mem_insert.mp hv1 with rfl | hvLb
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (hL_base_sub_U hvLb))
      · exact mem_insert_of_mem (mem_union_right _ hvQ)
    · exact (subset_union_left).trans (subset_insert _ _)
    · intro v hv
      rw [mem_insert, mem_union] at hv
      rcases hv with rfl | hvU₁ | hvQ
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hbQB))
      · exact hUsed₁_sub_parts hvU₁
      · have hqm := hQ_sub hvQ
        simp only [mem_union] at hqm
        rcases hqm with (hD | hB) | hℬ
        · exact mem_union_left _ (mem_union_right _ hD)
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hB))
        · exact mem_union_right _ hℬ
    · have h1 : (#Used₂ : ℝ) ≤ (#U_Q : ℝ) + 1 := by exact_mod_cast card_insert_le b_Q U_Q
      rw [hn_eq]; linarith
    · rw [hL₁_img, disjoint_union_left, disjoint_insert_left]
      refine ⟨⟨?_, hL_base_disj⟩, ?_⟩
      · simp only [mem_union, mem_sdiff, not_or]
        refine ⟨⟨fun h ↦ hbQ_notUQ (mem_union_left _ ?_),
            fun h ↦ hbQ_notUQ (mem_union_left _ ?_)⟩,
          fun h ↦ disjoint_left.mp hAB h.1 hbQB⟩
        · rw [hUsed₁_eq]
          exact mem_insert_of_mem (mem_union_left _ (hP₂_sub_VP h))
        · rw [hUsed₁_eq]; exact mem_insert_of_mem (mem_union_right _ h)
      · rw [disjoint_union_right, disjoint_union_right]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [disjoint_left]; intro v hvQ hvP2
          exact disjoint_left.mp hQ_disj hvQ
            (by rw [hUsed₁_eq]; exact mem_insert_of_mem (mem_union_left _ (hP₂_sub_VP hvP2)))
        · rw [disjoint_left]; intro v hvQ hvPC
          exact disjoint_left.mp hQ_disj hvQ
            (by rw [hUsed₁_eq]; exact mem_insert_of_mem (mem_union_right _ hvPC))
        · rw [disjoint_left]; intro v hvQ hvA
          have hqm := hQ_sub hvQ
          simp only [mem_union] at hqm
          rcases hqm with (hD | hB) | hℬ
          · exact disjoint_left.mp hAD (mem_sdiff.mp hvA).1 hD
          · exact disjoint_left.mp hAB (mem_sdiff.mp hvA).1 hB
          · exact disjoint_left.mp hℬ_disj_clean (mem_union_left _ hℬ)
              (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_sdiff.mp hvA).1)))

/-- **Case 1 (`|A₀| ≤ n / 50`) of Lemma 4.6**: constructs an even-length alternating path `P_A`
in `D.reverse` starting at `P₁ (Fin.last k₁)` and ending at `P₂ (Fin.last k₂)` that covers
`VP ∪ ℬ_A ∪ A`, stays inside `VP ∪ ℬ_A ∪ A ∪ B ∪ D_clean`, and avoids `P_C`. -/
theorem exists_path_PA_case1
    {D : Digraph V} {c₀ K ε δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP : Finset V}
    (ctx : CleanedPartition D c₀ K ε δ₁ A₀ B₀ C₀ D₀ A B C D_clean ℬ_A ℬ_C VP)
    (hA₀_small : (#A₀ : ℝ) ≤ (Fintype.card V : ℝ) / 50)
    {k₁ k₂ k_star k_C : ℕ}
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    {Pstar : Fin (k_star + 1) → V} {P_C : Fin (k_C + 1) → V}
    (hP₁ : IsAltPath D k₁ P₁ ∧ Odd k₁ ∧ 1 ≤ k₁ ∧ k₁ + 1 ≤ 10 ∧
      P₁ 0 ∈ D_clean ∧ P₁ (Fin.last k₁) ∈ D_clean)
    (hP₂ : IsAltPath D k₂ P₂ ∧ Odd k₂ ∧ 1 ≤ k₂ ∧ k₂ + 1 ≤ 10 ∧
      P₂ 0 ∈ D_clean ∧ P₂ (Fin.last k₂) ∈ D_clean)
    (hPstar : IsAltPath D k_star Pstar ∧ Even k_star ∧ 2 ≤ k_star ∧
      Pstar 0 ∈ D_clean ∧ Pstar (Fin.last k_star) ∈ D_clean)
    (hPstar_BD : univ.image Pstar ⊆ B ∪ D_clean)
    (hVP_eq : VP = univ.image P₁ ∪ univ.image P₂ ∪ univ.image Pstar)
    (hP_disj12 : Disjoint (univ.image P₁) (univ.image P₂))
    (hP_disj1s : Disjoint (univ.image P₁) (univ.image Pstar))
    (hP_disj2s : Disjoint (univ.image P₂) (univ.image Pstar))
    (hPC : IsAltPath D.reverse k_C P_C ∧ Even k_C ∧ 2 ≤ k_C ∧ k_C ≤ 4 * #ℬ_C + 14 ∧
      Disjoint (univ.image P_C) (VP ∪ ℬ_A ∪ A)) :
    ∃ (k_A : ℕ) (P_A : Fin (k_A + 1) → V),
      Even k_A ∧ 2 ≤ k_A ∧
      IsAltPath D.reverse k_A P_A ∧
      P_A 0 = P₁ (Fin.last k₁) ∧
      P_A (Fin.last k_A) = P₂ (Fin.last k₂) ∧
      VP ∪ ℬ_A ∪ A ⊆ univ.image P_A ∧
      univ.image P_A ⊆ VP ∪ ℬ_A ∪ A ∪ B ∪ D_clean ∧
      Disjoint (univ.image P_A) (univ.image P_C) ∧
      #(univ.image Pstar) + #A ≤ #(univ.image P_A ∩ (B ∪ D_clean)) + 21 := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by have := ctx.hn_big; omega)
  have hn_200k : (200000 : ℝ) ≤ n := Nat.cast_le.mpr ctx.hn_big
  obtain ⟨hAB, _, hAD, _, hBD, _⟩ := ctx.part_clean
  have hℬ_disj_clean := ctx.disj_ℬ_clean
  have hℬ_le_n : (#(ℬ_A ∪ ℬ_C) : ℝ) ≤ (1 / 10000) * n := by
    have h := ctx.hℬ_card; rw [hn_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le)
  have hℬC_le : (#ℬ_C : ℝ) ≤ (1 / 10000) * n :=
    (Nat.cast_le.mpr (card_le_card subset_union_right)).trans hℬ_le_n
  have hA_le : (#A : ℝ) ≤ n / 50 := by
    have := ctx.card_A_le
    linarith
  have hB_bounds := ctx.card_B_bounds
  rw [hn_eq] at hB_bounds
  have hC_large : 469 * n / 1000 ≤ (#C : ℝ) := by
    have hAC₀ := (abs_le.mp ctx.hN.card_AC_close).1
    rw [hn_eq] at hAC₀ hA₀_small
    have hK : K * ε * n ≤ (1 / 100) * n := mul_le_mul_of_nonneg_right ctx.hKε hn_pos.le
    have h1 := ctx.card_C₀_le
    have hδ : δ₁ * n ≤ (1 / 10000) * n := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le
    rw [hn_eq] at h1
    linarith
  have hDD_large : ∀ d₁ ∈ D_clean, ∀ d₂ ∈ D_clean,
      (Fintype.card V : ℝ) / 5 ≤ (#(outNeighborsIn D d₁ B ∩ outNeighborsIn D d₂ B) : ℝ) := by
    intro d₁ hd₁ d₂ hd₂
    have hc := ctx.commonOut_DD_B hd₁ hd₂
    have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
      have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
    rw [hn_eq] at hc ⊢
    linarith [hB_bounds.2]
  have hAD_B_large : ∀ a ∈ A, ∀ d ∈ D_clean,
      (Fintype.card V : ℝ) / 5 ≤ (#(outNeighborsIn D a B ∩ outNeighborsIn D d B) : ℝ) := by
    intro a ha d hd
    have hc := (ctx.commonOut_AD ha hd).2
    have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
      have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
    rw [hn_eq] at hc ⊢
    linarith
  let P₁_rev : Fin (k₁ + 1) → V := fun i ↦ P₁ i.rev
  have hP₁_rev : IsAltPath D.reverse k₁ P₁_rev := hP₁.1.rev_of_odd hP₁.2.1
  have hP₁_rev_img : univ.image P₁_rev = univ.image P₁ := by
    ext x; simp only [P₁_rev, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, by simpa using hi⟩⟩
  let Used₀ : Finset V := VP ∪ univ.image P_C
  have hUsed₀_card : (#Used₀ : ℝ) ≤ n / 230 + (4 / 10000) * n + 15 := by
    have h1 : (#Used₀ : ℝ) ≤ (#VP : ℝ) + (#(univ.image P_C) : ℝ) := by
      exact_mod_cast card_union_le VP (univ.image P_C)
    have hPC_card : (#(univ.image P_C) : ℝ) ≤ 4 * (#ℬ_C : ℝ) + 15 := by
      have : #(univ.image P_C) ≤ 4 * #ℬ_C + 15 := by
        rw [card_image_of_injective univ hPC.1.injective, card_univ, Fintype.card_fin]; omega
      exact_mod_cast this
    have hVP := ctx.hVP_card
    rw [hn_eq] at hVP
    linarith
  have hb₁_ne : ((outNeighborsIn D (P₁ 0) B ∩ outNeighborsIn D (Pstar 0) B) \ Used₀).Nonempty := by
    rw [← card_pos]
    have h1 : #(outNeighborsIn D (P₁ 0) B ∩ outNeighborsIn D (Pstar 0) B) ≤
        #((outNeighborsIn D (P₁ 0) B ∩ outNeighborsIn D (Pstar 0) B) \ Used₀) + #Used₀ :=
      card_le_card_sdiff_add_card
    have hc := hDD_large (P₁ 0) hP₁.2.2.2.2.1 (Pstar 0) hPstar.2.2.2.1
    rw [hn_eq] at hc
    exact Nat.cast_pos (α := ℝ).mp (by
      have h1r : (#(outNeighborsIn D (P₁ 0) B ∩ outNeighborsIn D (Pstar 0) B) : ℝ) ≤
          (#((outNeighborsIn D (P₁ 0) B ∩ outNeighborsIn D (Pstar 0) B) \ Used₀) : ℝ) +
            (#Used₀ : ℝ) := by exact_mod_cast h1
      linarith)
  obtain ⟨b₁, hb₁⟩ := hb₁_ne
  rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hb₁
  let P₁_b₁ := appendVertex P₁_rev b₁
  have hP₁_b₁ : IsAltPath D.reverse (k₁ + 1) P₁_b₁ :=
    hP₁_rev.append_in_of_odd hP₁.2.1
      (fun j h ↦ hb₁.2 (mem_union_left _
        (by rw [hVP_eq]; exact mem_union_left _ (mem_union_left _
          (hP₁_rev_img ▸ (h ▸ mem_image_of_mem P₁_rev (mem_univ j)))))))
      (by simpa [P₁_rev] using hb₁.1.1.2)
  let L_base := joinAltPaths P₁_b₁ Pstar
  have hP₁_b₁_Pstar_disj : Disjoint (univ.image P₁_b₁) (univ.image Pstar) := by
    rw [image_appendVertex, hP₁_rev_img, disjoint_insert_left]
    exact ⟨fun h ↦ hb₁.2 (mem_union_left _
      (by rw [hVP_eq]; exact mem_union_right _ h)), hP_disj1s⟩
  have hL_base : IsAltPath D.reverse ((k₁ + 1) + k_star + 1) L_base :=
    hP₁_b₁.join_even_with_dual (hP₁.2.1.add_one) hPstar.1 hP₁_b₁_Pstar_disj
      (by simpa [P₁_b₁] using hb₁.1.2.2)
  have hL_base_odd : Odd ((k₁ + 1) + k_star + 1) := by
    obtain ⟨a, ha⟩ := hP₁.2.1
    obtain ⟨b, hb⟩ := hPstar.2.1
    refine ⟨a + b + 1, by omega⟩
  have hL_base_img : univ.image L_base = insert b₁ (univ.image P₁) ∪ univ.image Pstar := by
    rw [image_joinAltPaths, image_appendVertex, hP₁_rev_img]
  have hL_base_last : L_base (Fin.last ((k₁ + 1) + k_star + 1)) = Pstar (Fin.last k_star) :=
    joinAltPaths_last P₁_b₁ Pstar
  let Used₁ : Finset V := insert b₁ Used₀
  have hUsed₁_card :
      (#Used₁ : ℝ) ≤ (Fintype.card V : ℝ) / 230 + (5 / 10000) * (Fintype.card V : ℝ) + 16 := by
    have : (#Used₁ : ℝ) ≤ (#Used₀ : ℝ) + 1 := by exact_mod_cast card_insert_le b₁ Used₀
    rw [hn_eq]; linarith
  have hL_base_sub_U : univ.image L_base ⊆ Used₁ := by
    intro v hv
    rw [hL_base_img, mem_union, mem_insert] at hv
    rcases hv with (rfl | h1) | hs
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _
        (by rw [hVP_eq]; exact mem_union_left _ (mem_union_left _ h1)))
    · exact mem_insert_of_mem (mem_union_left _ (by rw [hVP_eq]; exact mem_union_right _ hs))
  have hL_base_disj : Disjoint (univ.image L_base) (univ.image P₂ ∪ univ.image P_C ∪ (A \ VP)) := by
    rw [hL_base_img, disjoint_union_left, disjoint_insert_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [mem_union, mem_sdiff, not_or]
      exact ⟨⟨fun h ↦ hb₁.2 (mem_union_left _
          (by rw [hVP_eq]; exact mem_union_left _ (mem_union_right _ h))),
        fun h ↦ hb₁.2 (mem_union_right _ h)⟩,
        fun h ↦ disjoint_left.mp hAB h.1 hb₁.1.1.1⟩
    · rw [disjoint_union_right, disjoint_union_right]
      refine ⟨⟨hP_disj12, ?_⟩, ?_⟩
      · rw [disjoint_left]; intro v hv1 hvC
        exact disjoint_left.mp hPC.2.2.2.2 hvC
          (mem_union_left _ (mem_union_left _
            (by rw [hVP_eq]; exact mem_union_left _ (mem_union_left _ hv1))))
      · rw [disjoint_left]; intro v hv1 hvA
        exact (mem_sdiff.mp hvA).2
          (by rw [hVP_eq]; exact mem_union_left _ (mem_union_left _ hv1))
    · rw [disjoint_union_right, disjoint_union_right]
      refine ⟨⟨hP_disj2s.symm, ?_⟩, ?_⟩
      · rw [disjoint_left]; intro v hvs hvC
        exact disjoint_left.mp hPC.2.2.2.2 hvC
          (mem_union_left _ (mem_union_left _
            (by rw [hVP_eq]; exact mem_union_right _ hvs)))
      · rw [disjoint_left]; intro v hvs hvA
        exact (mem_sdiff.mp hvA).2 (by rw [hVP_eq]; exact mem_union_right _ hvs)
  have hP₂_sub_VP : univ.image P₂ ⊆ VP := by
    rw [hVP_eq]; exact subset_union_right.trans subset_union_left
  have hL_base_cov : univ.image P₁ ∪ univ.image Pstar ⊆ univ.image L_base := by
    rw [hL_base_img]; exact union_subset_union_left (subset_insert _ _)
  obtain ⟨k_L1, L₁, Used₂, hk_L1_odd, hk_L1_2, hL₁, hL₁0, hL₁last, hL₁_cov, hL₁_sub_U,
      hU1_sub_U2, hU2_sub_parts, hU2_card, hL₁_disj⟩ :=
    case1_attach_Q ctx hA₀_small hb₁.1.1.1 hL_base hL_base_odd (by omega)
      (by simp [L_base, P₁_b₁, P₁_rev]) (hL_base_last ▸ hPstar.2.2.2.2) hL_base_cov
      hL_base_disj rfl hUsed₁_card hL_base_sub_U hP₂_sub_VP hPC.2.2.2.2 hDD_large
  have hL₁_sub_parts : univ.image L₁ ⊆ VP ∪ ℬ_A ∪ B ∪ D_clean := by
    intro v hv
    have hp := hU2_sub_parts (hL₁_sub_U hv)
    simp only [mem_union] at hp
    rcases hp with (((hvVP | hvPC) | hvB) | hvD) | hvℬ
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hvVP))
    · exact False.elim (disjoint_left.mp hL₁_disj hv
        (mem_union_left _ (mem_union_right _ hvPC)))
    · exact mem_union_left _ (mem_union_right _ hvB)
    · exact mem_union_right _ hvD
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hvℬ))
  have hVP_sub_U2 : VP ⊆ Used₂ := fun v hv ↦
    hU1_sub_U2 (mem_insert_of_mem (mem_union_left _ hv))
  have hPC_sub_U2 : univ.image P_C ⊆ Used₂ := fun v hv ↦
    hU1_sub_U2 (mem_insert_of_mem (mem_union_right _ hv))
  have hP₂_sub_U2 : univ.image P₂ ⊆ Used₂ := hP₂_sub_VP.trans hVP_sub_U2
  let R_A : Finset V := A \ VP
  have hDisj_U2_RA : Disjoint Used₂ R_A := by
    rw [disjoint_left]; intro v hvU hvR
    have hvA : v ∈ A := (mem_sdiff.mp hvR).1
    have hvnotVP : v ∉ VP := (mem_sdiff.mp hvR).2
    have hp := hU2_sub_parts hvU
    simp only [mem_union] at hp
    rcases hp with (((hvVP | hvPC) | hvB) | hvD) | hvℬ
    · exact hvnotVP hvVP
    · exact disjoint_left.mp hPC.2.2.2.2 hvPC (mem_union_right _ hvA)
    · exact disjoint_left.mp hAB hvA hvB
    · exact disjoint_left.mp hAD hvA hvD
    · exact ctx.notMem_ℬ_of_mem_A hvA (mem_union_left _ hvℬ)
  have hA_le_RA : #A ≤ #R_A + 20 := by
    have hsub : A ⊆ R_A ∪ (univ.image P₁ ∪ univ.image P₂) := by
      intro v hvA
      by_cases hvp : v ∈ VP
      · rw [hVP_eq] at hvp
        rcases mem_union.mp hvp with h12 | hs
        · exact mem_union_right _ h12
        · exfalso
          rcases mem_union.mp (hPstar_BD hs) with hvB | hvD
          · exact disjoint_left.mp hAB hvA hvB
          · exact disjoint_left.mp hAD hvA hvD
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hvA, hvp⟩)
    have h12_card : #(univ.image P₁ ∪ univ.image P₂) ≤ 20 := by
      have hu := card_union_le (univ.image P₁) (univ.image P₂)
      have hc1 : #(univ.image P₁) ≤ 10 :=
        card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact hP₁.2.2.2.1)
      have hc2 : #(univ.image P₂) ≤ 10 :=
        card_image_le.trans (by rw [card_univ, Fintype.card_fin]; exact hP₂.2.2.2.1)
      omega
    have hc := (card_le_card hsub).trans (card_union_le R_A (univ.image P₁ ∪ univ.image P₂))
    omega
  have hPstar_in_PA : ∀ {S : Finset V}, VP ∪ ℬ_A ∪ A ⊆ S →
      univ.image Pstar ⊆ S ∩ (B ∪ D_clean) := by
    intro S hS v hv
    refine mem_inter.mpr ⟨hS (mem_union_left _ (mem_union_left _ ?_)), hPstar_BD hv⟩
    rw [hVP_eq]; exact mem_union_right _ hv
  by_cases hRA_em : R_A = ∅
  · have hb₂_ne :
        ((outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P₂ 0) B) \
          Used₂).Nonempty := by
      rw [← card_pos]
      have h1 : #(outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P₂ 0) B) ≤
          #((outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P₂ 0) B) \ Used₂) +
            #Used₂ :=
        card_le_card_sdiff_add_card
      have hc := hDD_large (L₁ (Fin.last k_L1)) hL₁last (P₂ 0) hP₂.2.2.2.2.1
      rw [hn_eq] at hc hU2_card
      exact Nat.cast_pos (α := ℝ).mp (by
        have h1r :
            (#(outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P₂ 0) B) : ℝ) ≤
              (#((outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P₂ 0) B) \
                Used₂) : ℝ) + (#Used₂ : ℝ) := by exact_mod_cast h1
        linarith)
    obtain ⟨b₂, hb₂⟩ := hb₂_ne
    rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hb₂
    obtain ⟨⟨⟨hb₂B, hL₁b₂⟩, ⟨_, hP₂b₂⟩⟩, hb₂_notU2⟩ := hb₂
    let L₁_b₂ := appendVertex L₁ b₂
    have hL₁_b₂ : IsAltPath D.reverse (k_L1 + 1) L₁_b₂ :=
      hL₁.append_in_of_odd hk_L1_odd (fun j hj ↦ hb₂_notU2
        (hL₁_sub_U (hj ▸ mem_image_of_mem L₁ (mem_univ j)))) hL₁b₂
    have hL₁_b₂_P₂_disj : Disjoint (univ.image L₁_b₂) (univ.image P₂) := by
      rw [image_appendVertex, disjoint_insert_left]
      exact ⟨fun h ↦ hb₂_notU2 (hP₂_sub_U2 h),
        disjoint_of_subset_right (subset_union_left.trans subset_union_left) hL₁_disj⟩
    let P_A := joinAltPaths L₁_b₂ P₂
    have hP_A : IsAltPath D.reverse ((k_L1 + 1) + k₂ + 1) P_A :=
      hL₁_b₂.join_even_with_dual hk_L1_odd.add_one hP₂.1 hL₁_b₂_P₂_disj
        (by simpa [L₁_b₂] using hP₂b₂)
    have hkA_ev : Even ((k_L1 + 1) + k₂ + 1) := by
      obtain ⟨a, ha⟩ := hk_L1_odd
      obtain ⟨b, hb⟩ := hP₂.2.1
      refine ⟨a + b + 2, by omega⟩
    have hP_A_img : univ.image P_A = insert b₂ (univ.image L₁) ∪ univ.image P₂ := by
      rw [image_joinAltPaths, image_appendVertex]
    have hP_A_cov : VP ∪ ℬ_A ∪ A ⊆ univ.image P_A := by
      intro v hv
      rw [hP_A_img]
      simp only [mem_union] at hv
      rcases hv with (hvVP | hvB) | hvA
      · rw [hVP_eq] at hvVP
        rcases mem_union.mp hvVP with h12 | hs
        · rcases mem_union.mp h12 with h1 | h2
          · exact mem_union_left _
              (mem_insert_of_mem (hL₁_cov (mem_union_left _ (mem_union_left _ h1))))
          · exact mem_union_right _ h2
        · exact mem_union_left _
            (mem_insert_of_mem (hL₁_cov (mem_union_left _ (mem_union_right _ hs))))
      · exact mem_union_left _ (mem_insert_of_mem (hL₁_cov (mem_union_right _ hvB)))
      · by_cases hvp : v ∈ VP
        · rw [hVP_eq] at hvp
          rcases mem_union.mp hvp with h12 | hs
          · rcases mem_union.mp h12 with h1 | h2
            · exact mem_union_left _
                (mem_insert_of_mem (hL₁_cov (mem_union_left _ (mem_union_left _ h1))))
            · exact mem_union_right _ h2
          · exact mem_union_left _
              (mem_insert_of_mem (hL₁_cov (mem_union_left _ (mem_union_right _ hs))))
        · exact False.elim (notMem_empty v (hRA_em ▸ mem_sdiff.mpr ⟨hvA, hvp⟩))
    refine ⟨(k_L1 + 1) + k₂ + 1, P_A, hkA_ev, by omega, hP_A,
      by simp [P_A, L₁_b₂, hL₁0], joinAltPaths_last L₁_b₂ P₂, hP_A_cov, ?_, ?_, ?_⟩
    · rw [hP_A_img]; intro v hv
      rcases mem_union.mp hv with hv1 | hv2
      · rcases mem_insert.mp hv1 with rfl | hvL
        · exact mem_union_left _ (mem_union_right _ hb₂B)
        · have hm := hL₁_sub_parts hvL
          simp only [mem_union] at hm
          rcases hm with ((hVP | hℬ) | hB) | hD
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hVP)))
          · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hℬ)))
          · exact mem_union_left _ (mem_union_right _ hB)
          · exact mem_union_right _ hD
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_union_left _ (hP₂_sub_VP hv2))))
    · rw [hP_A_img, disjoint_union_left, disjoint_insert_left]
      exact ⟨⟨fun h ↦ hb₂_notU2 (hPC_sub_U2 h),
          disjoint_of_subset_right (subset_union_right.trans subset_union_left) hL₁_disj⟩,
        disjoint_of_subset_left
          (hP₂_sub_VP.trans (subset_union_left.trans subset_union_left)) hPC.2.2.2.2.symm⟩
    · have hc := card_le_card (hPstar_in_PA hP_A_cov)
      rw [hRA_em, card_empty] at hA_le_RA
      omega
  · by_cases hRA_one : #R_A = 1
    · obtain ⟨a, ha_eq⟩ := card_eq_one.mp hRA_one
      have ha_RA : a ∈ R_A := ha_eq ▸ mem_singleton_self a
      have haA : a ∈ A := (mem_sdiff.mp ha_RA).1
      let Used₂' : Finset V := insert a Used₂
      have ha_notU2 : a ∉ Used₂ := disjoint_right.mp hDisj_U2_RA ha_RA
      have hU2'_card : (#Used₂' : ℝ) ≤ n / 230 + (10 / 10000) * n + 21 := by
        have h1 : (#Used₂' : ℝ) ≤ (#Used₂ : ℝ) + 1 := by exact_mod_cast card_insert_le a Used₂
        rw [hn_eq] at hU2_card; linarith
      have hb₂_ne :
          ((outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D a B) \
            Used₂').Nonempty := by
        rw [← card_pos]
        have h1 : #(outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D a B) ≤
            #((outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D a B) \ Used₂') +
              #Used₂' :=
          card_le_card_sdiff_add_card
        have hc := hAD_B_large a haA (L₁ (Fin.last k_L1)) hL₁last
        rw [inter_comm] at hc
        rw [hn_eq] at hc
        exact Nat.cast_pos (α := ℝ).mp (by
          have h1r :
              (#(outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D a B) : ℝ) ≤
                (#((outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D a B) \
                  Used₂') : ℝ) + (#Used₂' : ℝ) := by exact_mod_cast h1
          linarith)
      obtain ⟨b₂, hb₂⟩ := hb₂_ne
      rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hb₂
      obtain ⟨⟨⟨hb₂B, hL₁b₂⟩, ⟨_, hab₂⟩⟩, hb₂_notU2'⟩ := hb₂
      have hb₂_ne_a : b₂ ≠ a := fun h ↦ hb₂_notU2' (h ▸ mem_insert_self a Used₂)
      have hb₂_notU2 : b₂ ∉ Used₂ := fun h ↦ hb₂_notU2' (mem_insert_of_mem h)
      have hb₃_ne :
          ((outNeighborsIn D a B ∩ outNeighborsIn D (P₂ 0) B) \
            insert b₂ Used₂').Nonempty := by
        rw [← card_pos]
        have h1 : #(outNeighborsIn D a B ∩ outNeighborsIn D (P₂ 0) B) ≤
            #((outNeighborsIn D a B ∩ outNeighborsIn D (P₂ 0) B) \ insert b₂ Used₂') +
              #(insert b₂ Used₂') :=
          card_le_card_sdiff_add_card
        have h2 : (#(insert b₂ Used₂') : ℝ) ≤ (#Used₂' : ℝ) + 1 := by
          exact_mod_cast card_insert_le b₂ Used₂'
        have hc := hAD_B_large a haA (P₂ 0) hP₂.2.2.2.2.1
        rw [hn_eq] at hc
        exact Nat.cast_pos (α := ℝ).mp (by
          have h1r : (#(outNeighborsIn D a B ∩ outNeighborsIn D (P₂ 0) B) : ℝ) ≤
              (#((outNeighborsIn D a B ∩ outNeighborsIn D (P₂ 0) B) \ insert b₂ Used₂') : ℝ) +
                (#(insert b₂ Used₂') : ℝ) := by exact_mod_cast h1
          linarith)
      obtain ⟨b₃, hb₃⟩ := hb₃_ne
      rw [mem_sdiff, mem_insert, not_or, mem_inter, mem_outNeighborsIn_iff,
        mem_outNeighborsIn_iff] at hb₃
      obtain ⟨⟨⟨hb₃B, hab₃⟩, ⟨_, hP₂b₃⟩⟩, hb₃_ne_b₂, hb₃_notU2'⟩ := hb₃
      have hb₃_ne_a : b₃ ≠ a := fun h ↦ hb₃_notU2' (h ▸ mem_insert_self a Used₂)
      have hb₃_notU2 : b₃ ∉ Used₂ := fun h ↦ hb₃_notU2' (mem_insert_of_mem h)
      let M₁ := appendVertex L₁ b₂
      have hM₁ : IsAltPath D.reverse (k_L1 + 1) M₁ :=
        hL₁.append_in_of_odd hk_L1_odd
          (fun j hj ↦ hb₂_notU2 (hL₁_sub_U (hj ▸ mem_image_of_mem L₁ (mem_univ j)))) hL₁b₂
      let M₂ := appendVertex M₁ a
      have hM₂ : IsAltPath D.reverse (k_L1 + 2) M₂ :=
        hM₁.append_out_of_even hk_L1_odd.add_one
          (fun j hj ↦ by
            have hm : M₁ j ∈ univ.image M₁ := mem_image_of_mem M₁ (mem_univ j)
            rw [image_appendVertex, mem_insert] at hm
            rcases hm with hmb | hmL
            · exact hb₂_ne_a (hmb.symm.trans hj)
            · exact ha_notU2 (hL₁_sub_U (hj ▸ hmL)))
          (by simpa [M₁] using hab₂)
      let M₃ := appendVertex M₂ b₃
      have hM₃ : IsAltPath D.reverse (k_L1 + 3) M₃ :=
        hM₂.append_in_of_odd hk_L1_odd.add_one.add_one
          (fun j hj ↦ by
            have hm : M₂ j ∈ univ.image M₂ := mem_image_of_mem M₂ (mem_univ j)
            rw [image_appendVertex, image_appendVertex, mem_insert, mem_insert] at hm
            rcases hm with hma | hmb | hmL
            · exact hb₃_ne_a (hj.symm.trans hma)
            · exact hb₃_ne_b₂ (hj.symm.trans hmb)
            · exact hb₃_notU2 (hL₁_sub_U (hj ▸ hmL)))
          (by simpa [M₂] using hab₃)
      have hM₃_img : univ.image M₃ = insert b₃ (insert a (insert b₂ (univ.image L₁))) := by
        rw [image_appendVertex, image_appendVertex, image_appendVertex]
      have hM₃_P₂_disj : Disjoint (univ.image M₃) (univ.image P₂) := by
        rw [hM₃_img, disjoint_insert_left, disjoint_insert_left, disjoint_insert_left]
        exact ⟨fun h ↦ hb₃_notU2 (hP₂_sub_U2 h),
          fun h ↦ ha_notU2 (hP₂_sub_U2 h),
          fun h ↦ hb₂_notU2 (hP₂_sub_U2 h),
          disjoint_of_subset_right (subset_union_left.trans subset_union_left) hL₁_disj⟩
      let P_A := joinAltPaths M₃ P₂
      have hM₃_last : M₃ (Fin.last (k_L1 + 3)) = b₃ := by
        change appendVertex M₂ b₃ (Fin.last ((k_L1 + 1 + 1) + 1)) = b₃
        exact appendVertex_last M₂ b₃
      have hP_A : IsAltPath D.reverse ((k_L1 + 3) + k₂ + 1) P_A :=
        hM₃.join_even_with_dual hk_L1_odd.add_one.add_one.add_one hP₂.1 hM₃_P₂_disj
          (hM₃_last ▸ hP₂b₃)
      have hkA_ev : Even ((k_L1 + 3) + k₂ + 1) := by
        obtain ⟨u, hu⟩ := hk_L1_odd
        obtain ⟨v, hv⟩ := hP₂.2.1
        refine ⟨u + v + 3, by omega⟩
      have hP_A_img : univ.image P_A =
          insert b₃ (insert a (insert b₂ (univ.image L₁))) ∪ univ.image P₂ := by
        rw [image_joinAltPaths, hM₃_img]
      have hP_A_cov : VP ∪ ℬ_A ∪ A ⊆ univ.image P_A := by
        intro v hv
        rw [hP_A_img]
        simp only [mem_union] at hv
        rcases hv with (hvVP | hvB) | hvA
        · rw [hVP_eq] at hvVP
          rcases mem_union.mp hvVP with h12 | hs
          · rcases mem_union.mp h12 with h1 | h2
            · exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                (hL₁_cov (mem_union_left _ (mem_union_left _ h1))))))
            · exact mem_union_right _ h2
          · exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
              (hL₁_cov (mem_union_left _ (mem_union_right _ hs))))))
        · exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
            (hL₁_cov (mem_union_right _ hvB)))))
        · by_cases hvp : v ∈ VP
          · rw [hVP_eq] at hvp
            rcases mem_union.mp hvp with h12 | hs
            · rcases mem_union.mp h12 with h1 | h2
              · exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                  (hL₁_cov (mem_union_left _ (mem_union_left _ h1))))))
              · exact mem_union_right _ h2
            · exact mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
                (hL₁_cov (mem_union_left _ (mem_union_right _ hs))))))
          · have hva : v = a := by
              have hmem : v ∈ R_A := mem_sdiff.mpr ⟨hvA, hvp⟩
              rw [ha_eq, mem_singleton] at hmem; exact hmem
            subst hva; exact mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _))
      refine ⟨(k_L1 + 3) + k₂ + 1, P_A, hkA_ev, by omega, hP_A,
        by simp [P_A, M₃, M₂, M₁, hL₁0], joinAltPaths_last M₃ P₂, hP_A_cov, ?_, ?_, ?_⟩
      · rw [hP_A_img]; intro v hv
        rcases mem_union.mp hv with hv1 | hv2
        · rcases mem_insert.mp hv1 with rfl | hv1'
          · exact mem_union_left _ (mem_union_right _ hb₃B)
          · rcases mem_insert.mp hv1' with rfl | hv1''
            · exact mem_union_left _ (mem_union_left _ (mem_union_right _ haA))
            · rcases mem_insert.mp hv1'' with rfl | hvL
              · exact mem_union_left _ (mem_union_right _ hb₂B)
              · have hm := hL₁_sub_parts hvL
                simp only [mem_union] at hm
                rcases hm with ((hVP | hℬ) | hB) | hD
                · exact mem_union_left _ (mem_union_left _ (mem_union_left _
                    (mem_union_left _ hVP)))
                · exact mem_union_left _ (mem_union_left _ (mem_union_left _
                    (mem_union_right _ hℬ)))
                · exact mem_union_left _ (mem_union_right _ hB)
                · exact mem_union_right _ hD
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_union_left _ (hP₂_sub_VP hv2))))
      · rw [hP_A_img, disjoint_union_left, disjoint_insert_left, disjoint_insert_left,
          disjoint_insert_left]
        exact ⟨⟨fun h ↦ hb₃_notU2 (hPC_sub_U2 h),
            fun h ↦ ha_notU2 (hPC_sub_U2 h),
            fun h ↦ hb₂_notU2 (hPC_sub_U2 h),
            disjoint_of_subset_right (subset_union_right.trans subset_union_left) hL₁_disj⟩,
          disjoint_of_subset_left
            (hP₂_sub_VP.trans (subset_union_left.trans subset_union_left)) hPC.2.2.2.2.symm⟩
      · have hc := card_le_card (hPstar_in_PA hP_A_cov)
        omega
    · have hRA_ge2 : 2 ≤ #R_A := by
        have hne : R_A.Nonempty := nonempty_iff_ne_empty.mpr hRA_em
        have hpos := card_pos.mpr hne
        omega
      have hRA_le : (#R_A : ℝ) ≤ n / 50 :=
        (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hA_le
      have hAB_pair : ∀ x₁ ∈ R_A, ∀ x₂ ∈ R_A,
          #R_A + #(Used₂ ∩ B) + 1 ≤ #(outNeighborsIn D x₁ B ∩ outNeighborsIn D x₂ B) := by
        intro x₁ hx₁ x₂ hx₂
        have hc := ctx.commonOut_AB (mem_sdiff.mp hx₁).1 (mem_sdiff.mp hx₂).1
        have hδ : 4 * δ₁ * n ≤ (4 / 10000) * n := by
          have := mul_le_mul_of_nonneg_right ctx.hδ₁_le hn_pos.le; linarith
        have hUY : (#(Used₂ ∩ B) : ℝ) ≤ (#Used₂ : ℝ) :=
          Nat.cast_le.mpr (card_le_card inter_subset_left)
        rw [hn_eq] at hc hU2_card
        exact Nat.cast_le (α := ℝ).mp (by push_cast; linarith [hB_bounds.1])
      obtain ⟨k_AB, P_AB, hk_AB_ev, hk_AB_2, hk_AB_ub, hP_AB, hP_AB0, hP_ABlast,
          hRA_cov, hP_AB_sub, hP_AB_disj⟩ :=
        exists_exactCover_altChain (D := D) hAB sdiff_subset hDisj_U2_RA hRA_ge2 hAB_pair
      let Used₃ : Finset V := Used₂ ∪ univ.image P_AB
      have hP_AB_card : (#(univ.image P_AB) : ℝ) ≤ 2 * (#R_A : ℝ) := by
        have : #(univ.image P_AB) ≤ 2 * #R_A := by
          rw [card_image_of_injective univ hP_AB.injective, card_univ, Fintype.card_fin]
          dsimp [R_A] at hk_AB_ub ⊢; omega
        exact_mod_cast this
      have hU3_card : (#Used₃ : ℝ) ≤ n / 25 + n / 230 + (10 / 10000) * n + 20 := by
        have h1 : (#Used₃ : ℝ) ≤ (#Used₂ : ℝ) + (#(univ.image P_AB) : ℝ) := by
          exact_mod_cast card_union_le Used₂ (univ.image P_AB)
        rw [hn_eq] at hU2_card
        linarith
      have hb₂_ne :
          ((outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P_AB 0) B) \
            Used₃).Nonempty := by
        rw [← card_pos]
        have h1 : #(outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P_AB 0) B) ≤
            #((outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P_AB 0) B) \ Used₃) +
              #Used₃ :=
          card_le_card_sdiff_add_card
        have hc := hAD_B_large (P_AB 0) (mem_sdiff.mp hP_AB0).1 (L₁ (Fin.last k_L1)) hL₁last
        rw [inter_comm, hn_eq] at hc
        exact Nat.cast_pos (α := ℝ).mp (by
          have h1r :
              (#(outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P_AB 0) B) : ℝ) ≤
                (#((outNeighborsIn D (L₁ (Fin.last k_L1)) B ∩ outNeighborsIn D (P_AB 0) B) \
                  Used₃) : ℝ) + (#Used₃ : ℝ) := by exact_mod_cast h1
          linarith)
      obtain ⟨b₂, hb₂⟩ := hb₂_ne
      rw [mem_sdiff, mem_inter, mem_outNeighborsIn_iff, mem_outNeighborsIn_iff] at hb₂
      obtain ⟨⟨⟨hb₂B, hL₁b₂⟩, ⟨_, hPABb₂⟩⟩, hb₂_notU3⟩ := hb₂
      have hb₃_ne :
          ((outNeighborsIn D (P_AB (Fin.last k_AB)) B ∩ outNeighborsIn D (P₂ 0) B) \
            insert b₂ Used₃).Nonempty := by
        rw [← card_pos]
        have h1 : #(outNeighborsIn D (P_AB (Fin.last k_AB)) B ∩ outNeighborsIn D (P₂ 0) B) ≤
            #((outNeighborsIn D (P_AB (Fin.last k_AB)) B ∩ outNeighborsIn D (P₂ 0) B) \
              insert b₂ Used₃) + #(insert b₂ Used₃) :=
          card_le_card_sdiff_add_card
        have h2 : (#(insert b₂ Used₃) : ℝ) ≤ (#Used₃ : ℝ) + 1 := by
          exact_mod_cast card_insert_le b₂ Used₃
        have hc := hAD_B_large (P_AB (Fin.last k_AB)) (mem_sdiff.mp hP_ABlast).1
          (P₂ 0) hP₂.2.2.2.2.1
        rw [hn_eq] at hc
        exact Nat.cast_pos (α := ℝ).mp (by
          have h1r :
              (#(outNeighborsIn D (P_AB (Fin.last k_AB)) B ∩ outNeighborsIn D (P₂ 0) B) : ℝ) ≤
                (#((outNeighborsIn D (P_AB (Fin.last k_AB)) B ∩ outNeighborsIn D (P₂ 0) B) \
                  insert b₂ Used₃) : ℝ) + (#(insert b₂ Used₃) : ℝ) := by exact_mod_cast h1
          linarith)
      obtain ⟨b₃, hb₃⟩ := hb₃_ne
      rw [mem_sdiff, mem_insert, not_or, mem_inter, mem_outNeighborsIn_iff,
        mem_outNeighborsIn_iff] at hb₃
      obtain ⟨⟨⟨hb₃B, hPABb₃⟩, ⟨_, hP₂b₃⟩⟩, hb₃_ne_b₂, hb₃_notU3⟩ := hb₃
      let L₁_b₂ := appendVertex L₁ b₂
      have hL₁_b₂ : IsAltPath D.reverse (k_L1 + 1) L₁_b₂ :=
        hL₁.append_in_of_odd hk_L1_odd
          (fun j hj ↦ hb₂_notU3
            (mem_union_left _ (hL₁_sub_U (hj ▸ mem_image_of_mem L₁ (mem_univ j)))))
          hL₁b₂
      have hL₁_b₂_PAB_disj : Disjoint (univ.image L₁_b₂) (univ.image P_AB) := by
        rw [image_appendVertex, disjoint_insert_left]
        exact ⟨fun h ↦ hb₂_notU3 (mem_union_right _ h),
          (disjoint_of_subset_right hL₁_sub_U hP_AB_disj).symm⟩
      let M := joinAltPaths L₁_b₂ P_AB
      have hM : IsAltPath D.reverse ((k_L1 + 1) + k_AB + 1) M :=
        hL₁_b₂.join_even_with_dual hk_L1_odd.add_one hP_AB hL₁_b₂_PAB_disj
          (by simpa [L₁_b₂] using hPABb₂)
      have hkM_odd : Odd ((k_L1 + 1) + k_AB + 1) := by
        obtain ⟨u, hu⟩ := hk_L1_odd
        obtain ⟨v, hv⟩ := hk_AB_ev
        refine ⟨u + v + 1, by omega⟩
      have hM_img : univ.image M = insert b₂ (univ.image L₁) ∪ univ.image P_AB := by
        rw [image_joinAltPaths, image_appendVertex]
      let M_b₃ := appendVertex M b₃
      have hM_b₃ : IsAltPath D.reverse (((k_L1 + 1) + k_AB + 1) + 1) M_b₃ :=
        hM.append_in_of_odd hkM_odd
          (fun j hj ↦ hb₃_notU3 (by
            have hm : M j ∈ univ.image M := mem_image_of_mem M (mem_univ j)
            rw [hM_img, mem_union, mem_insert] at hm
            rcases hm with (hm2 | hmL) | hmP
            · exact absurd (hj.symm.trans hm2) hb₃_ne_b₂
            · exact mem_union_left _ (hL₁_sub_U (hj ▸ hmL))
            · exact mem_union_right _ (hj ▸ hmP)))
          (by simpa [M] using hPABb₃)
      have hM_b₃_img : univ.image M_b₃ =
          insert b₃ (insert b₂ (univ.image L₁) ∪ univ.image P_AB) := by
        rw [image_appendVertex, hM_img]
      have hM_b₃_P₂_disj : Disjoint (univ.image M_b₃) (univ.image P₂) := by
        rw [hM_b₃_img, disjoint_insert_left, disjoint_union_left, disjoint_insert_left]
        refine ⟨fun h ↦ hb₃_notU3 (mem_union_left _ (hP₂_sub_U2 h)), ?_, ?_⟩
        · exact ⟨fun h ↦ hb₂_notU3 (mem_union_left _ (hP₂_sub_U2 h)),
            disjoint_of_subset_right (subset_union_left.trans subset_union_left) hL₁_disj⟩
        · exact disjoint_of_subset_right hP₂_sub_U2 hP_AB_disj
      let P_A := joinAltPaths M_b₃ P₂
      have hP_A : IsAltPath D.reverse ((((k_L1 + 1) + k_AB + 1) + 1) + k₂ + 1) P_A :=
        hM_b₃.join_even_with_dual hkM_odd.add_one hP₂.1 hM_b₃_P₂_disj
          (by simpa [M_b₃] using hP₂b₃)
      have hkA_ev : Even ((((k_L1 + 1) + k_AB + 1) + 1) + k₂ + 1) := by
        obtain ⟨u, hu⟩ := hkM_odd
        obtain ⟨v, hv⟩ := hP₂.2.1
        refine ⟨u + v + 2, by omega⟩
      have hP_A_img : univ.image P_A =
          insert b₃ (insert b₂ (univ.image L₁) ∪ univ.image P_AB) ∪ univ.image P₂ := by
        rw [image_joinAltPaths, hM_b₃_img]
      have hP_A_cov : VP ∪ ℬ_A ∪ A ⊆ univ.image P_A := by
        intro v hv
        rw [hP_A_img]
        simp only [mem_union] at hv
        rcases hv with (hvVP | hvB) | hvA
        · rw [hVP_eq] at hvVP
          rcases mem_union.mp hvVP with h12 | hs
          · rcases mem_union.mp h12 with h1 | h2
            · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
                (hL₁_cov (mem_union_left _ (mem_union_left _ h1))))))
            · exact mem_union_right _ h2
          · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
              (hL₁_cov (mem_union_left _ (mem_union_right _ hs))))))
        · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
            (hL₁_cov (mem_union_right _ hvB)))))
        · by_cases hvp : v ∈ VP
          · rw [hVP_eq] at hvp
            rcases mem_union.mp hvp with h12 | hs
            · rcases mem_union.mp h12 with h1 | h2
              · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
                  (hL₁_cov (mem_union_left _ (mem_union_left _ h1))))))
              · exact mem_union_right _ h2
            · exact mem_union_left _ (mem_insert_of_mem (mem_union_left _ (mem_insert_of_mem
                (hL₁_cov (mem_union_left _ (mem_union_right _ hs))))))
          · exact mem_union_left _ (mem_insert_of_mem (mem_union_right _
              (hRA_cov (mem_sdiff.mpr ⟨hvA, hvp⟩))))
      refine ⟨(((k_L1 + 1) + k_AB + 1) + 1) + k₂ + 1, P_A, hkA_ev, by omega, hP_A,
        by simp [P_A, M_b₃, M, L₁_b₂, hL₁0], joinAltPaths_last M_b₃ P₂, hP_A_cov, ?_, ?_, ?_⟩
      · rw [hP_A_img]; intro v hv
        rcases mem_union.mp hv with hv1 | hv2
        · rcases mem_insert.mp hv1 with rfl | hv1'
          · exact mem_union_left _ (mem_union_right _ hb₃B)
          · rcases mem_union.mp hv1' with hvL | hvP
            · rcases mem_insert.mp hvL with rfl | hvL'
              · exact mem_union_left _ (mem_union_right _ hb₂B)
              · have hm := hL₁_sub_parts hvL'
                simp only [mem_union] at hm
                rcases hm with ((hVP | hℬ) | hB) | hD
                · exact mem_union_left _ (mem_union_left _ (mem_union_left _
                    (mem_union_left _ hVP)))
                · exact mem_union_left _ (mem_union_left _ (mem_union_left _
                    (mem_union_right _ hℬ)))
                · exact mem_union_left _ (mem_union_right _ hB)
                · exact mem_union_right _ hD
            · have hm := hP_AB_sub hvP
              rcases mem_union.mp hm with hR | hB
              · exact mem_union_left _ (mem_union_left _ (mem_union_right _
                  (mem_sdiff.mp hR).1))
              · exact mem_union_left _ (mem_union_right _ hB)
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_union_left _ (hP₂_sub_VP hv2))))
      · rw [hP_A_img, disjoint_union_left, disjoint_insert_left, disjoint_union_left,
          disjoint_insert_left]
        refine ⟨⟨fun h ↦ hb₃_notU3 (mem_union_left _ (hPC_sub_U2 h)),
            ⟨fun h ↦ hb₂_notU3 (mem_union_left _ (hPC_sub_U2 h)),
              disjoint_of_subset_right (subset_union_right.trans subset_union_left) hL₁_disj⟩,
            disjoint_of_subset_right hPC_sub_U2 hP_AB_disj⟩, ?_⟩
        exact disjoint_of_subset_left
          (hP₂_sub_VP.trans (subset_union_left.trans subset_union_left)) hPC.2.2.2.2.symm
      · have hPAB_B_card : #(univ.image P_AB ∩ B) = #R_A - 1 :=
          card_inter_exactCover_altChain hAB sdiff_subset hRA_ge2 hk_AB_ub hP_AB hRA_cov hP_AB_sub
        have hPAB_B_in_PA : univ.image P_AB ∩ B ⊆ univ.image P_A ∩ (B ∪ D_clean) := by
          intro v hv
          refine mem_inter.mpr ⟨?_, mem_union_left _ (mem_inter.mp hv).2⟩
          rw [hP_A_img]
          exact mem_union_left _ (mem_insert_of_mem (mem_union_right _ (mem_inter.mp hv).1))
        have hdisj_ps : Disjoint (univ.image Pstar) (univ.image P_AB ∩ B) := by
          rw [disjoint_left]; intro v hvs hvB
          exact disjoint_left.mp hP_AB_disj (mem_inter.mp hvB).1
            (hVP_sub_U2 (by rw [hVP_eq]; exact mem_union_right _ hvs))
        have hc := card_le_card (union_subset (hPstar_in_PA hP_A_cov) hPAB_B_in_PA)
        rw [card_union_of_disjoint hdisj_ps, hPAB_B_card] at hc
        omega

end Case1SmallA

end Papers.arxiv_2511_11302
