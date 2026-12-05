module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.MonotoneFibersBase
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Fiber Order: `phiMinWith`, `phiMaxWith`, and `Fact 3.5`

This helper module for `MonotoneFibers.lean` proves:
- The `Mon_w(C, D; i)` lattice order API (`selMin`, `selMax`, `phiMinWith`, `phiMaxWith`,
  `phiMin`, `phiMax`),
- `mon_fiber_path_of_le` and `fact_3_5_mon_fiber_connected` (`main.tex:562-565`),
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-! ### Fiber Order API (`Mon_w(C, D; i)`), `phiMinWith`, `phiMaxWith`, and `Fact 3.5` -/

private theorem selectionSubword_min_mem {m n w : ℕ}
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {i : ZMod n}
    (α β : SelectionSubword x y w i) :
    ∃ γ : SelectionSubword x y w i, ∀ t : Fin (w * n), γ.1 t = min (α.1 t) (β.1 t) := by
  have hsm : StrictMono (fun t : Fin (w * n) ↦ min (α.1 t) (β.1 t)) := fun a b hab ↦
    lt_min (lt_of_le_of_lt (min_le_left _ _) (α.1.strictMono hab))
      (lt_of_le_of_lt (min_le_right _ _) (β.1.strictMono hab))
  refine ⟨⟨OrderEmbedding.ofStrictMono _ hsm, fun j ↦ ?_⟩, fun _ ↦ rfl⟩
  change (repeatStr w (shiftStr i y) j).leStar (x ((min (α.1 j) (β.1 j)).val : ZMod m))
  rcases min_cases (α.1 j) (β.1 j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact α.2 j
  · exact β.2 j

private theorem selectionSubword_max_mem {m n w : ℕ}
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {i : ZMod n}
    (α β : SelectionSubword x y w i) :
    ∃ γ : SelectionSubword x y w i, ∀ t : Fin (w * n), γ.1 t = max (α.1 t) (β.1 t) := by
  have hsm : StrictMono (fun t : Fin (w * n) ↦ max (α.1 t) (β.1 t)) := fun a b hab ↦
    max_lt (lt_of_lt_of_le (α.1.strictMono hab) (le_max_left _ _))
      (lt_of_lt_of_le (β.1.strictMono hab) (le_max_right _ _))
  refine ⟨⟨OrderEmbedding.ofStrictMono _ hsm, fun j ↦ ?_⟩, fun _ ↦ rfl⟩
  change (repeatStr w (shiftStr i y) j).leStar (x ((max (α.1 j) (β.1 j)).val : ZMod m))
  rcases max_cases (α.1 j) (β.1 j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · exact α.2 j
  · exact β.2 j

/-- Nonempty `SelectionSubword x y w i` has a pointwise minimum selection function (`α_M`) and a
pointwise maximum selection function (`α_m`). -/
theorem exists_selMin_selMax {m n w : ℕ}
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {i : ZMod n}
    (hne : Nonempty (SelectionSubword x y w i)) :
    (∃ αM : SelectionSubword x y w i, ∀ α : SelectionSubword x y w i, ∀ t, αM.1 t ≤ α.1 t) ∧
    (∃ αm : SelectionSubword x y w i, ∀ α : SelectionSubword x y w i, ∀ t, α.1 t ≤ αm.1 t) := by
  classical
  let _hfin : Finite (SelectionSubword x y w i) :=
    Finite.of_injective (fun α : SelectionSubword x y w i ↦ (α.1 : Fin (w * n) → Fin m))
      (fun a b h ↦ Subtype.ext (RelEmbedding.ext (congrFun h)))
  let _hfint : Fintype (SelectionSubword x y w i) := Fintype.ofFinite _
  let L : List (SelectionSubword x y w i) := Finset.univ.toList
  have hL_all : ∀ α : SelectionSubword x y w i, α ∈ L :=
    fun α ↦ Finset.mem_toList.mpr (Finset.mem_univ _)
  have hfold_min : ∀ xs : List (SelectionSubword x y w i), xs ≠ [] →
      ∃ γ : SelectionSubword x y w i, ∀ α ∈ xs, ∀ t, γ.1 t ≤ α.1 t := by
    intro xs hne'
    induction xs with
    | nil => exact absurd rfl hne'
    | cons a tl ih =>
      cases tl with
      | nil => exact ⟨a, fun α hα t ↦ by simp only [List.mem_singleton] at hα; rw [hα]⟩
      | cons b tl' =>
        obtain ⟨γ₀, hγ₀⟩ := ih (List.cons_ne_nil b tl')
        obtain ⟨γ, hγ⟩ := selectionSubword_min_mem a γ₀
        refine ⟨γ, fun α hα t ↦ ?_⟩
        rw [hγ t]
        rcases List.mem_cons.mp hα with rfl | hmem
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hγ₀ α hmem t)
  have hfold_max : ∀ xs : List (SelectionSubword x y w i), xs ≠ [] →
      ∃ γ : SelectionSubword x y w i, ∀ α ∈ xs, ∀ t, α.1 t ≤ γ.1 t := by
    intro xs hne'
    induction xs with
    | nil => exact absurd rfl hne'
    | cons a tl ih =>
      cases tl with
      | nil => exact ⟨a, fun α hα t ↦ by simp only [List.mem_singleton] at hα; rw [hα]⟩
      | cons b tl' =>
        obtain ⟨γ₀, hγ₀⟩ := ih (List.cons_ne_nil b tl')
        obtain ⟨γ, hγ⟩ := selectionSubword_max_mem a γ₀
        refine ⟨γ, fun α hα t ↦ ?_⟩
        rw [hγ t]
        rcases List.mem_cons.mp hα with rfl | hmem
        · exact le_max_left _ _
        · exact (hγ₀ α hmem t).trans (le_max_right _ _)
  have hL_ne : L ≠ [] := by
    obtain ⟨a⟩ := hne
    exact List.ne_nil_of_mem (hL_all a)
  obtain ⟨αM, hM⟩ := hfold_min L hL_ne
  obtain ⟨αm, hm⟩ := hfold_max L hL_ne
  exact ⟨⟨αM, fun α t ↦ hM α (hL_all α) t⟩, ⟨αm, fun α t ↦ hm α (hL_all α) t⟩⟩

/-- Pointwise minimum selection function `selMin` (corresponding to `Φ_i^M`). -/
noncomputable def selMin {m n w : ℕ}
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {i : ZMod n}
    (hne : Nonempty (SelectionSubword x y w i)) : SelectionSubword x y w i :=
  Classical.choose (exists_selMin_selMax hne).1

theorem selMin_le {m n w : ℕ}
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {i : ZMod n}
    (hne : Nonempty (SelectionSubword x y w i)) (α : SelectionSubword x y w i) (t : Fin (w * n)) :
    (selMin hne).1 t ≤ α.1 t :=
  Classical.choose_spec (exists_selMin_selMax hne).1 α t

/-- Pointwise maximum selection function `selMax` (corresponding to `Φ_i^m`). -/
noncomputable def selMax {m n w : ℕ}
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {i : ZMod n}
    (hne : Nonempty (SelectionSubword x y w i)) : SelectionSubword x y w i :=
  Classical.choose (exists_selMin_selMax hne).2

theorem le_selMax {m n w : ℕ}
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {i : ZMod n}
    (hne : Nonempty (SelectionSubword x y w i)) (α : SelectionSubword x y w i) (t : Fin (w * n)) :
    α.1 t ≤ (selMax hne).1 t :=
  Classical.choose_spec (exists_selMin_selMax hne).2 α t

/-- Minimal element `Φ_i^m` in `Mon_w(C, D; i)` (for `w ≥ 1`). -/
noncomputable def phiMinWith {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) (hne : Nonempty (SelectionSubword x y w i)) :
    (reflexiveCycle m x).Hom (reflexiveCycle n y) :=
  homOfSelection hm hn hw i (selMax hne)

/-- Maximal element `Φ_i^M` in `Mon_w(C, D; i)` (for `w ≥ 1`). -/
noncomputable def phiMaxWith {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) (hne : Nonempty (SelectionSubword x y w i)) :
    (reflexiveCycle m x).Hom (reflexiveCycle n y) :=
  homOfSelection hm hn hw i (selMin hne)

/-- Minimal element `Φ_i^m` in `Mon_1(C, D; i)`. -/
noncomputable abbrev phiMin {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (i : ZMod n) (hne : Nonempty (SelectionSubword x y 1 i)) :
    (reflexiveCycle m x).Hom (reflexiveCycle n y) :=
  phiMinWith hm hn (le_refl 1) i hne

/-- Maximal element `Φ_i^M` in `Mon_1(C, D; i)`. -/
noncomputable abbrev phiMax {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (i : ZMod n) (hne : Nonempty (SelectionSubword x y 1 i)) :
    (reflexiveCycle m x).Hom (reflexiveCycle n y) :=
  phiMaxWith hm hn (le_refl 1) i hne

theorem phiMaxWith_def {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) (hne : Nonempty (SelectionSubword x y w i)) :
    phiMaxWith hm hn hw i hne = homOfSelection hm hn hw i (selMin hne) := rfl

theorem phiMax_def {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (i : ZMod n) (hne : Nonempty (SelectionSubword x y 1 i)) :
    phiMax hm hn x y i hne = phiMaxWith hm hn (le_refl 1) i hne := rfl

private theorem one_step_up_of_selection_drop {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {w : ℕ} (hw : 1 ≤ w) (i : ZMod n) (α β : SelectionSubword x y w i)
    (hle : ∀ t, α.1 t ≤ β.1 t) (hne : α ≠ β) :
    ∃ γ : SelectionSubword x y w i,
      (∀ t, α.1 t ≤ γ.1 t) ∧
      (∀ t, γ.1 t ≤ β.1 t) ∧
      (∑ t : Fin (w * n), (γ.1 t).val) < (∑ t : Fin (w * n), (β.1 t).val) ∧
      IsOneStepUpEdge (homOfSelection hm hn hw i β) (homOfSelection hm hn hw i γ) ∧
      IsIncreasingHom (homOfSelection hm hn hw i γ) ∧
      homWind (homOfSelection hm hn hw i γ) = (w : ℤ) ∧
      homOfSelection hm hn hw i γ 0 = i := by
  classical
  have hex : ∃ t : Fin (w * n), α.1 t < β.1 t := by
    by_contra hnone
    push Not at hnone
    apply hne
    apply Subtype.ext; apply RelEmbedding.ext; intro t
    exact le_antisymm (hle t) (hnone t)
  let filt := Finset.univ.filter fun t : Fin (w * n) ↦ α.1 t < β.1 t
  have hfilt_ne : filt.Nonempty := by
    rcases hex with ⟨t, ht⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  let t₀ := filt.min' hfilt_ne
  have ht₀_mem := Finset.mem_filter.mp (filt.min'_mem hfilt_ne)
  have ht₀_lt : α.1 t₀ < β.1 t₀ := ht₀_mem.2
  have hpref : ∀ t : Fin (w * n), t < t₀ → α.1 t = β.1 t := by
    intro t ht
    by_contra hneq
    have hlt' : α.1 t < β.1 t := lt_of_le_of_ne (hle t) hneq
    have hle' := filt.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
    change t₀ ≤ t at hle'
    exact (not_le_of_gt ht) hle'
  let f : Fin (w * n) → Fin m := fun t ↦ if t = t₀ then α.1 t₀ else β.1 t
  have hsm : StrictMono f := by
    intro a b hab
    simp only [f]
    split_ifs with ha hb hb
    · rw [ha, hb] at hab; exact absurd rfl (ne_of_lt hab)
    · rw [ha] at hab
      exact lt_of_lt_of_le ht₀_lt (le_of_lt (β.1.strictMono hab))
    · rw [hb] at hab
      rw [← hpref a hab]
      exact α.1.strictMono hab
    · exact β.1.strictMono hab
  let γ : SelectionSubword x y w i :=
    ⟨OrderEmbedding.ofStrictMono f hsm, fun t ↦ by
      change (repeatStr w (shiftStr i y) t).leStar (x ((f t).val : ZMod m))
      simp only [f]
      split_ifs with ht
      · rw [ht]; exact α.2 t₀
      · exact β.2 t⟩
  have hγα : ∀ t, α.1 t ≤ γ.1 t := by
    intro t; change α.1 t ≤ f t; simp only [f]; split_ifs with ht
    · rw [ht]
    · exact hle t
  have hγβ : ∀ t, γ.1 t ≤ β.1 t := by
    intro t; change f t ≤ β.1 t; simp only [f]; split_ifs with ht
    · rw [ht]; exact le_of_lt ht₀_lt
    · exact le_rfl
  have hsum_lt : (∑ t : Fin (w * n), (γ.1 t).val) < (∑ t : Fin (w * n), (β.1 t).val) := by
    refine Finset.sum_lt_sum (fun t _ ↦ hγβ t) ⟨t₀, Finset.mem_univ _, ?_⟩
    change (f t₀).val < (β.1 t₀).val
    simp [f, Fin.lt_def.mp ht₀_lt]
  let a := (α.1 t₀).val
  let b := (β.1 t₀).val
  let len := b - a
  have ha_lt_b : a < b := Fin.lt_def.mp ht₀_lt
  have hlen1 : 1 ≤ len := by omega
  have hlenm : len ≤ m := by have := (β.1 t₀).isLt; omega
  let d : ZMod n := i + (t₀.val : ZMod n)
  let φ := homOfSelection hm hn hw i β
  let φ' := homOfSelection hm hn hw i γ
  have hcard_range_in : ∀ u : ZMod m, a < u.val → u.val ≤ b →
      (Finset.univ.filter fun t : Fin (w * n) ↦ (γ.1 t).val < u.val).card =
      (Finset.univ.filter fun t : Fin (w * n) ↦ (β.1 t).val < u.val).card + 1 := by
    intro u hua hub
    have heq : (Finset.univ.filter fun t : Fin (w * n) ↦ (γ.1 t).val < u.val) =
        insert t₀ (Finset.univ.filter fun t : Fin (w * n) ↦ (β.1 t).val < u.val) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change (f t).val < u.val ↔ t = t₀ ∨ (β.1 t).val < u.val
      simp only [f]
      split_ifs with ht
      · subst ht; constructor <;> intro h
        · exact .inl rfl
        · exact hua
      · constructor
        · intro h; exact .inr h
        · rintro (rfl | h)
          · exact absurd rfl ht
          · exact h
    have hnot : t₀ ∉ Finset.univ.filter (fun t : Fin (w * n) ↦ (β.1 t).val < u.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change ¬ b < u.val
      omega
    rw [heq, Finset.card_insert_of_notMem hnot]
  have hcard_range_out : ∀ u : ZMod m, ¬ (a < u.val ∧ u.val ≤ b) →
      (Finset.univ.filter fun t : Fin (w * n) ↦ (γ.1 t).val < u.val).card =
      (Finset.univ.filter fun t : Fin (w * n) ↦ (β.1 t).val < u.val).card := by
    intro u _hnot
    congr 1; ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (f t).val < u.val ↔ (β.1 t).val < u.val
    simp only [f]
    split_ifs with ht
    · subst ht; change a < u.val ↔ b < u.val; omega
    · rfl
  have h_push_in : ∀ k < len, φ ((a + 1 + k : ℕ) : ZMod m) = d ∧
      φ' ((a + 1 + k : ℕ) : ZMod m) = d + 1 := by
    intro k hk
    have hlt_m : a + 1 + k < m := by omega
    have hval : ((a + 1 + k : ℕ) : ZMod m).val = a + 1 + k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt_m]
    have hfilt : (Finset.univ.filter fun t : Fin (w * n) ↦ (β.1 t).val < a + 1 + k) =
        Finset.univ.filter fun t : Fin (w * n) ↦ t < t₀ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ht
        by_contra hge
        have hle_t : t₀ ≤ t := le_of_not_gt hge
        have hbt : b ≤ (β.1 t).val := by
          rcases eq_or_lt_of_le hle_t with rfl | hlt_t
          · exact le_rfl
          · exact le_of_lt (Fin.lt_def.mp (β.1.strictMono hlt_t))
        omega
      · intro ht
        rw [← hpref t ht]
        have := Fin.lt_def.mp (α.1.strictMono ht)
        omega
    have hc_t0 : (Finset.univ.filter fun t : Fin (w * n) ↦ t < t₀).card = t₀.val := by
      have heq2 : (Finset.univ.filter fun t : Fin (w * n) ↦ t < t₀) =
          (Finset.range t₀.val).attach.image fun s ↦ ⟨s.1, by
            have hs := Finset.mem_range.mp s.2; omega⟩ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists]
        constructor
        · intro ht; exact ⟨t.val, Finset.mem_range.mpr ht, Fin.ext rfl⟩
        · rintro ⟨s, hs, rfl⟩; exact Finset.mem_range.mp hs
      rw [heq2, Finset.card_image_of_injective _ (fun x y h ↦ by ext; exact congrArg Fin.val h),
        Finset.card_attach, Finset.card_range]
    have hφ_k : φ ((a + 1 + k : ℕ) : ZMod m) = d := by
      simp only [φ, homOfSelection_apply, hval, hfilt, hc_t0, d]
    have hφ'_k : φ' ((a + 1 + k : ℕ) : ZMod m) = d + 1 := by
      have h1 : a < ((a + 1 + k : ℕ) : ZMod m).val := by rw [hval]; omega
      have h2 : ((a + 1 + k : ℕ) : ZMod m).val ≤ b := by rw [hval]; omega
      have hcard_g : (Finset.univ.filter fun t : Fin (w * n) ↦
          (γ.1 t).val < ((a + 1 + k : ℕ) : ZMod m).val).card = t₀.val + 1 := by
        rw [hcard_range_in _ h1 h2, hval, hfilt, hc_t0]
      simp only [φ', homOfSelection_apply, hcard_g, d]
      push_cast; ring
    exact ⟨hφ_k, hφ'_k⟩
  have h_push_out : ∀ u : ZMod m,
      (¬ ∃ k < len, u = ((a + 1 : ℕ) : ZMod m) + (k : ZMod m)) → φ' u = φ u := by
    intro u hnot
    have hnot_range : ¬ (a < u.val ∧ u.val ≤ b) := by
      rintro ⟨hu1, hu2⟩
      apply hnot
      refine ⟨u.val - (a + 1), by omega, ?_⟩
      have heq_nat : (a + 1) + (u.val - (a + 1)) = u.val := by omega
      calc u = (u.val : ZMod m) := (ZMod.natCast_zmod_val u).symm
        _ = ((a + 1 + (u.val - (a + 1)) : ℕ) : ZMod m) := by rw [heq_nat]
        _ = ((a + 1 : ℕ) : ZMod m) + ((u.val - (a + 1) : ℕ) : ZMod m) := by push_cast; ring
    simp only [φ', φ, homOfSelection_apply, hcard_range_out u hnot_range]
  have hup := lemma_2_1_pushup (by omega) (by omega) φ φ' (a + 1) len hlen1 hlenm d
    (fun k hk ↦ (h_push_in k hk).1) (fun k hk ↦ (h_push_in k hk).2) h_push_out
  exact ⟨γ, hγα, hγβ, hsum_lt, hup,
    homOfSelection_isIncreasingHom hm hn hw i γ,
    homOfSelection_homWind hm hn hw i γ,
    homOfSelection_zero hm hn hw i γ⟩

theorem mon_fiber_path_of_le {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ} (hw : 1 ≤ w)
    (i : ZMod n) (α β : SelectionSubword x y w i) (hle : ∀ t, α.1 t ≤ β.1 t) :
    Relation.ReflTransGen (fun a b ↦
      IsOneStepUpEdge a b ∧ IsIncreasingHom a ∧ IsIncreasingHom b ∧
      homWind a = (w : ℤ) ∧ homWind b = (w : ℤ) ∧ a 0 = i ∧ b 0 = i)
      (homOfSelection hm hn hw i β) (homOfSelection hm hn hw i α) := by
  have hmain : ∀ N : ℕ, ∀ β₀ : SelectionSubword x y w i,
      (∀ t, α.1 t ≤ β₀.1 t) →
      (∑ t : Fin (w * n), (β₀.1 t).val) - (∑ t : Fin (w * n), (α.1 t).val) ≤ N →
      Relation.ReflTransGen (fun a b ↦
        IsOneStepUpEdge a b ∧ IsIncreasingHom a ∧ IsIncreasingHom b ∧
        homWind a = (w : ℤ) ∧ homWind b = (w : ℤ) ∧ a 0 = i ∧ b 0 = i)
        (homOfSelection hm hn hw i β₀) (homOfSelection hm hn hw i α) := by
    intro N
    induction N with
    | zero =>
      intro β₀ hle₀ hdiff
      have hsum_le : (∑ t : Fin (w * n), (α.1 t).val) ≤ (∑ t : Fin (w * n), (β₀.1 t).val) :=
        Finset.sum_le_sum fun t _ ↦ hle₀ t
      have hsum_eq : (∑ t : Fin (w * n), (β₀.1 t).val) = (∑ t : Fin (w * n), (α.1 t).val) := by
        omega
      have heq_sub : α = β₀ := by
        apply Subtype.ext; apply RelEmbedding.ext; intro t
        by_contra hne
        have hlt : (α.1 t).val < (β₀.1 t).val := lt_of_le_of_ne (hle₀ t) (fun h ↦ hne (Fin.ext h))
        have hlt_sum : (∑ s : Fin (w * n), (α.1 s).val) <
            (∑ s : Fin (w * n), (β₀.1 s).val) :=
          Finset.sum_lt_sum (fun s _ ↦ hle₀ s) ⟨t, Finset.mem_univ _, hlt⟩
        omega
      rw [heq_sub]
    | succ N ih =>
      intro β₀ hle₀ hdiff
      by_cases heq : α = β₀
      · rw [heq]
      · obtain ⟨γ, hγα, hγβ, hsum_lt, hup, hincγ, hwγ, hzγ⟩ :=
          one_step_up_of_selection_drop hm hn hw i α β₀ hle₀ heq
        have hsum_le : (∑ t : Fin (w * n), (α.1 t).val) ≤ (∑ t : Fin (w * n), (γ.1 t).val) :=
          Finset.sum_le_sum fun t _ ↦ hγα t
        have hpath := ih γ hγα (by omega)
        exact Relation.ReflTransGen.head
          ⟨hup, homOfSelection_isIncreasingHom hm hn hw i β₀, hincγ,
            homOfSelection_homWind hm hn hw i β₀, hwγ,
            homOfSelection_zero hm hn hw i β₀, hzγ⟩ hpath
  exact hmain ((∑ t : Fin (w * n), (β.1 t).val) - (∑ t : Fin (w * n), (α.1 t).val)) β hle le_rfl

/-- **Fact 3.5 (`main.tex:562-565`)**: For each `i : ZMod n`, every `φ ∈ Mon_1(C, D; i)` is
connected to both `phiMin` (`Φ_i^m`) and `phiMax` (`Φ_i^M`) by paths of monotone one-step up edges
inside `Mon_1(C, D; i)`, and `Mon_1(C, D; i)` is connected. -/
theorem fact_3_5_mon_fiber_connected {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) (i : ZMod n)
    (hne : Nonempty (SelectionSubword x y 1 i))
    (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y))
    (hinc : IsIncreasingHom φ) (hwind : homWind φ = 1) (hzero : φ 0 = i) :
    Relation.ReflTransGen (fun a b ↦
      IsOneStepUpEdge a b ∧ IsIncreasingHom a ∧ IsIncreasingHom b ∧
      homWind a = 1 ∧ homWind b = 1 ∧ a 0 = i ∧ b 0 = i)
      (phiMin hm hn x y i hne) φ ∧
    Relation.ReflTransGen (fun a b ↦
      IsOneStepUpEdge a b ∧ IsIncreasingHom a ∧ IsIncreasingHom b ∧
      homWind a = 1 ∧ homWind b = 1 ∧ a 0 = i ∧ b 0 = i)
      φ (phiMax hm hn x y i hne) := by
  let α := selectionOfHom hm hn (le_refl 1) i φ hinc hwind hzero
  have hφ_eq : homOfSelection hm hn (le_refl 1) i α = φ :=
    homOfSelection_selectionOfHom hm hn (le_refl 1) i φ hinc hwind hzero
  rw [← hφ_eq]
  exact ⟨mon_fiber_path_of_le hm hn (le_refl 1) i α (selMax hne) (le_selMax hne α),
    mon_fiber_path_of_le hm hn (le_refl 1) i (selMin hne) α (selMin_le hne α)⟩

end Papers.arxiv_2501_01599
