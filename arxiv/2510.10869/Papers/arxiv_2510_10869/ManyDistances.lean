module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataly Brukhim, Ariel Bruner, Orit E. Raz,
   "A note on the distinct distances problem over finite fields", arXiv:2510.10869v1,
   https://arxiv.org/abs/2510.10869. Original paper copyright (c) 2025 Nataly Brukhim, Ariel
   Bruner, Orit E. Raz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10869.SimplexCodes
public import PaperLib.Combinatorics.SetFamily.HammingDistance.Basic
public import PaperLib.Combinatorics.SetFamily.LinearAlgebra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Section 3: Distinct Hamming Distances Lower Bound

This module formalizes Section 3 and Theorem 2 (`1-intro.tex:29-34`, `2-many_distances.tex:61-158`)
of `arXiv:2510.10869`, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Ray-Chaudhuri--Wilson theorem and diagonal-pair boundary check**
   (`not_thm_frankl_wilson_literal`, `ray_chaudhuri_wilson_repaired`): exhibits an explicit
   counterexample (`n = 4, r = 2`) when diagonal pairs `F = F'` are included in the
   intersection-size set, and proves the sharp bound excluding `F = F'` via
   `Finset.card_le_choose_of_sized_isIntersectingOf`.
2. **Binary sphere intersection-distance identity** (`supportFin`,
   `not_binary_sphere_dist_formula_literal`, `hammingDist_eq_two_mul_sub_card_inter`):
   exhibits a counterexample at `n = 4, r = 1` to the `2(n - |F₁ ∩ F₂|)` expression and
   proves the exact formula `hammingDist y₁ y₂ = 2 * (r - #(supportFin y₁ ∩ supportFin y₂))`.
3. **Binary distinct-distances bound** (`lem_binary_large_set_many_distances`): proves that for
   every `n > 2` and nonempty `S ⊆ Fin n → ZMod 2`,
   `Real.log |S| / (2 * Real.log n) ≤ |(Finset.hammingDistSet S)|`.
4. **General finite-alphabet bound** (`thm_large_set_many_distances`,
   `thm_large_set_many_distances_fintype`): extends the binary bound to arbitrary alphabets of
   size `q ≥ 2` (`q = 2` directly for `n ≤ 2` and via the binary lemma for `n ≥ 3`; `q ≥ 3` via
   `binarySimplexEmb` from `SimplexCodes`), together with the non-vacuity check
   `many_distances_domain_witness`.

## Main declarations

* `Papers.arxiv_2510_10869.not_thm_frankl_wilson_literal`
* `Papers.arxiv_2510_10869.ray_chaudhuri_wilson_repaired`
* `Papers.arxiv_2510_10869.supportFin`
* `Papers.arxiv_2510_10869.not_binary_sphere_dist_formula_literal`
* `Papers.arxiv_2510_10869.hammingDist_eq_two_mul_sub_card_inter`
* `Papers.arxiv_2510_10869.lem_binary_large_set_many_distances`
* `Papers.arxiv_2510_10869.thm_large_set_many_distances`
* `Papers.arxiv_2510_10869.thm_large_set_many_distances_fintype`
* `Papers.arxiv_2510_10869.many_distances_domain_witness`

## Source correspondence

* `2-many_distances.tex:73-80` (Theorem 8): `not_thm_frankl_wilson_literal`,
  `ray_chaudhuri_wilson_repaired`.
* `2-many_distances.tex:90-92`: `supportFin`, `not_binary_sphere_dist_formula_literal`,
  `hammingDist_eq_two_mul_sub_card_inter`.
* `2-many_distances.tex:64-71`, `82-111` (Lemma 7):
  `lem_binary_large_set_many_distances`.
* `1-intro.tex:29-34`, `2-many_distances.tex:120-158` (Theorem 2):
  `thm_large_set_many_distances`, `thm_large_set_many_distances_fintype`.
-/

public section

namespace Papers.arxiv_2510_10869

open Finset PaperLib

/-! ### 1. Ray-Chaudhuri--Wilson theorem and literal counterexample -/

/-- Counterexample to the literal `2-many_distances.tex:74-80` statement where diagonal pairs
`F = F'` are included in `\Delta(\mathcal{F})`: for `n = 4, r = 2`, the full `2`-uniform
family on `Fin 4` has `#ℱ = 6 > 4 = (4).choose 3`. -/
theorem not_thm_frankl_wilson_literal :
    ¬ ∀ (n r : ℕ) (ℱ : Finset (Finset (Fin n))),
      r ≤ n → ℱ.Nonempty → (ℱ : Set (Finset (Fin n))).Sized r →
        #ℱ ≤ n.choose ((ℱ ×ˢ ℱ).image fun p ↦ #(p.1 ∩ p.2)).card := by
  intro h
  let ℱ : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
  have hr : (ℱ : Set (Finset (Fin 4))).Sized 2 := Set.sized_powersetCard Finset.univ 2
  have hcard : #ℱ = 6 := by decide
  have hne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
  have hbound := h 4 2 ℱ (by omega) hne hr
  have hΔ : ((ℱ ×ˢ ℱ).image fun p ↦ #(p.1 ∩ p.2)).card = 3 := by decide
  rw [hcard, hΔ] at hbound
  norm_num at hbound

/-- Sharp repaired Ray-Chaudhuri--Wilson inequality (`thm:frankl_wilson`): for any `r`-uniform
family `ℱ` of subsets of `Fin n`, letting `L = ℱ.offDiag.image (fun p ↦ #(p.1 ∩ p.2))` be
the set of intersection sizes of distinct members `F ≠ F'`, we have `#ℱ ≤ n.choose #L`. -/
theorem ray_chaudhuri_wilson_repaired {n r : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hr : (ℱ : Set (Finset (Fin n))).Sized r) :
    #ℱ ≤ n.choose (ℱ.offDiag.image fun p ↦ #(p.1 ∩ p.2)).card := by
  let L : Finset ℕ := ℱ.offDiag.image fun p ↦ #(p.1 ∩ p.2)
  have hL : ∀ l ∈ L, l < r := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨⟨F₁, F₂⟩, hmem, rfl⟩
    rw [Finset.mem_offDiag] at hmem
    rcases hmem with ⟨hF₁, hF₂, hne⟩
    have hnsub : ¬ F₁ ⊆ F₂ := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub ((hr hF₂).trans (hr hF₁).symm).le)
    have hssub : F₁ ∩ F₂ ⊂ F₁ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun h ↦ hnsub (Finset.inter_eq_left.mp h)⟩
    exact (hr hF₁) ▸ Finset.card_lt_card hssub
  have hℱ : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin n))) := by
    intro F₁ hF₁ F₂ hF₂ hne
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(F₁, F₂), Finset.mem_offDiag.mpr ⟨hF₁, hF₂, hne⟩, rfl⟩)
  simpa using Finset.card_le_choose_of_sized_isIntersectingOf hL hr hℱ

/-! ### 2. Binary support and sphere intersection-distance identity -/

/-- The finite set of nonzero coordinates of a binary vector `y : Fin n → ZMod 2`. -/
def supportFin {n : ℕ} (y : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ y i ≠ 0

/-- Definitional expansion of `supportFin`. -/
theorem supportFin_def {n : ℕ} (y : Fin n → ZMod 2) :
    supportFin y = Finset.univ.filter fun i ↦ y i ≠ 0 := by rfl

/-- Membership characterization for `supportFin`. -/
@[simp, grind =]
theorem mem_supportFin {n : ℕ} {y : Fin n → ZMod 2} {i : Fin n} :
    i ∈ supportFin y ↔ y i ≠ 0 := by
  simp [supportFin_def]

/-- The cardinality of `supportFin y` equals `hammingNorm y`. -/
@[simp]
theorem card_supportFin {n : ℕ} (y : Fin n → ZMod 2) :
    #(supportFin y) = hammingNorm y := by
  rw [supportFin_def]
  rfl

private lemma zmod_two_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- On binary vectors `Fin n → ZMod 2`, the map `supportFin` is injective. -/
theorem supportFin_injective {n : ℕ} :
    Function.Injective (supportFin (n := n)) := by
  intro y₁ y₂ h
  ext i
  have hi : i ∈ supportFin y₁ ↔ i ∈ supportFin y₂ := by rw [h]
  simp only [mem_supportFin] at hi
  rcases zmod_two_eq_zero_or_one (y₁ i) with h1 | h1 <;>
    rcases zmod_two_eq_zero_or_one (y₂ i) with h2 | h2
  · rw [h1, h2]
  · exfalso; exact absurd h1 (hi.mpr (by rw [h2]; decide))
  · exfalso; exact absurd h2 (hi.mp (by rw [h1]; decide))
  · rw [h1, h2]

/-- Counterexample to the literal `2-many_distances.tex:92` proof typo `2 * (n - #(F₁ ∩ F₂))`:
for `n = 4, r = 1`, the distinct weight-1 vectors `![1, 0, 0, 0]` and `![0, 1, 0, 0]` in
`Fin 4 → ZMod 2` have Hamming distance `2`, whereas `2 * (4 - 0) = 8`. -/
theorem not_binary_sphere_dist_formula_literal :
    ¬ ∀ (n r : ℕ) (y₁ y₂ : Fin n → ZMod 2),
      0 < r → r < n → y₁ ≠ y₂ → hammingNorm y₁ = r → hammingNorm y₂ = r →
        hammingDist y₁ y₂ = 2 * (n - #(supportFin y₁ ∩ supportFin y₂)) := by
  intro h
  let y₁ : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  let y₂ : Fin 4 → ZMod 2 := ![0, 1, 0, 0]
  have hne : y₁ ≠ y₂ := by decide
  have h1 : hammingNorm y₁ = 1 := by decide
  have h2 : hammingNorm y₂ = 1 := by decide
  have hformula := h 4 1 y₁ y₂ (by omega) (by omega) hne h1 h2
  have hdist : hammingDist y₁ y₂ = 2 := by decide
  have hinter : #(supportFin y₁ ∩ supportFin y₂) = 0 := by
    rw [supportFin_def, supportFin_def]
    decide
  rw [hdist, hinter] at hformula
  omega

/-- Repaired sphere intersection-distance identity: for any two binary vectors
`y₁, y₂ : Fin n → ZMod 2` of Hamming weight `r`,
`hammingDist y₁ y₂ = 2 * (r - #(supportFin y₁ ∩ supportFin y₂))`. -/
theorem hammingDist_eq_two_mul_sub_card_inter {n r : ℕ} {y₁ y₂ : Fin n → ZMod 2}
    (h₁ : hammingNorm y₁ = r) (h₂ : hammingNorm y₂ = r) :
    hammingDist y₁ y₂ = 2 * (r - #(supportFin y₁ ∩ supportFin y₂)) := by
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ y₁ i ≠ y₂ i) =
      (supportFin y₁ \ supportFin y₂) ∪ (supportFin y₂ \ supportFin y₁) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff, mem_supportFin]
    rcases zmod_two_eq_zero_or_one (y₁ i) with hy₁ | hy₁ <;>
      rcases zmod_two_eq_zero_or_one (y₂ i) with hy₂ | hy₂ <;>
      simp [hy₁, hy₂]
  have hdisj : Disjoint (supportFin y₁ \ supportFin y₂) (supportFin y₂ \ supportFin y₁) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦
      (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
  have hs1 : #(supportFin y₁ \ supportFin y₂) + #(supportFin y₁ ∩ supportFin y₂) = r := by
    rw [add_comm, Finset.card_inter_add_card_sdiff, card_supportFin, h₁]
  have hs2 : #(supportFin y₂ \ supportFin y₁) + #(supportFin y₁ ∩ supportFin y₂) = r := by
    rw [Finset.inter_comm, add_comm, Finset.card_inter_add_card_sdiff, card_supportFin, h₂]
  rw [hammingDist, hfilter, Finset.card_union_of_disjoint hdisj]
  omega

/-! ### 3. Binary distinct-distances lower bound -/

private lemma real_log_le_sqrt {m : ℝ} (hm : 0 < m) :
    Real.log m ≤ Real.sqrt m := by
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hhalf_pos : 0 < Real.sqrt m / 2 := by positivity
  have hm_eq : m = (2 * (Real.sqrt m / 2)) * (2 * (Real.sqrt m / 2)) := by
    have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
    linarith
  have hlog_eq : Real.log m = 2 * (Real.log 2 + Real.log (Real.sqrt m / 2)) := by
    conv_lhs => rw [hm_eq]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hhalf_pos.ne']
    ring
  have hlog2 : Real.log 2 < 1 := by
    have hlt := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
    simpa only [Real.log_exp] using hlt
  have hlog_half : Real.log (Real.sqrt m / 2) ≤ Real.sqrt m / 2 - 1 :=
    Real.log_le_sub_one_of_pos hhalf_pos
  linarith

private lemma one_lt_real_log_of_two_lt {n : ℕ} (hn : 2 < n) :
    1 < Real.log (n : ℝ) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le Real.exp_one_lt_three hn3
  have hlt := Real.log_lt_log (Real.exp_pos 1) hexp
  simpa only [Real.log_exp] using hlt

private lemma zmod_two_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

/-- **Lemma (`thm:binary:large_set_many_distances`)**: for every `n > 2` and every nonempty
subset `S ⊆ Fin n → ZMod 2`,
`Real.log (S.card : ℝ) / (2 * Real.log (n : ℝ)) ≤ ((Finset.hammingDistSet S).card : ℝ)`. -/
theorem lem_binary_large_set_many_distances {n : ℕ} (hn : 2 < n)
    (S : Finset (Fin n → ZMod 2)) (hS : S.Nonempty) :
    Real.log (S.card : ℝ) / (2 * Real.log (n : ℝ)) ≤
      ((Finset.hammingDistSet S).card : ℝ) := by
  set d : ℕ := (Finset.hammingDistSet S).card
  by_cases hScard : S.card = 1
  · simp [hScard]
  have hS2 : 2 ≤ S.card := by
    have hpos : 0 < S.card := hS.card_pos
    omega
  obtain ⟨x, hxS⟩ := hS
  let S₀ : Finset (Fin n → ZMod 2) := S.image (· + x)
  have hS₀_card : S₀.card = S.card :=
    Finset.card_image_of_injective S (add_left_injective x)
  have h0_mem : (0 : Fin n → ZMod 2) ∈ S₀ := by
    refine Finset.mem_image.mpr ⟨x, hxS, ?_⟩
    ext i
    exact zmod_two_add_self (x i)
  have hpos_S₀ : Finset.hammingPosDistSet S₀ = Finset.hammingPosDistSet S :=
    Finset.hammingPosDistSet_image_add_right S x
  have hd_eq : d = (Finset.hammingPosDistSet S₀).card + 1 := by
    rw [hpos_S₀]
    exact Finset.card_hammingDistSet_eq_card_hammingPosDistSet_add_one ⟨x, hxS⟩
  let T₀ : Finset (Fin n → ZMod 2) := S₀.erase 0
  have hT₀_card : T₀.card = S.card - 1 := by
    rw [Finset.card_erase_of_mem h0_mem, hS₀_card]
  have hT₀_ne : T₀.Nonempty := Finset.card_pos.mp (by omega)
  let D : Finset ℕ := Finset.hammingPosDistSet S₀
  have hmaps : (T₀ : Set (Fin n → ZMod 2)).MapsTo hammingNorm D := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_erase] at hy
    rw [Finset.mem_coe, Finset.mem_hammingPosDistSet]
    exact ⟨y, hy.2, 0, h0_mem, hy.1, hammingDist_zero_right y⟩
  have hD_ne : D.Nonempty := by
    obtain ⟨y, hy⟩ := hT₀_ne
    exact ⟨hammingNorm y, hmaps hy⟩
  have hsum : T₀.card = ∑ r ∈ D, (T₀.filter fun y ↦ hammingNorm y = r).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  obtain ⟨r, -, hrmax⟩ :=
    Finset.exists_max_image D (fun r ↦ (T₀.filter fun y ↦ hammingNorm y = r).card) hD_ne
  let S' : Finset (Fin n → ZMod 2) := T₀.filter fun y ↦ hammingNorm y = r
  have hT₀_le : T₀.card ≤ D.card * S'.card := by
    calc
      T₀.card = ∑ r' ∈ D, (T₀.filter fun y ↦ hammingNorm y = r').card := hsum
      _ ≤ ∑ _r' ∈ D, S'.card := Finset.sum_le_sum fun r' hr' ↦ hrmax r' hr'
      _ = D.card * S'.card := by rw [Finset.sum_const, smul_eq_mul]
  have hS_le_mul : S.card ≤ 2 * d * S'.card := by
    have h1 : S.card ≤ 2 * T₀.card := by omega
    have hD_le : D.card ≤ d := by
      change (Finset.hammingPosDistSet S₀).card ≤ d
      omega
    calc
      S.card ≤ 2 * T₀.card := h1
      _ ≤ 2 * (D.card * S'.card) := Nat.mul_le_mul_left 2 hT₀_le
      _ ≤ 2 * (d * S'.card) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hD_le)
      _ = 2 * d * S'.card := by ring
  let ℱ : Finset (Finset (Fin n)) := S'.image (supportFin (n := n))
  have hℱ_card : ℱ.card = S'.card :=
    Finset.card_image_of_injective S' supportFin_injective
  have hℱ_sized : (ℱ : Set (Finset (Fin n))).Sized r := by
    intro F hF
    rw [Finset.mem_coe, Finset.mem_image] at hF
    obtain ⟨y, hy, rfl⟩ := hF
    rw [card_supportFin, (Finset.mem_filter.mp hy).2]
  let L : Finset ℕ := ℱ.offDiag.image fun p ↦ #(p.1 ∩ p.2)
  have hL_lt : ∀ l ∈ L, l < r := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨⟨F₁, F₂⟩, hmem, rfl⟩
    rw [Finset.mem_offDiag] at hmem
    rcases hmem with ⟨hF₁, hF₂, hne⟩
    have hnsub : ¬ F₁ ⊆ F₂ := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub
        ((hℱ_sized hF₂).trans (hℱ_sized hF₁).symm).le)
    have hssub : F₁ ∩ F₂ ⊂ F₁ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun h ↦ hnsub (Finset.inter_eq_left.mp h)⟩
    exact (hℱ_sized hF₁) ▸ Finset.card_lt_card hssub
  have hℱ_inter : Set.IsIntersectingOf (L : Set ℕ) (ℱ : Set (Finset (Fin n))) := by
    intro F₁ hF₁ F₂ hF₂ hne
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(F₁, F₂), Finset.mem_offDiag.mpr ⟨hF₁, hF₂, hne⟩, rfl⟩)
  have hℱ_le_choose : ℱ.card ≤ n.choose L.card := by
    simpa using Finset.card_le_choose_of_sized_isIntersectingOf hL_lt hℱ_sized hℱ_inter
  have hL_sub : L.image (fun l ↦ 2 * (r - l)) ⊆ D := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨l, hlL, rfl⟩
    rcases Finset.mem_image.mp hlL with ⟨⟨F₁, F₂⟩, hmem, rfl⟩
    rw [Finset.mem_offDiag] at hmem
    rcases hmem with ⟨hF₁, hF₂, hneF⟩
    rcases Finset.mem_image.mp hF₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hF₂ with ⟨y₂, hy₂, rfl⟩
    have hney : y₁ ≠ y₂ := fun heq ↦ hneF (congrArg supportFin heq)
    have hr₁ : hammingNorm y₁ = r := (Finset.mem_filter.mp hy₁).2
    have hr₂ : hammingNorm y₂ = r := (Finset.mem_filter.mp hy₂).2
    have hS'sub : S' ⊆ S₀ := Finset.filter_subset _ _ |>.trans (Finset.erase_subset _ _)
    rw [← hammingDist_eq_two_mul_sub_card_inter hr₁ hr₂]
    exact Finset.mem_hammingPosDistSet.mpr ⟨y₁, hS'sub hy₁, y₂, hS'sub hy₂, hney, rfl⟩
  have hL_inj : Set.InjOn (fun l ↦ 2 * (r - l)) (L : Set ℕ) := by
    intro l₁ hl₁ l₂ hl₂ heq
    dsimp only at heq
    have h1 := hL_lt l₁ (Finset.mem_coe.mp hl₁)
    have h2 := hL_lt l₂ (Finset.mem_coe.mp hl₂)
    omega
  have hL_le_d : L.card ≤ d := by
    have hL_le_D : L.card ≤ D.card := by
      rw [← Finset.card_image_of_injOn hL_inj]
      exact Finset.card_le_card hL_sub
    have hD_le : D.card ≤ d := by
      change (Finset.hammingPosDistSet S₀).card ≤ d
      omega
    exact hL_le_D.trans hD_le
  have hS'_le_pow : S'.card ≤ n ^ d := by
    calc
      S'.card = ℱ.card := hℱ_card.symm
      _ ≤ n.choose L.card := hℱ_le_choose
      _ ≤ n ^ L.card := Nat.choose_le_pow n L.card
      _ ≤ n ^ d := Nat.pow_le_pow_right (by omega) hL_le_d
  have hS_nat_bound : S.card ≤ 2 * d * n ^ d :=
    hS_le_mul.trans (Nat.mul_le_mul_left (2 * d) hS'_le_pow)
  have hd_pos : 0 < d := by omega
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := one_lt_real_log_of_two_lt hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hm_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  by_cases hcase : 2 * (d : ℝ) ≤ Real.sqrt (S.card : ℝ)
  · have hbound_real : (S.card : ℝ) ≤ 2 * (d : ℝ) * (n : ℝ) ^ d := by
      exact_mod_cast hS_nat_bound
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_real_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hlog_le : Real.log (S.card : ℝ) ≤ Real.log (2 * (d : ℝ) * (n : ℝ) ^ d) :=
      Real.log_le_log hm_pos hbound_real
    have hlog_eq : Real.log (2 * (d : ℝ) * (n : ℝ) ^ d) =
        Real.log (2 * (d : ℝ)) + (d : ℝ) * Real.log (n : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog2d : Real.log (2 * (d : ℝ)) ≤ Real.log (Real.sqrt (S.card : ℝ)) :=
      Real.log_le_log (by positivity) hcase
    rw [Real.log_sqrt hm_pos.le] at hlog2d
    linarith
  · push Not at hcase
    have hlogm : Real.log (S.card : ℝ) ≤ Real.sqrt (S.card : ℝ) := real_log_le_sqrt hm_pos
    have hmul_le : 2 * (d : ℝ) ≤ (d : ℝ) * (2 * Real.log (n : ℝ)) := by
      have hnonneg : (0 : ℝ) ≤ 2 * (d : ℝ) := by positivity
      nlinarith
    linarith

/-! ### 4. General finite-alphabet theorem and corollaries -/

private lemma fin_two_cast_zmod_injective :
    Function.Injective (fun a : Fin 2 ↦ (a : ZMod 2)) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

/-- **Theorem (`thm:large_set_many_distances`)**: for all `q ≥ 2`, `n ≥ 1`, and every nonempty
subset `S ⊆ Fin n → Fin q`,
`Real.log (S.card : ℝ) / (2 * Real.log (2 * n * q : ℝ)) ≤
((Finset.hammingDistSet S).card : ℝ)`. -/
theorem thm_large_set_many_distances {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (S : Finset (Fin n → Fin q)) (hS : S.Nonempty) :
    Real.log (S.card : ℝ) / (2 * Real.log (2 * n * q : ℝ)) ≤
      ((Finset.hammingDistSet S).card : ℝ) := by
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have h2nq_gt1 : (1 : ℝ) < (2 * n * q : ℝ) := by
    have : 4 ≤ 2 * n * q := by nlinarith
    exact_mod_cast (by omega : 1 < 2 * n * q)
  have hlog2nq_pos : 0 < Real.log (2 * n * q : ℝ) := Real.log_pos h2nq_gt1
  by_cases hq2 : q = 2
  · subst hq2
    by_cases hn2 : n ≤ 2
    · have hScard_le : S.card ≤ 2 * n * 2 := by
        have hsub : S.card ≤ Fintype.card (Fin n → Fin 2) := Finset.card_le_univ S
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsub
        have hpow : 2 ^ n ≤ 4 := by
          interval_cases n <;> norm_num
        omega
      have hlogS_le : Real.log (S.card : ℝ) ≤ Real.log (2 * (n : ℝ) * (2 : ℕ)) :=
        Real.log_le_log hS_pos (by exact_mod_cast hScard_le)
      have hdiv_le : Real.log (S.card : ℝ) / (2 * Real.log (2 * (n : ℝ) * (2 : ℕ))) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hdist_ge : (1 : ℝ) ≤ ((Finset.hammingDistSet S).card : ℝ) := by
        have h0 : 0 ∈ Finset.hammingDistSet S := Finset.zero_mem_hammingDistSet hS
        exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
      exact hdiv_le.trans hdist_ge
    · have hn3 : 2 < n := by omega
      let S' : Finset (Fin n → ZMod 2) := S.image fun x i ↦ (x i : ZMod 2)
      have hS'_ne : S'.Nonempty := hS.image _
      have hinj : Function.Injective (fun (x : Fin n → Fin 2) (i : Fin n) ↦ (x i : ZMod 2)) :=
        fun x y h ↦ funext fun i ↦ fin_two_cast_zmod_injective (congrFun h i)
      have hS'_card : S'.card = S.card := Finset.card_image_of_injective S hinj
      have hdist_eq : Finset.hammingDistSet S' = Finset.hammingDistSet S :=
        Finset.hammingDistSet_image_comp S (fun _ a ↦ (a : ZMod 2))
          (fun _ ↦ fin_two_cast_zmod_injective)
      have hbin := lem_binary_large_set_many_distances hn3 S' hS'_ne
      rw [hS'_card, hdist_eq] at hbin
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (2 * n * 2 : ℝ) := by
        refine Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) ?_
        exact_mod_cast (by omega : n ≤ 2 * n * 2)
      have hlogS_nn : 0 ≤ Real.log (S.card : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hS.card_pos)
      have hstep : Real.log (S.card : ℝ) / (2 * Real.log (2 * n * 2 : ℝ)) ≤
          Real.log (S.card : ℝ) / (2 * Real.log (n : ℝ)) := by
        exact div_le_div_of_nonneg_left hlogS_nn (by positivity) (by linarith)
      exact hstep.trans hbin
  · have hq3 : 3 ≤ q := by omega
    set N : ℕ := n * (2 ^ binaryExp q - 1)
    have hexp2 : 2 ≤ binaryExp q := two_le_binaryExp hq3
    have hpow4 : 4 ≤ 2 ^ binaryExp q := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ binaryExp q := Nat.pow_le_pow_right (by omega) hexp2
    have hN3 : 3 ≤ N := by
      have : 3 ≤ 2 ^ binaryExp q - 1 := by omega
      calc
        3 = 1 * 3 := by ring
        _ ≤ n * (2 ^ binaryExp q - 1) := Nat.mul_le_mul hn this
    have hN_gt2 : 2 < N := by omega
    have hN_le : N ≤ 2 * n * q := by
      have hpow_le := two_pow_binaryExp_le_two_mul_sub_one hq
      have hsub_le : 2 ^ binaryExp q - 1 ≤ 2 * q := by omega
      calc
        N = n * (2 ^ binaryExp q - 1) := rfl
        _ ≤ n * (2 * q) := Nat.mul_le_mul_left n hsub_le
        _ = 2 * n * q := by ring
    let S' : Finset (Fin N → ZMod 2) := S.image (binarySimplexEmb q n)
    have hS'_ne : S'.Nonempty := hS.image _
    have hS'_card : S'.card = S.card :=
      Finset.card_image_of_injective S (binarySimplexEmb q n).injective
    have hdist_card : (Finset.hammingDistSet S').card = (Finset.hammingDistSet S).card :=
      card_hammingDistSet_image_binarySimplexEmb hq n S
    have hbin := lem_binary_large_set_many_distances hN_gt2 S' hS'_ne
    rw [hS'_card, hdist_card] at hbin
    have hlogN_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log (2 * n * q : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hN_le)
    have hlogS_nn : 0 ≤ Real.log (S.card : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hS.card_pos)
    have hstep : Real.log (S.card : ℝ) / (2 * Real.log (2 * n * q : ℝ)) ≤
        Real.log (S.card : ℝ) / (2 * Real.log (N : ℝ)) :=
      div_le_div_of_nonneg_left hlogS_nn (by positivity) (by linarith)
    exact hstep.trans hbin

/-- General finite-alphabet corollary of `thm_large_set_many_distances`: for any finite
alphabet `α` with `2 ≤ Fintype.card α`, any `n ≥ 1`, and any nonempty `S : Finset (Fin n → α)`,
`Real.log (S.card : ℝ) / (2 * Real.log (2 * n * Fintype.card α : ℝ)) ≤
|(Finset.hammingDistSet S)|`. -/
theorem thm_large_set_many_distances_fintype {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hq : 2 ≤ Fintype.card α) (hn : 1 ≤ n)
    (S : Finset (Fin n → α)) (hS : S.Nonempty) :
    Real.log (S.card : ℝ) / (2 * Real.log (2 * n * Fintype.card α : ℝ)) ≤
      ((Finset.hammingDistSet S).card : ℝ) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let S' : Finset (Fin n → Fin (Fintype.card α)) := S.image fun x i ↦ e (x i)
  have hinj : Function.Injective (fun (x : Fin n → α) (i : Fin n) ↦ e (x i)) :=
    fun x y h ↦ funext fun i ↦ e.injective (congrFun h i)
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S hinj
  have hdist_eq : Finset.hammingDistSet S' = Finset.hammingDistSet S :=
    Finset.hammingDistSet_image_comp S (fun _ ↦ e) (fun _ ↦ e.injective)
  have hmain := thm_large_set_many_distances hq hn S' (hS.image _)
  simpa only [hS'_card, hdist_eq] using hmain

/-- Non-vacuity domain sanity check for `thm_large_set_many_distances` at `q = 3`, `n = 4`, and
`S = Finset.univ : Finset (Fin 4 → Fin 3)`: `#S = 81`, `#(hammingDistSet S) = 5`, and
`0 < Real.log 81 / (2 * Real.log 24) ≤ 5`. -/
theorem many_distances_domain_witness :
    let S : Finset (Fin 4 → Fin 3) := Finset.univ
    S.Nonempty ∧ S.card = 81 ∧ (Finset.hammingDistSet S).card = 5 ∧
      0 < Real.log (S.card : ℝ) / (2 * Real.log (2 * (4 : ℝ) * (3 : ℝ))) ∧
      Real.log (S.card : ℝ) / (2 * Real.log (2 * (4 : ℝ) * (3 : ℝ))) ≤
        ((Finset.hammingDistSet S).card : ℝ) := by
  intro S
  have hne : S.Nonempty := Finset.univ_nonempty
  have hcard : S.card = 81 := by
    simp [S]
  have hdist_eq : Finset.hammingDistSet S = Finset.Icc 0 4 := by
    refine Finset.Subset.antisymm ?_ ?_
    · simpa using Finset.hammingDistSet_subset_Icc S
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_hammingDistSet]
      let x₀ : Fin 4 → Fin 3 := fun _ ↦ 0
      let y₀ : Fin 4 → Fin 3 := fun i ↦ if i.val < k then 1 else 0
      refine ⟨x₀, Finset.mem_univ x₀, y₀, Finset.mem_univ y₀, ?_⟩
      have hne01 : (0 : Fin 3) ≠ 1 := by decide
      have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ x₀ i ≠ y₀ i) =
          Finset.univ.filter fun i : Fin 4 ↦ i.val < k := by
        ext i
        dsimp only [x₀, y₀]
        by_cases hi : i.val < k <;> simp [hi, hne01]
      rw [hammingDist, hfilt]
      refine (Finset.card_bij (fun i _ ↦ i.val)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hk.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩).trans
        (Finset.card_range k)
  have hdist_card : (Finset.hammingDistSet S).card = 5 := by
    rw [hdist_eq]
    decide
  have hbound := thm_large_set_many_distances (by omega : 2 ≤ 3) (by omega : 1 ≤ 4) S hne
  have hpos_num : 0 < Real.log (S.card : ℝ) := by
    rw [hcard]
    exact Real.log_pos (by norm_num)
  have hpos_den : 0 < 2 * Real.log (2 * (4 : ℝ) * (3 : ℝ)) := by
    have : 0 < Real.log (2 * (4 : ℝ) * (3 : ℝ)) := Real.log_pos (by norm_num)
    positivity
  have hpos : 0 < Real.log (S.card : ℝ) / (2 * Real.log (2 * (4 : ℝ) * (3 : ℝ))) :=
    div_pos hpos_num hpos_den
  refine ⟨hne, hcard, hdist_card, hpos, ?_⟩
  exact_mod_cast hbound

end Papers.arxiv_2510_10869
