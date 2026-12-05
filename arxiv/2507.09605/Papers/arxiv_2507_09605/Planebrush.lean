module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Izabella Łaba, Mukul Rai Choudhuri, Joshua
   Zahl, "A bound for plany Kakeya sets in $\mathbb{F}_q^4$ using the planebrush method",
   arXiv:2507.09605 (source 2025-07-12-planebrush.tex, pub. 2025-07-13; no vN tag in
   SOURCE_LICENSE.txt), https://arxiv.org/abs/2507.09605, DOI:
   https://doi.org/10.1007/s40687-025-00594-8. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09605.CordobaHairbrush
public import Papers.arxiv_2507_09605.PlanebrushClaims

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Planebrush Bound for Plany Kakeya Sets in $\mathbb{F}_q^4$

This module completes the proof of Theorem `\ref{thm-pb4}` of Łaba–Rai Choudhuri–Zahl under
standard Lean axioms: the $q^{1/3}$ lower bound on the union of a plany line family satisfying
the two- and three-plane density bounds, its distinct-directions specialization for $n \le 4$, and
the $q^{10/3}$ bound for plany Kakeya sets in $\mathbb{F}_q^4$.

## Main declarations

- `Papers.arxiv_2507_09605.planebrush_lines_bound_explicit`: explicit-constant bound
  $\left|\bigcup_{l \in \mathcal{L}} l\right| \ge \frac{1}{2000000} |\mathcal{L}| q^{1/3}$.
- `Papers.arxiv_2507_09605.planebrush_lines_bound`: Theorem `\ref{thm-pb4}` (part 1), giving
  a constant $C > 0$ independent of $q$ and $\mathcal{L}$ with
  $\left|\bigcup_{l \in \mathcal{L}} l\right| \ge C |\mathcal{L}| q^{1/3}$.
- `Papers.arxiv_2507_09605.planebrush_lines_bound_of_distinct_directions`: distinct-directions
  specialization of Theorem `\ref{thm-pb4}` for ambient dimension $n \le 4$.
- `Papers.arxiv_2507_09605.planebrush_plany_kakeya_four_bound`: Theorem `\ref{thm-pb4}`
  (part 2), showing $|K| \ge C q^{10/3}$ for any plany Kakeya set $K \subseteq \mathbb{F}_q^4$.

## Source correspondence

- `2025-07-12-planebrush.tex`:
  - Section 2, Theorem `\ref{thm-pb4}` (lines 173–179): `planebrush_lines_bound`,
    `planebrush_lines_bound_of_distinct_directions`, `planebrush_plany_kakeya_four_bound`.
  - Section 5, threshold branch (lines 404–407, correcting `10^{-5}` in line 404 to
    $\frac{1}{2} \cdot 10^{-5}$ so `\eqref{pbcard}` follows from `\eqref{pbcount}`), Case 1
    (lines 410–423), Case 2 (lines 427–505, reading `q/100` in `\eqref{constdens}` per lines 466
    and 488), and strong induction on $|\mathcal{L}|$ (lines 303, 507–511): proved in
    `planebrush_lines_bound_explicit`.

## Formalization Notes

- Section 2, Theorem `\ref{thm-pb4}` (line 174): the distinct-directions remark asserting that
  $|\mathcal{L}| \le 4q^3$ holds whenever all lines point in different directions requires
  $n \le 4$; see `planebrush_lines_bound_of_distinct_directions` and the $5$-dimensional
  counterexample in `Papers.arxiv_2507_09605.exists_plany_five_dim_distinct_directions_gt`.
-/

public section

universe u

namespace Papers.arxiv_2507_09605

open AffineSubspace

section PlanebrushProof

private lemma rpow_one_third_le_rpow_half {q : ℝ} (hq : 1 ≤ q) :
    q ^ ((1 : ℝ) / 3) ≤ q ^ ((1 : ℝ) / 2) :=
  Real.rpow_le_rpow_of_exponent_le hq (by norm_num)

private lemma rpow_one_third_cubed {q : ℝ} (hq : 0 ≤ q) :
    (q ^ ((1 : ℝ) / 3)) ^ 3 = q := by
  have h1 : (q ^ ((1 : ℝ) / 3)) ^ 3 = (q ^ ((1 : ℝ) / 3)) ^ ((3 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
  rw [h1, ← Real.rpow_mul hq]
  norm_num

private lemma planebrush_threshold_branch {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F) (L : Finset (AffineSubspace F (Fin n → F)))
    (hLne : L.Nonempty) (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hthresh : (1 / 200000 : ℝ) * (Fintype.card F : ℝ) ^ 3 * (L.card : ℝ) ^ 2 /
        ((lineUnion L).card : ℝ) ^ 2 ≤ 2 * (Fintype.card F : ℝ) ^ 2) :
    (1 / 2000000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) ≤
      ((lineUnion L).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set X : Finset (Fin n → F) := lineUnion L
  obtain ⟨l₀, hl₀⟩ := hLne
  obtain ⟨p₀, hp₀⟩ := (hlines l₀ hl₀).nonempty
  have hXpos : (0 : ℝ) < (X.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨p₀, mem_lineUnion.mpr ⟨l₀, hl₀, hp₀⟩⟩)
  have hq600 : (600 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
  change (600 : ℝ) < q at hq600
  have hq_pos : 0 < q := by linarith
  have hq_ge_one : 1 ≤ q := by linarith
  have hL_nn : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
  have hmul : (1 / 200000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 ≤ 2 * q ^ 2 * (X.card : ℝ) ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hXpos)).mp hthresh
  have hq_sq_pos : 0 < 2 * q ^ 2 := by positivity
  have hX_sq : (1 / 400000 : ℝ) * q * (L.card : ℝ) ^ 2 ≤ (X.card : ℝ) ^ 2 := by
    have hmul' : ((1 / 400000 : ℝ) * q * (L.card : ℝ) ^ 2) * (2 * q ^ 2) ≤
        ((X.card : ℝ) ^ 2) * (2 * q ^ 2) := by
      calc ((1 / 400000 : ℝ) * q * (L.card : ℝ) ^ 2) * (2 * q ^ 2)
          = (1 / 200000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 := by ring
        _ ≤ 2 * q ^ 2 * (X.card : ℝ) ^ 2 := hmul
        _ = ((X.card : ℝ) ^ 2) * (2 * q ^ 2) := by ring
    exact le_of_mul_le_mul_right hmul' hq_sq_pos
  have hhalf_sq : (q ^ ((1 : ℝ) / 2)) ^ 2 = q := by
    rw [← Real.rpow_natCast (q ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hq_pos.le]
    norm_num
  have hsq_bound : ((1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 2)) ^ 2 ≤
      (X.card : ℝ) ^ 2 := by
    calc ((1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 2)) ^ 2
        = (1 / 2000000 : ℝ) ^ 2 * (L.card : ℝ) ^ 2 * (q ^ ((1 : ℝ) / 2)) ^ 2 := by ring
      _ = (1 / 4000000000000 : ℝ) * q * (L.card : ℝ) ^ 2 := by rw [hhalf_sq]; ring
      _ ≤ (1 / 400000 : ℝ) * q * (L.card : ℝ) ^ 2 := by
          have h1 : (1 / 4000000000000 : ℝ) ≤ (1 / 400000 : ℝ) := by norm_num
          have h2 : 0 ≤ q * (L.card : ℝ) ^ 2 := by positivity
          nlinarith
      _ ≤ (X.card : ℝ) ^ 2 := hX_sq
  have hrpow_nn : 0 ≤ (1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 2) := by positivity
  have hhalf_bound : (1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 2) ≤ (X.card : ℝ) :=
    (pow_le_pow_iff_left₀ hrpow_nn hXpos.le (by norm_num : 2 ≠ 0)).mp hsq_bound
  calc (1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 3)
      ≤ (1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 2) := by
        have hfac : 0 ≤ (1 / 2000000 : ℝ) * (L.card : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left (rpow_one_third_le_rpow_half hq_ge_one) hfac
    _ ≤ (X.card : ℝ) := hhalf_bound

private lemma planebrush_incidence_cases {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (L : Finset (AffineSubspace F (Fin n → F))) (P : AffineSubspace F (Fin n → F))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1) :
    Fintype.card F * (planebrushLines L P).card ≤ 2 * (lineUnion L).card ∨
      Fintype.card F * (planebrushLines L P).card ≤
        2 * ∑ l ∈ planebrushLines L P, flatPointCount (planebrushMultiPoints L P) l := by
  classical
  set L₁ := planebrushLines L P
  set P₁' := planebrushMultiPoints L P
  set S := ((lineUnion L₁) ×ˢ L₁).filter (fun pl ↦ pl.1 ∈ pl.2)
  set S' := S.filter (fun pl ↦ pointMult L₁ pl.1 = 1)
  have hS_card : S.card = Fintype.card F * L₁.card := by
    have hsum : S.card = ∑ l ∈ L₁, (flatPoints l).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have heq : (lineUnion L₁).filter (fun p ↦ p ∈ l) = flatPoints l := by
        ext p
        simp only [Finset.mem_filter, mem_flatPoints, and_iff_right_iff_imp]
        intro hpl
        exact flatPoints_subset_lineUnion hl (mem_flatPoints.mpr hpl)
      rw [← Finset.card_filter, heq]
    have hterm : ∀ l ∈ L₁, (flatPoints l).card = Fintype.card F := fun l hl ↦ by
      rw [card_flatPoints_of_isFlatOfDim (hlines l (planebrushLines_subset L P hl)), pow_one]
    rw [hsum, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hS'_le : S'.card ≤ (lineUnion L).card := by
    have himg_sub : S'.image Prod.fst ⊆ lineUnion L := by
      intro p hp
      obtain ⟨⟨q, l⟩, hql, rfl⟩ := Finset.mem_image.mp hp
      have hS := (Finset.mem_filter.mp hql).1
      have hmem := (Finset.mem_filter.mp hS).1
      exact lineUnion_mono (planebrushLines_subset L P) (Finset.mem_product.mp hmem).1
    have hinj : Set.InjOn Prod.fst (S' : Set ((Fin n → F) × AffineSubspace F (Fin n → F))) := by
      rintro ⟨p₁, l₁⟩ h₁ ⟨p₂, l₂⟩ h₂ hp
      dsimp at hp
      subst hp
      have hS₁ := Finset.mem_filter.mp h₁
      have hS₂ := Finset.mem_filter.mp h₂
      have hm₁ := Finset.mem_filter.mp hS₁.1
      have hm₂ := Finset.mem_filter.mp hS₂.1
      have hl₁L : l₁ ∈ L₁.filter (fun l ↦ p₁ ∈ l) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm₁.1).2, hm₁.2⟩
      have hl₂L : l₂ ∈ L₁.filter (fun l ↦ p₁ ∈ l) :=
        Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm₂.1).2, hm₂.2⟩
      have hcard1 : (L₁.filter (fun l ↦ p₁ ∈ l)).card ≤ 1 := by
        rw [← pointMult_eq]
        exact le_of_eq hS₁.2
      exact Prod.ext rfl (Finset.card_le_one.mp hcard1 l₁ hl₁L l₂ hl₂L)
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  let S'' := S.filter (fun pl ↦ 2 ≤ pointMult L₁ pl.1)
  have hS''_card : S''.card = ∑ l ∈ L₁, flatPointCount P₁' l := by
    have heq_pairs : S''.card = ∑ l ∈ L₁, (flatPoints l ∩ P₁').card := by
      have hfilter_sum :
          S''.card =
            ∑ l ∈ L₁, ((lineUnion L₁).filter (fun p ↦ p ∈ l ∧ 2 ≤ pointMult L₁ p)).card := by
        have hS''eq : S'' = ((lineUnion L₁) ×ˢ L₁).filter
            (fun pl ↦ pl.1 ∈ pl.2 ∧ 2 ≤ pointMult L₁ pl.1) := by
          ext ⟨p, l⟩
          simp only [S'', S, Finset.mem_filter, Finset.mem_product, and_assoc]
        rw [hS''eq, Finset.card_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.card_filter]
      rw [hfilter_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter, mem_flatPoints, P₁',
        mem_planebrushMultiPoints_iff]
      constructor
      · rintro ⟨hpU, hpl, hpm⟩
        exact ⟨hpl, hpU, hpm⟩
      · rintro ⟨hpl, hpU, hpm⟩
        exact ⟨hpU, hpl, hpm⟩
    rw [heq_pairs]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [flatPointCount_eq_card_inter]
  have hS_split : S.card = S'.card + S''.card := by
    have heq : S'' = S.filter (fun pl ↦ ¬ pointMult L₁ pl.1 = 1) := by
      ext ⟨p, l⟩
      simp only [S'', Finset.mem_filter, and_congr_right_iff]
      intro hmem
      have hm := Finset.mem_filter.mp hmem
      have hge1 : 1 ≤ pointMult L₁ p := by
        rw [pointMult_eq]
        exact Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp hm.1).2, hm.2⟩⟩
      omega
    rw [heq]
    exact (Finset.card_filter_add_card_filter_not (s := S)
      (fun pl : (Fin n → F) × AffineSubspace F (Fin n → F) ↦ pointMult L₁ pl.1 = 1)).symm
  by_cases h1 : S.card ≤ 2 * S'.card
  · left
    omega
  · right
    omega

private lemma planebrush_case_one {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F) (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) (hL : L.card ≤ 4 * Fintype.card F ^ 3)
    (hLne : L.Nonempty) (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hL₁ : (1 / 200000 : ℝ) * (Fintype.card F : ℝ) ^ 3 * (L.card : ℝ) ^ 2 /
        ((lineUnion L).card : ℝ) ^ 2 ≤ ((planebrushLines L P).card : ℝ))
    (hS' : (Fintype.card F : ℝ) * ((planebrushLines L P).card : ℝ) ≤
        2 * ((lineUnion L).card : ℝ)) :
    (1 / 2000000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) ≤
      ((lineUnion L).card : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set X : Finset (Fin n → F) := lineUnion L
  obtain ⟨l₀, hl₀⟩ := hLne
  obtain ⟨p₀, hp₀⟩ := (hlines l₀ hl₀).nonempty
  have hXpos : (0 : ℝ) < (X.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨p₀, mem_lineUnion.mpr ⟨l₀, hl₀, hp₀⟩⟩)
  have hq600 : (600 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
  change (600 : ℝ) < q at hq600
  have hq_pos : 0 < q := by linarith
  have hL_nn : 0 ≤ (L.card : ℝ) := Nat.cast_nonneg _
  have hX_low : (1 / 400000 : ℝ) * q ^ 4 * (L.card : ℝ) ^ 2 / (X.card : ℝ) ^ 2 ≤
      (X.card : ℝ) := by
    have hmul : (q / 2) * ((1 / 200000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 / (X.card : ℝ) ^ 2) ≤
        (q / 2) * ((planebrushLines L P).card : ℝ) :=
      mul_le_mul_of_nonneg_left hL₁ (by positivity)
    have hid : (q / 2) * ((1 / 200000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 / (X.card : ℝ) ^ 2) =
        (1 / 400000 : ℝ) * q ^ 4 * (L.card : ℝ) ^ 2 / (X.card : ℝ) ^ 2 := by ring
    linarith
  have hX_cubed : (1 / 400000 : ℝ) * q ^ 4 * (L.card : ℝ) ^ 2 ≤ (X.card : ℝ) ^ 3 := by
    have hmul := (div_le_iff₀ (sq_pos_of_pos hXpos)).mp hX_low
    linarith
  have hL_le : (L.card : ℝ) ≤ 4 * (Fintype.card F : ℝ) ^ 3 := by exact_mod_cast hL
  change (L.card : ℝ) ≤ 4 * q ^ 3 at hL_le
  have hcube_bound : ((1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 3)) ^ 3 ≤
      (X.card : ℝ) ^ 3 := by
    have hq3 : (q ^ ((1 : ℝ) / 3)) ^ 3 = q := rpow_one_third_cubed hq_pos.le
    calc ((1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 3)) ^ 3
        = (1 / 2000000 : ℝ) ^ 3 * (L.card : ℝ) ^ 3 * (q ^ ((1 : ℝ) / 3)) ^ 3 := by ring
      _ = (1 / 8000000000000000000 : ℝ) * q * (L.card : ℝ) * (L.card : ℝ) ^ 2 := by
          rw [hq3]; ring
      _ ≤ (1 / 1600000 : ℝ) * q * (4 * q ^ 3) * (L.card : ℝ) ^ 2 := by
          have h1 : (1 / 8000000000000000000 : ℝ) * (L.card : ℝ) ≤
              (1 / 1600000 : ℝ) * (4 * q ^ 3) := by
            have hc : (1 / 8000000000000000000 : ℝ) ≤ (1 / 1600000 : ℝ) := by norm_num
            nlinarith
          have h2 : 0 ≤ q * (L.card : ℝ) ^ 2 := by positivity
          calc (1 / 8000000000000000000 : ℝ) * q * (L.card : ℝ) * (L.card : ℝ) ^ 2
              = ((1 / 8000000000000000000 : ℝ) * (L.card : ℝ)) * (q * (L.card : ℝ) ^ 2) := by ring
            _ ≤ ((1 / 1600000 : ℝ) * (4 * q ^ 3)) * (q * (L.card : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_right h1 h2
            _ = (1 / 1600000 : ℝ) * q * (4 * q ^ 3) * (L.card : ℝ) ^ 2 := by ring
      _ = (1 / 400000 : ℝ) * q ^ 4 * (L.card : ℝ) ^ 2 := by ring
      _ ≤ (X.card : ℝ) ^ 3 := hX_cubed
  have hterm_nn : 0 ≤ (1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 3) := by positivity
  exact (pow_le_pow_iff_left₀ hterm_nn hXpos.le (by norm_num : 3 ≠ 0)).mp hcube_bound

private lemma planebrush_case_two_plane_bound {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F) (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) (hP : P.IsFlatOfDim 2)
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hplane : ∀ R : AffineSubspace F (Fin n → F), R.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ R}).ncard ≤ 2 * Fintype.card F)
    (LPlane : Finset (AffineSubspace F (Fin n → F))) (QPlane : Finset (Fin n → F))
    (hLPlane_sub : LPlane ⊆ L) (hLPlane_leP : ∀ l ∈ LPlane, l ≤ P)
    (hLPlane_dense : ∀ l ∈ LPlane,
      (Fintype.card F : ℝ) / 100 < (flatPointCount (planebrushMultiPoints L P) l : ℝ))
    (hQPlane_sup : ∀ x, x ∈ planebrushMultiPoints L P → x ∈ P → x ∈ QPlane) :
    (1 / 540000 : ℝ) * (LPlane.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) ≤
      (QPlane.card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq600 : (600 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
  change (600 : ℝ) < q at hq600
  have hq_ge_one : 1 ≤ q := by linarith
  have hLPlane_card : LPlane.card ≤ 2 * Fintype.card F := by
    have hsub_set : (LPlane : Set (AffineSubspace F (Fin n → F))) ⊆
        {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P} := fun l hl ↦
      ⟨hLPlane_sub hl, hLPlane_leP l hl⟩
    have hfin : ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).Finite :=
      L.finite_toSet.subset (fun _ h ↦ h.1)
    calc LPlane.card = (LPlane : Set (AffineSubspace F (Fin n → F))).ncard :=
          (Set.ncard_coe_finset LPlane).symm
      _ ≤ ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard :=
          Set.ncard_le_ncard hsub_set hfin
      _ ≤ 2 * Fintype.card F := hplane P hP
  have hcord := cordoba_dense_lines_bound_explicit hq LPlane QPlane
    (fun l hl ↦ hlines l (hLPlane_sub hl)) hLPlane_card fun l hl ↦ by
      have hl_dense : q / 100 < (flatPointCount (planebrushMultiPoints L P) l : ℝ) :=
        hLPlane_dense l hl
      have hsub_inter : flatPoints l ∩ planebrushMultiPoints L P ⊆ flatPoints l ∩ QPlane := by
        intro x hx
        obtain ⟨hxl, hxP₁⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr
          ⟨hxl, hQPlane_sup x hxP₁ (hLPlane_leP l hl (mem_flatPoints.mp hxl))⟩
      have hcnt_le : flatPointCount (planebrushMultiPoints L P) l ≤ flatPointCount QPlane l := by
        rw [flatPointCount_eq_card_inter, flatPointCount_eq_card_inter]
        exact Finset.card_le_card hsub_inter
      have hcnt_leR : (flatPointCount (planebrushMultiPoints L P) l : ℝ) ≤
          (flatPointCount QPlane l : ℝ) := by exact_mod_cast hcnt_le
      change (Fintype.card F : ℝ) / 300 ≤ _
      linarith
  have hrpow_le : q ^ ((1 : ℝ) / 2) ≤ q := by
    calc q ^ ((1 : ℝ) / 2) ≤ q ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq_ge_one (by norm_num)
      _ = q := Real.rpow_one q
  have hfac : 0 ≤ (1 / 540000 : ℝ) * (LPlane.card : ℝ) := by positivity
  calc (1 / 540000 : ℝ) * (LPlane.card : ℝ) * q ^ ((1 : ℝ) / 2)
      ≤ (1 / 540000 : ℝ) * (LPlane.card : ℝ) * q := mul_le_mul_of_nonneg_left hrpow_le hfac
    _ ≤ (QPlane.card : ℝ) := hcord

private lemma planebrush_case_two_three_flat_bound {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F) (L : Finset (AffineSubspace F (Fin n → F)))
    (P V : AffineSubspace F (Fin n → F)) (hV : V.IsFlatOfDim 3)
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hplane : ∀ R : AffineSubspace F (Fin n → F), R.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ R}).ncard ≤ 2 * Fintype.card F)
    (hthree : ∀ W : AffineSubspace F (Fin n → F), W.IsFlatOfDim 3 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ W}).ncard ≤ 3 * Fintype.card F ^ 2)
    (LV : Finset (AffineSubspace F (Fin n → F))) (QV : Finset (Fin n → F))
    (hLV_sub : LV ⊆ L) (hLV_notP : ∀ l ∈ LV, ¬ l ≤ P) (hLV_leV : ∀ l ∈ LV, l ≤ V)
    (hLV_dense : ∀ l ∈ LV,
      (Fintype.card F : ℝ) / 100 < (flatPointCount (planebrushMultiPoints L P) l : ℝ))
    (hQV_sup : ∀ x, x ∈ planebrushMultiPoints L P → x ∈ V → x ∉ P → x ∈ QV) :
    (1 / 540000 : ℝ) * (LV.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) ≤ (QV.card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  set P₁' := planebrushMultiPoints L P
  have hq600 : (600 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
  change (600 : ℝ) < q at hq600
  have hLV_card : LV.card ≤ 3 * Fintype.card F ^ 2 := by
    have hsub_set : (LV : Set (AffineSubspace F (Fin n → F))) ⊆
        {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V} := fun l hl ↦
      ⟨hLV_sub hl, hLV_leV l hl⟩
    have hfin : ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V}).Finite :=
      L.finite_toSet.subset (fun _ h ↦ h.1)
    calc LV.card = (LV : Set (AffineSubspace F (Fin n → F))).ncard :=
          (Set.ncard_coe_finset LV).symm
      _ ≤ ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V}).ncard :=
          Set.ncard_le_ncard hsub_set hfin
      _ ≤ 3 * Fintype.card F ^ 2 := hthree V hV
  have hLV_plane : ∀ R : AffineSubspace F (Fin n → F), R.IsFlatOfDim 2 →
      ({l ∈ (LV : Set (AffineSubspace F (Fin n → F))) | l ≤ R}).ncard ≤
        2 * Fintype.card F := by
    intro R hR
    have hsub_set : {l ∈ (LV : Set (AffineSubspace F (Fin n → F))) | l ≤ R} ⊆
        {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ R} :=
      fun l ⟨hl, hlR⟩ ↦ ⟨hLV_sub hl, hlR⟩
    have hfin : ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ R}).Finite :=
      L.finite_toSet.subset (fun _ h ↦ h.1)
    exact (Set.ncard_le_ncard hsub_set hfin).trans (hplane R hR)
  have hhb := hairbrush_dense_lines_bound_explicit hq LV QV
    (fun l hl ↦ hlines l (hLV_sub hl)) hLV_plane hLV_card fun l hl ↦ by
      have hlL : l ∈ L := hLV_sub hl
      have hnot : ¬ l ≤ P := hLV_notP l hl
      have hsub_inter : (flatPoints l ∩ P₁') \ flatPoints P ⊆ flatPoints l ∩ QV := by
        intro x hx
        obtain ⟨hx_inter, hxP⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxl, hxP₁⟩ := Finset.mem_inter.mp hx_inter
        rw [mem_flatPoints] at hxl hxP
        exact Finset.mem_inter.mpr
          ⟨mem_flatPoints.mpr hxl, hQV_sup x hxP₁ (hLV_leV l hl hxl) hxP⟩
      rw [flatPointCount_eq_card_inter]
      have hcard_le : ((flatPoints l ∩ P₁') \ flatPoints P).card ≤ (flatPoints l ∩ QV).card :=
        Finset.card_le_card hsub_inter
      set S := flatPoints l ∩ P₁'
      have hpart : (S \ flatPoints P).card + (S ∩ flatPoints P).card = S.card :=
        Finset.card_sdiff_add_card_inter S (flatPoints P)
      have hinter_le : (S ∩ flatPoints P).card ≤ 1 := by
        have hsub : S ∩ flatPoints P ⊆ flatPoints l ∩ flatPoints P := fun x hx ↦
          Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1, (Finset.mem_inter.mp hx).2⟩
        exact (Finset.card_le_card hsub).trans
          (card_flatPoints_inter_le_one_of_not_le (hlines l hlL) hnot)
      have hpartR : ((S \ flatPoints P).card : ℝ) + ((S ∩ flatPoints P).card : ℝ) =
          (S.card : ℝ) := by
        exact_mod_cast hpart
      have hinterR : ((S ∩ flatPoints P).card : ℝ) ≤ 1 := by exact_mod_cast hinter_le
      have hcard_leR : ((S \ flatPoints P).card : ℝ) ≤ ((flatPoints l ∩ QV).card : ℝ) := by
        exact_mod_cast hcard_le
      have hS_gt : q / 100 < (S.card : ℝ) := by
        have h := hLV_dense l hl
        rwa [flatPointCount_eq_card_inter] at h
      change (Fintype.card F : ℝ) / 200 ≤ ((flatPoints l ∩ QV).card : ℝ)
      linarith
  have h1 : (1 / 540000 : ℝ) ≤ (1 / 360000 : ℝ) := by norm_num
  have hfac : 0 ≤ (LV.card : ℝ) * q ^ ((1 : ℝ) / 2) := by positivity
  calc (1 / 540000 : ℝ) * (LV.card : ℝ) * q ^ ((1 : ℝ) / 2)
      ≤ (1 / 360000 : ℝ) * (LV.card : ℝ) * q ^ ((1 : ℝ) / 2) := by nlinarith
    _ ≤ (QV.card : ℝ) := hhb

private lemma planebrush_case_two_multipoints {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F) (L : Finset (AffineSubspace F (Fin n → F)))
    (P : AffineSubspace F (Fin n → F)) (hP : P.IsFlatOfDim 2)
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hplane : ∀ R : AffineSubspace F (Fin n → F), R.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ R}).ncard ≤ 2 * Fintype.card F)
    (hthree : ∀ V : AffineSubspace F (Fin n → F), V.IsFlatOfDim 3 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V}).ncard ≤ 3 * Fintype.card F ^ 2)
    (hS'' : (Fintype.card F : ℝ) * ((planebrushLines L P).card : ℝ) ≤
        2 * ∑ l ∈ planebrushLines L P, (flatPointCount (planebrushMultiPoints L P) l : ℝ)) :
    (1 / 2000000 : ℝ) * ((planebrushLines L P).card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) ≤
      ((planebrushMultiPoints L P).card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  set L₁ := planebrushLines L P
  set P₁' := planebrushMultiPoints L P
  have hq600 : (600 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq
  change (600 : ℝ) < q at hq600
  have hq_pos : 0 < q := by linarith
  have hq_ge_one : 1 ≤ q := by linarith
  set L₁' := L₁.filter (fun l ↦ q / 100 < (flatPointCount P₁' l : ℝ))
  have hmass_conv :
      (49 / 100 : ℝ) * q * (L₁.card : ℝ) ≤ ∑ l ∈ L₁', (flatPointCount P₁' l : ℝ) := by
    have hsplit :
        ∑ l ∈ L₁, (flatPointCount P₁' l : ℝ) =
          (∑ l ∈ L₁', (flatPointCount P₁' l : ℝ)) +
            (∑ l ∈ L₁ \ L₁', (flatPointCount P₁' l : ℝ)) := by
      have heq : L₁ \ L₁' = L₁.filter (fun l ↦ ¬ q / 100 < (flatPointCount P₁' l : ℝ)) := by
        ext l
        simp only [Finset.mem_sdiff, Finset.mem_filter, L₁']
        tauto
      rw [heq]
      exact (Finset.sum_filter_add_sum_filter_not L₁ _ _).symm
    have hbad :
        ∑ l ∈ L₁ \ L₁', (flatPointCount P₁' l : ℝ) ≤ (L₁.card : ℝ) * (q / 100) := by
      have hterm : ∀ l ∈ L₁ \ L₁', (flatPointCount P₁' l : ℝ) ≤ q / 100 := by
        intro l hl
        have hl' := Finset.mem_sdiff.mp hl
        exact le_of_not_gt fun hgt ↦ hl'.2 (Finset.mem_filter.mpr ⟨hl'.1, hgt⟩)
      have hcard_le : ((L₁ \ L₁').card : ℝ) ≤ (L₁.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      calc ∑ l ∈ L₁ \ L₁', (flatPointCount P₁' l : ℝ)
          ≤ ∑ _l ∈ L₁ \ L₁', (q / 100) := Finset.sum_le_sum hterm
        _ = ((L₁ \ L₁').card : ℝ) * (q / 100) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L₁.card : ℝ) * (q / 100) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    linarith
  have hlines_cons : (49 / 100 : ℝ) * (L₁.card : ℝ) ≤ (L₁'.card : ℝ) := by
    have hup : ∑ l ∈ L₁', (flatPointCount P₁' l : ℝ) ≤ (L₁'.card : ℝ) * q := by
      have hterm : ∀ l ∈ L₁', (flatPointCount P₁' l : ℝ) ≤ q := by
        intro l hl
        have hlL : l ∈ L := planebrushLines_subset L P (Finset.mem_filter.mp hl).1
        rw [flatPointCount_eq_card_inter]
        have hle : (flatPoints l ∩ P₁').card ≤ Fintype.card F := by
          calc (flatPoints l ∩ P₁').card
              ≤ (flatPoints l).card := Finset.card_le_card Finset.inter_subset_left
            _ = Fintype.card F := by rw [card_flatPoints_of_isFlatOfDim (hlines l hlL), pow_one]
        have hleR : ((flatPoints l ∩ P₁').card : ℝ) ≤ (Fintype.card F : ℝ) := by
          exact_mod_cast hle
        exact hleR
      calc ∑ l ∈ L₁', (flatPointCount P₁' l : ℝ)
          ≤ ∑ _l ∈ L₁', q := Finset.sum_le_sum hterm
        _ = (L₁'.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : ((49 / 100 : ℝ) * (L₁.card : ℝ)) * q ≤ (L₁'.card : ℝ) * q := by linarith
    exact le_of_mul_le_mul_right hmul hq_pos
  set threeFlats := (flatFinset F (Fin n → F) 3).filter (fun V ↦ P ≤ V)
  set LPlane := L₁'.filter (· ≤ P)
  set LV : AffineSubspace F (Fin n → F) → Finset (AffineSubspace F (Fin n → F)) :=
    fun V ↦ (L₁' \ LPlane).filter (· ≤ V)
  have hL_decomp : L₁'.card = LPlane.card + ∑ V ∈ threeFlats, (LV V).card := by
    have hsplit : L₁'.card = LPlane.card + (L₁' \ LPlane).card := by
      rw [add_comm]
      exact (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
    have hV_sum : (L₁' \ LPlane).card = ∑ V ∈ threeFlats, (LV V).card := by
      calc (L₁' \ LPlane).card
          = ∑ _l ∈ L₁' \ LPlane, 1 := by simp
        _ = ∑ l ∈ L₁' \ LPlane, ∑ V ∈ threeFlats, (if l ≤ V then 1 else 0) := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hl_sdiff := Finset.mem_sdiff.mp hl
            have hl_L₁ := (Finset.mem_filter.mp hl_sdiff.1).1
            have hl_L₁' := mem_planebrushLines_iff.mp hl_L₁
            have hnot : ¬ l ≤ P := fun hle ↦ hl_sdiff.2 (Finset.mem_filter.mpr ⟨hl_sdiff.1, hle⟩)
            obtain ⟨V₀, hV₀, huniq⟩ := exists_unique_three_flat_of_mem_planebrushLines_not_le
              hP (hlines l hl_L₁'.1) hl_L₁'.2 hnot
            have hfilt : threeFlats.filter (fun V ↦ l ≤ V) = {V₀} := by
              ext V
              simp only [Finset.mem_filter, mem_flatFinset, Finset.mem_singleton, threeFlats]
              exact ⟨fun ⟨⟨hVd, hPV⟩, hlV⟩ ↦ huniq V ⟨hVd, hPV, hlV⟩,
                fun h ↦ h ▸ ⟨⟨hV₀.1, hV₀.2.1⟩, hV₀.2.2⟩⟩
            rw [← Finset.card_filter, hfilt, Finset.card_singleton]
        _ = ∑ V ∈ threeFlats, ∑ l ∈ L₁' \ LPlane, (if l ≤ V then 1 else 0) := Finset.sum_comm
        _ = ∑ V ∈ threeFlats, (LV V).card := by
            refine Finset.sum_congr rfl fun V _ ↦ ?_
            rw [Finset.card_filter]
    omega
  set QPlane := P₁' ∩ flatPoints P
  set QV : AffineSubspace F (Fin n → F) → Finset (Fin n → F) :=
    fun V ↦ (P₁' ∩ flatPoints V) \ flatPoints P
  have hQ_decomp : QPlane.card + ∑ V ∈ threeFlats, (QV V).card ≤ P₁'.card := by
    have hdisj_V : (threeFlats : Set (AffineSubspace F (Fin n → F))).PairwiseDisjoint QV := by
      have h𝒱_prop :
          ∀ V ∈ (threeFlats : Set (AffineSubspace F (Fin n → F))), V.IsFlatOfDim 3 ∧ P ≤ V := by
        intro V hV
        simp only [Finset.mem_coe, Finset.mem_filter, mem_flatFinset, threeFlats] at hV
        exact hV
      have hbase := pairwiseDisjoint_flatPoints_sdiff_of_isFlatOfDim_three hP
        (threeFlats : Set (AffineSubspace F (Fin n → F))) h𝒱_prop
      intro V₁ hV₁ V₂ hV₂ hne
      have hdisj := hbase hV₁ hV₂ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_inter, QV] at hx₁ hx₂
      exact (Finset.disjoint_left.mp hdisj) (Finset.mem_sdiff.mpr ⟨hx₁.1.2, hx₁.2⟩)
        (Finset.mem_sdiff.mpr ⟨hx₂.1.2, hx₂.2⟩)
    have hunion_card : (threeFlats.biUnion QV).card = ∑ V ∈ threeFlats, (QV V).card :=
      Finset.card_biUnion hdisj_V
    have hdisj_PQ : Disjoint QPlane (threeFlats.biUnion QV) := by
      rw [Finset.disjoint_left]
      intro x hxP hxV
      obtain ⟨V, _, hxQV⟩ := Finset.mem_biUnion.mp hxV
      exact (Finset.mem_sdiff.mp hxQV).2 (Finset.mem_inter.mp hxP).2
    have hsub1 : QPlane ⊆ P₁' := Finset.inter_subset_left
    have hsub2 : threeFlats.biUnion QV ⊆ P₁' := by
      intro x hx
      obtain ⟨V, _, hxQV⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxQV).1).1
    rw [← hunion_card, ← Finset.card_union_of_disjoint hdisj_PQ]
    exact Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have hQPlane_bound :
      (1 / 540000 : ℝ) * (LPlane.card : ℝ) * q ^ ((1 : ℝ) / 2) ≤ (QPlane.card : ℝ) :=
    planebrush_case_two_plane_bound hq L P hP hlines hplane LPlane QPlane
      (fun _ hl ↦ planebrushLines_subset L P
        (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1)
      (fun _ hl ↦ (Finset.mem_filter.mp hl).2)
      (fun _ hl ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2)
      (fun _ hx₁ hxP ↦ Finset.mem_inter.mpr ⟨hx₁, mem_flatPoints.mpr hxP⟩)
  have hQV_bound : ∀ V ∈ threeFlats,
      (1 / 540000 : ℝ) * ((LV V).card : ℝ) * q ^ ((1 : ℝ) / 2) ≤ ((QV V).card : ℝ) := by
    intro V hV
    have hVdim : V.IsFlatOfDim 3 := mem_flatFinset.mp (Finset.mem_filter.mp hV).1
    exact planebrush_case_two_three_flat_bound hq L P V hVdim hlines hplane hthree (LV V) (QV V)
      (fun _ hl ↦ planebrushLines_subset L P
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).1).1)
      (fun _ hl hle ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).1, hle⟩))
      (fun _ hl ↦ (Finset.mem_filter.mp hl).2)
      (fun _ hl ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).1).2)
      (fun _ hx₁ hxV hxP ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hx₁, mem_flatPoints.mpr hxV⟩,
          fun hm ↦ hxP (mem_flatPoints.mp hm)⟩)
  have hL₁'_cast : (L₁'.card : ℝ) = (LPlane.card : ℝ) + ∑ V ∈ threeFlats, ((LV V).card : ℝ) := by
    exact_mod_cast hL_decomp
  have hQ_cast : (QPlane.card : ℝ) + ∑ V ∈ threeFlats, ((QV V).card : ℝ) ≤ (P₁'.card : ℝ) := by
    exact_mod_cast hQ_decomp
  have hP₁'_half : (1 / 540000 : ℝ) * (L₁'.card : ℝ) * q ^ ((1 : ℝ) / 2) ≤ (P₁'.card : ℝ) := by
    calc (1 / 540000 : ℝ) * (L₁'.card : ℝ) * q ^ ((1 : ℝ) / 2)
        = (1 / 540000 : ℝ) * (LPlane.card : ℝ) * q ^ ((1 : ℝ) / 2) +
            ∑ V ∈ threeFlats, (1 / 540000 : ℝ) * ((LV V).card : ℝ) * q ^ ((1 : ℝ) / 2) := by
          rw [hL₁'_cast, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      _ ≤ (QPlane.card : ℝ) + ∑ V ∈ threeFlats, ((QV V).card : ℝ) :=
          add_le_add hQPlane_bound (Finset.sum_le_sum hQV_bound)
      _ ≤ (P₁'.card : ℝ) := hQ_cast
  have hP₁'_third : (1 / 2000000 : ℝ) * (L₁.card : ℝ) * q ^ ((1 : ℝ) / 3) ≤ (P₁'.card : ℝ) := by
    have hcoeff : (1 / 2000000 : ℝ) * (L₁.card : ℝ) ≤ (1 / 540000 : ℝ) * (L₁'.card : ℝ) := by
      linarith
    have hrpow_nn : 0 ≤ q ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hq_pos.le _
    have hL₁_nn : 0 ≤ (1 / 2000000 : ℝ) * (L₁.card : ℝ) := by positivity
    calc (1 / 2000000 : ℝ) * (L₁.card : ℝ) * q ^ ((1 : ℝ) / 3)
        ≤ (1 / 2000000 : ℝ) * (L₁.card : ℝ) * q ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (rpow_one_third_le_rpow_half hq_ge_one) hL₁_nn
      _ ≤ (1 / 540000 : ℝ) * (L₁'.card : ℝ) * q ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hcoeff hrpow_nn
      _ ≤ (P₁'.card : ℝ) := hP₁'_half
  exact hP₁'_third

/-- Explicit-constant form of the planebrush line-union bound: if $q > 600$ and $\mathcal{L}$
is a plany set of at most $4q^3$ lines in $\mathbb{F}_q^n$ with at most $2q$ lines in any
$2$-plane and at most $3q^2$ lines in any $3$-plane, then
$\left|\bigcup_{l \in \mathcal{L}} l\right| \ge \frac{1}{2000000} |\mathcal{L}| q^{1/3}$. -/
theorem planebrush_lines_bound_explicit {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F) (L : Finset (AffineSubspace F (Fin n → F)))
    (hplany : IsPlanyLines L) (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hplane : ∀ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤ 2 * Fintype.card F)
    (hthree : ∀ V : AffineSubspace F (Fin n → F), V.IsFlatOfDim 3 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V}).ncard ≤ 3 * Fintype.card F ^ 2)
    (hL : L.card ≤ 4 * Fintype.card F ^ 3) :
    (1 / 2000000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) ≤
      ((lineUnion L).card : ℝ) := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ L : Finset (AffineSubspace F (Fin n → F)),
      L.card = m →
      IsPlanyLines L →
      (∀ l ∈ L, l.IsFlatOfDim 1) →
      (∀ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 →
        ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤ 2 * Fintype.card F) →
      (∀ V : AffineSubspace F (Fin n → F), V.IsFlatOfDim 3 →
        ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V}).ncard ≤ 3 * Fintype.card F ^ 2) →
      L.card ≤ 4 * Fintype.card F ^ 3 →
      (1 / 2000000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) ≤
        ((lineUnion L).card : ℝ) from
    hmain L.card L rfl hplany hlines hplane hthree hL
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L hm hplany hlines hplane hthree hL
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · simp
    · obtain ⟨x₁, hx₁_rich, hbase⟩ := claim_planebrush_base L hLne hlines
      have hx₁_U : x₁ ∈ lineUnion L := richPoints_subset_lineUnion L hx₁_rich
      obtain ⟨l_x₁, hl_x₁, hxl_x₁⟩ := mem_lineUnion.mp hx₁_U
      obtain ⟨P, hP, hcov⟩ := (isPlanyLines_iff.mp hplany) x₁ ⟨l_x₁, hl_x₁, hxl_x₁⟩
      have hpb_ge := card_planebrushLines_ge L P x₁ hq hLne hlines hx₁_rich hcov (hplane P hP) hbase
      set q : ℝ := (Fintype.card F : ℝ)
      by_cases hthresh : (1 / 200000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 /
          ((lineUnion L).card : ℝ) ^ 2 ≤ 2 * q ^ 2
      · exact planebrush_threshold_branch hq L hLne hlines hthresh
      · have hthresh_gt : 2 * q ^ 2 < (1 / 200000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 /
            ((lineUnion L).card : ℝ) ^ 2 := lt_of_not_ge hthresh
        have hL₁ : (1 / 200000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 / ((lineUnion L).card : ℝ) ^ 2 ≤
            ((planebrushLines L P).card : ℝ) := by
          have hhalf : (1 / 100000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 / ((lineUnion L).card : ℝ) ^ 2 =
              2 * ((1 / 200000 : ℝ) * q ^ 3 * (L.card : ℝ) ^ 2 /
                ((lineUnion L).card : ℝ) ^ 2) := by ring
          linarith
        rcases planebrush_incidence_cases L P hlines with hcase1 | hcase2
        · have hS'_R : (Fintype.card F : ℝ) * ((planebrushLines L P).card : ℝ) ≤
              2 * ((lineUnion L).card : ℝ) := by
            exact_mod_cast hcase1
          exact planebrush_case_one hq L P hL hLne hlines hL₁ hS'_R
        · have hS''_R : (Fintype.card F : ℝ) * ((planebrushLines L P).card : ℝ) ≤
              2 * ∑ l ∈ planebrushLines L P,
                (flatPointCount (planebrushMultiPoints L P) l : ℝ) := by
            exact_mod_cast hcase2
          have hP₁' := planebrush_case_two_multipoints hq L P hP hlines hplane hthree hS''_R
          let L₁ := planebrushLines L P
          let P₁' := planebrushMultiPoints L P
          let Lc := planebrushComplLines L P
          have hL₁_ne : L₁.Nonempty := planebrushLines_nonempty hx₁_U hcov
          have hcard_add : L₁.card + Lc.card = L.card := card_planebrushLines_add_compl L P
          have hLc_lt : Lc.card < m := by
            have hpos : 0 < L₁.card := hL₁_ne.card_pos
            omega
          have hLc_sub : Lc ⊆ L := planebrushComplLines_subset L P
          have hLc_fin : (L : Set (AffineSubspace F (Fin n → F))).Finite := L.finite_toSet
          have hIH := ih Lc.card hLc_lt Lc rfl (hplany.subset hLc_sub)
            (fun l hl ↦ hlines l (hLc_sub hl))
            (fun R hR ↦ (Set.ncard_le_ncard
              (s := {l ∈ (Lc : Set (AffineSubspace F (Fin n → F))) | l ≤ R})
              (t := {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ R})
              (fun _ hl ↦ ⟨hLc_sub hl.1, hl.2⟩)
              (hLc_fin.subset fun _ h ↦ h.1)).trans (hplane R hR))
            (fun V hV ↦ (Set.ncard_le_ncard
              (s := {l ∈ (Lc : Set (AffineSubspace F (Fin n → F))) | l ≤ V})
              (t := {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V})
              (fun _ hl ↦ ⟨hLc_sub hl.1, hl.2⟩)
              (hLc_fin.subset fun _ h ↦ h.1)).trans (hthree V hV))
            ((Finset.card_le_card hLc_sub).trans hL)
          have hsep : (P₁'.card : ℝ) + ((lineUnion Lc).card : ℝ) ≤ ((lineUnion L).card : ℝ) := by
            exact_mod_cast card_planebrushMultiPoints_add_compl_le L P hplany hlines
          have hL_cast : (L.card : ℝ) = (L₁.card : ℝ) + (Lc.card : ℝ) := by
            exact_mod_cast hcard_add.symm
          calc (1 / 2000000 : ℝ) * (L.card : ℝ) * q ^ ((1 : ℝ) / 3)
              = (1 / 2000000 : ℝ) * (L₁.card : ℝ) * q ^ ((1 : ℝ) / 3) +
                  (1 / 2000000 : ℝ) * (Lc.card : ℝ) * q ^ ((1 : ℝ) / 3) := by
                rw [hL_cast]; ring
            _ ≤ (P₁'.card : ℝ) + ((lineUnion Lc).card : ℝ) := add_le_add hP₁' hIH
            _ ≤ ((lineUnion L).card : ℝ) := hsep

/-- **Planebrush line-union bound**: there exists $C > 0$ such that for any finite field
$\mathbb{F}_q$ with $q > 600$ and any plany set $\mathcal{L}$ of at most $4q^3$ lines in
$\mathbb{F}_q^n$ having at most $2q$ lines in any $2$-plane and at most $3q^2$ lines in any
$3$-plane, $\left|\bigcup_{l \in \mathcal{L}} l\right| \ge C |\mathcal{L}| q^{1/3}$. -/
theorem planebrush_lines_bound {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F] (L : Finset (AffineSubspace F (Fin n → F))),
        600 < Fintype.card F →
        IsPlanyLines L →
        (∀ l ∈ L, l.IsFlatOfDim 1) →
        (∀ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 →
          ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤
            2 * Fintype.card F) →
        (∀ V : AffineSubspace F (Fin n → F), V.IsFlatOfDim 3 →
          ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V}).ncard ≤
            3 * Fintype.card F ^ 2) →
        L.card ≤ 4 * Fintype.card F ^ 3 →
        C * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) ≤ ((lineUnion L).card : ℝ) :=
  ⟨1 / 2000000, by norm_num, fun L hq hplany hlines hplane hthree hL ↦
    planebrush_lines_bound_explicit hq L hplany hlines hplane hthree hL⟩

/-- **Planebrush line-union bound for distinct-direction families in dimension $n \le 4$**: if
$n \le 4$, $q > 600$, and $\mathcal{L}$ is a plany set of lines in $\mathbb{F}_q^n$ with pairwise
distinct directions, then $\left|\bigcup_{l \in \mathcal{L}} l\right| \ge C |\mathcal{L}| q^{1/3}$.
-/
theorem planebrush_lines_bound_of_distinct_directions {n : ℕ} (hn : n ≤ 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F] (L : Finset (AffineSubspace F (Fin n → F))),
        600 < Fintype.card F →
        IsPlanyLines L →
        (∀ l ∈ L, l.IsFlatOfDim 1) →
        (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.direction = l₂.direction → l₁ = l₂) →
        C * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) ≤ ((lineUnion L).card : ℝ) := by
  refine ⟨1 / 2000000, by norm_num, ?_⟩
  intro F _ _ L hq hplany hlines huniq
  have hplane : ∀ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤
        2 * Fintype.card F := fun _ hP ↦
    ncard_le_two_flat_of_distinct_directions L hlines huniq hP
  have hthree : ∀ V : AffineSubspace F (Fin n → F), V.IsFlatOfDim 3 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ V}).ncard ≤
        3 * Fintype.card F ^ 2 := fun _ hV ↦
    ncard_le_three_flat_of_distinct_directions L hlines huniq hV
  have hL_le_proj := card_le_natCard_projectivization_of_distinct_directions L hlines huniq
  rw [natCard_projectivization_fin] at hL_le_proj
  have hsum_le : ∑ i ∈ Finset.range n, Fintype.card F ^ i ≤
      ∑ i ∈ Finset.range 4, Fintype.card F ^ i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hn)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum_le
  simp only [pow_zero, pow_one] at hsum_le
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hL_le : L.card ≤ 4 * Fintype.card F ^ 3 := by nlinarith
  exact planebrush_lines_bound_explicit hq L hplany hlines hplane hthree hL_le

/-- **Planebrush bound for plany Kakeya sets in $\mathbb{F}_q^4$**: there exists $C > 0$ such that
for any finite field $\mathbb{F}_q$ with $q > 600$ and any plany Kakeya set
$K \subseteq \mathbb{F}_q^4$, $|K| \ge C q^{10/3}$. -/
theorem planebrush_plany_kakeya_four_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F],
        600 < Fintype.card F →
        ∀ K : Finset (Fin 4 → F),
          IsPlanyKakeya (K : Set (Fin 4 → F)) →
          C * (Fintype.card F : ℝ) ^ ((10 : ℝ) / 3) ≤ (K.card : ℝ) := by
  refine ⟨1 / 2000000, by norm_num, ?_⟩
  intro F _ _ hq K hK
  obtain ⟨L, hplany, hlines, huniq, hcard, hsub⟩ := exists_plany_kakeya_lines_of_isPlanyKakeya hK
  rw [natCard_projectivization_four] at hcard
  have hL_le : L.card ≤ 4 * Fintype.card F ^ 3 := by nlinarith
  have hplane : ∀ P : AffineSubspace F (Fin 4 → F), P.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin 4 → F))) | l ≤ P}).ncard ≤
        2 * Fintype.card F := fun _ hP ↦
    ncard_le_two_flat_of_distinct_directions L hlines huniq hP
  have hthree : ∀ V : AffineSubspace F (Fin 4 → F), V.IsFlatOfDim 3 →
      ({l ∈ (L : Set (AffineSubspace F (Fin 4 → F))) | l ≤ V}).ncard ≤
        3 * Fintype.card F ^ 2 := fun _ hV ↦
    ncard_le_three_flat_of_distinct_directions L hlines huniq hV
  have hbound := planebrush_lines_bound_explicit hq L hplany hlines hplane hthree hL_le
  have hK_card : ((lineUnion L).card : ℝ) ≤ (K.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hL_ge : (Fintype.card F : ℝ) ^ 3 ≤ (L.card : ℝ) := by
    rw [hcard]
    push_cast
    nlinarith
  have hrpow : (Fintype.card F : ℝ) ^ ((10 : ℝ) / 3) =
      (Fintype.card F : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) := by
    have hsplit : ((10 : ℝ) / 3) = (3 : ℝ) + ((1 : ℝ) / 3) := by norm_num
    rw [hsplit, Real.rpow_add hq_pos]
    norm_cast
  have hrpow_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hq_pos.le _
  rw [hrpow]
  have hmul : (1 / 2000000 : ℝ) * ((Fintype.card F : ℝ) ^ 3 *
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3)) ≤
      (1 / 2000000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (1 / 2000000 : ℝ) * (Fintype.card F : ℝ) ^ 3 ≤ (1 / 2000000 : ℝ) * (L.card : ℝ) :=
      mul_le_mul_of_nonneg_left hL_ge (by norm_num)
    calc (1 / 2000000 : ℝ) * ((Fintype.card F : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3))
        = ((1 / 2000000 : ℝ) * (Fintype.card F : ℝ) ^ 3) *
            (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) := by ring
      _ ≤ ((1 / 2000000 : ℝ) * (L.card : ℝ)) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right h1 hrpow_nn
      _ = (1 / 2000000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 3) := by ring
  exact hmul.trans (hbound.trans hK_card)

end PlanebrushProof

end Papers.arxiv_2507_09605
