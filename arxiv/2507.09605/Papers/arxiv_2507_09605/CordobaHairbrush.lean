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

public import Papers.arxiv_2507_09605.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Córdoba and Hairbrush Estimates in Finite-Field Affine Spaces

This module formalizes Córdoba's union-of-lines bound (`cordlemma`, `cordprop'`, `cordprop`) and
Wolff's hairbrush argument (`hbprop0'`, `hbprop0`) over finite fields $\mathbb{F}_q$ with
$q > 600$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_09605.cordoba_union_card_ge`,
  `Papers.arxiv_2507_09605.cordoba_union_card_ge_of_min_card`: Córdoba's inclusion–exclusion
  lower bound on unions of finite sets with pairwise intersections of size at most $1$
  (`cordlemma`).
- `Papers.arxiv_2507_09605.cordoba_dense_lines_bound_explicit`,
  `Papers.arxiv_2507_09605.cordoba_dense_lines_bound`: Córdoba's dense-line estimate
  `|X| ≥ (1 / 540000) |L| q` (`cordprop'`).
- `Papers.arxiv_2507_09605.cordoba_lines_bound_explicit`,
  `Papers.arxiv_2507_09605.cordoba_lines_bound`,
  `Papers.arxiv_2507_09605.cordoba_kakeya_bound`: Córdoba's line-union and Kakeya bounds in
  $\mathbb{F}_q^n$ for $n \ge 2$ (`cordprop`).
- `Papers.arxiv_2507_09605.hairbrush_dense_lines_bound_explicit`,
  `Papers.arxiv_2507_09605.hairbrush_dense_lines_bound`: Wolff's hairbrush dense-line estimate
  `|X| ≥ (1 / 360000) |L| q^{1/2}` (`hbprop0'`).
- `Papers.arxiv_2507_09605.hairbrush_lines_bound_explicit`,
  `Papers.arxiv_2507_09605.hairbrush_lines_bound`,
  `Papers.arxiv_2507_09605.hairbrush_kakeya_three_bound`: Wolff's hairbrush line-union bound and
  $\mathbb{F}_q^3$ Kakeya bound `|K| ≳ q^{5/2}` (`hbprop0`).

## Source correspondence

- `2025-07-12-planebrush.tex`:
  - Section 2, Proposition `\ref{cordprop}` (lines 138–145): `cordoba_lines_bound`,
    `cordoba_kakeya_bound`.
  - Section 2, Proposition `\ref{hbprop0}` (lines 153–159): `hairbrush_lines_bound`,
    `hairbrush_kakeya_three_bound`.
  - Section 3, Lemma `\ref{cordlemma}` (lines 194–221): `cordoba_union_card_ge`,
    `cordoba_union_card_ge_of_min_card`.
  - Section 3, Proposition `\ref{cordprop}'` (lines 224–229): `cordoba_dense_lines_bound_explicit`,
    `cordoba_dense_lines_bound`.
  - Section 4, Proposition `\ref{hbprop0}'` (lines 242–299):
    `hairbrush_dense_lines_bound_explicit`, `hairbrush_dense_lines_bound` (reading `X'` in line 243
    as `X` per lines 266 and 490).

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2507_09605

open AffineSubspace

section CordobaLemma

/-- **Córdoba's intersection lemma**: if finite sets $A_0, \dots, A_{N-1}$ satisfy
$|A_i \cap A_j| \le 1$ for all $i \ne j$, then
$\left|\bigcup_{i=0}^{N-1} A_i\right| \ge \sum_{i=0}^{N-1} |A_i| - \frac{N(N-1)}{2}$. -/
theorem cordoba_union_card_ge {α : Type*} [DecidableEq α] {N : ℕ} (A : Fin N → Finset α)
    (hinter : ∀ i j : Fin N, i ≠ j → (A i ∩ A j).card ≤ 1) :
    (∑ i : Fin N, ((A i).card : ℝ)) - (N : ℝ) * ((N : ℝ) - 1) / 2 ≤
      ((Finset.univ.biUnion A).card : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let A' : Fin N → Finset α := fun i ↦ A i.castSucc
    have hinter' : ∀ i j : Fin N, i ≠ j → (A' i ∩ A' j).card ≤ 1 := fun i j hij ↦
      hinter i.castSucc j.castSucc ((Fin.castSucc_injective N).ne hij)
    have hIH := ih A' hinter'
    set U : Finset α := Finset.univ.biUnion A'
    set B : Finset α := A (Fin.last N)
    have hunion : Finset.univ.biUnion A = U ∪ B := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, U, B, A']
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun h ↦ Or.inr h) (fun j h ↦ Or.inl ⟨j, h⟩) i hi
      · rintro (⟨j, hj⟩ | hB)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last N, hB⟩
    have hinter_eq : U ∩ B = Finset.univ.biUnion (fun i : Fin N ↦ A' i ∩ B) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, U]
      exact ⟨fun ⟨⟨i, hi⟩, hB⟩ ↦ ⟨i, hi, hB⟩, fun ⟨i, hi, hB⟩ ↦ ⟨⟨i, hi⟩, hB⟩⟩
    have hinter_le_nat : (U ∩ B).card ≤ N := by
      rw [hinter_eq]
      calc (Finset.univ.biUnion (fun i : Fin N ↦ A' i ∩ B)).card
          ≤ ∑ i : Fin N, (A' i ∩ B).card := Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin N, 1 := Finset.sum_le_sum fun i _ ↦
            hinter i.castSucc (Fin.last N) (Fin.castSucc_lt_last i).ne
        _ = N := by simp
    have hadd_nat : (U ∪ B).card + (U ∩ B).card = U.card + B.card :=
      Finset.card_union_add_card_inter U B
    have hstep : (U.card : ℝ) + (B.card : ℝ) - (N : ℝ) ≤ ((U ∪ B).card : ℝ) := by
      have h1 : ((U ∪ B).card : ℝ) + ((U ∩ B).card : ℝ) = (U.card : ℝ) + (B.card : ℝ) := by
        exact_mod_cast hadd_nat
      have h2 : ((U ∩ B).card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hinter_le_nat
      linarith
    have hsum : ∑ i : Fin (N + 1), ((A i).card : ℝ) =
        (∑ i : Fin N, ((A' i).card : ℝ)) + (B.card : ℝ) :=
      Fin.sum_univ_castSucc (fun i ↦ ((A i).card : ℝ))
    have hN : ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) - 1) / 2 =
        (N : ℝ) * ((N : ℝ) - 1) / 2 + (N : ℝ) := by
      push_cast
      ring
    rw [hunion, hsum, hN]
    linarith

/-- **Córdoba's intersection lemma (minimum-size form)**: if $|A_i \cap A_j| \le 1$ for $i \ne j$,
$C \ge 1$, and $|A_i| \ge C N$ for every $i$, then
$\left|\bigcup_{i=0}^{N-1} A_i\right| \ge \left(1 - (2C)^{-1}\right) \sum_{i=0}^{N-1} |A_i|$. -/
theorem cordoba_union_card_ge_of_min_card {α : Type*} [DecidableEq α] {N : ℕ}
    (A : Fin N → Finset α) {C : ℝ} (hC : 1 ≤ C)
    (hmin : ∀ i : Fin N, C * (N : ℝ) ≤ ((A i).card : ℝ))
    (hinter : ∀ i j : Fin N, i ≠ j → (A i ∩ A j).card ≤ 1) :
    (1 - (2 * C)⁻¹) * ∑ i : Fin N, ((A i).card : ℝ) ≤ ((Finset.univ.biUnion A).card : ℝ) := by
  have hbase := cordoba_union_card_ge A hinter
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hsum_min : C * (N : ℝ) ^ 2 ≤ ∑ i : Fin N, ((A i).card : ℝ) := by
    have h1 : ∑ _i : Fin N, C * (N : ℝ) ≤ ∑ i : Fin N, ((A i).card : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hmin i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith
  have hN_sq : (N : ℝ) * ((N : ℝ) - 1) / 2 ≤ (N : ℝ) ^ 2 / 2 := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have herr : (N : ℝ) * ((N : ℝ) - 1) / 2 ≤ (2 * C)⁻¹ * ∑ i : Fin N, ((A i).card : ℝ) := by
    have h2 : (N : ℝ) ^ 2 / 2 ≤ (2 * C)⁻¹ * (C * (N : ℝ) ^ 2) := by
      have heq : (2 * C)⁻¹ * (C * (N : ℝ) ^ 2) = (N : ℝ) ^ 2 / 2 := by
        field_simp [hCpos.ne']
      rw [heq]
    have h3 : (2 * C)⁻¹ * (C * (N : ℝ) ^ 2) ≤ (2 * C)⁻¹ * ∑ i : Fin N, ((A i).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_min (by positivity)
    exact hN_sq.trans (h2.trans h3)
  linarith

end CordobaLemma

section CordobaAndHairbrush

section CordobaBounds

/-- Explicit-constant form of Córdoba's dense-line estimate: if $q > 600$, $\mathcal{L}$ is a
set of at most $2q$ lines in $\mathbb{F}_q^n$, and $X \subseteq \mathbb{F}_q^n$ meets each line
in at least $q / 300$ points, then $|X| \ge \frac{1}{540000} |\mathcal{L}| q$. -/
theorem cordoba_dense_lines_bound_explicit {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F)
    (L : Finset (AffineSubspace F (Fin n → F))) (X : Finset (Fin n → F))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1) (hL : L.card ≤ 2 * Fintype.card F)
    (hdense : ∀ l ∈ L, (Fintype.card F : ℝ) / 300 ≤ (flatPointCount X l : ℝ)) :
    (1 / 540000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ≤ (X.card : ℝ) := by
  classical
  set q : ℕ := Fintype.card F
  rcases Nat.eq_zero_or_pos L.card with hL0 | _hLpos
  · simp [hL0]
  · set N : ℕ := min L.card (q / 300)
    obtain ⟨L', hL'sub, hL'card⟩ := Finset.exists_subset_card_eq (Nat.min_le_left L.card (q / 300))
    let e : L' ≃ Fin N := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL'card])
    let l : Fin N → AffineSubspace F (Fin n → F) := fun i ↦ (e.symm i).1
    let A : Fin N → Finset (Fin n → F) := fun i ↦ flatPoints (l i) ∩ X
    have hl_mem : ∀ i : Fin N, l i ∈ L := fun i ↦ hL'sub (e.symm i).2
    have hdense' : ∀ i : Fin N, (q : ℝ) / 300 ≤ ((A i).card : ℝ) := fun i ↦ by
      simpa [A, flatPointCount_eq_card_inter] using hdense (l i) (hl_mem i)
    have hmin : ∀ i : Fin N, (1 : ℝ) * (N : ℝ) ≤ ((A i).card : ℝ) := by
      intro i
      have h1 : (N : ℝ) ≤ ((q / 300 : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      have h2 : ((q / 300 : ℕ) : ℝ) ≤ (q : ℝ) / 300 := by
        have hmul : 300 * (q / 300) ≤ q := Nat.mul_div_le q 300
        have hmulR : (300 : ℝ) * ((q / 300 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hmul
        linarith
      have h3 : (q : ℝ) / 300 ≤ ((A i).card : ℝ) := hdense' i
      linarith
    have hinter : ∀ i j : Fin N, i ≠ j → (A i ∩ A j).card ≤ 1 := by
      intro i j hij
      have hne : l i ≠ l j := by
        intro heq
        apply hij
        exact e.symm.injective (Subtype.ext heq)
      have hsub : A i ∩ A j ⊆ flatPoints (l i) ∩ flatPoints (l j) := by
        intro x hx
        simp only [Finset.mem_inter, A] at hx ⊢
        exact ⟨hx.1.1, hx.2.1⟩
      exact (Finset.card_le_card hsub).trans
        (card_flatPoints_inter_le_one (hlines (l i) (hl_mem i)) (hlines (l j) (hl_mem j)) hne)
    have hcord := cordoba_union_card_ge_of_min_card A (le_refl (1 : ℝ)) hmin hinter
    have hunion_sub : Finset.univ.biUnion A ⊆ X := by
      intro x hx
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hxi).2
    have hunion_le : ((Finset.univ.biUnion A).card : ℝ) ≤ (X.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hunion_sub)
    have hsum_A : (N : ℝ) * ((q : ℝ) / 300) ≤ ∑ i : Fin N, ((A i).card : ℝ) := by
      have h1 : ∑ _i : Fin N, (q : ℝ) / 300 ≤ ∑ i : Fin N, ((A i).card : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hdense' i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hNX : (N : ℝ) * (q : ℝ) / 600 ≤ (X.card : ℝ) := by
      have hcoeff : (1 - (2 * (1 : ℝ))⁻¹) = (1 / 2 : ℝ) := by norm_num
      rw [hcoeff] at hcord
      linarith
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hL_nn : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg L.card
    rcases le_or_gt L.card (q / 300) with hle | hlt
    · have hN_eq : (N : ℝ) = (L.card : ℝ) := by simp [N, Nat.min_eq_left hle]
      rw [hN_eq] at hNX
      nlinarith
    · have hN_eq : (N : ℝ) = ((q / 300 : ℕ) : ℝ) := by simp [N, Nat.min_eq_right hlt.le]
      have hdiv_mod := Nat.div_add_mod q 300
      have hmod : q % 300 < 300 := Nat.mod_lt q (by norm_num)
      have hq_le_nat : q ≤ 450 * (q / 300) := by omega
      have hq_le : (q : ℝ) ≤ 450 * (N : ℝ) := by
        rw [hN_eq]
        exact_mod_cast hq_le_nat
      have hL_le : (L.card : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast hL
      have hprod : (L.card : ℝ) * (q : ℝ) ≤ 900 * (N : ℝ) * (q : ℝ) := by
        calc (L.card : ℝ) * (q : ℝ)
            ≤ (2 * (q : ℝ)) * (q : ℝ) := mul_le_mul_of_nonneg_right hL_le hq_nn
          _ ≤ (2 * (450 * (N : ℝ))) * (q : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hq_nn
          _ = 900 * (N : ℝ) * (q : ℝ) := by ring
      linarith

/-- **Córdoba's dense-line estimate**: there exists an absolute constant $C > 0$ such that for any
finite field $\mathbb{F}_q$ with $q > 600$, any collection $\mathcal{L}$ of at most $2q$ lines in
$\mathbb{F}_q^n$, and any $X \subseteq \mathbb{F}_q^n$ with $|l \cap X| \ge q / 300$ for all
$l \in \mathcal{L}$, we have $|X| \ge C |\mathcal{L}| q$. -/
theorem cordoba_dense_lines_bound {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F]
        (L : Finset (AffineSubspace F (Fin n → F))) (X : Finset (Fin n → F)),
        600 < Fintype.card F →
        (∀ l ∈ L, l.IsFlatOfDim 1) →
        L.card ≤ 2 * Fintype.card F →
        (∀ l ∈ L, (Fintype.card F : ℝ) / 300 ≤ (flatPointCount X l : ℝ)) →
        C * (L.card : ℝ) * (Fintype.card F : ℝ) ≤ (X.card : ℝ) :=
  ⟨1 / 540000, by norm_num, fun L X hq hlines hL hdense ↦
    cordoba_dense_lines_bound_explicit hq L X hlines hL hdense⟩

/-- Explicit-constant form of Córdoba's line-union bound: if $q > 600$ and $\mathcal{L}$ is a
set of at most $2q$ lines in $\mathbb{F}_q^n$, then
$\left|\bigcup_{l \in \mathcal{L}} l\right| \ge \frac{1}{540000} |\mathcal{L}| q$. -/
theorem cordoba_lines_bound_explicit {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F) (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1) (hL : L.card ≤ 2 * Fintype.card F) :
    (1 / 540000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ≤ ((lineUnion L).card : ℝ) := by
  classical
  refine cordoba_dense_lines_bound_explicit hq L (lineUnion L) hlines hL fun l hl ↦ ?_
  rw [flatPointCount_eq_card_inter]
  have hinter : flatPoints l ∩ lineUnion L = flatPoints l :=
    Finset.inter_eq_left.mpr (flatPoints_subset_lineUnion hl)
  rw [hinter, card_flatPoints_of_isFlatOfDim (hlines l hl), pow_one]
  linarith [show (0 : ℝ) ≤ (Fintype.card F : ℝ) from Nat.cast_nonneg _]

/-- **Córdoba's line-union bound**: there exists $C > 0$ such that for any finite field
$\mathbb{F}_q$ with $q > 600$ and any set $\mathcal{L}$ of at most $2q$ lines in $\mathbb{F}_q^n$,
$\left|\bigcup_{l \in \mathcal{L}} l\right| \ge C |\mathcal{L}| q$. -/
theorem cordoba_lines_bound {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F] (L : Finset (AffineSubspace F (Fin n → F))),
        600 < Fintype.card F →
        (∀ l ∈ L, l.IsFlatOfDim 1) →
        L.card ≤ 2 * Fintype.card F →
        C * (L.card : ℝ) * (Fintype.card F : ℝ) ≤ ((lineUnion L).card : ℝ) :=
  ⟨1 / 540000, by norm_num, fun L hq hlines hL ↦
    cordoba_lines_bound_explicit hq L hlines hL⟩

/-- **Córdoba's Kakeya bound**: for $n \ge 2$, there exists $C > 0$ such that for any finite
field $\mathbb{F}_q$ with $q > 600$ and any Kakeya set $K \subseteq \mathbb{F}_q^n$,
$|K| \ge C q^2$. -/
theorem cordoba_kakeya_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F],
        600 < Fintype.card F →
        ∀ K : Finset (Fin n → F),
          IsKakeyaSet (K : Set (Fin n → F)) →
          C * (Fintype.card F : ℝ) ^ 2 ≤ (K.card : ℝ) := by
  refine ⟨1 / 540000, by norm_num, ?_⟩
  intro F _ _ hq K hK
  obtain ⟨L₀, hlines₀, _, hcard₀, hsub₀⟩ := exists_kakeya_lines_of_isKakeyaSet hK
  have hle_proj : Fintype.card F + 1 ≤ L₀.card := by
    rw [hcard₀]
    exact card_add_one_le_natCard_projectivization hn
  obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq hle_proj
  have hL_le : L.card ≤ 2 * Fintype.card F := by omega
  have hbound := cordoba_lines_bound_explicit hq L (fun l hl ↦ hlines₀ l (hLsub hl)) hL_le
  have hK_card : ((lineUnion L).card : ℝ) ≤ (K.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card ((lineUnion_mono hLsub).trans hsub₀))
  have hL_ge : (Fintype.card F : ℝ) ≤ (L.card : ℝ) := by
    rw [hLcard]
    push_cast
    linarith
  have hq_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.cast_nonneg _
  nlinarith

end CordobaBounds

section HairbrushBounds

private lemma card_flatPoints_sdiff_ge {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l₁ l₂ : AffineSubspace F (Fin n → F)} (h₁ : l₁.IsFlatOfDim 1) (h₂ : l₂.IsFlatOfDim 1)
    (hne : l₁ ≠ l₂) (X : Finset (Fin n → F)) :
    ((flatPoints l₁ ∩ X).card : ℝ) - 1 ≤ (((flatPoints l₁ ∩ X) \ flatPoints l₂).card : ℝ) := by
  set S := flatPoints l₁ ∩ X
  have hpart : (S \ flatPoints l₂).card + (S ∩ flatPoints l₂).card = S.card :=
    Finset.card_sdiff_add_card_inter S (flatPoints l₂)
  have hinter_le : (S ∩ flatPoints l₂).card ≤ 1 := by
    have hsub : S ∩ flatPoints l₂ ⊆ flatPoints l₁ ∩ flatPoints l₂ := by
      intro x hx
      simp only [Finset.mem_inter, S] at hx ⊢
      exact ⟨hx.1.1, hx.2⟩
    exact (Finset.card_le_card hsub).trans (card_flatPoints_inter_le_one h₁ h₂ hne)
  have h1 : ((S \ flatPoints l₂).card : ℝ) + ((S ∩ flatPoints l₂).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hpart
  have h2 : ((S ∩ flatPoints l₂).card : ℝ) ≤ 1 := by exact_mod_cast hinter_le
  linarith

private lemma exists_stem_incident_lines {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [DecidableEq (AffineSubspace F (Fin n → F))]
    (L : Finset (AffineSubspace F (Fin n → F))) (X : Finset (Fin n → F))
    (hLne : L.Nonempty) (hXne : X.Nonempty) (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hdense : ∀ l ∈ L, (Fintype.card F : ℝ) / 200 ≤ ((flatPoints l ∩ X).card : ℝ))
    [∀ l₀ : AffineSubspace F (Fin n → F),
      DecidablePred fun l' : AffineSubspace F (Fin n → F) ↦ ∃ p ∈ X, p ∈ l₀ ∧ p ∈ l'] :
    ∃ l₀ ∈ L,
      (1 / 200 ^ 2 : ℝ) * (Fintype.card F : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ) -
        (Fintype.card F : ℝ) ≤
        (((L.erase l₀).filter (fun l' ↦ ∃ p ∈ X, p ∈ l₀ ∧ p ∈ l')).card : ℝ) := by
  classical
  set q : ℕ := Fintype.card F
  let μ : (Fin n → F) → ℕ := fun p ↦ (L.filter (fun l ↦ p ∈ l)).card
  let deg : AffineSubspace F (Fin n → F) → ℕ :=
    fun l ↦ ∑ l' ∈ L, (flatPoints l ∩ flatPoints l' ∩ X).card
  let T := (L ×ˢ (L ×ˢ X)).filter (fun t ↦ t.2.2 ∈ t.1 ∧ t.2.2 ∈ t.2.1)
  have hT_card_sum :
      T.card = ∑ l ∈ L, ∑ l' ∈ L, ∑ p ∈ X, if p ∈ l ∧ p ∈ l' then 1 else 0 := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_product]
  have hT_eq_sq : T.card = ∑ p ∈ X, μ p ^ 2 := by
    rw [hT_card_sum]
    calc ∑ l ∈ L, ∑ l' ∈ L, ∑ p ∈ X, (if p ∈ l ∧ p ∈ l' then 1 else 0)
        = ∑ l ∈ L, ∑ p ∈ X, ∑ l' ∈ L, (if p ∈ l ∧ p ∈ l' then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ X, ∑ l ∈ L, ∑ l' ∈ L, (if p ∈ l ∧ p ∈ l' then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ X, μ p ^ 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hμ : μ p = ∑ l ∈ L, if p ∈ l then 1 else 0 := Finset.card_filter _ _
          rw [sq, hμ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l' _ ↦ ?_
          by_cases h1 : p ∈ l <;> by_cases h2 : p ∈ l' <;> simp [h1, h2]
  have hT_eq_deg : T.card = ∑ l ∈ L, deg l := by
    rw [hT_card_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [← Finset.card_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter, mem_flatPoints]
    tauto
  have hsum_μ : ∑ p ∈ X, μ p = ∑ l ∈ L, (flatPoints l ∩ X).card := by
    calc ∑ p ∈ X, μ p
        = ∑ p ∈ X, ∑ l ∈ L, (if p ∈ l then 1 else 0) :=
          Finset.sum_congr rfl fun p _ ↦ Finset.card_filter _ _
      _ = ∑ l ∈ L, ∑ p ∈ X, (if p ∈ l then 1 else 0) := Finset.sum_comm
      _ = ∑ l ∈ L, (flatPoints l ∩ X).card := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_inter, mem_flatPoints]
          exact and_comm
  have hsum_μ_ge : (L.card : ℝ) * ((q : ℝ) / 200) ≤ ∑ p ∈ X, (μ p : ℝ) := by
    have h1 : (∑ l ∈ L, (q : ℝ) / 200) ≤ ∑ l ∈ L, ((flatPoints l ∩ X).card : ℝ) :=
      Finset.sum_le_sum fun l hl ↦ hdense l hl
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have hcast : (∑ p ∈ X, (μ p : ℝ)) = ∑ l ∈ L, ((flatPoints l ∩ X).card : ℝ) := by
      exact_mod_cast hsum_μ
    rwa [hcast]
  have hCS : (∑ p ∈ X, (μ p : ℝ)) ^ 2 ≤ (X.card : ℝ) * (T.card : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq X (fun _ ↦ (1 : ℝ)) (fun p ↦ (μ p : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have hTcast : (∑ p ∈ X, (μ p : ℝ) ^ 2) = (T.card : ℝ) := by exact_mod_cast hT_eq_sq.symm
    rwa [hTcast] at h
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hLne.card_pos
  have hT_ge : (1 / 200 ^ 2 : ℝ) * (q : ℝ) ^ 2 * (L.card : ℝ) ^ 2 / (X.card : ℝ) ≤
      (T.card : ℝ) := by
    have hsq : (1 / 200 ^ 2 : ℝ) * (q : ℝ) ^ 2 * (L.card : ℝ) ^ 2 ≤ (∑ p ∈ X, (μ p : ℝ)) ^ 2 := by
      have hnn : 0 ≤ (L.card : ℝ) * ((q : ℝ) / 200) := by positivity
      calc (1 / 200 ^ 2 : ℝ) * (q : ℝ) ^ 2 * (L.card : ℝ) ^ 2
          = ((L.card : ℝ) * ((q : ℝ) / 200)) ^ 2 := by ring
        _ ≤ (∑ p ∈ X, (μ p : ℝ)) ^ 2 := pow_le_pow_left₀ hnn hsum_μ_ge 2
    rw [div_le_iff₀ hXpos]
    linarith
  obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image L deg hLne
  refine ⟨l₀, hl₀, ?_⟩
  have hT_le : T.card ≤ L.card * deg l₀ := by
    rw [hT_eq_deg]
    calc ∑ l ∈ L, deg l ≤ ∑ _l ∈ L, deg l₀ := Finset.sum_le_sum fun l hl ↦ hmax l hl
      _ = L.card * deg l₀ := by simp
  let H := (L.erase l₀).filter (fun l' ↦ ∃ p ∈ X, p ∈ l₀ ∧ p ∈ l')
  have hdeg_le : deg l₀ ≤ q + H.card := by
    dsimp [deg]
    rw [← Finset.add_sum_erase L _ hl₀]
    have hself : (flatPoints l₀ ∩ flatPoints l₀ ∩ X).card ≤ q := by
      have hsub : flatPoints l₀ ∩ flatPoints l₀ ∩ X ⊆ flatPoints l₀ := by
        intro x hx
        exact (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
      have hle := Finset.card_le_card hsub
      rwa [card_flatPoints_of_isFlatOfDim (hlines l₀ hl₀), pow_one] at hle
    have hoff : ∑ l' ∈ L.erase l₀, (flatPoints l₀ ∩ flatPoints l' ∩ X).card ≤ H.card := by
      have hterm : ∀ l' ∈ L.erase l₀,
          (flatPoints l₀ ∩ flatPoints l' ∩ X).card ≤ (if l' ∈ H then 1 else 0) := by
        intro l' hl'
        have hne : l₀ ≠ l' := (Finset.ne_of_mem_erase hl').symm
        by_cases hmem : l' ∈ H
        · simp only [hmem, ↓reduceIte]
          have hsub : flatPoints l₀ ∩ flatPoints l' ∩ X ⊆ flatPoints l₀ ∩ flatPoints l' :=
            Finset.inter_subset_left
          exact (Finset.card_le_card hsub).trans (card_flatPoints_inter_le_one
            (hlines l₀ hl₀) (hlines l' (Finset.mem_of_mem_erase hl')) hne)
        · simp only [hmem, ↓reduceIte, Nat.le_zero, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          intro x hx
          simp only [Finset.mem_inter, mem_flatPoints] at hx
          exact hmem (Finset.mem_filter.mpr ⟨hl', x, hx.2, hx.1.1, hx.1.2⟩)
      calc ∑ l' ∈ L.erase l₀, (flatPoints l₀ ∩ flatPoints l' ∩ X).card
          ≤ ∑ l' ∈ L.erase l₀, (if l' ∈ H then 1 else 0) := Finset.sum_le_sum hterm
        _ = H.card := by
            rw [← Finset.card_filter]
            congr 1
            ext l'
            simp only [Finset.mem_filter, H]
            tauto
    exact add_le_add hself hoff
  have hT_le_R : (T.card : ℝ) ≤ (L.card : ℝ) * ((q : ℝ) + (H.card : ℝ)) := by
    have h1 : (T.card : ℝ) ≤ (L.card : ℝ) * (deg l₀ : ℝ) := by exact_mod_cast hT_le
    have h2 : (deg l₀ : ℝ) ≤ (q : ℝ) + (H.card : ℝ) := by exact_mod_cast hdeg_le
    nlinarith
  have hdivL : (1 / 200 ^ 2 : ℝ) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ) ≤
      (q : ℝ) + (H.card : ℝ) := by
    have hmulL : (1 / 200 ^ 2 : ℝ) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ) * (L.card : ℝ) ≤
        ((q : ℝ) + (H.card : ℝ)) * (L.card : ℝ) := by
      calc (1 / 200 ^ 2 : ℝ) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ) * (L.card : ℝ)
          = (1 / 200 ^ 2 : ℝ) * (q : ℝ) ^ 2 * (L.card : ℝ) ^ 2 / (X.card : ℝ) := by ring
        _ ≤ (T.card : ℝ) := hT_ge
        _ ≤ (L.card : ℝ) * ((q : ℝ) + (H.card : ℝ)) := hT_le_R
        _ = ((q : ℝ) + (H.card : ℝ)) * (L.card : ℝ) := by ring
    exact le_of_mul_le_mul_right hmulL hLpos
  rw [Finset.filter_congr_decidable]
  linarith

private lemma foliation_sum_of_hairbrush {n : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [DecidableEq (AffineSubspace F (Fin n → F))]
    (L : Finset (AffineSubspace F (Fin n → F))) (X : Finset (Fin n → F))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1) {l₀ : AffineSubspace F (Fin n → F)} (hl₀ : l₀ ∈ L)
    [DecidablePred fun l' : AffineSubspace F (Fin n → F) ↦ ∃ p ∈ X, p ∈ l₀ ∧ p ∈ l']
    [∀ P : AffineSubspace F (Fin n → F), DecidablePred (· ≤ P)] :
    let H := (L.erase l₀).filter (fun l' ↦ ∃ p ∈ X, p ∈ l₀ ∧ p ∈ l')
    let Planes := (flatFinset F (Fin n → F) 2).filter (fun P ↦ l₀ ≤ P)
    H.card = ∑ P ∈ Planes, (H.filter (· ≤ P)).card ∧
      ∑ P ∈ Planes, (((X \ flatPoints l₀) ∩ flatPoints P).card) ≤ X.card := by
  classical
  intro H Planes
  have hl₀dim : l₀.IsFlatOfDim 1 := hlines l₀ hl₀
  have huniq_plane : ∀ l ∈ H, ∃! P, P ∈ Planes ∧ l ≤ P := by
    intro l hl
    have hl_erase : l ∈ L.erase l₀ := (Finset.mem_filter.mp hl).1
    have hl_L : l ∈ L := Finset.mem_of_mem_erase hl_erase
    have hne : l ≠ l₀ := Finset.ne_of_mem_erase hl_erase
    have hldim : l.IsFlatOfDim 1 := hlines l hl_L
    obtain ⟨p, _, hp₀, hpl⟩ := (Finset.mem_filter.mp hl).2
    have hdiff_nonempty : (flatPoints l \ flatPoints l₀).Nonempty := by
      rw [← Finset.card_pos]
      have hcard_l : (flatPoints l).card = Fintype.card F := by
        rw [card_flatPoints_of_isFlatOfDim hldim, pow_one]
      have hinter_le : (flatPoints l ∩ flatPoints l₀).card ≤ 1 :=
        card_flatPoints_inter_le_one hldim hl₀dim hne
      have hpart := Finset.card_sdiff_add_card_inter (flatPoints l) (flatPoints l₀)
      have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card.nat_succ_le
      omega
    obtain ⟨z, hz⟩ := hdiff_nonempty
    simp only [Finset.mem_sdiff, mem_flatPoints] at hz
    rcases hz with ⟨hzl, hzl₀⟩
    let P₀ : AffineSubspace F (Fin n → F) := affineSpan F (insert z (l₀ : Set (Fin n → F)))
    have hP₀_dim : P₀.IsFlatOfDim 2 := isFlatOfDim_affineSpan_insert hl₀dim hzl₀
    have hl₀_le_P₀ : l₀ ≤ P₀ := fun y hy ↦
      subset_affineSpan F _ (Set.mem_insert_of_mem z hy)
    have hP₀_mem : P₀ ∈ Planes := by
      simp only [Finset.mem_filter, mem_flatFinset, Planes]
      exact ⟨hP₀_dim, hl₀_le_P₀⟩
    have hl_le_P₀ : l ≤ P₀ := by
      have hpz : p ≠ z := fun hpzeq ↦ hzl₀ (hpzeq ▸ hp₀)
      have hline_eq : line[F, p, z] = l :=
        isFlatOfDim_one_eq_affineSpan_pair hldim hpl hzl hpz
      rw [← hline_eq, affineSpan_le]
      exact Set.pair_subset (hl₀_le_P₀ hp₀) (subset_affineSpan F _ (Set.mem_insert z _))
    refine ⟨P₀, ⟨hP₀_mem, hl_le_P₀⟩, ?_⟩
    rintro P ⟨hPmem, hlP⟩
    simp only [Finset.mem_filter, mem_flatFinset, Planes] at hPmem
    exact eq_affineSpan_insert_of_isFlatOfDim hl₀dim hPmem.1 hPmem.2 (hlP hzl) hzl₀
  have hH_sum : H.card = ∑ P ∈ Planes, (H.filter (· ≤ P)).card := by
    calc H.card
        = ∑ _l ∈ H, 1 := by simp
      _ = ∑ l ∈ H, ∑ P ∈ Planes, (if l ≤ P then 1 else 0) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          obtain ⟨P₀, hP₀, huniq⟩ := huniq_plane l hl
          have hfilt : Planes.filter (fun P ↦ l ≤ P) = {P₀} := by
            ext P
            simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ huniq P h, fun h ↦ h ▸ hP₀⟩
          rw [← Finset.card_filter, hfilt, Finset.card_singleton]
      _ = ∑ P ∈ Planes, ∑ l ∈ H, (if l ≤ P then 1 else 0) := Finset.sum_comm
      _ = ∑ P ∈ Planes, (H.filter (· ≤ P)).card := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [Finset.card_filter]
  have hX_sum : ∑ P ∈ Planes, (((X \ flatPoints l₀) ∩ flatPoints P).card) ≤ X.card := by
    calc ∑ P ∈ Planes, (((X \ flatPoints l₀) ∩ flatPoints P).card)
        = ∑ P ∈ Planes, ∑ x ∈ X, (if x ∉ flatPoints l₀ ∧ x ∈ flatPoints P then 1 else 0) := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter]
          tauto
      _ = ∑ x ∈ X, ∑ P ∈ Planes, (if x ∉ flatPoints l₀ ∧ x ∈ flatPoints P then 1 else 0) :=
          Finset.sum_comm
      _ ≤ ∑ _x ∈ X, 1 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [← Finset.card_filter, Finset.card_le_one]
          intro P₁ hP₁ P₂ hP₂
          simp only [Finset.mem_filter, mem_flatFinset, mem_flatPoints, Planes] at hP₁ hP₂
          by_contra hne
          have hdisj := disjoint_sdiff_of_isFlatOfDim_succ hl₀dim hP₁.1.1 hP₂.1.1
            hP₁.1.2 hP₂.1.2 hne
          exact (Set.disjoint_left.mp hdisj) ⟨hP₁.2.2, hP₁.2.1⟩ ⟨hP₂.2.2, hP₂.2.1⟩
      _ = X.card := by simp
  exact ⟨hH_sum, hX_sum⟩

/-- Explicit-constant form of Wolff's hairbrush dense-line estimate: if $q > 600$, $\mathcal{L}$
is a set of at most $3q^2$ lines in $\mathbb{F}_q^n$ with at most $2q$ lines in any $2$-plane, and
$X \subseteq \mathbb{F}_q^n$ meets each line in at least $q / 200$ points, then
$|X| \ge \frac{1}{360000} |\mathcal{L}| q^{1/2}$. -/
theorem hairbrush_dense_lines_bound_explicit {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F) (L : Finset (AffineSubspace F (Fin n → F)))
    (X : Finset (Fin n → F)) (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hplane : ∀ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤ 2 * Fintype.card F)
    (hL : L.card ≤ 3 * Fintype.card F ^ 2)
    (hdense : ∀ l ∈ L, (Fintype.card F : ℝ) / 200 ≤ (flatPointCount X l : ℝ)) :
    (1 / 360000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) ≤ (X.card : ℝ) := by
  classical
  set q : ℕ := Fintype.card F
  have hdense' : ∀ l ∈ L, (q : ℝ) / 200 ≤ ((flatPoints l ∩ X).card : ℝ) := fun l hl ↦ by
    simpa [q, flatPointCount_eq_card_inter] using hdense l hl
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · simp
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by
      have : 1 ≤ q := by omega
      exact_mod_cast this
    have hXne : X.Nonempty := by
      obtain ⟨l, hl⟩ := hLne
      have hcard_pos : (0 : ℝ) < ((flatPoints l ∩ X).card : ℝ) :=
        lt_of_lt_of_le (by positivity) (hdense' l hl)
      have hnat_pos : 0 < (flatPoints l ∩ X).card := by
        by_contra h0
        have : (flatPoints l ∩ X).card = 0 := by omega
        rw [this, Nat.cast_zero] at hcard_pos
        exact lt_irrefl 0 hcard_pos
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hnat_pos
      exact ⟨x, (Finset.mem_inter.mp hx).2⟩
    have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
    obtain ⟨l₀, hl₀, hstem⟩ := exists_stem_incident_lines L X hLne hXne hlines hdense'
    let H := (L.erase l₀).filter (fun l' ↦ ∃ p ∈ X, p ∈ l₀ ∧ p ∈ l')
    let Planes := (flatFinset F (Fin n → F) 2).filter (fun P ↦ l₀ ≤ P)
    by_cases hcase : (1 / (2 * 200 ^ 2 : ℝ)) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ) ≤ (q : ℝ)
    · have hX_lin : (1 / (2 * 200 ^ 2 : ℝ)) * (L.card : ℝ) * (q : ℝ) ≤ (X.card : ℝ) := by
        have hmul : (1 / (2 * 200 ^ 2 : ℝ)) * (q : ℝ) ^ 2 * (L.card : ℝ) ≤
            (q : ℝ) * (X.card : ℝ) := (div_le_iff₀ hXpos).mp hcase
        have hmul' : (1 / (2 * 200 ^ 2 : ℝ)) * (L.card : ℝ) * (q : ℝ) * (q : ℝ) ≤
            (X.card : ℝ) * (q : ℝ) := by linarith
        exact le_of_mul_le_mul_right hmul' hq_pos
      have hrpow_le : (q : ℝ) ^ ((1 : ℝ) / 2) ≤ (q : ℝ) := by
        calc (q : ℝ) ^ ((1 : ℝ) / 2) ≤ (q : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hq_ge_one (by norm_num)
          _ = (q : ℝ) := Real.rpow_one (q : ℝ)
      have hL_nn : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
      have hrpow_nn : (0 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hq_pos.le _
      calc (1 / 360000 : ℝ) * (L.card : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (1 / (2 * 200 ^ 2 : ℝ)) * (L.card : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 2) := by
            have : (1 / 360000 : ℝ) ≤ (1 / (2 * 200 ^ 2 : ℝ)) := by norm_num
            nlinarith
        _ ≤ (1 / (2 * 200 ^ 2 : ℝ)) * (L.card : ℝ) * (q : ℝ) := by
            have : 0 ≤ (1 / (2 * 200 ^ 2 : ℝ)) * (L.card : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_left hrpow_le this
        _ ≤ (X.card : ℝ) := hX_lin
    · have hcase2 : (q : ℝ) ≤
          (1 / (2 * 200 ^ 2 : ℝ)) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ) :=
        le_of_not_ge hcase
      have hstem_q : (1 / 200 ^ 2 : ℝ) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ) - (q : ℝ) ≤
          (H.card : ℝ) := by
        simpa [q, H] using hstem
      have hhalf : (1 / 200 ^ 2 : ℝ) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ) =
          2 * ((1 / (2 * 200 ^ 2 : ℝ)) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ)) := by ring
      have hH_ge : (1 / (2 * 200 ^ 2 : ℝ)) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ) ≤
          (H.card : ℝ) := by linarith [hcase2, hstem_q, hhalf]
      obtain ⟨hH_sum, hX_sum⟩ := foliation_sum_of_hairbrush L X hlines hl₀
      have hplane_bound : ∀ P ∈ Planes,
          (1 / 540000 : ℝ) * ((H.filter (· ≤ P)).card : ℝ) * (q : ℝ) ≤
            (((X \ flatPoints l₀) ∩ flatPoints P).card : ℝ) := by
        intro P hP
        have hPmem := Finset.mem_filter.mp hP
        have hPdim : P.IsFlatOfDim 2 := mem_flatFinset.mp hPmem.1
        have hH_sub_L : H.filter (· ≤ P) ⊆ L := fun l hl ↦
          Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
        have hcard_le : (H.filter (· ≤ P)).card ≤ 2 * q := by
          have hsub : H.filter (· ≤ P) ⊆ L.filter (· ≤ P) := fun l hl ↦
            Finset.mem_filter.mpr ⟨hH_sub_L hl, (Finset.mem_filter.mp hl).2⟩
          have heq : {l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P} =
              ((L.filter (· ≤ P) : Finset (AffineSubspace F (Fin n → F))) :
                Set (AffineSubspace F (Fin n → F))) := by
            ext l
            simp
          have hL_le := hplane P hPdim
          rw [heq, Set.ncard_coe_finset] at hL_le
          exact (Finset.card_le_card hsub).trans hL_le
        refine cordoba_dense_lines_bound_explicit hq (H.filter (· ≤ P))
          ((X \ flatPoints l₀) ∩ flatPoints P) (fun l hl ↦ hlines l (hH_sub_L hl))
          hcard_le fun l hl ↦ ?_
        rw [flatPointCount_eq_card_inter]
        have hl_filt := Finset.mem_filter.mp hl
        have hl_H := Finset.mem_filter.mp hl_filt.1
        have hl_L : l ∈ L := Finset.mem_of_mem_erase hl_H.1
        have hne : l ≠ l₀ := Finset.ne_of_mem_erase hl_H.1
        have hsub_P : flatPoints l ⊆ flatPoints P := flatPoints_mono hl_filt.2
        have hinter_eq : flatPoints l ∩ ((X \ flatPoints l₀) ∩ flatPoints P) =
            (flatPoints l ∩ X) \ flatPoints l₀ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hxl, ⟨hxX, hxl₀⟩, _⟩
            exact ⟨⟨hxl, hxX⟩, hxl₀⟩
          · rintro ⟨⟨hxl, hxX⟩, hxl₀⟩
            exact ⟨hxl, ⟨hxX, hxl₀⟩, hsub_P hxl⟩
        rw [hinter_eq]
        have hsdiff := card_flatPoints_sdiff_ge (hlines l hl_L) (hlines l₀ hl₀) hne X
        have hq600 : (600 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have h200 : (q : ℝ) / 200 ≤ ((flatPoints l ∩ X).card : ℝ) := hdense' l hl_L
        linarith
      have hX_sum_R : ∑ P ∈ Planes, (((X \ flatPoints l₀) ∩ flatPoints P).card : ℝ) ≤
          (X.card : ℝ) := by exact_mod_cast hX_sum
      have hH_sum_R : (H.card : ℝ) = ∑ P ∈ Planes, ((H.filter (· ≤ P)).card : ℝ) := by
        exact_mod_cast hH_sum
      have hcomb : (1 / 540000 : ℝ) * (H.card : ℝ) * (q : ℝ) ≤ (X.card : ℝ) := by
        calc (1 / 540000 : ℝ) * (H.card : ℝ) * (q : ℝ)
            = ∑ P ∈ Planes, (1 / 540000 : ℝ) * ((H.filter (· ≤ P)).card : ℝ) * (q : ℝ) := by
              rw [hH_sum_R, Finset.mul_sum, Finset.sum_mul]
          _ ≤ ∑ P ∈ Planes, (((X \ flatPoints l₀) ∩ flatPoints P).card : ℝ) :=
              Finset.sum_le_sum hplane_bound
          _ ≤ (X.card : ℝ) := hX_sum_R
      have hX_sq : (1 / 43200000000 : ℝ) * (q : ℝ) ^ 3 * (L.card : ℝ) ≤ (X.card : ℝ) ^ 2 := by
        have h1 : (1 / 43200000000 : ℝ) * (q : ℝ) ^ 3 * (L.card : ℝ) / (X.card : ℝ) ≤
            (X.card : ℝ) := by
          have hmul : (1 / 540000 : ℝ) *
              ((1 / (2 * 200 ^ 2 : ℝ)) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ)) * (q : ℝ) ≤
              (1 / 540000 : ℝ) * (H.card : ℝ) * (q : ℝ) := by
            have hcoeff : 0 ≤ (1 / 540000 : ℝ) * (q : ℝ) := by positivity
            nlinarith
          have heq : (1 / 540000 : ℝ) *
              ((1 / (2 * 200 ^ 2 : ℝ)) * (q : ℝ) ^ 2 * (L.card : ℝ) / (X.card : ℝ)) * (q : ℝ) =
              (1 / 43200000000 : ℝ) * (q : ℝ) ^ 3 * (L.card : ℝ) / (X.card : ℝ) := by ring
          linarith
        have h2 := (div_le_iff₀ hXpos).mp h1
        linarith
      have hL_le : (L.card : ℝ) ≤ 3 * (q : ℝ) ^ 2 := by exact_mod_cast hL
      have hq_sq_ge : (L.card : ℝ) / 3 ≤ (q : ℝ) ^ 2 := by linarith
      have hsq_bound : ((1 / 360000 : ℝ) * (L.card : ℝ) * Real.sqrt (q : ℝ)) ^ 2 ≤
          (X.card : ℝ) ^ 2 := by
        have hrhs_sq : ((1 / 360000 : ℝ) * (L.card : ℝ) * Real.sqrt (q : ℝ)) ^ 2 =
            (1 / 129600000000 : ℝ) * (L.card : ℝ) ^ 2 * (q : ℝ) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hq_pos.le]
          ring
        have hL_nn : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
        have hmid : (1 / 129600000000 : ℝ) * (L.card : ℝ) ^ 2 * (q : ℝ) ≤
            (1 / 43200000000 : ℝ) * (q : ℝ) ^ 3 * (L.card : ℝ) := by
          have : (1 / 129600000000 : ℝ) * (L.card : ℝ) ^ 2 * (q : ℝ) =
              (1 / 43200000000 : ℝ) * ((L.card : ℝ) / 3) * (q : ℝ) * (L.card : ℝ) := by ring
          rw [this]
          have hfac : 0 ≤ (1 / 43200000000 : ℝ) := by positivity
          calc (1 / 43200000000 : ℝ) * ((L.card : ℝ) / 3) * (q : ℝ) * (L.card : ℝ)
              ≤ (1 / 43200000000 : ℝ) * ((q : ℝ) ^ 2) * (q : ℝ) * (L.card : ℝ) := by
                have h1 : (1 / 43200000000 : ℝ) * ((L.card : ℝ) / 3) ≤
                    (1 / 43200000000 : ℝ) * (q : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hq_sq_ge hfac
                have h2 : (1 / 43200000000 : ℝ) * ((L.card : ℝ) / 3) * (q : ℝ) ≤
                    (1 / 43200000000 : ℝ) * (q : ℝ) ^ 2 * (q : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 hq_pos.le
                exact mul_le_mul_of_nonneg_right h2 hL_nn
            _ = (1 / 43200000000 : ℝ) * (q : ℝ) ^ 3 * (L.card : ℝ) := by ring
        exact hrhs_sq.symm ▸ hmid.trans hX_sq
      have hsqrt_le : (1 / 360000 : ℝ) * (L.card : ℝ) * Real.sqrt (q : ℝ) ≤ (X.card : ℝ) := by
        calc (1 / 360000 : ℝ) * (L.card : ℝ) * Real.sqrt (q : ℝ)
            ≤ Real.sqrt ((X.card : ℝ) ^ 2) := Real.le_sqrt_of_sq_le hsq_bound
          _ = (X.card : ℝ) := Real.sqrt_sq hXpos.le
      rwa [Real.sqrt_eq_rpow] at hsqrt_le

/-- **Wolff's hairbrush dense-line estimate**: there exists $C > 0$ such that for any finite field
$\mathbb{F}_q$ with $q > 600$, any set $\mathcal{L}$ of at most $3q^2$ lines in $\mathbb{F}_q^n$
with at most $2q$ lines in any $2$-plane, and any $X \subseteq \mathbb{F}_q^n$ satisfying
$|l \cap X| \ge q / 200$ for all $l \in \mathcal{L}$, we have $|X| \ge C |\mathcal{L}| q^{1/2}$. -/
theorem hairbrush_dense_lines_bound {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F]
        (L : Finset (AffineSubspace F (Fin n → F))) (X : Finset (Fin n → F)),
        600 < Fintype.card F →
        (∀ l ∈ L, l.IsFlatOfDim 1) →
        (∀ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 →
          ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤
            2 * Fintype.card F) →
        L.card ≤ 3 * Fintype.card F ^ 2 →
        (∀ l ∈ L, (Fintype.card F : ℝ) / 200 ≤ (flatPointCount X l : ℝ)) →
        C * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) ≤ (X.card : ℝ) :=
  ⟨1 / 360000, by norm_num, fun L X hq hlines hplane hL hdense ↦
    hairbrush_dense_lines_bound_explicit hq L X hlines hplane hL hdense⟩

/-- Explicit-constant form of Wolff's hairbrush line-union bound: if $q > 600$ and $\mathcal{L}$
is a set of at most $3q^2$ lines in $\mathbb{F}_q^n$ with at most $2q$ lines in any $2$-plane, then
$\left|\bigcup_{l \in \mathcal{L}} l\right| \ge \frac{1}{360000} |\mathcal{L}| q^{1/2}$. -/
theorem hairbrush_lines_bound_explicit {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hq : 600 < Fintype.card F) (L : Finset (AffineSubspace F (Fin n → F)))
    (hlines : ∀ l ∈ L, l.IsFlatOfDim 1)
    (hplane : ∀ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤ 2 * Fintype.card F)
    (hL : L.card ≤ 3 * Fintype.card F ^ 2) :
    (1 / 360000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) ≤
      ((lineUnion L).card : ℝ) := by
  classical
  refine hairbrush_dense_lines_bound_explicit hq L (lineUnion L) hlines hplane hL fun l hl ↦ ?_
  rw [flatPointCount_eq_card_inter]
  have hinter : flatPoints l ∩ lineUnion L = flatPoints l :=
    Finset.inter_eq_left.mpr (flatPoints_subset_lineUnion hl)
  rw [hinter, card_flatPoints_of_isFlatOfDim (hlines l hl), pow_one]
  linarith [show (0 : ℝ) ≤ (Fintype.card F : ℝ) from Nat.cast_nonneg _]

/-- **Wolff's hairbrush line-union bound**: there exists $C > 0$ such that for any finite field
$\mathbb{F}_q$ with $q > 600$ and any set $\mathcal{L}$ of at most $3q^2$ lines in $\mathbb{F}_q^n$
with at most $2q$ lines in any $2$-plane,
$\left|\bigcup_{l \in \mathcal{L}} l\right| \ge C |\mathcal{L}| q^{1/2}$. -/
theorem hairbrush_lines_bound {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F]
        (L : Finset (AffineSubspace F (Fin n → F))),
        600 < Fintype.card F →
        (∀ l ∈ L, l.IsFlatOfDim 1) →
        (∀ P : AffineSubspace F (Fin n → F), P.IsFlatOfDim 2 →
          ({l ∈ (L : Set (AffineSubspace F (Fin n → F))) | l ≤ P}).ncard ≤
            2 * Fintype.card F) →
        L.card ≤ 3 * Fintype.card F ^ 2 →
        C * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) ≤ ((lineUnion L).card : ℝ) :=
  ⟨1 / 360000, by norm_num, fun L hq hlines hplane hL ↦
    hairbrush_lines_bound_explicit hq L hlines hplane hL⟩

/-- **Wolff's hairbrush bound for Kakeya sets in $\mathbb{F}_q^3$**: there exists $C > 0$ such
that for any finite field $\mathbb{F}_q$ with $q > 600$ and any Kakeya set
$K \subseteq \mathbb{F}_q^3$, $|K| \ge C q^{5/2}$. -/
theorem hairbrush_kakeya_three_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F],
        600 < Fintype.card F →
        ∀ K : Finset (Fin 3 → F),
          IsKakeyaSet (K : Set (Fin 3 → F)) →
          C * (Fintype.card F : ℝ) ^ ((5 : ℝ) / 2) ≤ (K.card : ℝ) := by
  refine ⟨1 / 360000, by norm_num, ?_⟩
  intro F _ _ hq K hK
  classical
  obtain ⟨L, hlines, huniq, hcard, hsub⟩ := exists_kakeya_lines_of_isKakeyaSet hK
  rw [natCard_projectivization_three] at hcard
  have hL_le : L.card ≤ 3 * Fintype.card F ^ 2 := by nlinarith
  have hplane : ∀ P : AffineSubspace F (Fin 3 → F), P.IsFlatOfDim 2 →
      ({l ∈ (L : Set (AffineSubspace F (Fin 3 → F))) | l ≤ P}).ncard ≤
        2 * Fintype.card F := fun P hP ↦
    ncard_le_two_flat_of_distinct_directions L hlines huniq hP
  have hbound := hairbrush_lines_bound_explicit hq L hlines hplane hL_le
  have hK_card : ((lineUnion L).card : ℝ) ≤ (K.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hL_ge : (Fintype.card F : ℝ) ^ 2 ≤ (L.card : ℝ) := by
    rw [hcard]
    push_cast
    linarith
  have hrpow : (Fintype.card F : ℝ) ^ ((5 : ℝ) / 2) =
      (Fintype.card F : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsplit : ((5 : ℝ) / 2) = (2 : ℝ) + ((1 : ℝ) / 2) := by norm_num
    rw [hsplit, Real.rpow_add hq_pos]
    norm_cast
  have hrpow_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hq_pos.le _
  rw [hrpow]
  have hmul : (1 / 360000 : ℝ) * ((Fintype.card F : ℝ) ^ 2 *
      (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2)) ≤
      (1 / 360000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) := by
    have h1 : (1 / 360000 : ℝ) * (Fintype.card F : ℝ) ^ 2 ≤ (1 / 360000 : ℝ) * (L.card : ℝ) :=
      mul_le_mul_of_nonneg_left hL_ge (by norm_num)
    calc (1 / 360000 : ℝ) * ((Fintype.card F : ℝ) ^ 2 * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2))
        = ((1 / 360000 : ℝ) * (Fintype.card F : ℝ) ^ 2) *
            (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ ((1 / 360000 : ℝ) * (L.card : ℝ)) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h1 hrpow_nn
      _ = (1 / 360000 : ℝ) * (L.card : ℝ) * (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) := by ring
  exact hmul.trans (hbound.trans hK_card)

end HairbrushBounds

end CordobaAndHairbrush

end Papers.arxiv_2507_09605
