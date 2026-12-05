module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "Possible Sizes of
   Sumsets", arXiv:2510.23022, https://arxiv.org/abs/2510.23022, DOI:
   https://doi.org/10.19086/da.165102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23022.Basic
public import Papers.arxiv_2510_23022.HypercubeAndGenFunc

import TauCeti.RingTheory.PowerSeries.Geometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generating Functions for Dense and Sparse Component Sets

Formalization of Section 4.3.3 (`\ref{sssection: components}`) of Isaac Rajagopal, *Possible
Sizes of Sumsets* (`arXiv:2510.23022`, Discrete Analysis 2026):

* Dense component sets `denseSetB h j ℓ` (`B_{j,ℓ}`), exact sumset cardinality formula via
  interval unions (`card_nsmul_denseSetB`), and the four parts of `lemmadense`.
* Sparse component sets `sparseSetS m ℓ` (`S_{m,ℓ}`) with base-`m` representation counting,
  exact rational generating function `lemmaHSML_exact`, quantitative factor `lemmaHSML_factor`,
  difference identity `lemmaHSML_diff`, and asymptotic family `lemmaHSML_asymptotic`.
* Sparse component sets `sparseSetT m ℓ` (`T_{m,ℓ}`) via `r`-normal form reduction, exact
  rational generating function `lemmaHTML_exact`, quantitative factor `lemmaHTML_factor`,
  difference identity `lemmaHTML_diff`, and asymptotic family `lemmaHTML_asymptotic`.

## Main declarations

* `Papers.arxiv_2510_23022.denseSetB`, `Papers.arxiv_2510_23022.card_nsmul_denseSetB`,
  `Papers.arxiv_2510_23022.lemmadense`
* `Papers.arxiv_2510_23022.sparseSetS`, `Papers.arxiv_2510_23022.lemmaHSML_exact`,
  `Papers.arxiv_2510_23022.lemmaHSML_factor`, `Papers.arxiv_2510_23022.lemmaHSML_diff`,
  `Papers.arxiv_2510_23022.lemmaHSML_asymptotic`
* `Papers.arxiv_2510_23022.sparseSetT`, `Papers.arxiv_2510_23022.normWeight`,
  `Papers.arxiv_2510_23022.lemmaHTML_exact`, `Papers.arxiv_2510_23022.lemmaHTML_factor`,
  `Papers.arxiv_2510_23022.lemmaHTML_diff`, `Papers.arxiv_2510_23022.lemmaHTML_asymptotic`

## Source correspondence

Corresponds to `main.tex` (arXiv:2510.23022), Section 4.3.3
(L623–690):
* Definition of `B_{j,ℓ}` (L625–627): `denseSetB`.
* Lemma `\label{lemmadense}` (L628–641): `lemmadense` (parts `lemmadense_a`–`lemmadense_d`).
* Definition of `S_{m,ℓ}` (L645–647): `sparseSetS`.
* Lemma `\label{lemmaHSML}` (L649–660): `lemmaHSML_exact`, `lemmaHSML_factor`, `lemmaHSML_diff`,
  `lemmaHSML_asymptotic`.
* Definition of `T_{m,ℓ}` (L664–666): `sparseSetT`.
* Lemma `\label{lemmaHTML}` (L668–688): `lemmaHTML_exact`, `lemmaHTML_factor`, `lemmaHTML_diff`,
  `lemmaHTML_asymptotic`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2510_23022

section DenseSetB

/-- Dense component set `B_{j, ℓ} = [0, ℓ - 2] ∪ {h(ℓ - 2) + 2 - j}` in `ℤ`. -/
def denseSetB (h j ℓ : ℕ) : Finset ℤ :=
  Finset.Icc (0 : ℤ) ((ℓ : ℤ) - 2) ∪ {(h : ℤ) * ((ℓ : ℤ) - 2) + 2 - j}

theorem denseSetB_def (h j ℓ : ℕ) :
    denseSetB h j ℓ = Finset.Icc (0 : ℤ) ((ℓ : ℤ) - 2) ∪ {(h : ℤ) * ((ℓ : ℤ) - 2) + 2 - j} := by
  rfl

@[simp]
theorem mem_denseSetB_iff {h j ℓ : ℕ} {x : ℤ} :
    x ∈ denseSetB h j ℓ ↔
      (0 ≤ x ∧ x ≤ (ℓ : ℤ) - 2) ∨ x = (h : ℤ) * ((ℓ : ℤ) - 2) + 2 - j := by
  simp only [denseSetB, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]

/-- Cardinality of `denseSetB h j ℓ` is `ℓ` when `1 ≤ h`, `3 ≤ ℓ`, and
`j ≤ (h - 1)*(ℓ - 2) + 1`. -/
theorem denseSetB_card {h j ℓ : ℕ} (hh : 1 ≤ h) (hℓ : 3 ≤ ℓ)
    (hjs : j ≤ (h - 1) * (ℓ - 2) + 1) : (denseSetB h j ℓ).card = ℓ := by
  have hj_z : (j : ℤ) ≤ (((h - 1) * (ℓ - 2) + 1 : ℕ) : ℤ) := by exact_mod_cast hjs
  zify [hh, show 2 ≤ ℓ by omega] at hj_z
  have hM : (ℓ : ℤ) - 1 ≤ (h : ℤ) * ((ℓ : ℤ) - 2) + 2 - j := by linarith
  have hnot : (h : ℤ) * ((ℓ : ℤ) - 2) + 2 - j ∉ Finset.Icc (0 : ℤ) ((ℓ : ℤ) - 2) := by
    rw [Finset.mem_Icc]; omega
  rw [denseSetB_def, Finset.union_comm, ← Finset.insert_eq,
    Finset.card_insert_of_notMem hnot, Int.card_Icc]
  omega

private lemma nsmul_denseSetB_eq_biUnion (h j ℓ : ℕ) (hℓ : 2 ≤ ℓ) (η : ℕ) :
    η • denseSetB h j ℓ =
      (Finset.range (η + 1)).biUnion fun t ↦
        Finset.Icc ((t : ℤ) * ((h : ℤ) * ((ℓ : ℤ) - 2) + 2 - j))
          ((t : ℤ) * ((h : ℤ) * ((ℓ : ℤ) - 2) + 2 - j) +
            ((η - t : ℕ) : ℤ) * ((ℓ : ℤ) - 2)) := by
  let M : ℤ := (h : ℤ) * ((ℓ : ℤ) - 2) + 2 - j
  change η • denseSetB h j ℓ = (Finset.range (η + 1)).biUnion fun t ↦
    Finset.Icc ((t : ℤ) * M) ((t : ℤ) * M + ((η - t : ℕ) : ℤ) * ((ℓ : ℤ) - 2))
  induction η with
  | zero => rw [zero_nsmul, Finset.range_one, Finset.singleton_biUnion]; ext z; simp
  | succ η ih =>
    rw [succ_nsmul, ih]; ext z
    simp only [Finset.mem_add, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc,
      mem_denseSetB_iff]
    constructor
    · rintro ⟨u, ⟨t, ht, huL, huR⟩, b, (⟨hb0, hbR⟩ | rfl), rfl⟩
      · refine ⟨t, by omega, by linarith, ?_⟩
        rw [show ((η + 1 - t : ℕ) : ℤ) = ((η - t : ℕ) : ℤ) + 1 by omega]; linarith
      · refine ⟨t + 1, by omega, by push_cast; linarith, ?_⟩
        rw [show η + 1 - (t + 1) = η - t by omega]; push_cast; linarith
    · rintro ⟨t, ht, hzL, hzR⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | ht_lt
      · rw [Nat.sub_self] at hzR; simp only [Nat.cast_zero, zero_mul, add_zero] at hzR
        refine ⟨(η : ℤ) * M, ⟨η, by omega, by simp⟩, M, Or.inr rfl, ?_⟩
        rw [le_antisymm hzR hzL]; push_cast; ring
      · have hle_len : (0 : ℤ) ≤ ((η - t : ℕ) : ℤ) * ((ℓ : ℤ) - 2) :=
          mul_nonneg (Nat.cast_nonneg _) (by omega)
        have hIcc : z ∈ Finset.Icc ((t : ℤ) * M)
            ((t : ℤ) * M + ((η - t : ℕ) : ℤ) * ((ℓ : ℤ) - 2)) +
            Finset.Icc (0 : ℤ) ((ℓ : ℤ) - 2) := by
          rw [PaperLib.Finset.Icc_add_Icc_int (by linarith) (by omega), add_zero, Finset.mem_Icc]
          refine ⟨hzL, ?_⟩
          rw [show ((η + 1 - t : ℕ) : ℤ) = ((η - t : ℕ) : ℤ) + 1 by omega] at hzR; linarith
        obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_add.mp hIcc
        rw [Finset.mem_Icc] at hu hb; exact ⟨u, ⟨t, by omega, hu.1, hu.2⟩, b, Or.inl hb, rfl⟩

/-- Exact cardinality of `η • denseSetB h j ℓ` for `3 ≤ ℓ`, `1 ≤ h`, `j ≤ (h - 1)*(ℓ - 2) + 1`. -/
theorem card_nsmul_denseSetB {h j ℓ : ℕ} (hh : 1 ≤ h) (hℓ : 3 ≤ ℓ)
    (hjs : j ≤ (h - 1) * (ℓ - 2) + 1) (η : ℕ) :
    (η • denseSetB h j ℓ).card =
      η * (ℓ - 2) + 1 +
        ∑ u ∈ Finset.range η, min ((h - 1) * (ℓ - 2) + 2 - j) (u * (ℓ - 2) + 1) := by
  rw [nsmul_denseSetB_eq_biUnion h j ℓ (by omega) η]
  let M : ℤ := (h : ℤ) * ((ℓ : ℤ) - 2) + 2 - j
  let L : ℕ → ℤ := fun t ↦ (t : ℤ) * M
  let R : ℕ → ℤ := fun t ↦ (t : ℤ) * M + ((η - t : ℕ) : ℤ) * ((ℓ : ℤ) - 2)
  have hM_sub : M - ((ℓ : ℤ) - 2) = (((h - 1) * (ℓ - 2) + 2 - j : ℕ) : ℤ) := by
    dsimp [M]; zify [hh, show 2 ≤ ℓ by omega, show j ≤ (h - 1) * (ℓ - 2) + 2 by omega]; ring
  have hM_gt : (ℓ : ℤ) - 2 < M := by
    have : (1 : ℤ) ≤ (((h - 1) * (ℓ - 2) + 2 - j : ℕ) : ℤ) := by omega
    linarith
  have hM_pos : 0 < M := by omega
  have hLR : ∀ t ≤ η, L t ≤ R t := fun t _ ↦ by
    have : (0 : ℤ) ≤ ((η - t : ℕ) : ℤ) * ((ℓ : ℤ) - 2) :=
      mul_nonneg (Nat.cast_nonneg _) (by omega)
    dsimp [L, R]; linarith
  have hL_mono : ∀ t < η, L t < L (t + 1) := fun t _ ↦ by dsimp [L]; linarith
  have hR_mono : ∀ t < η, R t < R (t + 1) := fun t ht ↦ by
    dsimp [R]; rw [show ((η - t : ℕ) : ℤ) = ((η - (t + 1) : ℕ) : ℤ) + 1 by omega]; linarith
  change ((Finset.range (η + 1)).biUnion fun t ↦ Finset.Icc (L t) (R t)).card = _
  rw [card_biUnion_Icc_int_of_strictMono hLR hL_mono hR_mono]
  have h0 : (R 0 - L 0).toNat + 1 = η * (ℓ - 2) + 1 := by
    dsimp [L, R]; simp only [zero_mul, zero_add, sub_zero]
    have hnn : 0 ≤ (η : ℤ) * ((ℓ : ℤ) - 2) := mul_nonneg (Nat.cast_nonneg _) (by omega)
    rw [show ((η : ℤ) * ((ℓ : ℤ) - 2)).toNat = η * (ℓ - 2) by
      zify [show 2 ≤ ℓ by omega]; exact Int.toNat_of_nonneg hnn]
  have hterm : ∀ t ∈ Finset.range η,
      min (R (t + 1) - R t).toNat ((R (t + 1) - L (t + 1)).toNat + 1) =
        min ((h - 1) * (ℓ - 2) + 2 - j) ((η - (t + 1)) * (ℓ - 2) + 1) := by
    intro t ht; rw [Finset.mem_range] at ht
    have hRdiff : R (t + 1) - R t = (((h - 1) * (ℓ - 2) + 2 - j : ℕ) : ℤ) := by
      dsimp [R]; rw [show ((η - t : ℕ) : ℤ) = ((η - (t + 1) : ℕ) : ℤ) + 1 by omega]; linarith
    have hRL : R (t + 1) - L (t + 1) = ((η - (t + 1) : ℕ) : ℤ) * ((ℓ : ℤ) - 2) := by
      dsimp [L, R]; ring
    have hnn : 0 ≤ ((η - (t + 1) : ℕ) : ℤ) * ((ℓ : ℤ) - 2) :=
      mul_nonneg (Nat.cast_nonneg _) (by omega)
    rw [hRdiff, Int.toNat_natCast, show (R (t + 1) - L (t + 1)).toNat = (η - (t + 1)) * (ℓ - 2) by
      rw [hRL]; zify [show 2 ≤ ℓ by omega]; exact Int.toNat_of_nonneg hnn]
  rw [h0, Finset.sum_congr rfl hterm]; congr 1
  refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans (Finset.sum_range_reflect
    (fun u ↦ min ((h - 1) * (ℓ - 2) + 2 - j) (u * (ℓ - 2) + 1)) η)
  rw [Finset.mem_range] at ht; rw [show η - (t + 1) = η - 1 - t by omega]

/-- Stepwise monotonicity and step-size bound `0 ≤ |η B_{j-1,ℓ}| - |η B_{j,ℓ}| ≤ η` for all
`η : ℕ`. -/
theorem lemmadense_step_mono {h j ℓ : ℕ} (hh : 1 ≤ h) (hℓ : 3 ≤ ℓ) (hj2 : 2 ≤ j)
    (hjs : j ≤ (h - 1) * (ℓ - 2) + 1) (η : ℕ) :
    (η • denseSetB h j ℓ).card ≤ (η • denseSetB h (j - 1) ℓ).card ∧
      (η • denseSetB h (j - 1) ℓ).card ≤ (η • denseSetB h j ℓ).card + η := by
  have h1 := card_nsmul_denseSetB hh hℓ hjs η
  have h2 := card_nsmul_denseSetB hh hℓ (by omega : j - 1 ≤ (h - 1) * (ℓ - 2) + 1) η
  rw [h1, h2, show (h - 1) * (ℓ - 2) + 2 - (j - 1) = ((h - 1) * (ℓ - 2) + 2 - j) + 1 by omega]
  refine ⟨Nat.add_le_add_left
    (Finset.sum_le_sum fun u _ ↦ min_le_min (Nat.le_succ _) le_rfl) _, ?_⟩
  have hsum_le : ∑ u ∈ Finset.range η,
      min (((h - 1) * (ℓ - 2) + 2 - j) + 1) (u * (ℓ - 2) + 1) ≤
      ∑ u ∈ Finset.range η, (min ((h - 1) * (ℓ - 2) + 2 - j) (u * (ℓ - 2) + 1) + 1) :=
    Finset.sum_le_sum fun u _ ↦ by omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one] at hsum_le; omega

/-- Part (a) of Lemma `lemmadense`: `0 ≤ |η B_{j-1,ℓ}| - |η B_{j,ℓ}| ≤ h` for `j ∈ [2, s]` and
`η ∈ [2, h]`. -/
theorem lemmadense_a {h j ℓ η : ℕ} (hh : 1 ≤ h) (hℓ : 3 ≤ ℓ) (hj2 : 2 ≤ j)
    (hjs : j ≤ (h - 1) * (ℓ - 2) + 1) (_hη2 : 2 ≤ η) (hη : η ≤ h) :
    0 ≤ ((η • denseSetB h (j - 1) ℓ).card : ℤ) - ((η • denseSetB h j ℓ).card : ℤ) ∧
      ((η • denseSetB h (j - 1) ℓ).card : ℤ) - ((η • denseSetB h j ℓ).card : ℤ) ≤ h := by
  obtain ⟨hle1, hle2⟩ := lemmadense_step_mono hh hℓ hj2 hjs η; omega

/-- Part (b) of Lemma `lemmadense`: `|η B_{j,ℓ}| < h^2 * ℓ` for `j ∈ [1, s]` and `η ∈ [2, h]`. -/
theorem lemmadense_b {h j ℓ η : ℕ} (hh : 1 ≤ h) (hℓ : 3 ≤ ℓ) (hj1 : 1 ≤ j)
    (hjs : j ≤ (h - 1) * (ℓ - 2) + 1) (hη2 : 2 ≤ η) (hη : η ≤ h) :
    (η • denseSetB h j ℓ).card < h ^ 2 * ℓ := by
  rw [card_nsmul_denseSetB hh hℓ hjs η]
  have hterm : ∑ u ∈ Finset.range η, min ((h - 1) * (ℓ - 2) + 2 - j) (u * (ℓ - 2) + 1) ≤
      η * ((h - 1) * (ℓ - 2) + 1) := by
    refine (Finset.sum_le_sum fun u _ ↦ (min_le_left _ _).trans
      (by omega : (h - 1) * (ℓ - 2) + 2 - j ≤ (h - 1) * (ℓ - 2) + 1)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h1 : η * (ℓ - 2) ≤ h * (ℓ - 2) := Nat.mul_le_mul_right _ hη
  have h2 : η * ((h - 1) * (ℓ - 2) + 1) ≤ h * ((h - 1) * (ℓ - 2) + 1) :=
    Nat.mul_le_mul_right _ hη
  have heq : h * (ℓ - 2) + 1 + h * ((h - 1) * (ℓ - 2) + 1) = h ^ 2 * (ℓ - 2) + h + 1 := by
    zify [hh, show 2 ≤ ℓ by omega]; ring
  have hlt : h ^ 2 * (ℓ - 2) + h + 1 < h ^ 2 * ℓ := by
    zify [le_trans hη2 hη, show 2 ≤ ℓ by omega]; nlinarith
  omega

/-- Part (c) of Lemma `lemmadense`: `F_{B_{1,3}}(z) ≡ (1 - z)^{-3}` modulo `z^(h + 1)`. -/
theorem lemmadense_c {h : ℕ} (hh : 1 ≤ h) :
    SeriesTruncEq h (genFunc (denseSetB h 1 3))
      ((1 - PowerSeries.X : PowerSeries ℝ) ^ 3)⁻¹ := by
  rw [seriesTruncEq_iff]; intro η hη
  rw [coeff_genFunc, inv_one_sub_X_coeff 3 η, card_nsmul_denseSetB hh (by omega) (by omega) η]
  have hsum : ∑ u ∈ Finset.range η, min ((h - 1) * (3 - 2) + 2 - 1) (u * (3 - 2) + 1) =
      ∑ u ∈ Finset.range η, (u + 1) := Finset.sum_congr rfl fun u hu ↦ by
    rw [Finset.mem_range] at hu
    rw [min_eq_right (by omega : u * (3 - 2) + 1 ≤ (h - 1) * (3 - 2) + 2 - 1)]; omega
  have hind : ∀ t : ℕ, t + 1 + ∑ u ∈ Finset.range t, (u + 1) = Nat.choose (t + 2) t := fun t ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, show k + 1 + 1 + (∑ u ∈ Finset.range k, (u + 1) + (k + 1)) =
        (k + 1 + ∑ u ∈ Finset.range k, (u + 1)) + (k + 2) by omega, ih,
        Nat.choose_succ_succ (k + 2) k, ← Nat.choose_symm (by omega : k + 1 ≤ k + 2),
        show k + 2 - (k + 1) = 1 by omega, Nat.choose_one_right]
  rw [hsum]; norm_cast; simpa [show η + 3 - 1 = η + 2 by omega] using hind η

/-- Part (d) of Lemma `lemmadense`: `F_{B_{1,ℓ}}(z) ≡ (1 - z)^{-1} F_{B_{s,ℓ-1}}(z)` modulo
`z^(h + 1)` when `3 < ℓ`. -/
theorem lemmadense_d {h ℓ : ℕ} (hh : 1 ≤ h) (hℓ : 3 < ℓ) :
    SeriesTruncEq h (genFunc (denseSetB h 1 ℓ))
      ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹ *
        genFunc (denseSetB h ((h - 1) * (ℓ - 3) + 1) (ℓ - 1))) := by
  have hB_eq : denseSetB h ((h - 1) * (ℓ - 3) + 1) (ℓ - 1) =
      Finset.Icc (0 : ℤ) ((ℓ : ℤ) - 2) := by
    have hM : (h : ℤ) * (((ℓ - 1 : ℕ) : ℤ) - 2) + 2 - (((h - 1) * (ℓ - 3) + 1 : ℕ) : ℤ) =
        (ℓ : ℤ) - 2 := by zify [hh, show 1 ≤ ℓ by omega, show 3 ≤ ℓ by omega]; ring
    rw [denseSetB_def, hM]; ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hB_eq, seriesTruncEq_iff]; intro η hη
  rw [coeff_genFunc, card_nsmul_denseSetB hh (by omega) (by omega) η]
  have hsum : ∑ u ∈ Finset.range η, min ((h - 1) * (ℓ - 2) + 2 - 1) (u * (ℓ - 2) + 1) =
      ∑ u ∈ Finset.range η, (u * (ℓ - 2) + 1) := Finset.sum_congr rfl fun u hu ↦ by
    rw [Finset.mem_range] at hu
    have hmul := Nat.mul_le_mul_right (ℓ - 2) (by omega : u ≤ h - 1); rw [min_eq_right (by omega)]
  have hrhs : ∑ i ∈ Finset.range (η + 1),
      PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) *
        PowerSeries.coeff (η - i) (genFunc (Finset.Icc (0 : ℤ) ((ℓ : ℤ) - 2))) =
      ∑ i ∈ Finset.range (η + 1), (((η - i) * (ℓ - 2) + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinv : PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹) = 1 := by
      simpa using inv_one_sub_X_coeff 1 i
    have hcard : ((η - i) • Finset.Icc (0 : ℤ) ((ℓ : ℤ) - 2)).card = (η - i) * (ℓ - 2) + 1 := by
      rw [PaperLib.Finset.nsmul_Icc_int (by omega) (η - i), Int.card_Icc]
      simp only [mul_zero, sub_zero]
      have hnn : 0 ≤ ((η - i : ℕ) : ℤ) * ((ℓ : ℤ) - 2) + 1 := by
        have := mul_nonneg (Nat.cast_nonneg (η - i)) (by omega : (0 : ℤ) ≤ (ℓ : ℤ) - 2); linarith
      zify [show 2 ≤ ℓ by omega]; exact Int.toNat_of_nonneg hnn
    rw [hinv, one_mul, coeff_genFunc, hcard]
  rw [hsum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hrhs]
  norm_cast; rw [← add_comm (∑ u ∈ Finset.range η, (u * (ℓ - 2) + 1)), ← Finset.sum_range_succ,
    ← Finset.sum_range_reflect (fun u ↦ u * (ℓ - 2) + 1) (η + 1)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [show η + 1 - 1 - i = η - i by omega]

/-- Combined Lemma `lemmadense`: all four properties (a)–(d) of the dense sets `B_{j,ℓ}`. -/
theorem lemmadense {h ℓ : ℕ} (hh : 1 ≤ h) (hℓ : 3 ≤ ℓ) :
    (∀ j η, 2 ≤ j → j ≤ (h - 1) * (ℓ - 2) + 1 → 2 ≤ η → η ≤ h →
      0 ≤ ((η • denseSetB h (j - 1) ℓ).card : ℤ) - ((η • denseSetB h j ℓ).card : ℤ) ∧
        ((η • denseSetB h (j - 1) ℓ).card : ℤ) - ((η • denseSetB h j ℓ).card : ℤ) ≤ h) ∧
    (∀ j η, 1 ≤ j → j ≤ (h - 1) * (ℓ - 2) + 1 → 2 ≤ η → η ≤ h →
      (η • denseSetB h j ℓ).card < h ^ 2 * ℓ) ∧
    SeriesTruncEq h (genFunc (denseSetB h 1 3)) ((1 - PowerSeries.X : PowerSeries ℝ) ^ 3)⁻¹ ∧
    (3 < ℓ → SeriesTruncEq h (genFunc (denseSetB h 1 ℓ))
      ((1 - PowerSeries.X : PowerSeries ℝ)⁻¹ *
        genFunc (denseSetB h ((h - 1) * (ℓ - 3) + 1) (ℓ - 1)))) :=
  ⟨fun _ _ hj2 hjs hη2 hη ↦ lemmadense_a hh hℓ hj2 hjs hη2 hη,
   fun _ _ hj1 hjs hη2 hη ↦ lemmadense_b hh hℓ hj1 hjs hη2 hη,
   lemmadense_c hh,
   fun hℓ3 ↦ lemmadense_d hh hℓ3⟩

end DenseSetB

section BaseAndSeriesHelpers

private lemma pow_strictMono_int_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (fun i : ℕ ↦ (m : ℤ) ^ i) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    have hpos : (0 : ℤ) < (m : ℤ) ^ n := pow_pos (by omega) n; rw [pow_succ]; nlinarith

private lemma sum_update_add {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → M) (i : ι) (y : M) :
    (∑ j, Function.update f i y j) + f i = (∑ j, f j) + y := by
  have h1 := Finset.add_sum_erase Finset.univ (Function.update f i y) (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
  have hrest : ∑ j ∈ Finset.univ.erase i, Function.update f i y j =
      ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [Function.update_self, hrest] at h1; rw [← h1, ← h2]; ac_rfl

private lemma sum_update_mul_pow {d : ℕ} (a : Fin (d + 1) → ℕ) (i : Fin (d + 1)) (v m : ℕ) :
    (∑ k, Function.update a i v k * m ^ k.1) + a i * m ^ i.1 =
      (∑ k, a k * m ^ k.1) + v * m ^ i.1 := by
  have h := sum_update_add (fun k ↦ a k * m ^ k.1) i (v * m ^ i.1)
  have hfn : (fun k ↦ Function.update a i v k * m ^ k.1) =
      Function.update (fun k ↦ a k * m ^ k.1) i (v * m ^ i.1) :=
    funext fun k ↦ by by_cases hk : k = i <;> simp [hk]
  rw [← hfn] at h; exact h

private lemma base_decomp_eq {m : ℕ} (_hm : 2 ≤ m) :
    ∀ d r : ℕ, r < m ^ d → r = ∑ i ∈ Finset.range d, ((r / m ^ i) % m) * m ^ i := by
  intro d; induction d with
  | zero => intro r hr; simp only [pow_zero] at hr; simp; omega
  | succ d ih =>
    intro r hr; rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.div_one, mul_one]
    have hih := ih (r / m) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hr))
    have hsum : ∑ i ∈ Finset.range d, ((r / m ^ (i + 1)) % m) * m ^ (i + 1) = m * (r / m) := by
      have hterm : ∀ i ∈ Finset.range d,
          ((r / m ^ (i + 1)) % m) * m ^ (i + 1) = m * (((r / m) / m ^ i) % m * m ^ i) :=
        fun i _ ↦ by rw [pow_succ', Nat.div_div_eq_div_mul]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hih]
    rw [hsum, add_comm, Nat.mod_add_div]

private lemma sum_digits_lt_pow {m : ℕ} (_hm : 2 ≤ m) :
    ∀ d (c : Fin d → ℕ), (∀ i, c i < m) → ∑ i : Fin d, c i * m ^ i.1 < m ^ d := by
  intro d; induction d with
  | zero => intro _ _; simp
  | succ d ih =>
    intro c hc; rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have htail : ∑ i : Fin d, c i.succ * m ^ (i.1 + 1) =
        m * ∑ i : Fin d, c i.succ * m ^ i.1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    have := ih (fun i ↦ c i.succ) (fun i ↦ hc i.succ)
    have := hc 0; rw [htail, pow_succ']; nlinarith

private lemma base_repr_nat_unique {m : ℕ} (hm : 2 ≤ m) :
    ∀ d (c c' : Fin d → ℕ), (∀ i, c i < m) → (∀ i, c' i < m) →
      ∑ i : Fin d, c i * m ^ i.1 = ∑ i : Fin d, c' i * m ^ i.1 → c = c' := by
  intro d; induction d with
  | zero => intro _ _ _ _ _; funext i; exact Fin.elim0 i
  | succ d ih =>
    intro c c' hc hc' hsum
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hsum
    have hf : ∀ g : Fin d → ℕ,
        ∑ i : Fin d, g i * m ^ (i.1 + 1) = m * ∑ i : Fin d, g i * m ^ i.1 := fun g ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
    rw [hf (fun i ↦ c i.succ), hf (fun i ↦ c' i.succ)] at hsum
    have hc0 : c 0 = c' 0 := by
      have hmod := congrArg (· % m) hsum
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hc 0), Nat.mod_eq_of_lt (hc' 0)] at hmod
    have htail_eq : ∑ i : Fin d, c i.succ * m ^ i.1 = ∑ i : Fin d, c' i.succ * m ^ i.1 := by
      have hdiv := congrArg (· / m) hsum
      rwa [Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (hc 0), Nat.div_eq_of_lt (hc' 0), zero_add, zero_add] at hdiv
    have htail := ih _ _ (fun i ↦ hc i.succ) (fun i ↦ hc' i.succ) htail_eq
    exact funext (Fin.cases hc0 fun j ↦ congrFun htail j)

private lemma mod_div_pow_mod_eq {m d i n : ℕ} (hm : 2 ≤ m) (hi : i < d) :
    ((n % m ^ d) / m ^ i) % m = (n / m ^ i) % m := by
  have hd : m ^ d = m ^ i * (m * m ^ (d - i - 1)) := by
    calc m ^ d = m ^ (i + (1 + (d - i - 1))) := by congr 1; omega
      _ = m ^ i * (m * m ^ (d - i - 1)) := by rw [pow_add, pow_add, pow_one]
  have hsplit : n = m ^ i * (m * (m ^ (d - i - 1) * (n / m ^ d))) + n % m ^ d := by
    calc n = m ^ d * (n / m ^ d) + n % m ^ d := (Nat.div_add_mod n (m ^ d)).symm
      _ = m ^ i * (m * (m ^ (d - i - 1) * (n / m ^ d))) + n % m ^ d := by rw [hd]; ring
  have hdiv : n / m ^ i = m * (m ^ (d - i - 1) * (n / m ^ d)) + (n % m ^ d) / m ^ i := by
    conv_rhs => rw [← Nat.mul_add_div (pow_pos (by omega) i)]
    rw [← hsplit]
  rw [hdiv, Nat.mul_add_mod]

private def toNatBox (m d : ℕ) (c : Fin d → ℕ) (q : ℕ) : ℕ :=
  q * m ^ d + ∑ i : Fin d, c i * m ^ i.1

private lemma toNatBox_div_mod {m d : ℕ} (hm : 2 ≤ m) {c : Fin d → ℕ} (hc : ∀ i, c i < m)
    (q : ℕ) :
    toNatBox m d c q / m ^ d = q ∧
      (∀ i : Fin d, (toNatBox m d c q / m ^ i.1) % m = c i) := by
  have hrem_lt : ∑ i : Fin d, c i * m ^ i.1 < m ^ d := sum_digits_lt_pow hm d c hc
  have hdiv : toNatBox m d c q / m ^ d = q := by
    dsimp [toNatBox]
    rw [add_comm, Nat.add_mul_div_right _ _ (pow_pos (by omega) d),
      Nat.div_eq_of_lt hrem_lt, zero_add]
  have hmod : toNatBox m d c q % m ^ d = ∑ i : Fin d, c i * m ^ i.1 := by
    dsimp [toNatBox]; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have hdig : (fun j : Fin d ↦ (toNatBox m d c q / m ^ j.1) % m) = c := by
    refine base_repr_nat_unique hm d _ c (fun j ↦ Nat.mod_lt _ (by omega)) hc ?_
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        ((toNatBox m d c q / m ^ j.1) % m) * m ^ j.1 =
          (((toNatBox m d c q % m ^ d) / m ^ j.1) % m) * m ^ j.1 :=
      fun j _ ↦ by rw [mod_div_pow_mod_eq hm j.2]
    rw [Finset.sum_congr rfl hterm, Fin.sum_univ_eq_sum_range
      (fun k ↦ (((toNatBox m d c q % m ^ d) / m ^ k) % m) * m ^ k) d,
      ← base_decomp_eq hm d _ (Nat.mod_lt _ (pow_pos (by omega) d)), hmod]
  exact ⟨hdiv, fun i ↦ congrFun hdig i⟩

private lemma toNatBox_inj {m d : ℕ} (hm : 2 ≤ m) {c₁ c₂ : Fin d → ℕ}
    (hc₁ : ∀ i, c₁ i < m) (hc₂ : ∀ i, c₂ i < m) {q₁ q₂ : ℕ}
    (h : toNatBox m d c₁ q₁ = toNatBox m d c₂ q₂) : c₁ = c₂ ∧ q₁ = q₂ := by
  obtain ⟨hd1, hdig1⟩ := toNatBox_div_mod hm hc₁ q₁
  obtain ⟨hd2, hdig2⟩ := toNatBox_div_mod hm hc₂ q₂
  exact ⟨funext fun i ↦ by rw [← hdig1 i, ← hdig2 i, h], by rw [← hd1, ← hd2, h]⟩

private lemma eq_toNatBox {m d n : ℕ} (hm : 2 ≤ m) :
    n = toNatBox m d (fun i ↦ (n / m ^ i.1) % m) (n / m ^ d) := by
  dsimp [toNatBox]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), ((n / m ^ i.1) % m) * m ^ i.1 =
      (((n % m ^ d) / m ^ i.1) % m) * m ^ i.1 := fun i _ ↦ by rw [mod_div_pow_mod_eq hm i.2]
  rw [Finset.sum_congr rfl hterm, Fin.sum_univ_eq_sum_range
    (fun k ↦ (((n % m ^ d) / m ^ k) % m) * m ^ k) d,
    ← base_decomp_eq hm d (n % m ^ d) (Nat.mod_lt n (pow_pos (by omega) d)),
    mul_comm (n / m ^ d) (m ^ d), Nat.div_add_mod]

private def normDigits (m d n : ℕ) (i : Fin (d + 1)) : ℕ :=
  if i.1 < d then (n / m ^ i.1) % m else n / m ^ d

private lemma sum_normDigits_eq {m d n : ℕ} :
    ∑ i : Fin (d + 1), normDigits m d n i =
      n / m ^ d + ∑ i ∈ Finset.range d, (n / m ^ i) % m := by
  rw [Fin.sum_univ_castSucc, add_comm]
  have hlast : normDigits m d n (Fin.last d) = n / m ^ d := by simp [normDigits]
  have hrest : ∑ i : Fin d, normDigits m d n i.castSucc = ∑ i : Fin d, (n / m ^ i.1) % m :=
    Finset.sum_congr rfl fun i _ ↦ by simp [normDigits, i.2]
  rw [hlast, hrest, Fin.sum_univ_eq_sum_range (fun k ↦ (n / m ^ k) % m) d]

private lemma sum_normDigits_mul_pow {m d n : ℕ} (hm : 2 ≤ m) :
    ∑ i : Fin (d + 1), normDigits m d n i * m ^ i.1 = n := by
  rw [Fin.sum_univ_castSucc]
  have hlast : normDigits m d n (Fin.last d) * m ^ (Fin.last d).1 = (n / m ^ d) * m ^ d := by
    simp [normDigits]
  have hrest : ∑ i : Fin d, normDigits m d n i.castSucc * m ^ i.castSucc.1 =
      ∑ i : Fin d, ((n / m ^ i.1) % m) * m ^ i.1 :=
    Finset.sum_congr rfl fun i _ ↦ by simp [normDigits, i.2]
  rw [hlast, hrest, add_comm]; exact (eq_toNatBox hm).symm

private lemma normal_form_reduction {m d : ℕ} (hm : 2 ≤ m) :
    ∀ (W : ℕ) (a : Fin (d + 1) → ℕ), ∑ i, a i = W →
      ∑ i, normDigits m d (∑ j, a j * m ^ j.1) i ≤ W ∧
        (m - 1) ∣ (W - ∑ i, normDigits m d (∑ j, a j * m ^ j.1) i) := by
  intro W; induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro a haW
    by_cases hnorm : ∀ i : Fin (d + 1), i.1 < d → a i < m
    · let c : Fin d → ℕ := fun i ↦ a i.castSucc
      have hn_eq : ∑ j : Fin (d + 1), a j * m ^ j.1 = toNatBox m d c (a (Fin.last d)) := by
        rw [Fin.sum_univ_castSucc, add_comm]; simp [toNatBox, c]
      obtain ⟨hd, hdig⟩ := toNatBox_div_mod hm (fun i ↦ hnorm i.castSucc i.2) (a (Fin.last d))
      have ha_eq : ∀ i : Fin (d + 1),
          normDigits m d (toNatBox m d c (a (Fin.last d))) i = a i := fun i ↦ by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with hi | hi
        · rw [show i = Fin.castSucc ⟨i.1, hi⟩ from Fin.ext rfl]
          simp only [normDigits, Fin.val_castSucc, hi]; exact hdig ⟨i.1, hi⟩
        · rw [show i = Fin.last d from Fin.ext hi]
          simp only [normDigits, Fin.val_last, lt_self_iff_false, ↓reduceIte]; exact hd
      rw [hn_eq]; simp_rw [ha_eq, haW, Nat.sub_self]; exact ⟨le_rfl, dvd_zero _⟩
    · push Not at hnorm; obtain ⟨i₀, hi₀_lt, hi₀_ge⟩ := hnorm
      let j₀ : Fin (d + 1) := ⟨i₀.1 + 1, by omega⟩
      have hij : i₀ ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀] at this; omega
      let b1 := Function.update a i₀ (a i₀ - m)
      let b := Function.update b1 j₀ (b1 j₀ + 1)
      have hb1_j : b1 j₀ = a j₀ := Function.update_of_ne hij.symm _ _
      have hs1 := sum_update_add a i₀ (a i₀ - m)
      have hs2 := sum_update_add b1 j₀ (b1 j₀ + 1)
      have hb_sum : ∑ k, b k + (m - 1) = W := by dsimp [b, b1] at *; omega
      have hv1 := sum_update_mul_pow a i₀ (a i₀ - m) m
      have hv2 := sum_update_mul_pow b1 j₀ (b1 j₀ + 1) m
      have hpow_j : (m : ℤ) ^ j₀.1 = (m : ℤ) * (m : ℤ) ^ i₀.1 := by dsimp [j₀]; rw [pow_succ']
      have hb_val : ∑ k, b k * m ^ k.1 = ∑ k, a k * m ^ k.1 := by
        dsimp [b, b1] at hv1 hv2 ⊢; zify [hi₀_ge] at hv1 hv2 hb1_j ⊢
        rw [hb1_j, hpow_j] at hv2; linarith
      obtain ⟨hih_le, hih_dvd⟩ := ih (∑ k, b k) (by omega) b rfl
      rw [hb_val] at hih_le hih_dvd; refine ⟨by omega, ?_⟩
      rw [show W - ∑ i, normDigits m d (∑ j, a j * m ^ j.1) i =
        (∑ k, b k - ∑ i, normDigits m d (∑ j, a j * m ^ j.1) i) + (m - 1) by omega]
      exact dvd_add hih_dvd (dvd_refl _)

private lemma sum_update_int {k : ℕ} (a : Fin k → ℕ) (f : Fin k → ℤ) (i : Fin k) (v : ℕ) :
    (∑ j, (Function.update a i v j : ℤ) * f j) + (a i : ℤ) * f i =
      (∑ j, (a j : ℤ) * f j) + (v : ℤ) * f i := by
  have h := sum_update_add (fun j ↦ (a j : ℤ) * f j) i ((v : ℤ) * f i)
  have hfn : (fun j ↦ (Function.update a i v j : ℤ) * f j) =
      Function.update (fun j ↦ (a j : ℤ) * f j) i ((v : ℤ) * f i) :=
    funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
  rw [← hfn] at h; exact h

private lemma mem_nsmul_image_fin_iff {k : ℕ} (f : Fin k → ℤ) (η : ℕ) (z : ℤ) :
    z ∈ η • Finset.univ.image f ↔
      ∃ a : Fin k → ℕ, ∑ i, a i = η ∧ ∑ i, (a i : ℤ) * f i = z := by
  induction η generalizing z with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero]; constructor
    · rintro rfl; exact ⟨0, by simp, by simp⟩
    · rintro ⟨a, ha0, hsum⟩
      have haz : ∀ i, a i = 0 := fun i ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq ha0)
      rw [← hsum]; simp [haz]
  | succ η ih =>
    rw [succ_nsmul, Finset.mem_add]; constructor
    · rintro ⟨u, hu, x, hx, rfl⟩
      obtain ⟨a, ha, rfl⟩ := (ih u).mp hu; obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨Function.update a i₀ (a i₀ + 1),
        by have := sum_update_add a i₀ (a i₀ + 1); omega, ?_⟩
      have hv := sum_update_int a f i₀ (a i₀ + 1); push_cast at hv; linarith
    · rintro ⟨a, ha, rfl⟩
      have hex : ∃ i₀ : Fin k, 0 < a i₀ := by
        by_contra hnot; push Not at hnot
        have : ∑ i : Fin k, a i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hnot i)
        omega
      obtain ⟨i₀, hi₀⟩ := hex; let a' := Function.update a i₀ (a i₀ - 1)
      have ha' : ∑ i, a' i = η := by have := sum_update_add a i₀ (a i₀ - 1); dsimp [a']; omega
      have hv := sum_update_int a f i₀ (a i₀ - 1)
      have hsum : ∑ i, (a i : ℤ) * f i = (∑ i, (a' i : ℤ) * f i) + f i₀ := by
        dsimp [a'] at hv ⊢; zify [hi₀] at hv; linarith
      exact ⟨∑ i, (a' i : ℤ) * f i, (ih _).mpr ⟨a', ha', rfl⟩, f i₀,
        Finset.mem_image_of_mem f (Finset.mem_univ i₀), hsum.symm⟩

private noncomputable def geomTrunc (m : ℕ) : PowerSeries ℝ :=
  ∑ k ∈ Finset.range m, PowerSeries.X ^ k

private lemma one_sub_X_mul_geomTrunc (m : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℝ) * geomTrunc m = 1 - PowerSeries.X ^ m := by
  dsimp [geomTrunc]; rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ by
    rw [sub_mul, one_mul, ← pow_succ']]
  simpa using Finset.sum_range_sub' (fun k ↦ (PowerSeries.X : PowerSeries ℝ) ^ k) m

private def boxesCount (m d t : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter fun c ↦ ∑ i, c i = t).card

private lemma sum_boxesCount_le (m d B : ℕ) :
    ((Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter
      fun c ↦ ∑ i, c i ≤ B).card = ∑ t ∈ Finset.range (B + 1), boxesCount m d t := by
  have hpart : (Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter
      (fun c ↦ ∑ i, c i ≤ B) = (Finset.range (B + 1)).biUnion fun t ↦
        (Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter fun c ↦ ∑ i, c i = t := by
    ext c; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_biUnion,
      Finset.mem_range]
    exact ⟨fun ⟨hc, hle⟩ ↦ ⟨∑ i, c i, by omega, hc, rfl⟩,
      fun ⟨t, ht, hc, hsum⟩ ↦ ⟨hc, by omega⟩⟩
  have hdisj : (Finset.range (B + 1) : Set ℕ).PairwiseDisjoint fun t ↦
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter fun c ↦ ∑ i, c i = t := by
    intro t₁ _ t₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro c h1 h2; simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.card_biUnion hdisj]; rfl

private lemma coeff_geomTrunc (m k : ℕ) :
    PowerSeries.coeff k (geomTrunc m) = if k < m then 1 else 0 := by
  simp only [geomTrunc, map_sum, PowerSeries.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]

private lemma coeff_geomTrunc_pow (m d t : ℕ) :
    PowerSeries.coeff t (geomTrunc m ^ d) = (boxesCount m d t : ℝ) := by
  induction d generalizing t with
  | zero =>
    rw [pow_zero]; dsimp [boxesCount]
    have hpi : (Fintype.piFinset fun _ : Fin 0 ↦ Finset.range m) = {Fin.elim0} := by
      ext c; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
    rw [hpi]; cases t with
    | zero => simp
    | succ t => simp [PowerSeries.coeff_one]
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ i ∈ Finset.range (t + 1),
        PowerSeries.coeff i (geomTrunc m ^ d) * PowerSeries.coeff (t - i) (geomTrunc m) =
        ∑ k ∈ Finset.range (min (t + 1) m), (boxesCount m d (t - k) : ℝ) := by
      rw [← Finset.sum_range_reflect (fun i ↦
        PowerSeries.coeff i (geomTrunc m ^ d) * PowerSeries.coeff (t - i) (geomTrunc m)) (t + 1)]
      have h1 : ∀ k ∈ Finset.range (t + 1),
          PowerSeries.coeff (t + 1 - 1 - k) (geomTrunc m ^ d) *
            PowerSeries.coeff (t - (t + 1 - 1 - k)) (geomTrunc m) =
            if k < m then (boxesCount m d (t - k) : ℝ) else 0 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [show t + 1 - 1 - k = t - k by omega, show t - (t - k) = k by omega, ih,
          coeff_geomTrunc]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hsum]; norm_cast
    let S_all := (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range m).filter
      fun c ↦ ∑ i, c i = t
    let T_sig := (Finset.range (min (t + 1) m)).sigma fun k ↦
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter fun c ↦ ∑ i, c i = t - k
    have himg : S_all = T_sig.image (fun p ↦ Fin.snoc p.2 p.1) := by
      ext c; simp only [S_all, T_sig, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_range, Sigma.exists]; constructor
      · rintro ⟨hc_lt, hc_sum⟩
        have hlast : c (Fin.last d) ≤ t := by
          rw [← hc_sum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
        refine ⟨c (Fin.last d), fun i ↦ c i.castSucc, ⟨by have := hc_lt (Fin.last d); omega,
          fun i ↦ hc_lt i.castSucc, by have := Fin.sum_univ_castSucc c; dsimp only; omega⟩, ?_⟩
        funext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
      · rintro ⟨k, c', ⟨hk, hc', hcs⟩, rfl⟩
        refine ⟨fun i ↦ Fin.lastCases (by simpa using (by omega : k < m))
          (fun j ↦ by simpa using hc' j) i, ?_⟩
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_last, Fin.snoc_castSucc]; omega
    have hinj : Set.InjOn
        (fun p : (k : ℕ) × (Fin d → ℕ) ↦ (Fin.snoc (α := fun _ ↦ ℕ) p.2 p.1 : Fin (d + 1) → ℕ))
        T_sig := by
      rintro ⟨k₁, c₁⟩ _ ⟨k₂, c₂⟩ _ h
      have hk : k₁ = k₂ := by simpa using congrFun h (Fin.last d)
      subst hk; congr 1; funext i; simpa using congrFun h i.castSucc
    change _ = S_all.card; rw [himg, Finset.card_image_of_injOn hinj, Finset.card_sigma]; rfl

private lemma one_sub_X_mul_mk_one :
    (1 - PowerSeries.X : PowerSeries ℝ) * PowerSeries.mk 1 = 1 := by
  have hgeom := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : ℝ)
  rw [show (fun n : ℕ ↦ (1 : ℝ) ^ n) = (1 : ℕ → ℝ) from funext fun _ ↦ one_pow _,
    map_one, one_mul, mul_comm] at hgeom
  exact hgeom

private lemma choose_le_pow (n r : ℕ) : Nat.choose n r ≤ n ^ r := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero => simp
    | succ k =>
      calc Nat.choose (k + 1) (r + 1)
          ≤ Nat.choose (k + 1) (r + 1) * (r + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
        _ = (k + 1) * Nat.choose k r := (Nat.add_one_mul_choose_eq k r).symm
        _ ≤ (k + 1) * (k + 1) ^ r :=
            Nat.mul_le_mul_left _ ((ih k).trans (Nat.pow_le_pow_left (Nat.le_succ k) r))
        _ = (k + 1) ^ (r + 1) := (pow_succ' (k + 1) r).symm

private lemma choose_succ_div_le {d r : ℕ} (hd : 1 ≤ d) :
    (Nat.choose d (r + 1) : ℝ) / (d : ℝ) ≤ (Nat.choose (d - 1) r : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have h := Nat.add_one_mul_choose_eq (d - 1) r; rw [show d - 1 + 1 = d by omega] at h
  exact_mod_cast
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos r)).trans_eq h.symm).trans_eq (mul_comm _ _)

private lemma one_sub_X_pow_pow_eq_sum (m d : ℕ) :
    (1 - PowerSeries.X ^ m : PowerSeries ℝ) ^ d =
      ∑ k ∈ Finset.range (d + 1),
        ((-1 : ℝ) ^ k * (Nat.choose d k : ℝ)) • (PowerSeries.X : PowerSeries ℝ) ^ (k * m) := by
  rw [sub_eq_neg_add, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm m k, PowerSeries.smul_eq_C_mul,
    map_mul, map_pow, map_neg, map_one, map_natCast]; ring

private lemma seriesBigO_of_coeff_bound {h : ℕ} {a : ℕ → ℝ} {Q : ℕ → PowerSeries ℝ} {C : ℝ}
    (_hC : 0 ≤ C) (ha : ∀ n, 0 ≤ a n) (h0 : ∀ n, PowerSeries.coeff 0 (Q n) = 1)
    (hbd : ∀ n i, |PowerSeries.coeff i (Q n)| ≤ C * (a n) ^ i) :
    SeriesBigO h a Q := by
  rw [seriesBigO_iff]
  refine ⟨h0, fun i _ ↦ Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (ha n) i)]; exact hbd n i

end BaseAndSeriesHelpers

section SparseSetS

/-- Sparse component set `S_{m, ℓ} = {0, 1, m, ..., m^{ℓ - 2}}` in `ℤ`. -/
def sparseSetS (m ℓ : ℕ) : Finset ℤ :=
  insert 0 ((Finset.range (ℓ - 1)).image fun i : ℕ ↦ (m : ℤ) ^ i)

theorem sparseSetS_def (m ℓ : ℕ) :
    sparseSetS m ℓ = insert 0 ((Finset.range (ℓ - 1)).image fun i : ℕ ↦ (m : ℤ) ^ i) := by
  rfl

@[simp]
theorem mem_sparseSetS_iff {m ℓ : ℕ} {x : ℤ} :
    x ∈ sparseSetS m ℓ ↔ x = 0 ∨ ∃ i < ℓ - 1, x = (m : ℤ) ^ i := by
  simp [sparseSetS, eq_comm]

/-- Cardinality of `sparseSetS m ℓ` is `ℓ` for `2 ≤ m` and `2 ≤ ℓ`. -/
theorem sparseSetS_card {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) : (sparseSetS m ℓ).card = ℓ := by
  have hnot : (0 : ℤ) ∉ (Finset.range (ℓ - 1)).image fun i : ℕ ↦ (m : ℤ) ^ i := by
    rw [Finset.mem_image]; rintro ⟨i, _, hi⟩
    have : (0 : ℤ) < (m : ℤ) ^ i := pow_pos (by omega) i; omega
  rw [sparseSetS_def, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (pow_strictMono_int_of_two_le hm).injective,
    Finset.card_range]
  omega

private lemma mem_nsmul_sparseSetS_iff_digits {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (η : ℕ)
    (z : ℤ) :
    z ∈ η • sparseSetS m ℓ ↔
      ∃ n : ℕ, (n : ℤ) = z ∧
        n / m ^ (ℓ - 2) + ∑ i ∈ Finset.range (ℓ - 2), (n / m ^ i) % m ≤ η := by
  let d := ℓ - 2
  let f : Fin (d + 2) → ℤ := fun i ↦ if i.1 < d + 1 then (m : ℤ) ^ i.1 else 0
  have hf_cast : ∀ i : Fin (d + 1), f i.castSucc = (m : ℤ) ^ i.1 :=
    fun i ↦ by dsimp [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd i.2 h
  have hf_last : f (Fin.last (d + 1)) = 0 := by
    dsimp [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hS_eq : sparseSetS m ℓ = Finset.univ.image f := by
    ext x
    simp only [mem_sparseSetS_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨Fin.last (d + 1), hf_last⟩
      · exact ⟨Fin.castSucc ⟨i, by omega⟩, hf_cast ⟨i, by omega⟩⟩
    · rintro ⟨i, rfl⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with hi | hi
      · rw [show i = Fin.castSucc ⟨i.1, hi⟩ from Fin.ext rfl, hf_cast]
        exact Or.inr ⟨i.1, by omega, rfl⟩
      · rw [show i = Fin.last (d + 1) from Fin.ext hi, hf_last]; exact Or.inl rfl
  rw [hS_eq, mem_nsmul_image_fin_iff f η z]; constructor
  · rintro ⟨a, ha_sum, rfl⟩
    let a' : Fin (d + 1) → ℕ := fun i ↦ a i.castSucc
    let n : ℕ := ∑ i : Fin (d + 1), a' i * m ^ i.1
    have hn_eq : (n : ℤ) = ∑ i : Fin (d + 2), (a i : ℤ) * f i := by
      rw [Fin.sum_univ_castSucc, hf_last, mul_zero, add_zero]
      dsimp [n, a']; push_cast; exact (Finset.sum_congr rfl fun i _ ↦ by rw [hf_cast]).symm
    have hred := (normal_form_reduction hm (∑ i, a' i) a' rfl).1
    have ha'_le : ∑ i : Fin (d + 1), a' i ≤ η := by
      have := Fin.sum_univ_castSucc a
      exact (Nat.le_add_right _ _ |>.trans_eq this.symm).trans_eq ha_sum
    refine ⟨n, hn_eq, ?_⟩
    rw [show ℓ - 2 = d by rfl, ← sum_normDigits_eq (m := m) (d := d) (n := n)]
    exact hred.trans ha'_le
  · rintro ⟨n, rfl, hle⟩
    let a : Fin (d + 2) → ℕ :=
      Fin.lastCases (η - ∑ i : Fin (d + 1), normDigits m d n i) (normDigits m d n)
    refine ⟨a, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]; simp only [a, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hsum_eq : ∑ i : Fin (d + 1), normDigits m d n i =
          n / m ^ (ℓ - 2) + ∑ i ∈ Finset.range (ℓ - 2), (n / m ^ i) % m := sum_normDigits_eq
      omega
    · rw [Fin.sum_univ_castSucc, hf_last, mul_zero, add_zero]
      have hrest : ∑ i : Fin (d + 1), (a i.castSucc : ℤ) * f i.castSucc =
          ((∑ i : Fin (d + 1), normDigits m d n i * m ^ i.1 : ℕ) : ℤ) := by
        push_cast; exact Finset.sum_congr rfl fun i _ ↦ by simp [a, hf_cast]
      rw [hrest, sum_normDigits_mul_pow hm]

private lemma card_nsmul_sparseSetS_eq_coeff {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (η : ℕ) :
    ((η • sparseSetS m ℓ).card : ℝ) =
      PowerSeries.coeff η (geomTrunc m ^ (ℓ - 2) * (PowerSeries.mk 1) ^ 2) := by
  let d := ℓ - 2
  let Q_S := (Finset.range (η + 1)).sigma fun t ↦
    ((Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter fun c ↦ ∑ i, c i = t) ×ˢ
      Finset.range (η - t + 1)
  have himg : η • sparseSetS m ℓ = Q_S.image fun p ↦ (toNatBox m d p.2.1 p.2.2 : ℤ) := by
    ext z; simp only [mem_nsmul_sparseSetS_iff_digits hm hℓ η z, Finset.mem_image, Q_S,
      Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range, Sigma.exists]; constructor
    · rintro ⟨n, rfl, hn_le⟩
      let c : Fin d → ℕ := fun i ↦ (n / m ^ i.1) % m
      have hsum_d : ∑ i, c i + n / m ^ d ≤ η := by
        rwa [Fin.sum_univ_eq_sum_range (fun k ↦ (n / m ^ k) % m) d, add_comm]
      have hc_le : ∑ i, c i ≤ η := le_trans (Nat.le_add_right _ _) hsum_d
      exact ⟨∑ i, c i, (c, n / m ^ d), ⟨Nat.lt_succ_of_le hc_le,
        ⟨fun i ↦ Nat.mod_lt _ (by omega), rfl⟩,
        Nat.lt_succ_of_le (Nat.le_sub_of_add_le' hsum_d)⟩, by dsimp; rw [← eq_toNatBox hm]⟩
    · rintro ⟨t, ⟨c, q⟩, ⟨_, ⟨hc, hct⟩, hq⟩, rfl⟩
      simp only at hc hct hq
      obtain ⟨hd, hdig⟩ := toNatBox_div_mod hm hc q
      have hsum_d : ∑ i ∈ Finset.range d, (toNatBox m d c q / m ^ i) % m = ∑ i : Fin d, c i := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (toNatBox m d c q / m ^ k) % m) d]
        exact Finset.sum_congr rfl fun i _ ↦ hdig i
      exact ⟨toNatBox m d c q, rfl, by rw [hd, hsum_d]; omega⟩
  have hinj : Set.InjOn
      (fun p : (t : ℕ) × ((Fin d → ℕ) × ℕ) ↦ (toNatBox m d p.2.1 p.2.2 : ℤ)) Q_S := by
    rintro ⟨t₁, c₁, q₁⟩ hp₁ ⟨t₂, c₂, q₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Q_S, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_range] at hp₁ hp₂
    obtain ⟨rfl, rfl⟩ := toNatBox_inj hm hp₁.2.1.1 hp₂.2.1.1 (Int.ofNat.inj heq)
    have ht : t₁ = t₂ := hp₁.2.1.2.symm.trans hp₂.2.1.2
    subst ht; rfl
  have hcard : (η • sparseSetS m ℓ).card =
      ∑ t ∈ Finset.range (η + 1), boxesCount m d t * (η - t + 1) := by
    rw [himg, Finset.card_image_of_injOn hinj, Finset.card_sigma]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Finset.card_product, Finset.card_range]; rfl
  rw [hcard, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; push_cast
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [coeff_geomTrunc_pow, PowerSeries.mk_one_sq, PowerSeries.coeff_mk]

/-- Exact rational generating function for `sparseSetS m ℓ`:
`(1 - X)^ℓ * F_{S_{m,ℓ}}(X) = (1 - X^m)^{ℓ - 2}`. -/
theorem lemmaHSML_exact {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * genFunc (sparseSetS m ℓ) =
      (1 - PowerSeries.X ^ m) ^ (ℓ - 2) := by
  have hgen : genFunc (sparseSetS m ℓ) = geomTrunc m ^ (ℓ - 2) * (PowerSeries.mk 1) ^ 2 := by
    ext η; rw [coeff_genFunc, card_nsmul_sparseSetS_eq_coeff hm hℓ η]
  have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ =
      (1 - PowerSeries.X) ^ (ℓ - 2) * (1 - PowerSeries.X) ^ 2 := by
    rw [← pow_add, show (ℓ - 2) + 2 = ℓ by omega]
  rw [hgen]; calc (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ *
        (geomTrunc m ^ (ℓ - 2) * (PowerSeries.mk 1) ^ 2)
      = ((1 - PowerSeries.X) * geomTrunc m) ^ (ℓ - 2) *
          ((1 - PowerSeries.X) * PowerSeries.mk 1) ^ 2 := by rw [hpow, mul_pow, mul_pow]; ring
    _ = (1 - PowerSeries.X ^ m) ^ (ℓ - 2) := by
        rw [one_sub_X_mul_geomTrunc, one_sub_X_mul_mk_one, one_pow, mul_one]

/-- Quantitative expansion `(1 - X)^ℓ * F_{S_{m,ℓ}}(X) = 1 - (ℓ - 2) X^m Q` with
`Q.coeff 0 = 1` and `|Q.coeff i| ≤ ℓ^i`. -/
theorem lemmaHSML_factor {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    ∃ Q : PowerSeries ℝ, PowerSeries.coeff 0 Q = 1 ∧
      (∀ i, |PowerSeries.coeff i Q| ≤ (ℓ : ℝ) ^ i) ∧
      (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * genFunc (sparseSetS m ℓ) =
        1 - ((ℓ - 2 : ℕ) : ℝ) • PowerSeries.X ^ m * Q := by
  rw [lemmaHSML_exact hm hℓ]
  rcases Nat.eq_or_lt_of_le hℓ with rfl | hℓ3
  · refine ⟨1, by simp, fun i ↦ by cases i <;> simp, by simp⟩
  · let d := ℓ - 2; have hd : 1 ≤ d := by omega
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    let Q : PowerSeries ℝ := ∑ r ∈ Finset.range d,
      (((-1 : ℝ) ^ r * (Nat.choose d (r + 1) : ℝ)) / (d : ℝ)) •
        (PowerSeries.X : PowerSeries ℝ) ^ (r * m)
    refine ⟨Q, ?_, fun i ↦ ?_, ?_⟩
    · dsimp [Q]; rw [map_sum]
      simp_rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
      rw [Finset.sum_eq_single 0]
      · simp [hd0]
      · intro r _ hr0; simp [hr0, show m ≠ 0 by omega]
      · intro h0; exact absurd (Finset.mem_range.mpr hd) h0
    · dsimp [Q]; rw [map_sum]
      simp_rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow]
      by_cases hex : ∃ r₀ ∈ Finset.range d, i = r₀ * m
      · obtain ⟨r₀, hr₀, rfl⟩ := hex; rw [Finset.sum_eq_single r₀]
        · simp only [↓reduceIte, mul_one, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, Nat.abs_cast]
          have hdiv : (Nat.choose d (r₀ + 1) : ℝ) / (d : ℝ) ≤ (d : ℝ) ^ r₀ :=
            (choose_succ_div_le hd).trans (by exact_mod_cast
              (choose_le_pow (d - 1) r₀).trans (Nat.pow_le_pow_left (by omega) r₀))
          have h1 : (d : ℝ) ^ r₀ ≤ (ℓ : ℝ) ^ r₀ := by gcongr; exact_mod_cast (by omega : d ≤ ℓ)
          exact hdiv.trans (h1.trans (pow_le_pow_right₀
            (by exact_mod_cast (by omega : 1 ≤ ℓ)) (Nat.le_mul_of_pos_right r₀ (by omega))))
        · intro r _ hne
          simp [show r₀ * m ≠ r * m from
            fun h ↦ hne (Nat.eq_of_mul_eq_mul_right (by omega) h).symm]
        · intro hnot; exact absurd hr₀ hnot
      · rw [Finset.sum_eq_zero]
        · simp
        · intro r hr; rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨r, hr, h⟩ hex, mul_zero]
    · rw [one_sub_X_pow_pow_eq_sum m d, Finset.sum_range_succ', add_comm,
        show ((-1 : ℝ) ^ 0 * (Nat.choose d 0 : ℝ)) • (PowerSeries.X : PowerSeries ℝ) ^ (0 * m) =
          1 by simp,
        sub_eq_add_neg]; congr 1
      dsimp [Q]; rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_smul_comm, smul_smul, ← pow_add, show m + r * m = (r + 1) * m by ring,
        ← neg_smul]; congr 1
      rw [pow_succ']; field_simp [hd0]; ring

/-- Exact difference identity for consecutive `sparseSetS m ℓ`:
`(1 - X)^ℓ F_{S_{m,ℓ}}(X) - (1 - X)^{ℓ+1} F_{S_{m,ℓ+1}}(X) = X^m (1 - X^m)^{ℓ - 2}`. -/
theorem lemmaHSML_diff {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * genFunc (sparseSetS m ℓ) -
        (1 - PowerSeries.X : PowerSeries ℝ) ^ (ℓ + 1) * genFunc (sparseSetS m (ℓ + 1)) =
      PowerSeries.X ^ m * (1 - PowerSeries.X ^ m) ^ (ℓ - 2) := by
  rw [lemmaHSML_exact hm hℓ, lemmaHSML_exact hm (by omega : 2 ≤ ℓ + 1),
    show ℓ + 1 - 2 = (ℓ - 2) + 1 by omega, pow_succ]
  ring

/-- Asymptotic `SeriesBigO` version of `lemmaHSML_factor` for any family `ℓ : ℕ → ℕ`. -/
theorem lemmaHSML_asymptotic (h : ℕ) {m : ℕ} (hm : 2 ≤ m) {ℓ : ℕ → ℕ} (hℓ : ∀ n, 2 ≤ ℓ n) :
    ∃ Q : ℕ → PowerSeries ℝ,
      SeriesBigO h (fun n ↦ (ℓ n : ℝ)) Q ∧
      ∀ n, (1 - PowerSeries.X : PowerSeries ℝ) ^ (ℓ n) * genFunc (sparseSetS m (ℓ n)) =
        1 - ((ℓ n - 2 : ℕ) : ℝ) • PowerSeries.X ^ m * Q n := by
  choose Q hQ0 hQbd hQeq using fun n ↦ lemmaHSML_factor hm (hℓ n)
  exact ⟨Q, seriesBigO_of_coeff_bound zero_le_one (fun n ↦ Nat.cast_nonneg _) hQ0
    (fun n i ↦ by simpa using hQbd n i), hQeq⟩

end SparseSetS

section SparseSetT

/-- Sparse component set `T_{m, ℓ} = {1, m, m^2, ..., m^{ℓ - 1}}` in `ℤ`. -/
def sparseSetT (m ℓ : ℕ) : Finset ℤ :=
  (Finset.range ℓ).image fun i : ℕ ↦ (m : ℤ) ^ i

theorem sparseSetT_def (m ℓ : ℕ) :
    sparseSetT m ℓ = (Finset.range ℓ).image fun i : ℕ ↦ (m : ℤ) ^ i := by
  rfl

@[simp]
theorem mem_sparseSetT_iff {m ℓ : ℕ} {x : ℤ} :
    x ∈ sparseSetT m ℓ ↔ ∃ i < ℓ, x = (m : ℤ) ^ i := by
  simp [sparseSetT, eq_comm]

/-- Cardinality of `sparseSetT m ℓ` is `ℓ` for `2 ≤ m` and `2 ≤ ℓ`. -/
theorem sparseSetT_card {m ℓ : ℕ} (hm : 2 ≤ m) (_hℓ : 2 ≤ ℓ) : (sparseSetT m ℓ).card = ℓ := by
  rw [sparseSetT_def,
    Finset.card_image_of_injective _ (pow_strictMono_int_of_two_le hm).injective,
    Finset.card_range]

/-- Truncated base-`m` normal-form digit sum
`⌊n / m^{ℓ - 1}⌋ + ∑_{i < ℓ - 1} ((n / m^i) mod m)`. -/
def normWeight (m ℓ n : ℕ) : ℕ :=
  n / m ^ (ℓ - 1) + ∑ i ∈ Finset.range (ℓ - 1), (n / m ^ i) % m

theorem normWeight_def (m ℓ n : ℕ) :
    normWeight m ℓ n = n / m ^ (ℓ - 1) + ∑ i ∈ Finset.range (ℓ - 1), (n / m ^ i) % m := by
  rfl

private lemma normWeight_eq_sum_normDigits (m ℓ n : ℕ) :
    normWeight m ℓ n = ∑ i : Fin ((ℓ - 1) + 1), normDigits m (ℓ - 1) n i := by
  rw [normWeight_def, sum_normDigits_eq]

private lemma normWeight_le_and_dvd {m ℓ n : ℕ} (hm : 2 ≤ m) :
    normWeight m ℓ n ≤ n ∧ (m - 1) ∣ (n - normWeight m ℓ n) := by
  let a : Fin ((ℓ - 1) + 1) → ℕ := fun i ↦ if i = 0 then n else 0
  have ha_val : ∑ i, a i * m ^ i.1 = n := by
    rw [Finset.sum_eq_single 0]
    · simp [a]
    · intro b _ hb; simp [a, hb]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  simpa [ha_val, normWeight_eq_sum_normDigits] using normal_form_reduction hm n a (by simp [a])

theorem normWeight_le_self {m ℓ n : ℕ} (hm : 2 ≤ m) : normWeight m ℓ n ≤ n :=
  (normWeight_le_and_dvd hm).1

theorem sub_one_dvd_self_sub_normWeight {m ℓ n : ℕ} (hm : 2 ≤ m) :
    (m - 1) ∣ (n - normWeight m ℓ n) :=
  (normWeight_le_and_dvd hm).2

private lemma pullback_norm_form {m d : ℕ} (hm : 2 ≤ m) (n η : ℕ) (hle : η ≤ n) :
    ∀ j (a : Fin (d + 1) → ℕ), ∑ i, a i + j * (m - 1) = η → ∑ i, a i * m ^ i.1 = n →
      ∃ b : Fin (d + 1) → ℕ, ∑ i, b i = η ∧ ∑ i, b i * m ^ i.1 = n := by
  intro j; induction j with
  | zero => intro a ha hn; simp only [zero_mul, add_zero] at ha; exact ⟨a, ha, hn⟩
  | succ j ih =>
    intro a ha hn
    have hlt : ∑ i, a i < ∑ i, a i * m ^ i.1 := by
      have hpos : 0 < (j + 1) * (m - 1) := Nat.mul_pos (Nat.succ_pos j) (by omega); omega
    have hex : ∃ i₀ : Fin (d + 1), i₀ ≠ 0 ∧ 0 < a i₀ := by
      by_contra hnot; push Not at hnot
      have heq : ∑ i : Fin (d + 1), a i * m ^ i.1 = ∑ i : Fin (d + 1), a i :=
        Finset.sum_congr rfl fun i _ ↦ if hi : i = 0 then by subst hi; simp
          else by simp [Nat.eq_zero_of_le_zero (hnot i hi)]
      omega
    obtain ⟨i₀, hi₀_ne, hi₀_pos⟩ := hex
    have hi₀_val : 0 < i₀.1 := Nat.pos_of_ne_zero fun h ↦ hi₀_ne (Fin.ext h)
    let k₀ : Fin (d + 1) := ⟨i₀.1 - 1, by omega⟩
    have hik : i₀ ≠ k₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀] at this; omega
    let b1 := Function.update a i₀ (a i₀ - 1); let b := Function.update b1 k₀ (b1 k₀ + m)
    have hb1_k : b1 k₀ = a k₀ := Function.update_of_ne hik.symm _ _
    have hs1 := sum_update_add a i₀ (a i₀ - 1); have hs2 := sum_update_add b1 k₀ (b1 k₀ + m)
    have hv1 := sum_update_mul_pow a i₀ (a i₀ - 1) m
    have hv2 := sum_update_mul_pow b1 k₀ (b1 k₀ + m) m
    have hpow : (m : ℤ) ^ i₀.1 = (m : ℤ) * (m : ℤ) ^ k₀.1 := by
      dsimp [k₀]; rw [← pow_succ', show i₀.1 - 1 + 1 = i₀.1 by omega]
    exact ih b (by dsimp [b, b1] at *; rw [Nat.succ_mul] at ha; omega) (by
      dsimp [b, b1] at hv1 hv2 ⊢; zify [hi₀_pos] at hv1 hv2 hb1_k ⊢
      rw [hb1_k] at hv2; rw [hpow] at hv1; linarith)

private lemma mem_nsmul_sparseSetT_iff_z {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (η : ℕ) (z : ℤ) :
    z ∈ η • sparseSetT m ℓ ↔
      ∃ n : ℕ, (n : ℤ) = z ∧ normWeight m ℓ n ≤ η ∧
        (m - 1) ∣ (η - normWeight m ℓ n) ∧ η ≤ n := by
  let d := ℓ - 1; have hd_eq : d + 1 = ℓ := by omega
  let f : Fin (d + 1) → ℤ := fun i ↦ (m : ℤ) ^ i.1
  have hT_eq : sparseSetT m ℓ = Finset.univ.image f := by
    ext x; simp only [mem_sparseSetT_iff, Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, by omega⟩, hx.symm⟩, fun ⟨i, hx⟩ ↦ ⟨i.1, by omega, hx.symm⟩⟩
  rw [hT_eq, mem_nsmul_image_fin_iff f η z]; constructor
  · rintro ⟨a, ha_sum, rfl⟩
    let n : ℕ := ∑ i : Fin (d + 1), a i * m ^ i.1
    have hred := normal_form_reduction hm η a ha_sum
    have hle_n : η ≤ n := by
      rw [← ha_sum]
      exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    rw [← normWeight_eq_sum_normDigits] at hred
    exact ⟨n, by dsimp [n, f]; push_cast; rfl, hred.1, hred.2, hle_n⟩
  · rintro ⟨n, rfl, hnorm, ⟨j, hj⟩, hle⟩
    refine (pullback_norm_form hm n η hle j (normDigits m d n) ?_
      (sum_normDigits_mul_pow hm)).imp fun b ⟨hb1, hb2⟩ ↦ ⟨hb1, by dsimp [f]; exact_mod_cast hb2⟩
    rw [← normWeight_eq_sum_normDigits]; rw [mul_comm] at hj; omega

/-- Characterization of `η • sparseSetT m ℓ` via truncated normal-form weight. -/
theorem mem_nsmul_sparseSetT_iff {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (η n : ℕ) :
    (n : ℤ) ∈ η • sparseSetT m ℓ ↔
      normWeight m ℓ n ≤ η ∧ (m - 1) ∣ (η - normWeight m ℓ n) ∧ η ≤ n := by
  rw [mem_nsmul_sparseSetT_iff_z hm hℓ η (n : ℤ)]
  exact ⟨fun ⟨_, hn', h⟩ ↦ by cases Int.ofNat.inj hn'; exact h, fun h ↦ ⟨n, rfl, h⟩⟩

private noncomputable def invOneSubXPow (u : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ if u ∣ k then 1 else 0

private lemma one_sub_X_pow_mul_invOneSubXPow {u : ℕ} (hu : 1 ≤ u) :
    (1 - PowerSeries.X ^ u : PowerSeries ℝ) * invOneSubXPow u = 1 := by
  ext η; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  rcases Nat.lt_or_ge η u with hlt | hle
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), sub_zero]
    cases η with
    | zero => simp [invOneSubXPow]
    | succ t =>
      have hndvd : ¬ u ∣ t + 1 := fun ⟨r, hr⟩ ↦ by
        rcases Nat.eq_zero_or_pos r with rfl | hrp
        · simp at hr
        · have := Nat.le_mul_of_pos_right u hrp; omega
      simp [invOneSubXPow, hndvd, PowerSeries.coeff_one]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    have hdvd_iff : u ∣ η ↔ u ∣ η - u :=
      ⟨fun ⟨r, hr⟩ ↦ by
        rcases Nat.eq_zero_or_pos r with rfl | hrp
        · simp at hr; omega
        · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrp.ne'
          rw [Nat.mul_succ] at hr; exact ⟨r', by omega⟩,
       fun ⟨r, hr⟩ ↦ ⟨r + 1, by rw [Nat.mul_succ]; omega⟩⟩
    have h1 : PowerSeries.coeff η (1 : PowerSeries ℝ) = 0 := by
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega)]
    by_cases hd : u ∣ η
    · simp [invOneSubXPow, h1, hd, hdvd_iff.mp hd]
    · simp [invOneSubXPow, h1, hd, mt hdvd_iff.mpr hd]

private lemma coeff_mul_invOneSubXPow {u η : ℕ} (hu : 1 ≤ u) (Q : PowerSeries ℝ) :
    PowerSeries.coeff η (Q * invOneSubXPow u) =
      ∑ j ∈ Finset.range (η / u + 1), PowerSeries.coeff (η - j * u) Q := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect _ (η + 1)]
  have href : ∀ k ∈ Finset.range (η + 1),
      PowerSeries.coeff (η + 1 - 1 - k, η - (η + 1 - 1 - k)).1 Q *
        PowerSeries.coeff (η + 1 - 1 - k, η - (η + 1 - 1 - k)).2 (invOneSubXPow u) =
        if u ∣ k then PowerSeries.coeff (η - k) Q else 0 := fun k hk ↦ by
    rw [Finset.mem_range] at hk; dsimp only
    rw [show η + 1 - 1 - k = η - k by omega, show η - (η - k) = k by omega,
      invOneSubXPow, PowerSeries.coeff_mk, mul_ite, mul_one, mul_zero]
  have hset : (Finset.range (η + 1)).filter (u ∣ ·) =
      (Finset.range (η / u + 1)).image (· * u) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]; constructor
    · rintro ⟨hk, r, rfl⟩
      exact ⟨r, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hu).mpr (by linarith)), mul_comm r u⟩
    · rintro ⟨r, hr, rfl⟩
      have := (Nat.le_div_iff_mul_le hu).mp (Nat.lt_succ_iff.mp hr)
      exact ⟨by omega, r, mul_comm r u⟩
  rw [Finset.sum_congr rfl href, ← Finset.sum_filter, hset,
    Finset.sum_image fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_right hu h]

private lemma coeff_X_pow_mul_floor {u η : ℕ} (hu : 1 ≤ u) :
    PowerSeries.coeff η (PowerSeries.X ^ u * (PowerSeries.mk 1 * invOneSubXPow u)) =
      ((η / u : ℕ) : ℝ) := by
  have hmk : ∀ s : ℕ, PowerSeries.coeff s (PowerSeries.mk 1 * invOneSubXPow u) =
      ((s / u + 1 : ℕ) : ℝ) := fun s ↦ by rw [coeff_mul_invOneSubXPow hu]; simp
  rw [PowerSeries.coeff_X_pow_mul']; by_cases hle : u ≤ η
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), hmk]; norm_cast
    have hdiv := Nat.add_div_right (η - u) hu
    rw [show η - u + u = η by omega] at hdiv; exact hdiv.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]; norm_cast
    exact (Nat.div_eq_of_lt (by omega)).symm

private lemma card_nsmul_sparseSetT_add_div {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (η : ℕ) :
    ((η • sparseSetT m ℓ).card : ℝ) + ((η / (m - 1) : ℕ) : ℝ) =
      PowerSeries.coeff η
        (geomTrunc m ^ (ℓ - 1) * PowerSeries.mk 1 * invOneSubXPow (m - 1)) := by
  let d := ℓ - 1; let u := m - 1; have hu : 1 ≤ u := by omega
  let Q_T := (Finset.range (η / u + 1)).sigma fun j ↦
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range m).filter fun c ↦ ∑ i, c i ≤ η - j * u
  let S_img := Q_T.image fun p ↦ (toNatBox m d p.2 (η - p.1 * u - ∑ i, p.2 i) : ℤ)
  have hS_iff : ∀ z : ℤ, z ∈ S_img ↔
      ∃ n : ℕ, (n : ℤ) = z ∧ normWeight m ℓ n ≤ η ∧ u ∣ (η - normWeight m ℓ n) := fun z ↦ by
    simp only [S_img, Finset.mem_image, Q_T, Finset.mem_sigma, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_range, Sigma.exists]; constructor
    · rintro ⟨j, c, ⟨hj, hc, hsum⟩, rfl⟩
      have hj_mul : j * u ≤ η := (Nat.le_div_iff_mul_le hu).mp (Nat.lt_succ_iff.mp hj)
      let q := η - j * u - ∑ i, c i
      obtain ⟨hd, hdig⟩ := toNatBox_div_mod hm hc q
      have hnw : normWeight m ℓ (toNatBox m d c q) = q + ∑ i : Fin d, c i := by
        rw [normWeight_def, show ∑ i ∈ Finset.range d, (toNatBox m d c q / m ^ i) % m =
            ∑ i : Fin d, c i by
          rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (toNatBox m d c q / m ^ k) % m) d]
          exact Finset.sum_congr rfl fun i _ ↦ hdig i]
        change _ / m ^ d + _ = _; rw [hd]
      exact ⟨toNatBox m d c q, rfl, by omega, ⟨j, by have := mul_comm u j; omega⟩⟩
    · rintro ⟨n, rfl, hnw, ⟨j, hj⟩⟩
      let c : Fin d → ℕ := fun i ↦ (n / m ^ i.1) % m
      have hsum_eq : ∑ i : Fin d, c i + n / m ^ d = normWeight m ℓ n := by
        rw [normWeight_def, Fin.sum_univ_eq_sum_range (fun k ↦ (n / m ^ k) % m) d, add_comm]
      have hnw_j : normWeight m ℓ n + j * u = η := by
        rw [mul_comm j u, ← hj]; exact Nat.add_sub_of_le hnw
      have hsum_j : ∑ i : Fin d, c i + n / m ^ d = η - j * u := by rw [hsum_eq]; omega
      refine ⟨j, c, ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hu).mpr (by omega)),
        fun i ↦ Nat.mod_lt _ (by omega), le_trans (Nat.le_add_right _ _) hsum_j.le⟩, ?_⟩
      rw [← hsum_j, Nat.add_sub_cancel_left, ← eq_toNatBox hm]
  let O_set := (Finset.Icc 1 (η / u)).image fun j ↦ ((η - j * u : ℕ) : ℤ)
  have hS_union : S_img = (η • sparseSetT m ℓ) ∪ O_set := by
    ext z; rw [Finset.mem_union, hS_iff, mem_nsmul_sparseSetT_iff_z hm hℓ]
    simp only [O_set, Finset.mem_image, Finset.mem_Icc]; constructor
    · rintro ⟨n, rfl, hnw, hdvd⟩
      rcases le_or_gt η n with hle | hlt
      · exact Or.inl ⟨n, rfl, hnw, hdvd, hle⟩
      · obtain ⟨a, ha⟩ := hdvd
        obtain ⟨b, hb⟩ := sub_one_dvd_self_sub_normWeight (m := m) (ℓ := ℓ) (n := n) hm
        have hnw_n := normWeight_le_self (m := m) (ℓ := ℓ) (n := n) hm
        obtain ⟨j, hj⟩ : u ∣ (η - n) := ⟨a - b, by
          zify [hnw, hnw_n, show n ≤ η by omega] at ha hb ⊢
          have hba : (b : ℤ) ≤ a := by nlinarith
          rw [show ((a - b : ℕ) : ℤ) = (a : ℤ) - b by omega]; linarith⟩
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hj; omega
        exact Or.inr ⟨j, ⟨hj1, (Nat.le_div_iff_mul_le hu).mpr (by rw [mul_comm]; omega)⟩,
          by have := mul_comm j u; omega⟩
    · rintro (⟨n, rfl, hnw, hdvd, _⟩ | ⟨j, ⟨_, hj_le⟩, rfl⟩)
      · exact ⟨n, rfl, hnw, hdvd⟩
      · have hj_mul : j * u ≤ η := (Nat.le_div_iff_mul_le hu).mp hj_le
        obtain ⟨b, hb⟩ := sub_one_dvd_self_sub_normWeight (m := m) (ℓ := ℓ) (n := η - j * u) hm
        have hnw_n := normWeight_le_self (m := m) (ℓ := ℓ) (n := η - j * u) hm
        refine ⟨η - j * u, rfl, (normWeight_le_self hm).trans (Nat.sub_le _ _), j + b, ?_⟩
        rw [mul_add, show u * b = (m - 1) * b from rfl, ← hb, mul_comm u j]; omega
  have hdisj : Disjoint (η • sparseSetT m ℓ) O_set := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rw [mem_nsmul_sparseSetT_iff_z hm hℓ] at hz1
    simp only [O_set, Finset.mem_image, Finset.mem_Icc] at hz2
    obtain ⟨n, rfl, _, _, hle⟩ := hz1; obtain ⟨j, ⟨hj1, hj2⟩, hj_eq⟩ := hz2
    have := (Nat.le_div_iff_mul_le hu).mp hj2; have := Int.ofNat.inj hj_eq
    have := Nat.mul_pos hj1 hu; omega
  have hO_card : O_set.card = η / u := by
    have hO_inj : Set.InjOn (fun j ↦ ((η - j * u : ℕ) : ℤ)) (Finset.Icc 1 (η / u)) := by
      intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      have := (Nat.le_div_iff_mul_le hu).mp hj₁.2; have := (Nat.le_div_iff_mul_le hu).mp hj₂.2
      have := Int.ofNat.inj heq; exact Nat.eq_of_mul_eq_mul_right hu (by omega)
    rw [Finset.card_image_of_injOn hO_inj, Nat.card_Icc]; exact Nat.add_sub_cancel (η / u) 1
  have hS_inj : Set.InjOn
      (fun p : (j : ℕ) × (Fin d → ℕ) ↦ (toNatBox m d p.2 (η - p.1 * u - ∑ i, p.2 i) : ℤ))
      Q_T := by
    rintro ⟨j₁, c₁⟩ hp₁ ⟨j₂, c₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Q_T, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range] at hp₁ hp₂
    dsimp only at hp₁ hp₂ heq
    have hj₁ : j₁ * u ≤ η := (Nat.le_div_iff_mul_le hu).mp (Nat.lt_succ_iff.mp hp₁.1)
    have hj₂ : j₂ * u ≤ η := (Nat.le_div_iff_mul_le hu).mp (Nat.lt_succ_iff.mp hp₂.1)
    obtain ⟨rfl, hq⟩ := toNatBox_inj hm hp₁.2.1 hp₂.2.1 (Int.ofNat.inj heq)
    have hsum1 : ∑ i, c₁ i ≤ η - j₁ * u := hp₁.2.2
    have hsum2 : ∑ i, c₁ i ≤ η - j₂ * u := hp₂.2.2
    have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hu (by omega)
    subst hj_eq; rfl
  have hQ_card : Q_T.card = ∑ j ∈ Finset.range (η / u + 1),
      ∑ t ∈ Finset.range (η - j * u + 1), boxesCount m d t := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ sum_boxesCount_le m d (η - j * u)
  have hS_card : (η • sparseSetT m ℓ).card + η / u = Q_T.card := by
    rw [← hO_card, ← Finset.card_union_of_disjoint hdisj, ← hS_union,
      Finset.card_image_of_injOn hS_inj]
  have hrhs : PowerSeries.coeff η (geomTrunc m ^ d * PowerSeries.mk 1 * invOneSubXPow u) =
      (Q_T.card : ℝ) := by
    rw [coeff_mul_invOneSubXPow hu, hQ_card]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [coeff_geomTrunc_pow, PowerSeries.coeff_mk, Pi.one_apply, mul_one]
  change _ = PowerSeries.coeff η (geomTrunc m ^ d * PowerSeries.mk 1 * invOneSubXPow u)
  rw [hrhs, ← Nat.cast_add, hS_card]

/-- Exact rational generating function for `sparseSetT m ℓ`:
`(1 - X)^ℓ (1 - X^{m - 1}) F_{T_{m,ℓ}}(X) = (1 - X^m)^{ℓ - 1} - X^{m - 1} (1 - X)^{ℓ - 1}`. -/
theorem lemmaHTML_exact {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * (1 - PowerSeries.X ^ (m - 1)) *
        genFunc (sparseSetT m ℓ) =
      (1 - PowerSeries.X ^ m) ^ (ℓ - 1) -
        PowerSeries.X ^ (m - 1) * (1 - PowerSeries.X) ^ (ℓ - 1) := by
  have hgen : genFunc (sparseSetT m ℓ) +
      PowerSeries.X ^ (m - 1) * (PowerSeries.mk 1 * invOneSubXPow (m - 1)) =
      geomTrunc m ^ (ℓ - 1) * PowerSeries.mk 1 * invOneSubXPow (m - 1) := by
    ext η; rw [map_add, coeff_genFunc, coeff_X_pow_mul_floor (by omega)]
    exact card_nsmul_sparseSetT_add_div hm hℓ η
  have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ =
      (1 - PowerSeries.X) ^ (ℓ - 1) * (1 - PowerSeries.X) := by
    rw [← pow_succ, show ℓ - 1 + 1 = ℓ by omega]
  have hinvu := one_sub_X_pow_mul_invOneSubXPow (by omega : 1 ≤ m - 1)
  have hmul := congrArg
    ((1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * (1 - PowerSeries.X ^ (m - 1)) * ·) hgen
  rw [mul_add, show (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * (1 - PowerSeries.X ^ (m - 1)) *
      (PowerSeries.X ^ (m - 1) * (PowerSeries.mk 1 * invOneSubXPow (m - 1))) =
      PowerSeries.X ^ (m - 1) * (1 - PowerSeries.X) ^ (ℓ - 1) *
        ((1 - PowerSeries.X) * PowerSeries.mk 1) *
        ((1 - PowerSeries.X ^ (m - 1)) * invOneSubXPow (m - 1)) by rw [hpow]; ring,
    show (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * (1 - PowerSeries.X ^ (m - 1)) *
      (geomTrunc m ^ (ℓ - 1) * PowerSeries.mk 1 * invOneSubXPow (m - 1)) =
      ((1 - PowerSeries.X) * geomTrunc m) ^ (ℓ - 1) *
        ((1 - PowerSeries.X) * PowerSeries.mk 1) *
        ((1 - PowerSeries.X ^ (m - 1)) * invOneSubXPow (m - 1)) by rw [hpow, mul_pow]; ring,
    one_sub_X_mul_geomTrunc, one_sub_X_mul_mk_one, hinvu] at hmul
  simp only [mul_one] at hmul; exact eq_sub_of_add_eq hmul

private lemma one_sub_X_pow_mul_geom_sum (u k : ℕ) :
    (1 - PowerSeries.X ^ u : PowerSeries ℝ) *
      ∑ r ∈ Finset.range k, PowerSeries.X ^ (r * u) = 1 - PowerSeries.X ^ (k * u) := by
  rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ ↦ by
    rw [sub_mul, one_mul, ← pow_add, show u + r * u = (r + 1) * u by ring]]
  simpa using Finset.sum_range_sub' (fun r ↦ (PowerSeries.X : PowerSeries ℝ) ^ (r * u)) k

private lemma sum_pow_le_two_mul_pow {d : ℕ} (hd : 2 ≤ d) (i : ℕ) :
    ∑ s ∈ Finset.range (i + 1), (d : ℝ) ^ s ≤ 2 * (d : ℝ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, pow_succ']; have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ d by linarith) i]

private lemma cancel_one_sub_X_pow {u : ℕ} (hu : 1 ≤ u) {A B : PowerSeries ℝ}
    (h : (1 - PowerSeries.X ^ u : PowerSeries ℝ) * A =
      (1 - PowerSeries.X ^ u : PowerSeries ℝ) * B) : A = B := by
  have h1 := congrArg (invOneSubXPow u * ·) h
  rwa [← mul_assoc, ← mul_assoc, mul_comm (invOneSubXPow u), one_sub_X_pow_mul_invOneSubXPow hu,
    one_mul, one_mul] at h1

private noncomputable def geomQ (a b d u : ℕ) (f : ℕ → ℝ) : PowerSeries ℝ :=
  ∑ k ∈ Finset.Icc a d, f k •
    (PowerSeries.X ^ (k - a) * ∑ r ∈ Finset.range (k - b), PowerSeries.X ^ (r * u))

private lemma coeff_zero_geomQ {a b d u : ℕ} (hu : 1 ≤ u) (had : a ≤ d) (hba : b < a)
    {f : ℕ → ℝ} (hfa : f a = 1) : PowerSeries.coeff 0 (geomQ a b d u f) = 1 := by
  dsimp [geomQ]; rw [map_sum]
  have hterm : ∀ k ∈ Finset.Icc a d,
      PowerSeries.coeff 0 (f k • (PowerSeries.X ^ (k - a) *
        ∑ r ∈ Finset.range (k - b), (PowerSeries.X : PowerSeries ℝ) ^ (r * u))) =
      if k = a then 1 else 0 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
    by_cases hka : k = a
    · subst hka; simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, tsub_zero, map_sum,
        PowerSeries.coeff_X_pow, hfa, one_mul]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0; rcases Nat.eq_zero_or_pos r with rfl | hrp
        · exact absurd rfl hr0
        · simp [Nat.ne_of_lt (Nat.mul_pos hrp hu)]
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h hka, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single a]
  · simp
  · intro k _ hka; simp [hka]
  · intro ha; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, had⟩) ha

private lemma abs_coeff_geomQ_le {a b d u : ℕ} (hu : 1 ≤ u) (f g : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.Icc a d, |f k| ≤ g k) (hg : ∀ s, 0 ≤ g s) (i : ℕ) :
    |PowerSeries.coeff i (geomQ a b d u f)| ≤ ∑ s ∈ Finset.range (i + 1), g (s + a) := by
  have hgeom : ∀ s M : ℕ, |PowerSeries.coeff i (PowerSeries.X ^ s *
      ∑ r ∈ Finset.range M, (PowerSeries.X : PowerSeries ℝ) ^ (r * u))| ≤
      if s ≤ i then 1 else 0 := fun s M ↦ by
    rw [PowerSeries.coeff_X_pow_mul']; split_ifs with hsi
    · rw [map_sum]; simp_rw [PowerSeries.coeff_X_pow]
      by_cases hex : ∃ r₀ ∈ Finset.range M, i - s = r₀ * u
      · obtain ⟨r₀, hr₀, hreq⟩ := hex; rw [Finset.sum_eq_single r₀]
        · simp [hreq]
        · intro r _ hne
          have hne' : i - s ≠ r * u := fun h ↦ hne (Nat.eq_of_mul_eq_mul_right hu (hreq ▸ h)).symm
          simp [hne']
        · intro hnot; exact absurd hr₀ hnot
      · rw [Finset.sum_eq_zero]
        · simp
        · intro r hr; rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨r, hr, h⟩ hex]
    · simp
  have hfilt : (Finset.Icc a d).filter (fun k ↦ k - a ≤ i) ⊆
      (Finset.range (i + 1)).image (· + a) := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hk ⊢
    exact ⟨k - a, by omega, by omega⟩
  dsimp [geomQ]; rw [map_sum]
  calc |∑ k ∈ Finset.Icc a d, PowerSeries.coeff i (f k • (PowerSeries.X ^ (k - a) *
          ∑ r ∈ Finset.range (k - b), (PowerSeries.X : PowerSeries ℝ) ^ (r * u)))|
      ≤ ∑ k ∈ Finset.Icc a d, |PowerSeries.coeff i (f k • (PowerSeries.X ^ (k - a) *
          ∑ r ∈ Finset.range (k - b), (PowerSeries.X : PowerSeries ℝ) ^ (r * u)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc a d, (if k - a ≤ i then g k else 0) :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [PowerSeries.coeff_smul, smul_eq_mul, abs_mul]
          simpa only [mul_ite, mul_one, mul_zero] using
            mul_le_mul (hf k hk) (hgeom (k - a) (k - b)) (abs_nonneg _) (hg k)
    _ = ∑ k ∈ (Finset.Icc a d).filter (fun k ↦ k - a ≤ i), g k := (Finset.sum_filter _ _).symm
    _ ≤ ∑ k ∈ (Finset.range (i + 1)).image (· + a), g k :=
        Finset.sum_le_sum_of_subset_of_nonneg hfilt fun _ _ _ ↦ hg _
    _ = ∑ s ∈ Finset.range (i + 1), g (s + a) := Finset.sum_image fun _ _ _ _ h ↦ by omega

private lemma one_sub_X_pow_mul_X_pow_mul_geomQ {a b d u M : ℕ} (hM : a ≤ M) (f : ℕ → ℝ) :
    (1 - PowerSeries.X ^ u : PowerSeries ℝ) * (PowerSeries.X ^ M * geomQ a b d u f) =
      ∑ k ∈ Finset.Icc a d, f k •
        (PowerSeries.X ^ (M - a + k) - PowerSeries.X ^ (M - a + k + (k - b) * u)) := by
  dsimp [geomQ]; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  rw [mul_smul_comm, mul_smul_comm]; congr 1
  have hpow : (PowerSeries.X : PowerSeries ℝ) ^ M * PowerSeries.X ^ (k - a) =
      PowerSeries.X ^ (M - a + k) := by rw [← pow_add, show M + (k - a) = M - a + k by omega]
  rw [show (1 - PowerSeries.X ^ u : PowerSeries ℝ) *
      (PowerSeries.X ^ M * (PowerSeries.X ^ (k - a) *
        ∑ r ∈ Finset.range (k - b), PowerSeries.X ^ (r * u))) =
      (PowerSeries.X ^ M * PowerSeries.X ^ (k - a)) *
        ((1 - PowerSeries.X ^ u) * ∑ r ∈ Finset.range (k - b), PowerSeries.X ^ (r * u)) by ring,
    hpow, one_sub_X_pow_mul_geom_sum, mul_sub, mul_one, ← pow_add]

/-- Quantitative expansion `(1 - X)^ℓ F_{T_{m,ℓ}}(X) = 1 - binom(ℓ - 1, 2) X^{m + 1} Q` with
`Q.coeff 0 = 1` and `|Q.coeff i| ≤ 2 ℓ^i`. -/
theorem lemmaHTML_factor {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    ∃ Q : PowerSeries ℝ, PowerSeries.coeff 0 Q = 1 ∧
      (∀ i, |PowerSeries.coeff i Q| ≤ 2 * (ℓ : ℝ) ^ i) ∧
      (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * genFunc (sparseSetT m ℓ) =
        1 - ((Nat.choose (ℓ - 1) 2 : ℕ) : ℝ) • PowerSeries.X ^ (m + 1) * Q := by
  let d := ℓ - 1; let u := m - 1; have hu : 1 ≤ u := by omega
  have hum : u + 1 = m := by omega
  rcases Nat.eq_or_lt_of_le hℓ with rfl | hℓ3
  · refine ⟨1, by simp, fun i ↦ ?_, ?_⟩
    · cases i with | zero => simp | succ i => simp [PowerSeries.coeff_one]
    · have hex := lemmaHTML_exact hm (le_refl 2); simp only [Nat.reduceSub, pow_one] at hex ⊢
      rw [show (1 - PowerSeries.X ^ m : PowerSeries ℝ) - PowerSeries.X ^ u * (1 - PowerSeries.X) =
          (1 - PowerSeries.X ^ u) * 1 by rw [mul_one, show m = u + 1 by omega]; ring,
        show (1 - PowerSeries.X : PowerSeries ℝ) ^ 2 * (1 - PowerSeries.X ^ u) *
          genFunc (sparseSetT m 2) =
          (1 - PowerSeries.X ^ u) * ((1 - PowerSeries.X) ^ 2 * genFunc (sparseSetT m 2)) by ring]
        at hex
      simpa using cancel_one_sub_X_pow hu hex
  · have hd2 : 2 ≤ d := by omega
    have hch2_pos : 0 < Nat.choose d 2 := Nat.choose_pos hd2
    have hch2_ne : (Nat.choose d 2 : ℝ) ≠ 0 := by exact_mod_cast hch2_pos.ne'
    let f : ℕ → ℝ := fun k ↦ ((-1 : ℝ) ^ k * (Nat.choose d k : ℝ)) / (Nat.choose d 2 : ℝ)
    let Q := geomQ 2 1 d u f
    refine ⟨Q, coeff_zero_geomQ hu hd2 (by omega) (by simp [f, hch2_ne]), fun i ↦ ?_, ?_⟩
    · have hf : ∀ k ∈ Finset.Icc 2 d, |f k| ≤ (Nat.choose d k : ℝ) / (Nat.choose d 2 : ℝ) :=
        fun k _ ↦ by simp [f, abs_div, abs_mul, abs_pow]
      calc |PowerSeries.coeff i Q|
          ≤ ∑ s ∈ Finset.range (i + 1), (Nat.choose d (s + 2) : ℝ) / (Nat.choose d 2 : ℝ) :=
            abs_coeff_geomQ_le hu f (fun k ↦ (Nat.choose d k : ℝ) / (Nat.choose d 2 : ℝ))
              hf (fun _ ↦ by positivity) i
        _ ≤ ∑ s ∈ Finset.range (i + 1), (d : ℝ) ^ s := Finset.sum_le_sum fun s _ ↦ by
            have hmul := Nat.choose_mul (n := d) (k := s + 2) (s := 2) (by omega)
            have h1 : Nat.choose d (s + 2) ≤ Nat.choose d 2 * Nat.choose (d - 2) s := by
              calc Nat.choose d (s + 2)
                  ≤ Nat.choose d (s + 2) * Nat.choose (s + 2) 2 :=
                    Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
                _ = Nat.choose d 2 * Nat.choose (d - 2) s := by simpa using hmul
            have h2 : (Nat.choose d (s + 2) : ℝ) / (Nat.choose d 2 : ℝ) ≤
                (Nat.choose (d - 2) s : ℝ) := by
              rw [div_le_iff₀ (by exact_mod_cast hch2_pos)]
              exact_mod_cast h1.trans_eq (mul_comm _ _)
            have h3 : Nat.choose (d - 2) s ≤ d ^ s :=
              (choose_le_pow (d - 2) s).trans (Nat.pow_le_pow_left (by omega) s)
            exact h2.trans (by exact_mod_cast h3)
        _ ≤ 2 * (d : ℝ) ^ i := sum_pow_le_two_mul_pow hd2 i
        _ ≤ 2 * (ℓ : ℝ) ^ i := by gcongr; exact_mod_cast (by omega : d ≤ ℓ)
    · have hex := lemmaHTML_exact hm hℓ
      have hnum : (1 - PowerSeries.X ^ m : PowerSeries ℝ) ^ d -
          PowerSeries.X ^ u * (1 - PowerSeries.X) ^ d =
          (1 - PowerSeries.X ^ u) *
            (1 - ((Nat.choose d 2 : ℕ) : ℝ) • PowerSeries.X ^ (m + 1) * Q) := by
        have hdiff : (1 - PowerSeries.X ^ m : PowerSeries ℝ) ^ d -
            PowerSeries.X ^ u * (1 - PowerSeries.X) ^ d =
            ∑ k ∈ Finset.range (d + 1), ((-1 : ℝ) ^ k * (Nat.choose d k : ℝ)) •
              (PowerSeries.X ^ (k * m) - PowerSeries.X ^ (k + u)) := by
          have h1 := one_sub_X_pow_pow_eq_sum 1 d; simp only [pow_one, mul_one] at h1
          rw [one_sub_X_pow_pow_eq_sum m d, h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [mul_smul_comm, ← pow_add, add_comm u k, smul_sub]
        rw [hdiff, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < d + 1),
          show ((-1 : ℝ) ^ 0 * (Nat.choose d 0 : ℝ)) •
            ((PowerSeries.X : PowerSeries ℝ) ^ (0 * m) - PowerSeries.X ^ (0 + u)) =
            1 - PowerSeries.X ^ u by simp,
          show ((-1 : ℝ) ^ 1 * (Nat.choose d 1 : ℝ)) •
            ((PowerSeries.X : PowerSeries ℝ) ^ (1 * m) - PowerSeries.X ^ (1 + u)) = 0 by
            rw [one_mul, add_comm 1 u, hum, sub_self, smul_zero],
          zero_add, show Finset.Ico 2 (d + 1) = Finset.Icc 2 d by ext k; simp]
        have htail : ∑ k ∈ Finset.Icc 2 d, ((-1 : ℝ) ^ k * (Nat.choose d k : ℝ)) •
            ((PowerSeries.X : PowerSeries ℝ) ^ (k * m) - PowerSeries.X ^ (k + u)) =
            - ((1 - PowerSeries.X ^ u : PowerSeries ℝ) *
              (((Nat.choose d 2 : ℕ) : ℝ) • PowerSeries.X ^ (m + 1) * Q)) := by
          rw [smul_mul_assoc, mul_smul_comm,
            one_sub_X_pow_mul_X_pow_mul_geomQ (by omega : 2 ≤ m + 1) f,
            Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
          have hkm : m + 1 - 2 + k + (k - 1) * u = k * m := by
            rw [← hum]; cases k with
            | zero => omega
            | succ k => simp [Nat.mul_succ, Nat.succ_mul]; ring
          have hcf : (Nat.choose d 2 : ℝ) * f k = (-1 : ℝ) ^ k * (Nat.choose d k : ℝ) := by
            dsimp [f]; field_simp [hch2_ne]
          rw [smul_smul, hcf, ← smul_neg, neg_sub, hkm, show m + 1 - 2 + k = k + u by omega]
        rw [htail, mul_sub, mul_one]; ring
      rw [hnum] at hex; exact cancel_one_sub_X_pow hu (by rw [← hex]; ring)

/-- Difference identity for consecutive `sparseSetT m ℓ` generating functions:
`(1 - X)^ℓ F_{T_{m,ℓ}}(X) - (1 - X)^{ℓ+1} F_{T_{m,ℓ+1}}(X) = (ℓ - 1) X^{m+1} Q` with
`Q.coeff 0 = 1` and `|Q.coeff i| ≤ 2 (ℓ + 1)^i`. -/
theorem lemmaHTML_diff {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) :
    ∃ Q : PowerSeries ℝ, PowerSeries.coeff 0 Q = 1 ∧
      (∀ i, |PowerSeries.coeff i Q| ≤ 2 * ((ℓ + 1 : ℕ) : ℝ) ^ i) ∧
      (1 - PowerSeries.X : PowerSeries ℝ) ^ ℓ * genFunc (sparseSetT m ℓ) -
          (1 - PowerSeries.X : PowerSeries ℝ) ^ (ℓ + 1) * genFunc (sparseSetT m (ℓ + 1)) =
        ((ℓ - 1 : ℕ) : ℝ) • PowerSeries.X ^ (m + 1) * Q := by
  let d := ℓ - 1; let u := m - 1; have hu : 1 ≤ u := by omega
  have hum : u + 1 = m := by omega
  have hd1 : 1 ≤ d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  let f : ℕ → ℝ := fun k ↦ ((-1 : ℝ) ^ (k + 1) * (Nat.choose d k : ℝ)) / (d : ℝ)
  let Q := geomQ 1 0 d u f
  refine ⟨Q, coeff_zero_geomQ hu hd1 (by omega) (by simp [f, hd_ne]), fun i ↦ ?_, ?_⟩
  · have hf : ∀ k ∈ Finset.Icc 1 d, |f k| ≤ (Nat.choose d k : ℝ) / (d : ℝ) :=
      fun k _ ↦ by simp [f, abs_div, abs_mul, abs_pow]
    have hstep : |PowerSeries.coeff i Q| ≤
        ∑ s ∈ Finset.range (i + 1), (Nat.choose (d - 1) s : ℝ) :=
      (abs_coeff_geomQ_le hu f (fun k ↦ (Nat.choose d k : ℝ) / (d : ℝ))
        hf (fun _ ↦ by positivity) i).trans
        (Finset.sum_le_sum fun s _ ↦ choose_succ_div_le hd1)
    refine hstep.trans ?_
    rcases Nat.eq_or_lt_of_le hd1 with hd_eq1 | hd2
    · rw [← hd_eq1, Nat.sub_self]
      have h01 : ∑ s ∈ Finset.range (i + 1), (Nat.choose 0 s : ℝ) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro s _ hs0; cases s with | zero => exact absurd rfl hs0 | succ s => simp
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h0
      have : (1 : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) ^ i :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ℓ + 1))
      rw [h01]; linarith
    · exact (Finset.sum_le_sum fun s _ ↦ (by
        exact_mod_cast (choose_le_pow (d - 1) s).trans (Nat.pow_le_pow_left (by omega) s) :
        (Nat.choose (d - 1) s : ℝ) ≤ (d : ℝ) ^ s)).trans
        ((sum_pow_le_two_mul_pow hd2 i).trans (by gcongr; exact_mod_cast (by omega : d ≤ ℓ + 1)))
  · have hex1 := lemmaHTML_exact hm hℓ; have hex2 := lemmaHTML_exact hm (by omega : 2 ≤ ℓ + 1)
    have hm_eq : (PowerSeries.X : PowerSeries ℝ) ^ m = PowerSeries.X ^ u * PowerSeries.X := by
      rw [← hum, pow_succ]
    have hdiff_exact : (1 - PowerSeries.X ^ u : PowerSeries ℝ) *
        ((1 - PowerSeries.X) ^ ℓ * genFunc (sparseSetT m ℓ) -
          (1 - PowerSeries.X) ^ (ℓ + 1) * genFunc (sparseSetT m (ℓ + 1))) =
        PowerSeries.X ^ m * ((1 - PowerSeries.X ^ m) ^ d - (1 - PowerSeries.X) ^ d) := by
      rw [mul_sub, show (1 - PowerSeries.X ^ u : PowerSeries ℝ) *
          ((1 - PowerSeries.X) ^ ℓ * genFunc (sparseSetT m ℓ)) =
          (1 - PowerSeries.X) ^ ℓ * (1 - PowerSeries.X ^ u) * genFunc (sparseSetT m ℓ) by ring,
        show (1 - PowerSeries.X ^ u : PowerSeries ℝ) *
          ((1 - PowerSeries.X) ^ (ℓ + 1) * genFunc (sparseSetT m (ℓ + 1))) =
          (1 - PowerSeries.X) ^ (ℓ + 1) * (1 - PowerSeries.X ^ u) *
            genFunc (sparseSetT m (ℓ + 1)) by ring,
        hex1, hex2, show ℓ + 1 - 1 = d + 1 by omega, pow_succ (1 - PowerSeries.X ^ m),
        pow_succ (1 - PowerSeries.X), hm_eq]
      ring
    have hnum : PowerSeries.X ^ m * ((1 - PowerSeries.X ^ m : PowerSeries ℝ) ^ d -
        (1 - PowerSeries.X) ^ d) =
        (1 - PowerSeries.X ^ u) * ((d : ℝ) • PowerSeries.X ^ (m + 1) * Q) := by
      have hexp : (1 - PowerSeries.X ^ m : PowerSeries ℝ) ^ d - (1 - PowerSeries.X) ^ d =
          ∑ k ∈ Finset.range (d + 1), ((-1 : ℝ) ^ k * (Nat.choose d k : ℝ)) •
            (PowerSeries.X ^ (k * m) - PowerSeries.X ^ k) := by
        have h1 := one_sub_X_pow_pow_eq_sum 1 d; simp only [pow_one, mul_one] at h1
        rw [one_sub_X_pow_pow_eq_sum m d, h1, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_sub]
      rw [hexp, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d + 1),
        show ((-1 : ℝ) ^ 0 * (Nat.choose d 0 : ℝ)) •
          ((PowerSeries.X : PowerSeries ℝ) ^ (0 * m) - PowerSeries.X ^ 0) = 0 by simp,
        zero_add, show Finset.Ico 1 (d + 1) = Finset.Icc 1 d by ext k; simp, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm,
        one_sub_X_pow_mul_X_pow_mul_geomQ (by omega : 1 ≤ m + 1) f, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcf : (d : ℝ) * f k = -((-1 : ℝ) ^ k * (Nat.choose d k : ℝ)) := by
        dsimp [f]; field_simp [hd_ne]; rw [pow_succ]; ring
      rw [smul_smul, hcf, neg_smul, ← smul_neg, neg_sub, show m + 1 - 1 = m by omega,
        show m + k + (k - 0) * u = m + k * m by rw [Nat.sub_zero, ← hum]; ring,
        mul_smul_comm, mul_sub, ← pow_add, ← pow_add]
    rw [hnum] at hdiff_exact; exact cancel_one_sub_X_pow hu hdiff_exact

/-- Asymptotic `SeriesBigO` version of `lemmaHTML_factor` for any family `ℓ : ℕ → ℕ`. -/
theorem lemmaHTML_asymptotic (h : ℕ) {m : ℕ} (hm : 2 ≤ m) {ℓ : ℕ → ℕ} (hℓ : ∀ n, 2 ≤ ℓ n) :
    ∃ Q : ℕ → PowerSeries ℝ,
      SeriesBigO h (fun n ↦ (ℓ n : ℝ)) Q ∧
      ∀ n, (1 - PowerSeries.X : PowerSeries ℝ) ^ (ℓ n) * genFunc (sparseSetT m (ℓ n)) =
        1 - ((Nat.choose (ℓ n - 1) 2 : ℕ) : ℝ) • PowerSeries.X ^ (m + 1) * Q n := by
  choose Q hQ0 hQbd hQeq using fun n ↦ lemmaHTML_factor hm (hℓ n)
  exact ⟨Q, seriesBigO_of_coeff_bound (by norm_num : (0 : ℝ) ≤ 2)
    (fun n ↦ Nat.cast_nonneg _) hQ0 (fun n i ↦ by simpa using hQbd n i), hQeq⟩

end SparseSetT

end Papers.arxiv_2510_23022
