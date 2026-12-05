module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Wang, Tuvi Etzion, Denis S. Krotov,
   Minjia Shi, "Maximum Size $t$-Intersecting Families and Anticodes", arXiv:2503.15116,
   https://arxiv.org/abs/2503.15116, DOI: https://doi.org/10.37236/14074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15116.Families

import PaperLib.Combinatorics.SetFamily.WilsonRigidity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Section 2 (Part 1): Maximum-Size Word $t$-Intersecting Families and Uniqueness

Formalization of the word $t$-intersecting family results in Section 2 of
Xuan Wang, Tuvi Etzion, Denis S. Krotov, and Minjia Shi, *Maximum Size $t$-Intersecting Families
and Anticodes* (`arXiv:2503.15116`, `main.tex`, lines 371–466),
proved under standard Lean axioms via symbol compression (`valueCompress`), Wilson's slice theorem,
compressed core-star rigidity, and disjoint-outside-$T$ compression-step inversion.

## Main declarations

- `Papers.arxiv_2503_15116.wordTStar_props`, `Papers.arxiv_2503_15116.wordTStar_maximum_size`
- `Papers.arxiv_2503_15116.wordTStar_unique_maximum`,
  `Papers.arxiv_2503_15116.areCodesEquiv_of_isWordTIntersecting_maximum`
- `Papers.arxiv_2503_15116.hasHammingDiameter_wordTStar`,
  `Papers.arxiv_2503_15116.exists_isCWAnticode_not_isWordTIntersecting`
- `Papers.arxiv_2503_15116.section_two_intersecting_nonvacuity_witness`,
  `Papers.arxiv_2503_15116.wordTStar_uniqueness_threshold_sharpness_fin_four_zmod_two`

## Source correspondence

- `main.tex`:
  - `\label{lem:propF}` (lines 378–387): `Papers.arxiv_2503_15116.wordTStar_props`.
  - `\label{thm:asymF}` (lines 396–400): `Papers.arxiv_2503_15116.wordTStar_maximum_size`.
  - `\label{thm:uniqueInter}` (lines 428–432): `Papers.arxiv_2503_15116.wordTStar_unique_maximum`,
    `Papers.arxiv_2503_15116.areCodesEquiv_of_isWordTIntersecting_maximum`.
  - Lines 458–466: `Papers.arxiv_2503_15116.hasHammingDiameter_wordTStar`,
    `Papers.arxiv_2503_15116.exists_isCWAnticode_not_isWordTIntersecting`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15116

open Finset TauCeti InformationTheory

section Helpers

private lemma zmod_one_ne_zero {q : ℕ} (hq : 2 ≤ q) : (1 : ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro h; have hv := congrArg ZMod.val h; simp [ZMod.val_one, ZMod.val_zero] at hv

private lemma zmod_two_ne_zero {q : ℕ} (hq : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
  have hle := Nat.le_of_dvd (by decide) hdvd; omega

private lemma zmod_one_ne_two {q : ℕ} (hq : 3 ≤ q) : (1 : ZMod q) ≠ 2 := fun h ↦
  zmod_one_ne_zero (q := q) (by omega) (by linear_combination -h)

private lemma card_filter_Ico_fin {n a b : ℕ} (hbn : b ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b) = b - a := by
  rw [← Nat.card_Ico a b]
  refine Finset.card_bij (fun i _ ↦ i.val) (fun _ hi ↦ mem_Ico.mpr (mem_filter.mp hi).2)
    (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦
      ⟨⟨m, by have := mem_Ico.mp hm; omega⟩, mem_filter.mpr ⟨mem_univ _, mem_Ico.mp hm⟩, rfl⟩

private lemma hammingNorm_ite_lt {q k n : ℕ} (hq : 2 ≤ q) (hkn : k ≤ n) :
    hammingNorm (fun i : Fin n ↦ if i.val < k then (1 : ZMod q) else 0) = k := by
  have h1 := zmod_one_ne_zero hq
  have hsupp : (Finset.univ.filter fun i : Fin n ↦
      (if i.val < k then (1 : ZMod q) else 0) ≠ 0) =
      Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < k := by ext i; simp [h1]
  rw [hammingNorm, hsupp, card_filter_Ico_fin hkn, Nat.sub_zero]

private lemma unique_thresholds_of_cond {t k n : ℕ} (ht1 : 1 ≤ t) (htk : t < k)
    (hn : if t = 1 then 3 * k - 2 < n else (t + 1) * (k - t + 1) < n) :
    (t + 1) * (k - t + 1) < n ∧ 3 * k - 2 * t - 1 ≤ n := by
  rcases eq_or_lt_of_le ht1 with rfl | ht2
  · simp only [↓reduceIte] at hn; exact ⟨lt_of_le_of_lt (by omega) hn, by omega⟩
  · simp only [show t ≠ 1 by omega, ↓reduceIte] at hn
    refine ⟨hn, le_trans ?_ hn.le⟩
    zify [htk.le, show 2 * t ≤ 3 * k by omega, show 1 ≤ 3 * k - 2 * t by omega]
    nlinarith [show (0 : ℤ) ≤ t - 2 by omega, show (0 : ℤ) ≤ k - t by omega]

private lemma card_fixed_core {q n k t : ℕ} [NeZero q] {T : Finset (Fin n)} (hT : #T = t)
    (c : Fin n → ZMod q) (hc : ∀ i ∈ T, c i ≠ 0) (htk : t ≤ k) :
    #((weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i ∈ T, x i = c i) =
      (n - t).choose (k - t) * (q - 1) ^ (k - t) := by
  have hcf := card_filter_weightShell_fixed (ι := Fin n) (α := ZMod q) (k := k) T c hc (hT ▸ htk)
  rw [hT, Fintype.card_fin, ZMod.card] at hcf; convert hcf

end Helpers

/-! ### 1. Symbol compression, Wilson slice bounds, and core-star rigidity -/

section CompressionRigidity

private noncomputable def nonTargetOneCount {q n : ℕ} (F : Finset (Fin n → ZMod q)) : ℕ :=
  ∑ x ∈ F, (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0 ∧ x j ≠ 1).card

private lemma nonTargetOneCount_valueCompress_lt {q n : ℕ} {i : Fin n} {b : ZMod q}
    (hb : b ≠ 0) (hba : b ≠ 1) {F : Finset (Fin n → ZMod q)} (hne : valueCompress i b 1 F ≠ F) :
    nonTargetOneCount (valueCompress i b 1 F) < nonTargetOneCount F := by
  let φ : (Fin n → ZMod q) → ℕ := fun x ↦ (Finset.univ.filter fun j ↦ x j ≠ 0 ∧ x j ≠ 1).card
  have hle : ∀ x ∈ F, φ (if x i = b ∧ Function.update x i 1 ∉ F then
      Function.update x i 1 else x) ≤ φ x := fun x _ ↦ by
    split_ifs with h
    · refine card_le_card fun j hj ↦ ?_
      rw [mem_filter] at hj ⊢
      by_cases hji : j = i
      · exact absurd (by simp [hji]) hj.2.2
      · simpa [Function.update_of_ne hji] using hj
    · exact le_rfl
  obtain ⟨x₀, hx₀, hxi, hupd⟩ := exists_mem_of_valueCompress_ne hne
  have herase : (Finset.univ.filter fun j ↦
      Function.update x₀ i 1 j ≠ 0 ∧ Function.update x₀ i 1 j ≠ 1) =
      (Finset.univ.filter fun j : Fin n ↦ x₀ j ≠ 0 ∧ x₀ j ≠ 1).erase i := by
    ext j; by_cases hji : j = i <;> simp [hji]
  have hlt : φ (if x₀ i = b ∧ Function.update x₀ i 1 ∉ F then Function.update x₀ i 1 else x₀) <
      φ x₀ := by
    simp only [hxi, hupd, not_false_eq_true, and_self, ↓reduceIte, φ, herase]
    exact card_erase_lt_of_mem (mem_filter.mpr ⟨mem_univ i, hxi ▸ hb, hxi ▸ hba⟩)
  rw [nonTargetOneCount, sum_valueCompress i b 1 F φ]
  exact Finset.sum_lt_sum hle ⟨x₀, hx₀, hlt⟩

private lemma update_mem_of_forall_valueCompress_eq {q n : ℕ} {F : Finset (Fin n → ZMod q)}
    (hcomp : ∀ (i : Fin n) (b : ZMod q), b ≠ 0 → b ≠ 1 → valueCompress i b 1 F = F) :
    ∀ x ∈ F, ∀ i : Fin n, x i ≠ 0 → Function.update x i 1 ∈ F := fun x hx i hxi ↦ by
  by_cases hxa : x i = 1
  · rwa [Function.update_eq_self_iff.mpr hxa.symm]
  · by_contra hnot
    have hmem : Function.update x i 1 ∈ valueCompress i (x i) 1 F := by
      rw [valueCompress_def, mem_image]; exact ⟨x, hx, by simp [hnot]⟩
    exact hnot (hcomp i (x i) hxi hxa ▸ hmem)

private lemma ite_mem_of_compressed {q n : ℕ} {F : Finset (Fin n → ZMod q)}
    (hcomp : ∀ x ∈ F, ∀ i : Fin n, x i ≠ 0 → Function.update x i 1 ∈ F)
    {S : Finset (Fin n)} {x : Fin n → ZMod q} (hx : x ∈ F) (hxS : ∀ i ∈ S, x i ≠ 0) :
    (fun i ↦ if i ∈ S then 1 else x i) ∈ F := by
  induction S using Finset.induction with
  | empty => simpa using hx
  | @insert j S hjS ih =>
    have hupd : Function.update (fun i ↦ if i ∈ S then (1 : ZMod q) else x i) j 1 =
        fun i ↦ if i ∈ insert j S then 1 else x i := by
      ext i; by_cases hi : i = j <;> simp [Function.update_of_ne, hi]
    rw [← hupd]
    exact hcomp _ (ih fun i hi ↦ hxS i (mem_insert_of_mem hi)) j
      (by simpa [hjS] using hxS j (mem_insert_self j S))

private abbrev oneSet {q n : ℕ} (x : Fin n → ZMod q) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ x i = 1

private lemma compressed_oneSet_isTIntersecting {q n t : ℕ} (hq : 2 ≤ q)
    {G : Finset (Fin n → ZMod q)} (hGint : IsWordTIntersecting G t)
    (hGcomp : ∀ x ∈ G, ∀ i : Fin n, x i ≠ 0 → Function.update x i 1 ∈ G) :
    ((G.image oneSet : Finset (Finset (Fin n))) : Set (Finset (Fin n))).IsTIntersecting t := by
  have ha := zmod_one_ne_zero hq
  intro X hX Y hY
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hX)
  obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hY)
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = y i ∧ x i ≠ 1 ∧ x i ≠ 0
  have hx' := ite_mem_of_compressed hGcomp hx (S := S) fun _ hi ↦ (mem_filter.mp hi).2.2.2
  have hagree : nonzeroAgreeCount (fun i ↦ if i ∈ S then 1 else x i) y =
      #(oneSet x ∩ oneSet y) := by
    rw [nonzeroAgreeCount_def]; congr 1; ext i; by_cases hiS : i ∈ S
    · rcases mem_filter.mp hiS with ⟨_, hxy, hx1, _⟩
      simp only [hiS, ↓reduceIte, oneSet, mem_filter, mem_univ, true_and, mem_inter]
      exact ⟨fun ⟨h1y, _⟩ ↦ absurd (hxy.trans h1y.symm) hx1, fun ⟨h, _⟩ ↦ absurd h hx1⟩
    · simp only [hiS, ↓reduceIte, oneSet, mem_filter, mem_univ, true_and, mem_inter]
      exact ⟨fun ⟨hxy, hxi⟩ ↦
        have hx1 : x i = 1 := by
          by_contra hne; exact hiS (mem_filter.mpr ⟨mem_univ i, hxy, hne, hxi⟩)
        ⟨hx1, hxy.symm.trans hx1⟩, fun ⟨hx1, hy1⟩ ↦ ⟨hx1.trans hy1.symm, hx1 ▸ ha⟩⟩
  exact hagree ▸ isWordTIntersecting_iff.mp hGint _ hx' y hy

private lemma card_filter_oneSet_eq_le {q n k : ℕ} [NeZero q] (hq : 2 ≤ q)
    {G : Finset (Fin n → ZMod q)} (hGk : G ⊆ weightShell (Fin n) (ZMod q) k)
    (A : Finset (Fin n)) :
    #(G.filter fun x ↦ oneSet x = A) ≤ (n - #A).choose (k - #A) * (q - 2) ^ (k - #A) := by
  have ha := zmod_one_ne_zero hq
  let R := {i : Fin n // i ∉ A}
  let E : Finset (ZMod q) := (Finset.univ.erase 0).erase 1
  let WR : Finset (R → ZMod q) := (Finset.univ : Finset (R → ZMod q)).filter fun f ↦
    (Finset.univ.filter fun r : R ↦ f r ≠ 0).card = k - #A ∧ ∀ r, f r ≠ 0 → f r ∈ E
  let restMap : (Fin n → ZMod q) → (R → ZMod q) := fun x r ↦ x r.1
  have hinj : Set.InjOn restMap ((G.filter fun x ↦ oneSet x = A) : Set (Fin n → ZMod q)) :=
    fun x hx y hy hxy ↦ funext fun i ↦ by
      rw [mem_coe, mem_filter] at hx hy; by_cases hi : i ∈ A
      · exact ((mem_filter.mp (hx.2.symm ▸ hi)).2).trans ((mem_filter.mp (hy.2.symm ▸ hi)).2).symm
      · exact congrFun hxy ⟨i, hi⟩
  have himg_sub : (G.filter fun x ↦ oneSet x = A).image restMap ⊆ WR := fun f hf ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hf; rw [mem_filter] at hx ⊢
    have hwt := hammingNorm_eq_card_add_compl (S := A)
      (fun i hi ↦ (mem_filter.mp (hx.2.symm ▸ hi)).2 ▸ ha)
    rw [(mem_weightShell _ _).mp (hGk hx.1)] at hwt
    refine ⟨mem_univ _, by dsimp only [restMap, R] at *; omega, fun r hr ↦ ?_⟩
    have hr1 : r.1 ∉ oneSet x := hx.2.symm ▸ r.2
    exact mem_erase.mpr ⟨fun hxa ↦ hr1 (mem_filter.mpr ⟨mem_univ _, hxa⟩),
      mem_erase.mpr ⟨hr, mem_univ _⟩⟩
  have hcardR : Fintype.card R = n - #A := by
    dsimp only [R]; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hEcard : #E = q - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ha, mem_univ _⟩), card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card]; omega
  refine ((card_image_of_injOn hinj).symm ▸ card_le_card himg_sub).trans_eq ?_
  simpa [WR, hcardR, hEcard] using card_filter_fun_weight_subset (R := R) E
    (fun h ↦ notMem_erase 0 _ (mem_of_mem_erase h)) (k - #A)

private lemma image_oneSet_filter_card {q n : ℕ} (G : Finset (Fin n → ZMod q)) (j : ℕ) :
    (G.filter fun x ↦ #(oneSet x) = j).image oneSet = (G.image oneSet).filter fun A ↦ #A = j := by
  ext A; simp only [mem_image, mem_filter]
  exact ⟨fun ⟨x, ⟨hx, hc⟩, hA⟩ ↦ ⟨⟨x, hx, hA⟩, hA ▸ hc⟩,
    fun ⟨⟨x, hx, hA⟩, hc⟩ ↦ ⟨x, ⟨hx, hA.symm ▸ hc⟩, hA⟩⟩

private lemma slice_bound_of_compressed {q n k t : ℕ} [NeZero q] (hq : 2 ≤ q)
    {G : Finset (Fin n → ZMod q)} (hGk : G ⊆ weightShell (Fin n) (ZMod q) k)
    (hGint : IsWordTIntersecting G t)
    (hGcomp : ∀ x ∈ G, ∀ i : Fin n, x i ≠ 0 → Function.update x i 1 ∈ G)
    (htk : t ≤ k) (hn : (t + 1) * (k - t + 1) ≤ n) :
    ∀ j ∈ Finset.Icc t k, #(G.filter fun x ↦ #(oneSet x) = j) ≤
      (n - t).choose (j - t) * (n - j).choose (k - j) * (q - 2) ^ (k - j) := by
  have hℱ₁_int := compressed_oneSet_isTIntersecting hq hGint hGcomp
  intro j hj; rw [mem_Icc] at hj
  let Gj := G.filter fun x ↦ #(oneSet x) = j
  let ℱj : Finset (Finset (Fin n)) := (G.image oneSet).filter fun A ↦ #A = j
  have hℱj_sz : (ℱj : Set (Finset (Fin n))).Sized j := fun _ hA ↦ (mem_filter.mp (mem_coe.mp hA)).2
  have hℱj_int : (ℱj : Set (Finset (Fin n))).IsTIntersecting t := fun _ hA _ hB ↦
    hℱ₁_int (mem_coe.mpr (mem_filter.mp (mem_coe.mp hA)).1)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hB)).1)
  have hthr : (t + 1) * (j - t + 1) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_left (t + 1) (by omega : j - t + 1 ≤ k - t + 1)).trans hn
  have hwilson : #ℱj ≤ (n - t).choose (j - t) := by
    simpa [Fintype.card_fin] using
      Finset.card_le_choose_sub_of_sized_isTIntersecting hj.1 hthr hℱj_sz hℱj_int
  calc #Gj = ∑ A ∈ ℱj, #(Gj.filter fun x ↦ oneSet x = A) := by
        dsimp only [Gj, ℱj]; rw [← image_oneSet_filter_card G j]
        exact Finset.card_eq_sum_card_image oneSet _
    _ ≤ ∑ _A ∈ ℱj, (n - j).choose (k - j) * (q - 2) ^ (k - j) :=
        sum_le_sum fun A hA ↦ (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
          (by simpa [(mem_filter.mp hA).2] using card_filter_oneSet_eq_le hq hGk A)
    _ ≤ (n - t).choose (j - t) * ((n - j).choose (k - j) * (q - 2) ^ (k - j)) := by
        rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hwilson
    _ = (n - t).choose (j - t) * (n - j).choose (k - j) * (q - 2) ^ (k - j) := by ring

private lemma sum_Icc_choose_mul_pow (n k t q : ℕ) (hq : 2 ≤ q) (htk : t ≤ k) :
    ∑ j ∈ Finset.Icc t k,
        (n - t).choose (j - t) * (n - j).choose (k - j) * (q - 2) ^ (k - j) =
      (n - t).choose (k - t) * (q - 1) ^ (k - t) := by
  have hterm : ∀ j ∈ Finset.Icc t k,
      (n - t).choose (j - t) * (n - j).choose (k - j) * (q - 2) ^ (k - j) =
        (n - t).choose (k - t) * ((k - t).choose (j - t) * (q - 2) ^ (k - j)) := fun j hj ↦ by
    rw [mem_Icc] at hj
    have hch := Nat.choose_mul (n := n - t) (k := k - t) (s := j - t) (by omega)
    rw [show (n - t) - (j - t) = n - j by omega, show (k - t) - (j - t) = k - j by omega] at hch
    rw [← hch, mul_assoc]
  rw [sum_congr rfl hterm, ← mul_sum]; congr 1
  have hshift : ∑ j ∈ Finset.Icc t k, (k - t).choose (j - t) * (q - 2) ^ (k - j) =
      ∑ m ∈ Finset.range (k - t + 1),
        (1 : ℕ) ^ m * (q - 2) ^ ((k - t) - m) * (k - t).choose m :=
    Finset.sum_nbij' (· - t) (· + t)
      (fun _ hj ↦ by simp only [mem_Icc, mem_range] at hj ⊢; omega)
      (fun _ hm ↦ by simp only [mem_range, mem_Icc] at hm ⊢; omega)
      (fun _ hj ↦ by simp only [mem_Icc] at hj; omega)
      (fun _ hm ↦ by simp only [mem_range] at hm; omega) fun j hj ↦ by
        simp only [mem_Icc] at hj
        rw [one_pow, one_mul, mul_comm, show (k - t) - (j - t) = k - j by omega]
  rw [hshift]
  simpa [show 1 + (q - 2) = q - 1 by omega] using (add_pow (1 : ℕ) (q - 2) (k - t)).symm

private lemma partition_compressed_oneSet {q n k t : ℕ} [NeZero q] (hq : 2 ≤ q)
    {G : Finset (Fin n → ZMod q)} (hGk : G ⊆ weightShell (Fin n) (ZMod q) k)
    (hGint : IsWordTIntersecting G t)
    (hGcomp : ∀ x ∈ G, ∀ i : Fin n, x i ≠ 0 → Function.update x i 1 ∈ G) :
    #G = ∑ j ∈ Finset.Icc t k, #(G.filter fun x ↦ #(oneSet x) = j) := by
  have ha := zmod_one_ne_zero hq
  let cnt : (Fin n → ZMod q) → ℕ := fun x ↦ #(oneSet x)
  have hℱ₁_int := compressed_oneSet_isTIntersecting hq hGint hGcomp
  have hsub : G.image cnt ⊆ Finset.Icc t k := fun j hj ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    have ht_le : t ≤ cnt x := by
      simpa [cnt] using hℱ₁_int (mem_image_of_mem oneSet hx) (mem_image_of_mem oneSet hx)
    exact mem_Icc.mpr ⟨ht_le,
      (card_le_card fun i hi ↦ mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2 ▸ ha⟩).trans_eq
        ((mem_weightShell _ _).mp (hGk hx))⟩
  rw [Finset.card_eq_sum_card_image cnt G]
  exact Finset.sum_subset hsub fun j _ hj ↦ card_eq_zero.mpr (filter_eq_empty_iff.mpr
    fun x hx hEq ↦ hj (hEq ▸ mem_image_of_mem cnt hx))

private lemma card_le_choose_sub_mul_pow_of_isWordTIntersecting {q n k t : ℕ} [NeZero q]
    (hq : 2 ≤ q) {F : Finset (Fin n → ZMod q)}
    (hFk : F ⊆ weightShell (Fin n) (ZMod q) k) (hFt : IsWordTIntersecting F t)
    (htk : t ≤ k) (hn : (t + 1) * (k - t + 1) ≤ n) :
    #F ≤ (n - t).choose (k - t) * (q - 1) ^ (k - t) := by
  have ha := zmod_one_ne_zero hq
  let w := nonTargetOneCount F; have hw : nonTargetOneCount F = w := rfl; clear_value w
  induction w using Nat.strong_induction_on generalizing F with
  | ind w ih =>
    by_cases hcomp : ∀ (i : Fin n) (b : ZMod q), b ≠ 0 → b ≠ 1 → valueCompress i b 1 F = F
    · have hc := update_mem_of_forall_valueCompress_eq hcomp
      rw [partition_compressed_oneSet hq hFk hFt hc]
      exact (sum_le_sum (slice_bound_of_compressed hq hFk hFt hc htk hn)).trans_eq
        (sum_Icc_choose_mul_pow n k t q hq htk)
    · push Not at hcomp; obtain ⟨i, b, hb0, hba, hne⟩ := hcomp
      rw [← card_valueCompress i b 1 F]
      exact ih _ (hw ▸ nonTargetOneCount_valueCompress_lt hb0 hba hne)
        (subset_weightShell_valueCompress hb0 ha hFk)
        (isWordTIntersecting_valueCompress i hb0 ha hFt) rfl

private lemma compressed_fixed_core_of_card_eq {q n k t : ℕ} [NeZero q] (hq : 2 ≤ q)
    {G : Finset (Fin n → ZMod q)} (hGk : G ⊆ weightShell (Fin n) (ZMod q) k)
    (hGint : IsWordTIntersecting G t)
    (hGcomp : ∀ x ∈ G, ∀ i : Fin n, x i ≠ 0 → Function.update x i 1 ∈ G)
    (ht1 : 1 ≤ t) (htk : t < k) (hn_thr : (t + 1) * (k - t + 1) < n)
    (hcard : #G = (n - t).choose (k - t) * (q - 1) ^ (k - t)) :
    ∃ T : Finset (Fin n), #T = t ∧
      G = (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i ∈ T, x i = 1 := by
  have ha := zmod_one_ne_zero hq
  let Gk := G.filter fun x ↦ #(oneSet x) = k
  let ℱk : Finset (Finset (Fin n)) := (G.image oneSet).filter fun A ↦ #A = k
  have hℱ₁_int := compressed_oneSet_isTIntersecting hq hGint hGcomp
  have hk_eq : #Gk = (n - t).choose (k - t) := by
    have hall_eq := (Finset.sum_eq_sum_iff_of_le
      (slice_bound_of_compressed hq hGk hGint hGcomp htk.le hn_thr.le)).mp
      (by rw [← partition_compressed_oneSet hq hGk hGint hGcomp, hcard,
        ← sum_Icc_choose_mul_pow n k t q hq htk.le])
    simpa [Gk] using hall_eq k (mem_Icc.mpr ⟨htk.le, le_rfl⟩)
  have hℱk_le_card : #Gk ≤ #ℱk := by
    dsimp only [Gk, ℱk]; rw [Finset.card_eq_sum_card_image oneSet _, image_oneSet_filter_card G k]
    exact (sum_le_sum fun A hA ↦ (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (by simpa [(mem_filter.mp hA).2] using card_filter_oneSet_eq_le hq hGk A)).trans_eq (by simp)
  have hℱk_sz : (ℱk : Set (Finset (Fin n))).Sized k := fun _ hA ↦ (mem_filter.mp (mem_coe.mp hA)).2
  have hℱk_int : (ℱk : Set (Finset (Fin n))).IsTIntersecting t := fun _ hA _ hB ↦
    hℱ₁_int (mem_coe.mpr (mem_filter.mp (mem_coe.mp hA)).1)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hB)).1)
  have hn_fin : (t + 1) * (k - t + 1) < Fintype.card (Fin n) := by simpa using hn_thr
  have hℱk_card : #ℱk = (Fintype.card (Fin n) - t).choose (k - t) :=
    le_antisymm (Finset.card_le_choose_sub_of_sized_isTIntersecting htk.le hn_fin.le hℱk_sz hℱk_int)
      (by simpa [Fintype.card_fin, hk_eq] using hℱk_le_card)
  obtain ⟨T, hT, hℱk_star⟩ := (Finset.card_eq_choose_sub_iff_exists_trivialIntersectingStar htk.le
    hn_fin hℱk_sz hℱk_int).mp hℱk_card
  have h2k : 2 * k ≤ n := by
    have : (t - 1) * (k - t - 1) + 2 * k = (t + 1) * (k - t + 1) := by
      zify [ht1, htk.le, show 1 ≤ k - t by omega]; ring
    omega
  have hGsub_star : G ⊆ (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i ∈ T, x i = 1 :=
    fun x hx ↦ mem_filter.mpr ⟨hGk hx, fun i₀ hi₀ ↦ by
      let supp_x := Finset.univ.filter fun i : Fin n ↦ x i ≠ 0
      have hsupp_card : #supp_x = k := (mem_weightShell _ _).mp (hGk hx)
      have hdisj_compl : k - t ≤ #(Finset.univ \ (T ∪ supp_x)) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have := card_union_le T supp_x; omega
      obtain ⟨R, hRsub, hRcard⟩ := exists_subset_card_eq hdisj_compl
      have hTR := (Disjoint.mono_left hRsub disjoint_sdiff_self_left).mono_right subset_union_left
      have hRx := (Disjoint.mono_left hRsub disjoint_sdiff_self_left).mono_right subset_union_right
      have hBR_mem : T ∪ R ∈ ℱk := hℱk_star ▸ mem_trivialIntersectingStar.mpr
        ⟨by rw [card_union_of_disjoint hTR.symm, hT, hRcard]; omega, subset_union_left⟩
      obtain ⟨y, hyG, hy_one⟩ := mem_image.mp (mem_filter.mp hBR_mem).1
      have hy_one_le : T ∪ R ⊆ Finset.univ.filter fun i : Fin n ↦ y i ≠ 0 := fun i hi ↦ by
        have hyi : i ∈ oneSet y := by rw [hy_one]; exact hi
        exact mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hyi).2 ▸ ha⟩
      have hy_supp : Finset.univ.filter (fun i : Fin n ↦ y i ≠ 0) = T ∪ R :=
        (eq_of_subset_of_card_le hy_one_le (by rw [← hammingNorm, (mem_weightShell _ _).mp
          (hGk hyG), card_union_of_disjoint hTR.symm, hT, hRcard]; omega)).symm
      have hagree_sub : (Finset.univ.filter fun i : Fin n ↦ x i = y i ∧ x i ≠ 0) ⊆
          T ∩ oneSet x := fun i hi ↦ by
        rw [mem_filter] at hi
        have hiTR : i ∈ T ∪ R := hy_supp ▸ mem_filter.mpr ⟨mem_univ _, hi.2.1 ▸ hi.2.2⟩
        have hiT := (mem_union.mp hiTR).resolve_right fun hiR ↦
          Finset.disjoint_left.mp hRx hiR (mem_filter.mpr ⟨mem_univ _, hi.2.2⟩)
        have hyT : i ∈ oneSet y := by rw [hy_one]; exact mem_union_left R hiT
        exact mem_inter.mpr ⟨hiT, mem_filter.mpr ⟨mem_univ _, hi.2.1.trans (mem_filter.mp hyT).2⟩⟩
      have hxy_t : t ≤ (Finset.univ.filter fun i : Fin n ↦ x i = y i ∧ x i ≠ 0).card := by
        rw [← nonzeroAgreeCount_def]; exact isWordTIntersecting_iff.mp hGint x hx y hyG
      have hcard_agree : #(T ∩ oneSet x) = #T :=
        le_antisymm (card_le_card inter_subset_left) (hT ▸ hxy_t.trans (card_le_card hagree_sub))
      exact (mem_filter.mp (((eq_of_subset_of_card_le inter_subset_left
        hcard_agree.ge).symm.trans_subset inter_subset_right) hi₀)).2⟩
  exact ⟨T, hT, eq_of_subset_of_card_le hGsub_star
    ((card_fixed_core hT (fun _ ↦ 1) (fun _ _ ↦ ha) htk.le).trans hcard.symm).le⟩

private lemma not_agree_of_ne_at_i0 {q n t : ℕ} (ht1 : 1 ≤ t) {i₀ : Fin n} {T R : Finset (Fin n)}
    {F : Finset (Fin n → ZMod q)} (hFt : IsWordTIntersecting F t) (hi₀T : i₀ ∈ T) (hT : #T = t)
    {z y w : Fin n → ZMod q} (hzF : z ∈ F) (hyF : y ∈ F) (hzy_i0 : z i₀ ≠ y i₀)
    (hz_off : ∀ i ≠ i₀, z i = w i) (hw_out : ∀ i ∉ T, w i = if i ∈ R then 1 else 0)
    (hR_disj : Disjoint R ((Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) \ T)) : False := by
  have hsub : (Finset.univ.filter fun i : Fin n ↦ z i = y i ∧ z i ≠ 0) ⊆ T.erase i₀ :=
    fun i hi ↦ by
      rw [mem_filter] at hi; have hii₀ : i ≠ i₀ := fun h ↦ hzy_i0 (h ▸ hi.2.1)
      refine mem_erase.mpr ⟨hii₀, ?_⟩; by_contra hiT
      have hzi := (hz_off i hii₀).trans (hw_out i hiT)
      by_cases hiR : i ∈ R
      · exact Finset.disjoint_left.mp hR_disj hiR
          (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi.2.1 ▸ hi.2.2⟩, hiT⟩)
      · simp only [hiR, ↓reduceIte] at hzi; exact hi.2.2 hzi
  have hlt : nonzeroAgreeCount z y ≤ t - 1 := by
    rw [nonzeroAgreeCount_def]
    exact (card_le_card hsub).trans_eq (by rw [card_erase_of_mem hi₀T, hT])
  have := isWordTIntersecting_iff.mp hFt z hzF y hyF; omega

private lemma valueCompress_step_inv {q n k t : ℕ} [NeZero q] {i₀ : Fin n} {b : ZMod q}
    (hb : b ≠ 0) (hba : b ≠ 1) {F : Finset (Fin n → ZMod q)}
    (hFk : F ⊆ weightShell (Fin n) (ZMod q) k) (hFt : IsWordTIntersecting F t)
    (ht1 : 1 ≤ t) (htk : t < k) (hn3 : 3 * k - 2 * t - 1 ≤ n)
    {T : Finset (Fin n)} {c : Fin n → ZMod q} (hT : #T = t) (hc : ∀ i ∈ T, c i ≠ 0)
    (hstep : valueCompress i₀ b 1 F =
      (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i ∈ T, x i = c i) :
    ∃ c' : Fin n → ZMod q, (∀ i ∈ T, c' i ≠ 0) ∧
      F = (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i ∈ T, x i = c' i := by
  let F₁ := (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i ∈ T, x i = c i
  have hcardF₁ := card_fixed_core (k := k) hT c hc htk.le
  have hcardF : #F = #F₁ := by dsimp only [F₁]; rw [← hstep, card_valueCompress]
  have hstep_mem : ∀ x ∈ F,
      (if x i₀ = b ∧ Function.update x i₀ 1 ∉ F then Function.update x i₀ 1 else x) ∈ F₁ :=
    fun x hx ↦ by dsimp only [F₁]; rw [← hstep, valueCompress_def, mem_image]; exact ⟨x, hx, rfl⟩
  by_cases hi₀c : i₀ ∈ T ∧ c i₀ = 1
  · rcases hi₀c with ⟨hi₀T, hca⟩
    have hx_dich : ∀ x ∈ F, (∀ i ∈ T.erase i₀, x i = c i) ∧ (x i₀ = 1 ∨ x i₀ = b) := fun x hx ↦ by
      have hy_T := (mem_filter.mp (hstep_mem x hx)).2; refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hyxi : (if x i₀ = b ∧ Function.update x i₀ 1 ∉ F then Function.update x i₀ 1
            else x) i = x i := by split_ifs <;> simp [Function.update_of_ne (mem_erase.mp hi).1]
        exact hyxi.symm.trans (hy_T i (mem_erase.mp hi).2)
      · have hyi₀ := hy_T i₀ hi₀T; rw [hca] at hyi₀
        split_ifs at hyi₀ with h; · exact Or.inr h.1
        · exact Or.inl hyi₀
    by_cases hall_a : ∀ x ∈ F, x i₀ = 1
    · exact ⟨c, hc, eq_of_subset_of_card_le (fun x hx ↦ mem_filter.mpr ⟨hFk hx, fun i hi ↦
        if hii₀ : i = i₀ then hii₀ ▸ (hall_a x hx).trans hca.symm
        else (hx_dich x hx).1 i (mem_erase.mpr ⟨hii₀, hi⟩)⟩) hcardF.ge⟩
    · by_cases hall_b : ∀ x ∈ F, x i₀ = b
      · let c' := Function.update c i₀ b
        have hc' : ∀ i ∈ T, c' i ≠ 0 := fun i hi ↦
          if hii₀ : i = i₀ then by simp [c', hii₀, hb] else by simp [c', hii₀, hc i hi]
        refine ⟨c', hc', eq_of_subset_of_card_le (fun x hx ↦ mem_filter.mpr ⟨hFk hx, fun i hi ↦
          if hii₀ : i = i₀ then by simp [c', hii₀, hall_b x hx]
          else by simp [c', hii₀, (hx_dich x hx).1 i (mem_erase.mpr ⟨hii₀, hi⟩)]⟩) ?_⟩
        rw [hcardF, hcardF₁, card_fixed_core hT c' hc' htk.le]
      · push Not at hall_a hall_b
        obtain ⟨u, huF, hua⟩ := hall_a; obtain ⟨v, hvF, hvb⟩ := hall_b
        have hui₀ : u i₀ = b := (hx_dich u huF).2.resolve_left hua
        have hvi₀ : v i₀ = 1 := (hx_dich v hvF).2.resolve_right hvb
        have ha0 : (1 : ZMod q) ≠ 0 := hca ▸ hc i₀ hi₀T
        have hT_nz : ∀ x ∈ F, T ⊆ Finset.univ.filter fun i ↦ x i ≠ 0 := fun x hx i hi ↦
          mem_filter.mpr ⟨mem_univ i, if hii₀ : i = i₀ then
            (hx_dich x hx).2.elim (fun h1 ↦ by simp [hii₀, h1, ha0])
              (fun hb' ↦ by simp [hii₀, hb', hb])
          else (hx_dich x hx).1 i (mem_erase.mpr ⟨hii₀, hi⟩) ▸ hc i hi⟩
        let Su : Finset (Fin n) := (Finset.univ.filter fun i ↦ u i ≠ 0) \ T
        let Sv : Finset (Fin n) := (Finset.univ.filter fun i ↦ v i ≠ 0) \ T
        have hSu_card : #Su = k - t := (card_sdiff_of_subset (hT_nz u huF)).trans
          (hT ▸ congrArg (· - t) ((mem_weightShell _ _).mp (hFk huF)))
        have hSv_card : #Sv = k - t := (card_sdiff_of_subset (hT_nz v hvF)).trans
          (hT ▸ congrArg (· - t) ((mem_weightShell _ _).mp (hFk hvF)))
        have huv_sub : (Finset.univ.filter fun i : Fin n ↦ u i = v i ∧ u i ≠ 0) ⊆
            T.erase i₀ ∪ (Su ∩ Sv) := fun i hi ↦ by
          rw [mem_filter] at hi; by_cases hiT : i ∈ T
          · exact mem_union_left _ (mem_erase.mpr
              ⟨fun h ↦ hba (hui₀.symm.trans (h ▸ hi.2.1 |>.trans hvi₀)), hiT⟩)
          · exact mem_union_right _ (mem_inter.mpr
              ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi.2.2⟩, hiT⟩,
               mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi.2.1 ▸ hi.2.2⟩, hiT⟩⟩)
        have hSuv_pos : 1 ≤ #(Su ∩ Sv) := by
          have huv_t : t ≤ (Finset.univ.filter fun i : Fin n ↦ u i = v i ∧ u i ≠ 0).card := by
            rw [← nonzeroAgreeCount_def]; exact isWordTIntersecting_iff.mp hFt u huF v hvF
          have := huv_t.trans ((card_le_card huv_sub).trans (card_union_le _ _))
          have : #(T.erase i₀) = t - 1 := by rw [card_erase_of_mem hi₀T, hT]
          omega
        have hdisj_T : Disjoint T (Su ∪ Sv) :=
          Finset.disjoint_union_right.mpr ⟨disjoint_sdiff_self_right, disjoint_sdiff_self_right⟩
        have hsub_compl : k - t ≤ #(Finset.univ \ (T ∪ (Su ∪ Sv))) := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_union_of_disjoint hdisj_T, hT]
          have := card_union_add_card_inter Su Sv; omega
        obtain ⟨R, hRsub, hRcard⟩ := exists_subset_card_eq hsub_compl
        have hRT := (Disjoint.mono_left hRsub disjoint_sdiff_self_left).mono_right subset_union_left
        have hRSu := (Disjoint.mono_left hRsub disjoint_sdiff_self_left).mono_right
          (subset_union_left.trans subset_union_right)
        have hRSv := (Disjoint.mono_left hRsub disjoint_sdiff_self_left).mono_right
          (subset_union_right.trans subset_union_right)
        let w : Fin n → ZMod q := fun i ↦ if i ∈ T then c i else if i ∈ R then 1 else 0
        have hw_norm : hammingNorm w = k := by
          have hsupp : (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0) = T ∪ R := by
            ext i; by_cases hiT : i ∈ T; · simp [w, hiT, hc i hiT]
            by_cases hiR : i ∈ R <;> simp [w, hiT, hiR, ha0]
          rw [hammingNorm, hsupp, card_union_of_disjoint hRT.symm, hT, hRcard]; omega
        have hwF₁ : w ∈ F₁ :=
          mem_filter.mpr ⟨(mem_weightShell _ _).mpr hw_norm, fun i hi ↦ by simp [w, hi]⟩
        obtain ⟨z, hzF, hzw⟩ : ∃ z ∈ F,
            (if z i₀ = b ∧ Function.update z i₀ 1 ∉ F then Function.update z i₀ 1 else z) = w := by
          dsimp only [F₁] at hwF₁; rwa [← hstep, valueCompress_def, mem_image] at hwF₁
        have hz_off : ∀ i ≠ i₀, z i = w i := fun i hi ↦ by
          have hcon := congrFun hzw i
          split_ifs at hcon <;> simpa [Function.update_of_ne hi] using hcon
        have hw_out : ∀ i ∉ T, w i = if i ∈ R then 1 else 0 := fun i hiT ↦ by simp [w, hiT]
        rcases (hx_dich z hzF).2 with hza | hzb
        · exact False.elim (not_agree_of_ne_at_i0 ht1 hFt hi₀T hT hzF huF
            (fun h ↦ hba (hui₀.symm.trans (h.symm.trans hza))) hz_off hw_out hRSu)
        · exact False.elim (not_agree_of_ne_at_i0 ht1 hFt hi₀T hT hzF hvF
            (fun h ↦ hba (hzb.symm.trans (h.trans hvi₀))) hz_off hw_out hRSv)
  · refine ⟨c, hc, eq_of_subset_of_card_le (fun x hx ↦ mem_filter.mpr ⟨hFk hx, fun i hi ↦ ?_⟩)
      hcardF.ge⟩
    have hy_T := (mem_filter.mp (hstep_mem x hx)).2
    by_cases hii₀ : i = i₀
    · subst hii₀; have hyi := hy_T i hi
      have hnot : ¬ (x i = b ∧ Function.update x i 1 ∉ F) := fun h ↦ by
        simp only [eq_true h, ↓reduceIte, Function.update_self] at hyi; exact hi₀c ⟨hi, hyi.symm⟩
      simpa [eq_false hnot] using hyi
    · have hyx : (if x i₀ = b ∧ Function.update x i₀ 1 ∉ F then Function.update x i₀ 1 else x) i =
          x i := by split_ifs <;> simp [Function.update_of_ne hii₀]
      exact hyx.symm.trans (hy_T i hi)

private lemma exists_fixed_core_of_isWordTIntersecting_card_eq {q n k t : ℕ} [NeZero q]
    (hq : 2 ≤ q) {F : Finset (Fin n → ZMod q)}
    (hFk : F ⊆ weightShell (Fin n) (ZMod q) k) (hFt : IsWordTIntersecting F t)
    (ht1 : 1 ≤ t) (htk : t < k) (hn_thr : (t + 1) * (k - t + 1) < n)
    (hn3 : 3 * k - 2 * t - 1 ≤ n)
    (hcard : #F = (n - t).choose (k - t) * (q - 1) ^ (k - t)) :
    ∃ (T : Finset (Fin n)) (c : Fin n → ZMod q), #T = t ∧ (∀ i ∈ T, c i ≠ 0) ∧
      F = (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i ∈ T, x i = c i := by
  have ha := zmod_one_ne_zero hq
  let w := nonTargetOneCount F; have hw : nonTargetOneCount F = w := rfl; clear_value w
  induction w using Nat.strong_induction_on generalizing F with
  | ind w ih =>
    by_cases hcomp : ∀ (i : Fin n) (b : ZMod q), b ≠ 0 → b ≠ 1 → valueCompress i b 1 F = F
    · obtain ⟨T, hT, hG⟩ := compressed_fixed_core_of_card_eq hq hFk hFt
        (update_mem_of_forall_valueCompress_eq hcomp) ht1 htk hn_thr hcard
      exact ⟨T, fun _ ↦ 1, hT, fun _ _ ↦ ha, hG⟩
    · push Not at hcomp; obtain ⟨i₀, b, hb0, hba, hne⟩ := hcomp
      obtain ⟨T, c, hT, hc, hF₁⟩ := ih _ (hw ▸ nonTargetOneCount_valueCompress_lt hb0 hba hne)
        (subset_weightShell_valueCompress hb0 ha hFk)
        (isWordTIntersecting_valueCompress i₀ hb0 ha hFt) (by rw [card_valueCompress, hcard]) rfl
      obtain ⟨c', hc', hF⟩ := valueCompress_step_inv hb0 hba hFk hFt ht1 htk hn3 hT hc hF₁
      exact ⟨T, c', hT, hc', hF⟩

end CompressionRigidity

/-! ### 2. Properties, asymptotic maximality, and uniqueness of `wordTStar` -/

section IntersectingFamilies

/-- For `2 ≤ q` (`[NeZero q]`), `t < k`, and `k ≤ n`, `wordTStar q t k n` is a word
`t`-intersecting family of constant weight `k` in `Fin n → ZMod q` with exact cardinality
`(n - t).choose (k - t) * (q - 1) ^ (k - t)`. -/
theorem wordTStar_props {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htk : t < k) (hkn : k ≤ n) :
    wordTStar q t k n ⊆ weightShell (Fin n) (ZMod q) k ∧
      IsWordTIntersecting (wordTStar q t k n) t ∧
      #(wordTStar q t k n) = (n - t).choose (k - t) * (q - 1) ^ (k - t) :=
  ⟨subset_weightShell_wordTStar q t k n,
    isWordTIntersecting_wordTStar hq (htk.le.trans hkn),
    card_wordTStar hq htk.le (htk.le.trans hkn)⟩

/-- Asymptotic maximality of `wordTStar q t k n`: for `2 ≤ q` (`[NeZero q]`), `t < k`, `k ≤ n`,
and `(t + 1) * (k - t + 1) ≤ n`, `wordTStar q t k n` is a `(t, k)_q`-intersecting family of
length `n` whose cardinality dominates every `(t, k)_q`-intersecting family `G` of length `n`. -/
theorem wordTStar_maximum_size {q t k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (htk : t < k) (hkn : k ≤ n) (hn : (t + 1) * (k - t + 1) ≤ n) :
    wordTStar q t k n ⊆ weightShell (Fin n) (ZMod q) k ∧
      IsWordTIntersecting (wordTStar q t k n) t ∧
      ∀ G : Finset (Fin n → ZMod q),
        G ⊆ weightShell (Fin n) (ZMod q) k → IsWordTIntersecting G t →
        #G ≤ #(wordTStar q t k n) := by
  obtain ⟨hsub, hint, hcard⟩ := wordTStar_props hq htk hkn
  exact ⟨hsub, hint, fun G hGk hGt ↦
    hcard ▸ card_le_choose_sub_mul_pow_of_isWordTIntersecting hq hGk hGt htk.le hn⟩

/-- Uniqueness of `wordTStar q t k n` up to monomial code equivalence: for `2 ≤ q` (`[NeZero q]`),
`1 ≤ t`, `t < k`, `k ≤ n`, and `(if t = 1 then 3 * k - 2 < n else (t + 1) * (k - t + 1) < n)`,
every `(t, k)_q`-intersecting family `G ⊆ weightShell (Fin n) (ZMod q) k` attaining
`#G = #(wordTStar q t k n)` satisfies `AreCodesEquiv (wordTStar q t k n) G`. -/
theorem wordTStar_unique_maximum {q t k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (ht1 : 1 ≤ t) (htk : t < k) (hkn : k ≤ n)
    (hn : if t = 1 then 3 * k - 2 < n else (t + 1) * (k - t + 1) < n)
    {G : Finset (Fin n → ZMod q)} (hGk : G ⊆ weightShell (Fin n) (ZMod q) k)
    (hGt : IsWordTIntersecting G t) (hcard : #G = #(wordTStar q t k n)) :
    AreCodesEquiv (wordTStar q t k n) G := by
  obtain ⟨hn_thr, hn3⟩ := unique_thresholds_of_cond ht1 htk hn
  have htn : t ≤ n := htk.le.trans hkn
  obtain ⟨T, c, hT, hc, rfl⟩ := exists_fixed_core_of_isWordTIntersecting_card_eq hq hGk hGt
    ht1 htk hn_thr hn3 (hcard.trans (card_wordTStar hq htk.le htn))
  exact areCodesEquiv_wordTStar_of_fixed_core hq htn hT hc

/-- Any two maximum-size `(t, k)_q`-intersecting families of length `n` are monomially equivalent
under `AreCodesEquiv` whenever `2 ≤ q` (`[NeZero q]`), `1 ≤ t`, `t < k`, `k ≤ n`, and
`(if t = 1 then 3 * k - 2 < n else (t + 1) * (k - t + 1) < n)`. -/
theorem areCodesEquiv_of_isWordTIntersecting_maximum {q t k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (ht1 : 1 ≤ t) (htk : t < k) (hkn : k ≤ n)
    (hn : if t = 1 then 3 * k - 2 < n else (t + 1) * (k - t + 1) < n)
    {G₁ G₂ : Finset (Fin n → ZMod q)}
    (hG₁k : G₁ ⊆ weightShell (Fin n) (ZMod q) k) (hG₁t : IsWordTIntersecting G₁ t)
    (hG₁max : ∀ H : Finset (Fin n → ZMod q),
      H ⊆ weightShell (Fin n) (ZMod q) k → IsWordTIntersecting H t → #H ≤ #G₁)
    (hG₂k : G₂ ⊆ weightShell (Fin n) (ZMod q) k) (hG₂t : IsWordTIntersecting G₂ t)
    (hG₂max : ∀ H : Finset (Fin n → ZMod q),
      H ⊆ weightShell (Fin n) (ZMod q) k → IsWordTIntersecting H t → #H ≤ #G₂) :
    AreCodesEquiv G₁ G₂ := by
  obtain ⟨hFsub, hFt, hFmax⟩ :=
    wordTStar_maximum_size hq htk hkn (unique_thresholds_of_cond ht1 htk hn).1.le
  have hcard₁ := le_antisymm (hFmax G₁ hG₁k hG₁t) (hG₁max (wordTStar q t k n) hFsub hFt)
  have hcard₂ := le_antisymm (hFmax G₂ hG₂k hG₂t) (hG₂max (wordTStar q t k n) hFsub hFt)
  exact areCodesEquiv_trans
    (areCodesEquiv_symm (wordTStar_unique_maximum hq ht1 htk hkn hn hG₁k hG₁t hcard₁))
    (wordTStar_unique_maximum hq ht1 htk hkn hn hG₂k hG₂t hcard₂)

end IntersectingFamilies

/-! ### 3. Anticode diameter bridge and non-implication separation -/

section AnticodeBridge

/-- When `2 ≤ q` (`[NeZero q]`), `t ≤ k`, and `2 * k - t ≤ n`, `wordTStar q t k n` has exact
Hamming diameter `2 * (k - t)`. -/
theorem hasHammingDiameter_wordTStar {q t k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (htk : t ≤ k) (hn : 2 * k - t ≤ n) :
    HasHammingDiameter (wordTStar q t k n) (2 * (k - t)) := by
  have h1 := zmod_one_ne_zero hq; have htn : t ≤ n := by omega
  let x : Fin n → ZMod q := fun i ↦ if i.val < k then 1 else 0
  let y : Fin n → ZMod q := fun i ↦ if i.val < t ∨ (k ≤ i.val ∧ i.val < 2 * k - t) then 1 else 0
  refine hasHammingDiameter_iff.mpr ⟨isAnticode_wordTStar hq htn,
    x, mem_wordTStar.mpr ⟨hammingNorm_ite_lt hq (by omega), fun i hi ↦ by
      simp [x, show i.val < k by omega]⟩,
    y, mem_wordTStar.mpr ⟨?_, fun i hi ↦ by simp [y, hi]⟩, ?_⟩
  · have hsupp : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < t) ∪
          (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val ∧ i.val < 2 * k - t) := by
      ext i; simp only [y, mem_filter, mem_univ, true_and, mem_union, Nat.zero_le]
      split_ifs <;> simp_all
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < t)
        (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val ∧ i.val < 2 * k - t) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; omega
    rw [hammingNorm, hsupp, card_union_of_disjoint hdisj,
      card_filter_Ico_fin htn, card_filter_Ico_fin hn]; omega
  · have h01 : (0 : ZMod q) ≠ 1 := h1.symm
    have hdiff : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
        Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < 2 * k - t := by
      ext i; simp only [x, y, mem_filter, mem_univ, true_and]
      split_ifs <;> simp_all <;> omega
    rw [hammingDist, hdiff, card_filter_Ico_fin hn]; omega

/-- Separation between constant-weight anticodes and word `t`-intersecting families: for
`3 ≤ q` (`[NeZero q]`), `1 ≤ t`, `t < k`, and `k ≤ n`, there exists an `(n, 2 * (k - t), k)_q`
constant-weight anticode that is not `(t, k)_q`-intersecting. -/
theorem exists_isCWAnticode_not_isWordTIntersecting {q t k n : ℕ} [NeZero q]
    (hq : 3 ≤ q) (ht1 : 1 ≤ t) (htk : t < k) (hkn : k ≤ n) :
    ∃ A : Finset (Fin n → ZMod q),
      IsCWAnticode A (2 * (k - t)) k ∧ ¬ IsWordTIntersecting A t := by
  have h1 := zmod_one_ne_zero (q := q) (by omega); have h2 := zmod_two_ne_zero hq
  have h12 := zmod_one_ne_two hq; let m := 2 * t - k
  let x : Fin n → ZMod q := fun i ↦ if i.val < k then 1 else 0
  let y : Fin n → ZMod q := fun i ↦ if i.val < m then 1 else if i.val < k then 2 else 0
  have hx_norm : hammingNorm x = k := hammingNorm_ite_lt (by omega) hkn
  have hy_norm : hammingNorm y = k := by
    have hsupp : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < k := by
      ext i; simp only [y, mem_filter, mem_univ, true_and, Nat.zero_le]
      split_ifs <;> simp_all; omega
    rw [hammingNorm, hsupp, card_filter_Ico_fin hkn, Nat.sub_zero]
  have hdist : hammingDist x y ≤ 2 * (k - t) := by
    have hdiff : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
        Finset.univ.filter fun i : Fin n ↦ m ≤ i.val ∧ i.val < k := by
      ext i; simp only [x, y, mem_filter, mem_univ, true_and]
      split_ifs <;> simp_all; omega
    rw [hammingDist, hdiff, card_filter_Ico_fin hkn]; omega
  refine ⟨{x, y}, isCWAnticode_iff.mpr ⟨by simp [subset_iff, mem_weightShell, hx_norm, hy_norm],
    isAnticode_iff.mpr fun u hu v hv ↦ ?_⟩, fun hint ↦ ?_⟩
  · rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
    · simp
    · exact mem_singleton.mp hv' ▸ hdist
    · exact mem_singleton.mp hu' ▸ hammingDist_comm x y ▸ hdist
    · simp [mem_singleton.mp hu', mem_singleton.mp hv']
  · have hxy := isWordTIntersecting_iff.mp hint x (by simp) y (by simp)
    have hagree : (Finset.univ.filter fun i : Fin n ↦ x i = y i ∧ x i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < m := by
      ext i; simp only [x, y, mem_filter, mem_univ, true_and, Nat.zero_le]
      split_ifs <;> simp_all; omega
    rw [nonzeroAgreeCount_def, hagree, card_filter_Ico_fin (by omega), Nat.sub_zero] at hxy; omega

end AnticodeBridge

/-! ### 4. Concrete `[Nontrivial]` non-vacuity and threshold-sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` joint non-vacuity witness across `wordTStar_props`,
`wordTStar_maximum_size`, `wordTStar_unique_maximum`, `hasHammingDiameter_wordTStar`, and
`exists_isCWAnticode_not_isWordTIntersecting` on `Fin 7 → ZMod 3` (`t = 2, k = 3`) and
`Fin 5 → ZMod 3` (`t = 1, k = 2`). -/
theorem section_two_intersecting_nonvacuity_witness :
    let F₇ : Finset (Fin 7 → ZMod 3) := wordTStar 3 2 3 7
    let G₇ := (weightShell (Fin 7) (ZMod 3) 3).filter fun x ↦
      ∀ i ∈ ({1, 4} : Finset (Fin 7)), x i = 2
    let F₅ : Finset (Fin 5 → ZMod 3) := wordTStar 3 1 2 5
    let G₅ := (weightShell (Fin 5) (ZMod 3) 2).filter fun x ↦
      ∀ i ∈ ({3} : Finset (Fin 5)), x i = 2
    let A₅ : Finset (Fin 5 → ZMod 3) := {![1, 1, 0, 0, 0], ![2, 2, 0, 0, 0]}
    Nontrivial (Fin 7 → ZMod 3) ∧ Nontrivial (Fin 5 → ZMod 3) ∧
      (F₇ ⊆ weightShell (Fin 7) (ZMod 3) 3 ∧ IsWordTIntersecting F₇ 2 ∧ #F₇ = 10 ∧
        (∀ H, H ⊆ weightShell (Fin 7) (ZMod 3) 3 → IsWordTIntersecting H 2 → #H ≤ #F₇) ∧
        G₇ ⊆ weightShell (Fin 7) (ZMod 3) 3 ∧ IsWordTIntersecting G₇ 2 ∧
        #G₇ = #F₇ ∧ AreCodesEquiv F₇ G₇ ∧ HasHammingDiameter F₇ 2) ∧
      (F₅ ⊆ weightShell (Fin 5) (ZMod 3) 2 ∧ IsWordTIntersecting F₅ 1 ∧ #F₅ = 8 ∧
        (∀ H, H ⊆ weightShell (Fin 5) (ZMod 3) 2 → IsWordTIntersecting H 1 → #H ≤ #F₅) ∧
        G₅ ⊆ weightShell (Fin 5) (ZMod 3) 2 ∧ IsWordTIntersecting G₅ 1 ∧
        #G₅ = #F₅ ∧ AreCodesEquiv F₅ G₅ ∧ HasHammingDiameter F₅ 2 ∧
        IsCWAnticode A₅ 2 2 ∧ ¬ IsWordTIntersecting A₅ 1) := by
  dsimp only
  have h7p := @wordTStar_props 3 2 3 7 _ (by decide) (by decide) (by decide)
  have h7m := @wordTStar_maximum_size 3 2 3 7 _ (by decide) (by decide) (by decide) (by decide)
  have h7c := @areCodesEquiv_wordTStar_of_fixed_core 3 2 3 7 _ (by decide) (by decide)
    {1, 4} (by decide) (fun _ ↦ 2) (fun _ _ ↦ by decide)
  have h7e := @wordTStar_unique_maximum 3 2 3 7 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) _ (filter_subset _ _) (h7c.isWordTIntersecting h7p.2.1) h7c.card_eq.symm
  have h5p := @wordTStar_props 3 1 2 5 _ (by decide) (by decide) (by decide)
  have h5m := @wordTStar_maximum_size 3 1 2 5 _ (by decide) (by decide) (by decide) (by decide)
  have h5c := @areCodesEquiv_wordTStar_of_fixed_core 3 1 2 5 _ (by decide) (by decide)
    {3} (by decide) (fun _ ↦ 2) (fun _ _ ↦ by decide)
  have h5e := @wordTStar_unique_maximum 3 1 2 5 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) _ (filter_subset _ _) (h5c.isWordTIntersecting h5p.2.1) h5c.card_eq.symm
  have hA5_cw : IsCWAnticode ({![1, 1, 0, 0, 0], ![2, 2, 0, 0, 0]} : Finset (Fin 5 → ZMod 3))
      2 2 := isCWAnticode_iff.mpr ⟨fun z hz ↦ by
    rw [mem_weightShell, hammingNorm]; rcases mem_insert.mp hz with rfl | hz'
    · decide
    · rw [mem_singleton.mp hz']; decide, isAnticode_iff.mpr fun u hu v hv ↦ by
    rw [hammingDist]
    rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv' <;>
      simp only [mem_singleton] at * <;> subst_vars <;> decide⟩
  have hA5_not : ¬ IsWordTIntersecting
      ({![1, 1, 0, 0, 0], ![2, 2, 0, 0, 0]} : Finset (Fin 5 → ZMod 3)) 1 := fun hint ↦ by
    have h1 := isWordTIntersecting_iff.mp hint ![1, 1, 0, 0, 0] (by simp) ![2, 2, 0, 0, 0] (by simp)
    rw [nonzeroAgreeCount_def] at h1; revert h1; decide
  exact ⟨inferInstance, inferInstance,
    ⟨h7p.1, h7p.2.1, by rw [h7p.2.2]; decide, h7m.2.2, filter_subset _ _,
      h7c.isWordTIntersecting h7p.2.1, h7c.card_eq.symm, h7e,
      hasHammingDiameter_wordTStar (by decide) (by decide) (by decide)⟩,
    ⟨h5p.1, h5p.2.1, by rw [h5p.2.2]; decide, h5m.2.2, filter_subset _ _,
      h5c.isWordTIntersecting h5p.2.1, h5c.card_eq.symm, h5e,
      hasHammingDiameter_wordTStar (by decide) (by decide) (by decide), hA5_cw, hA5_not⟩⟩

/-- Negative threshold witness on `Fin 4 → ZMod 2` (`t = 1, k = 2`, where
`(1 + 1) * (2 - 1 + 1) = 4 ≤ 4` holds for maximality, while the strict uniqueness threshold
`3 * 2 - 2 < 4` fails): the triangle `{1100, 1010, 0110}` is a maximum-size
`(1, 2)_2`-intersecting family not equivalent to `wordTStar 2 1 2 4`. -/
theorem wordTStar_uniqueness_threshold_sharpness_fin_four_zmod_two :
    let F : Finset (Fin 4 → ZMod 2) := wordTStar 2 1 2 4
    let G : Finset (Fin 4 → ZMod 2) := {![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]}
    Nontrivial (Fin 4 → ZMod 2) ∧
      (1 + 1) * (2 - 1 + 1) ≤ 4 ∧ ¬ (3 * 2 - 2 < 4) ∧
      F ⊆ weightShell (Fin 4) (ZMod 2) 2 ∧ IsWordTIntersecting F 1 ∧ #F = 3 ∧
      G ⊆ weightShell (Fin 4) (ZMod 2) 2 ∧ IsWordTIntersecting G 1 ∧ #G = #F ∧
      (∀ H, H ⊆ weightShell (Fin 4) (ZMod 2) 2 → IsWordTIntersecting H 1 → #H ≤ #G) ∧
      ¬ AreCodesEquiv F G := by
  dsimp only
  let F : Finset (Fin 4 → ZMod 2) := wordTStar 2 1 2 4
  let G : Finset (Fin 4 → ZMod 2) := {![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]}
  have hprops := @wordTStar_props 2 1 2 4 _ (by decide) (by decide) (by decide)
  have hmax := @wordTStar_maximum_size 2 1 2 4 _ (by decide) (by decide) (by decide) (by decide)
  have hF3 : #F = 3 := by rw [hprops.2.2]; decide
  have hGk : G ⊆ weightShell (Fin 4) (ZMod 2) 2 := fun x hx ↦ by
    rw [mem_weightShell, hammingNorm]; rcases mem_insert.mp hx with rfl | hx; · decide
    rcases mem_insert.mp hx with rfl | hx <;> [decide; (rw [mem_singleton.mp hx]; decide)]
  have hGt : IsWordTIntersecting G 1 := by
    rw [isWordTIntersecting_iff]; simp only [G, forall_mem_insert, nonzeroAgreeCount_def]; decide
  have hGcard : #G = #F := (show #G = 3 by decide).trans hF3.symm
  refine ⟨inferInstance, by decide, by decide, hprops.1, hprops.2.1, hF3,
    hGk, hGt, hGcard, fun H hHk hHt ↦ hGcard ▸ hmax.2.2 H hHk hHt, fun heq ↦ ?_⟩
  obtain ⟨e, σ, hσ0, hImg⟩ := areCodesEquiv_iff.mp heq
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, e.symm 0 = i₀ := ⟨e.symm 0, rfl⟩
  have hconst : ∀ y ∈ G, y i₀ = σ i₀ 1 := fun y hy ↦ by
    change y ∈ ({![1, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 1, 0]} : Finset (Fin 4 → ZMod 2)) at hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (hImg ▸ hy)
    rw [← hi₀, hammingIsometry_apply, Equiv.apply_symm_apply, (mem_wordTStar.mp hx).2 0 (by decide)]
  have hσ1 : σ i₀ 1 ≠ 0 := fun h0 ↦ absurd ((σ i₀).injective (h0.trans (hσ0 i₀).symm)) (by decide)
  have h1 := hconst ![1, 1, 0, 0] (by simp [G]); have h2 := hconst ![1, 0, 1, 0] (by simp [G])
  have h3 := hconst ![0, 1, 1, 0] (by simp [G])
  fin_cases i₀ <;>
    first | exact hσ1 (h3.symm.trans (by decide)) | exact hσ1 (h2.symm.trans (by decide))
          | exact hσ1 (h1.symm.trans (by decide))

end Witnesses

end Papers.arxiv_2503_15116
