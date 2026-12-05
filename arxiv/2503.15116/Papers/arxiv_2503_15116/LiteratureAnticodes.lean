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

public import Papers.arxiv_2503_15116.Hierarchy

/-!
# Comparisons with Constant-Weight Anticodes in the Literature

This module formalizes the comparisons between the anticode hierarchy
$\mathcal{A}_q(t, \epsilon, k, n)$ and constant-weight anticode constructions from Etzion (2022)
and Shi, Xia, and Krotov (2023) in Xuan Wang, Tuvi Etzion, Denis S. Krotov, and Minjia Shi,
*Maximum Size $t$-Intersecting Families and Anticodes* (`arXiv:2503.15116`,
`main.tex`, lines 840–886), under standard Lean axioms:

1. **Star family and Etzion (2022) constant-weight anticodes**:
   `etzion22_star_anticode_props` records the coincidence
   $\mathcal{F}_q(t, k, n) = \mathcal{A}'_q(t, k, n) = \mathcal{A}_q(t, 0, k, n)$ with exact
   Hamming diameter `2 * (k - t)` and cardinality `(n - t).choose (k - t) * (q - 1) ^ (k - t)`.
   `etzion22_anticode_eq_explicit` and `etzion22_anticode_equiv` identify the Etzion (2022)
   anticode $(b_1 \cdots b_\epsilon, 1^{k - \epsilon}, 0^{n - k})$ up to zero-preserving monomial
   equivalence (`AreCodesEquiv`) with `hierarchyAnticode q (k - ε) ε k n`, proving `IsCWAnticode`,
   exact Hamming diameter `ε`, and cardinality `(q - 1) ^ ε`.
2. **First Shi–Xia–Krotov (2023) anticode and line-867 parameter correction**:
   `sxk23_first_anticode_props` identifies the nonzero-prefix family with
   `hierarchyAnticode q 0 ε k n`, proving `IsCWAnticode`, exact Hamming diameter `2 * k - ε`, and
   cardinality `(n - ε).choose (k - ε) * (q - 1) ^ k`. `not_sxk23_first_anticode_line867_typo`
   provides a concrete `[Nontrivial]` counterexample (together with general strict failure whenever
   `1 ≤ ε ≤ k < n` and `2 < q`) refuting the literal substitution of `t` (`= 0`) for `ε` in line
   867 of `main.tex`.
3. **Second Shi–Xia–Krotov (2023) zero-prefix anticode and diameter sharpness**:
   `sxk23_second_anticode_props` proves that the `t`-zero-prefix family of weight `k` has
   cardinality `(n - t).choose k * (q - 1) ^ k`, satisfies both
   `IsCWAnticode S (min (2 * k) (n - t)) k` and `IsCWAnticode S (n - t) k`, and has exact Hamming
   diameter `min (2 * k) (n - t)` (equal to `n - t` whenever `n - t ≤ 2 * k`), paired with
   `not_sxk23_second_anticode_hasHammingDiameter_of_lt` when `2 * k < n - t`.
4. **Concrete `[Nontrivial]` witness**: `literature_anticodes_witness` exercises all three
   literature constructions across non-binary alphabets.

## Main declarations

- `Papers.arxiv_2503_15116.etzion22_star_anticode_props`
- `Papers.arxiv_2503_15116.etzion22_anticode_eq_explicit`
- `Papers.arxiv_2503_15116.etzion22_anticode_equiv`
- `Papers.arxiv_2503_15116.sxk23_first_anticode_props`
- `Papers.arxiv_2503_15116.not_sxk23_first_anticode_line867_typo`
- `Papers.arxiv_2503_15116.sxk23_second_anticode_props`
- `Papers.arxiv_2503_15116.not_sxk23_second_anticode_hasHammingDiameter_of_lt`
- `Papers.arxiv_2503_15116.literature_anticodes_witness`

## Source correspondence

- `main.tex`, Section `\label{sec:conclusion}` (lines 840–886):
  - Star family $\mathcal{F}_q(t, k, n) = \mathcal{A}'_q(t, k, n) = \mathcal{A}_q(t, 0, k, n)$
    (lines 847–850): `etzion22_star_anticode_props`.
  - Etzion (2022) constant-weight anticode (lines 852–860): `etzion22_anticode_eq_explicit`,
    `etzion22_anticode_equiv`.
  - First Shi–Xia–Krotov (2023) anticode (lines 861–868): `sxk23_first_anticode_props`,
    `not_sxk23_first_anticode_line867_typo`.
  - Second Shi–Xia–Krotov (2023) anticode (lines 870–876): `sxk23_second_anticode_props`,
    `not_sxk23_second_anticode_hasHammingDiameter_of_lt`.

## Formalization Notes

1. In `main.tex` (`arXiv:2503.15116`), Section
   `\label{sec:conclusion}`, line 867: after identifying the first Shi–Xia–Krotov (2023) anticode
   as $\mathcal{A}_q(0, \epsilon, k, n)$ (where $t = 0$), the text writes that it is an
   $(n, 2k - t, k)$ anticode with $\binom{n - t}{k - t}(q - 1)^k$ codewords instead of
   $(n, 2k - \epsilon, k)$ and $\binom{n - \epsilon}{k - \epsilon}(q - 1)^k$. At $q = 3, t = 0,
   \epsilon = 1, k = 2, n = 4$, `hierarchyAnticode 3 0 1 2 4` has exact Hamming diameter
   $2 \cdot 2 - 1 = 3 \neq 2 \cdot 2 - 0 = 4$ and exact cardinality
   $\binom{4 - 1}{2 - 1} \cdot 2^2 = 12 \neq \binom{4 - 0}{2 - 0} \cdot 2^2 = 24$
   (`not_sxk23_first_anticode_line867_typo`); the sharp parameters $(n, 2k - \epsilon, k)_q$ and
   $\binom{n - \epsilon}{k - \epsilon}(q - 1)^k$ are proved in `sxk23_first_anticode_props`.
-/

public section

namespace Papers.arxiv_2503_15116

open Finset Function TauCeti InformationTheory

/-! ### 1. Private `ZMod` and coordinate-interval counting helpers -/

section Helpers

private lemma zmod_one_ne_zero {q : ℕ} (hq : 2 ≤ q) : (1 : ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  simp [ZMod.val_one, ZMod.val_zero] at hv

private lemma zmod_two_ne_zero {q : ℕ} (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have h2 : (2 : ZMod q).val = 2 := by
    rw [← Nat.cast_ofNat, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  rw [h2, ZMod.val_zero] at hv
  omega

private lemma zmod_one_ne_two {q : ℕ} (hq : 2 < q) : (1 : ZMod q) ≠ (2 : ZMod q) := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  have h2 : (2 : ZMod q).val = 2 := by
    rw [← Nat.cast_ofNat, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  rw [ZMod.val_one, h2] at hv
  omega

private lemma card_filter_lt {a n : ℕ} (han : a ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.val < a) = a := by
  have hbij : #(Finset.univ.filter fun i : Fin n ↦ i.val < a) = #(Finset.range a) := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · exact mem_range.mpr (mem_filter.mp hi).2
    · have hma : m < a := mem_range.mp hm
      exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hma⟩, rfl⟩
  rw [hbij, card_range]

private lemma card_filter_Ico {a b n : ℕ} (hbn : b ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b) = b - a := by
  have hbij :
      #(Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b) = #(Finset.Ico a b) := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · exact mem_Ico.mpr (mem_filter.mp hi).2
    · have hm' := mem_Ico.mp hm
      exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hm'⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma card_filter_ge {a n : ℕ} :
    #(Finset.univ.filter fun i : Fin n ↦ a ≤ i.val) = n - a := by
  have hcongr : (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val) =
      Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < n := by
    ext i
    simp
  rw [hcongr, card_filter_Ico le_rfl]

private lemma hammingNorm_eq_card_support {n q : ℕ} (x : Fin n → ZMod q) :
    hammingNorm x = #(Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) :=
  rfl

private lemma hammingDist_eq_card_diff {n q : ℕ} (x y : Fin n → ZMod q) :
    hammingDist x y = #(Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) :=
  rfl

end Helpers

/-! ### 2. Comparisons with Etzion (2022) anticodes -/

section EtzionComparisons

/-- For `t ≤ k`, `2 * k - t ≤ n`, and `2 ≤ q`, the intersecting star family `wordTStar q t k n`
coincides with both `anticodeA' q t k n` and `hierarchyAnticode q t 0 k n`, is an
`(n, 2 * (k - t), k)_q` constant-weight anticode with exact Hamming diameter `2 * (k - t)`, and has
cardinality `(n - t).choose (k - t) * (q - 1) ^ (k - t)`. -/
theorem etzion22_star_anticode_props {q t k n : ℕ} [NeZero q]
    (htk : t ≤ k) (hn : 2 * k - t ≤ n) (hq : 2 ≤ q) :
    wordTStar q t k n = anticodeA' q t k n ∧
      wordTStar q t k n = hierarchyAnticode q t 0 k n ∧
      IsKTQIntersecting (wordTStar q t k n) t k ∧
      IsCWAnticode (wordTStar q t k n) (2 * (k - t)) k ∧
      HasHammingDiameter (wordTStar q t k n) (2 * (k - t)) ∧
      #(wordTStar q t k n) = (n - t).choose (k - t) * (q - 1) ^ (k - t) := by
  have hzero : wordTStar q t k n = hierarchyAnticode q t 0 k n :=
    (hierarchyAnticode_zero q t k n).symm
  have hprops := hierarchyAnticode_hasHammingDiameter (q := q) (t := t) (ε := 0) (k := k) (n := n)
    (by omega) (by omega) hq (Or.inl rfl)
  have hdiam_eq : 2 * k - 2 * t - 0 = 2 * (k - t) := by omega
  rw [← hzero, hdiam_eq] at hprops
  exact ⟨(anticodeA'_eq_wordTStar q t k n).symm, hzero,
    isKTQIntersecting_wordTStar hq (by omega), hprops.1, hprops.2,
    card_wordTStar hq htk (by omega)⟩

/-- For `ε ≤ k ≤ n` and `2 ≤ q`, the Etzion (2022) slice of `weightShell (Fin n) (ZMod q) k`
coincides with the explicit coordinate set of words `(b_1, ..., b_ε, 1^{k - ε}, 0^{n - k})` having
nonzero entries on the first `ε` coordinates, `1` on coordinates `ε .. k - 1`, and `0` on the last
`n - k` coordinates. -/
theorem etzion22_anticode_eq_explicit {q ε k n : ℕ} [NeZero q]
    (hεk : ε ≤ k) (hkn : k ≤ n) (hq : 2 ≤ q) :
    ((weightShell (Fin n) (ZMod q) k).filter fun x ↦
        (∀ i : Fin n, i.val < ε → x i ≠ 0) ∧
          (∀ i : Fin n, ε ≤ i.val → i.val < k → x i = 1)) =
      Finset.univ.filter fun x : Fin n → ZMod q ↦
        (∀ i : Fin n, i.val < ε → x i ≠ 0) ∧
          (∀ i : Fin n, ε ≤ i.val → i.val < k → x i = 1) ∧
          (∀ i : Fin n, k ≤ i.val → x i = 0) := by
  have h1 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero hq
  ext x
  simp only [mem_filter, mem_weightShell, mem_univ, true_and]
  constructor
  · rintro ⟨hxk, hx1, hx2⟩
    refine ⟨hx1, hx2, fun i hik ↦ ?_⟩
    let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < k
    let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ x j ≠ 0
    have hAB : A ⊆ B := fun j hj ↦ by
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, ?_⟩
      by_cases hjε : j.val < ε
      · exact hx1 j hjε
      · exact (hx2 j (by omega) hj.2).symm ▸ h1
    have hcardA : #A = k := card_filter_lt hkn
    have hcardB : #B = k := by
      rw [← hammingNorm_eq_card_support]
      exact hxk
    have hAB_eq : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
    by_contra hne
    have hiB : i ∈ B := mem_filter.mpr ⟨mem_univ _, hne⟩
    rw [← hAB_eq] at hiB
    have hiA := (mem_filter.mp hiB).2
    omega
  · rintro ⟨hx1, hx2, hx0⟩
    refine ⟨?_, hx1, hx2⟩
    rw [hammingNorm_eq_card_support]
    have hsupp : (Finset.univ.filter fun j : Fin n ↦ x j ≠ 0) =
        Finset.univ.filter fun j : Fin n ↦ j.val < k := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      by_cases hjε : j.val < ε
      · exact ⟨fun _ ↦ by omega, fun _ ↦ hx1 j hjε⟩
      · by_cases hjk : j.val < k
        · exact ⟨fun _ ↦ hjk, fun _ ↦ (hx2 j (by omega) hjk).symm ▸ h1⟩
        · exact ⟨fun hne ↦ absurd (hx0 j (by omega)) hne, fun hlt ↦ absurd hlt hjk⟩
    rw [hsupp, card_filter_lt hkn]

/-- For `1 ≤ ε ≤ k ≤ n` and `2 < q`, the Etzion (2022) anticode
`{x ∈ weightShell (Fin n) (ZMod q) k | (∀ i, i.val < ε → x i ≠ 0) ∧ (∀ i, ε ≤ i.val < k → x i = 1)}`
is monomially equivalent (`AreCodesEquiv`) to `hierarchyAnticode q (k - ε) ε k n`, is an
`(n, ε, k)_q` constant-weight anticode with exact Hamming diameter `ε`, and has cardinality
`(q - 1) ^ ε`. -/
theorem etzion22_anticode_equiv {q ε k n : ℕ} [NeZero q]
    (hε : 1 ≤ ε) (hεk : ε ≤ k) (hkn : k ≤ n) (hq : 2 < q) :
    let E : Finset (Fin n → ZMod q) :=
      (weightShell (Fin n) (ZMod q) k).filter fun x ↦
        (∀ i : Fin n, i.val < ε → x i ≠ 0) ∧
          (∀ i : Fin n, ε ≤ i.val → i.val < k → x i = 1)
    AreCodesEquiv E (hierarchyAnticode q (k - ε) ε k n) ∧
      IsCWAnticode E ε k ∧ HasHammingDiameter E ε ∧ #E = (q - 1) ^ ε := by
  dsimp only
  let E : Finset (Fin n → ZMod q) :=
    (weightShell (Fin n) (ZMod q) k).filter fun x ↦
      (∀ i : Fin n, i.val < ε → x i ≠ 0) ∧
        (∀ i : Fin n, ε ≤ i.val → i.val < k → x i = 1)
  let e : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦
        if h1 : j.val < k - ε then ⟨j.val + ε, by omega⟩
        else if h2 : j.val < k then ⟨j.val - (k - ε), by omega⟩
        else j
      invFun := fun i ↦
        if h1 : i.val < ε then ⟨i.val + (k - ε), by omega⟩
        else if h2 : i.val < k then ⟨i.val - ε, by omega⟩
        else i
      left_inv := fun j ↦ by
        ext
        dsimp only
        by_cases h1 : j.val < k - ε
        · have h1' : ¬ j.val + ε < ε := by omega
          have h2' : j.val + ε < k := by omega
          simp [h1, h1', h2']
        · by_cases h2 : j.val < k
          · have h1' : j.val - (k - ε) < ε := by omega
            simp [h1, h2, h1']
            omega
          · have h1' : ¬ j.val < ε := by omega
            simp [h1, h2, h1']
      right_inv := fun i ↦ by
        ext
        dsimp only
        by_cases h1 : i.val < ε
        · have h1' : ¬ i.val + (k - ε) < k - ε := by omega
          have h2' : i.val + (k - ε) < k := by omega
          simp [h1, h1', h2']
        · by_cases h2 : i.val < k
          · have h1' : i.val - ε < k - ε := by omega
            simp [h1, h2, h1']
            omega
          · have h1' : ¬ i.val < k - ε := by omega
            simp [h1, h2, h1'] }
  let σ : Fin n → Equiv.Perm (ZMod q) := fun _ ↦ Equiv.refl (ZMod q)
  have heq : AreCodesEquiv E (hierarchyAnticode q (k - ε) ε k n) := by
    refine areCodesEquiv_iff.mpr ⟨e, σ, fun _ ↦ rfl, ?_⟩
    ext y
    simp only [mem_hierarchyAnticode, mem_image, mem_filter, mem_weightShell, E]
    constructor
    · rintro ⟨hyk, hy1, hy2⟩
      refine ⟨(hammingIsometry e σ).symm y, ⟨?_, fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩,
        (hammingIsometry e σ).apply_symm_apply y⟩
      · have hnorm := hammingNorm_hammingIsometry e σ (fun _ ↦ rfl)
          ((hammingIsometry e σ).symm y)
        rw [(hammingIsometry e σ).apply_symm_apply, hyk] at hnorm
        exact hnorm.symm
      · have hval : (e.symm i).val = i.val + (k - ε) := by
          change (e.invFun i).val = i.val + (k - ε)
          dsimp only [e]
          simp [hi]
        have hnz := hy2 (e.symm i) (by omega) (by omega)
        simpa [hammingIsometry_symm_apply, σ] using hnz
      · have hval : (e.symm i).val = i.val - ε := by
          change (e.invFun i).val = i.val - ε
          dsimp only [e]
          simp [show ¬ i.val < ε by omega, hi2]
        have heq1 := hy1 (e.symm i) (by omega)
        simpa [hammingIsometry_symm_apply, σ] using heq1
    · rintro ⟨x, ⟨hxk, hx1, hx2⟩, rfl⟩
      refine ⟨?_, fun j hj ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
      · rw [hammingNorm_hammingIsometry e σ (fun _ ↦ rfl), hxk]
      · have hval : (e j).val = j.val + ε := by
          change (e.toFun j).val = j.val + ε
          dsimp only [e]
          simp [hj]
        simpa [hammingIsometry_apply, σ] using hx2 (e j) (by omega) (by omega)
      · have hval : (e j).val = j.val - (k - ε) := by
          change (e.toFun j).val = j.val - (k - ε)
          dsimp only [e]
          simp [show ¬ j.val < k - ε by omega, show j.val < k by omega]
        simpa [hammingIsometry_apply, σ] using hx1 (e j) (by omega)
  have hprops := hierarchyAnticode_hasHammingDiameter (q := q) (t := k - ε) (ε := ε) (k := k)
    (n := n) (by omega) (by omega) (by omega) (Or.inr hq)
  have hdiam_eq : 2 * k - 2 * (k - ε) - ε = ε := by omega
  rw [hdiam_eq] at hprops
  have hsymm := areCodesEquiv_symm heq
  have hcard : #(hierarchyAnticode q (k - ε) ε k n) = (q - 1) ^ ε := by
    rw [card_hierarchyAnticode (by omega) (by omega) (by omega)]
    have hsub : k - (k - ε) - ε = 0 := by omega
    have hexp : k - (k - ε) = ε := by omega
    rw [hsub, hexp, Nat.choose_zero_right, one_mul]
  exact ⟨heq, hsymm.isCWAnticode hprops.1, hsymm.hasHammingDiameter hprops.2,
    heq.card_eq.trans hcard⟩

end EtzionComparisons

/-! ### 3. Comparisons with Shi–Xia–Krotov (2023) anticodes -/

section ShiXiaKrotovComparisons

/-- For `ε ≤ k`, `2 * k - ε ≤ n`, and `2 < q`, the first Shi–Xia–Krotov (2023) anticode coincides
with `hierarchyAnticode q 0 ε k n` (all weight-`k` words nonzero on the first `ε` coordinates), is
an `(n, 2 * k - ε, k)_q` constant-weight anticode with exact Hamming diameter `2 * k - ε`, and has
cardinality `(n - ε).choose (k - ε) * (q - 1) ^ k`. -/
theorem sxk23_first_anticode_props {q ε k n : ℕ} [NeZero q]
    (hεk : ε ≤ k) (hn : 2 * k - ε ≤ n) (hq : 2 < q) :
    hierarchyAnticode q 0 ε k n =
      ((weightShell (Fin n) (ZMod q) k).filter fun x ↦
        ∀ i : Fin n, i.val < ε → x i ≠ 0) ∧
      IsCWAnticode (hierarchyAnticode q 0 ε k n) (2 * k - ε) k ∧
      HasHammingDiameter (hierarchyAnticode q 0 ε k n) (2 * k - ε) ∧
      #(hierarchyAnticode q 0 ε k n) = (n - ε).choose (k - ε) * (q - 1) ^ k := by
  have heq : hierarchyAnticode q 0 ε k n =
      (weightShell (Fin n) (ZMod q) k).filter fun x ↦
        ∀ i : Fin n, i.val < ε → x i ≠ 0 := by
    ext x
    simp only [mem_hierarchyAnticode, mem_filter, mem_weightShell, zero_add]
    exact ⟨fun ⟨hxk, _, hx2⟩ ↦ ⟨hxk, fun i hi ↦ hx2 i (Nat.zero_le _) hi⟩,
      fun ⟨hxk, hx⟩ ↦ ⟨hxk, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ hi ↦ hx i hi⟩⟩
  have hprops := hierarchyAnticode_hasHammingDiameter (q := q) (t := 0) (ε := ε) (k := k) (n := n)
    (by omega) (by omega) (by omega) (Or.inr hq)
  have hcard := card_hierarchyAnticode (q := q) (t := 0) (ε := ε) (k := k) (n := n)
    (by omega) (by omega) (by omega)
  simp only [Nat.mul_zero, Nat.sub_zero] at hprops hcard
  exact ⟨heq, hprops.1, hprops.2, hcard⟩

/-- Counterexample to the literal parameter expressions `2 * k - t` and
`(n - t).choose (k - t) * (q - 1) ^ k` for `hierarchyAnticode q 0 ε k n` (where `t = 0`):
(1) at `q = 3, t = 0, ε = 1, k = 2, n = 4` on the `[Nontrivial]` space `Fin 4 → ZMod 3`,
`hierarchyAnticode 3 0 1 2 4` has exact Hamming diameter `2 * 2 - 1 = 3 ≠ 2 * 2 - 0` and exact
cardinality `(4 - 1).choose (2 - 1) * (3 - 1) ^ 2 = 12 ≠ (4 - 0).choose (2 - 0) * (3 - 1) ^ 2`;
(2) more generally, for every `1 ≤ ε ≤ k`, `2 * k - ε ≤ n`, and `2 < q` (`[NeZero q]`),
`hierarchyAnticode q 0 ε k n` never has Hamming diameter `2 * k - 0`, and whenever `k < n` its
cardinality is strictly smaller than `(n - 0).choose (k - 0) * (q - 1) ^ k`. -/
theorem not_sxk23_first_anticode_line867_typo :
    (Nontrivial (Fin 4 → ZMod 3) ∧
      HasHammingDiameter (hierarchyAnticode 3 0 1 2 4) (2 * 2 - 1) ∧
      ¬ HasHammingDiameter (hierarchyAnticode 3 0 1 2 4) (2 * 2 - 0) ∧
      #(hierarchyAnticode 3 0 1 2 4) = 12 ∧
      #(hierarchyAnticode 3 0 1 2 4) ≠ (4 - 0).choose (2 - 0) * (3 - 1) ^ 2) ∧
    (∀ {q ε k n : ℕ} [NeZero q], 1 ≤ ε → ε ≤ k → 2 * k - ε ≤ n → 2 < q →
      ¬ HasHammingDiameter (hierarchyAnticode q 0 ε k n) (2 * k - 0) ∧
        (k < n →
          #(hierarchyAnticode q 0 ε k n) < (n - 0).choose (k - 0) * (q - 1) ^ k)) := by
  have hgen : ∀ {q ε k n : ℕ} [NeZero q], 1 ≤ ε → ε ≤ k → 2 * k - ε ≤ n → 2 < q →
      ¬ HasHammingDiameter (hierarchyAnticode q 0 ε k n) (2 * k - 0) ∧
        (k < n → #(hierarchyAnticode q 0 ε k n) < (n - 0).choose (k - 0) * (q - 1) ^ k) := by
    intro q ε k n _ hε1 hεk hn hq
    have hprops := sxk23_first_anticode_props (q := q) (ε := ε) (k := k) (n := n) hεk hn hq
    refine ⟨fun hdiam0 ↦ ?_, fun hkn ↦ ?_⟩
    · have heq := hprops.2.2.1.eq hdiam0
      omega
    · have hsub : hierarchyAnticode q 0 ε k n ⊆ weightShell (Fin n) (ZMod q) k :=
        subset_weightShell_hierarchyAnticode q 0 ε k n
      let w : Fin n → ZMod q := fun i ↦ if 1 ≤ i.val ∧ i.val < k + 1 then 1 else 0
      have h1 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero (by omega)
      have hw_shell : w ∈ weightShell (Fin n) (ZMod q) k := by
        rw [mem_weightShell, hammingNorm_eq_card_support]
        have hsupp : (Finset.univ.filter fun i : Fin n ↦ w i ≠ 0) =
            Finset.univ.filter fun i : Fin n ↦ 1 ≤ i.val ∧ i.val < k + 1 := by
          ext i
          simp only [mem_filter, mem_univ, true_and]
          by_cases hi : 1 ≤ i.val ∧ i.val < k + 1
          · exact ⟨fun _ ↦ hi, fun _ ↦ by dsimp only [w]; split_ifs; exact h1⟩
          · exact ⟨fun hne ↦ by dsimp only [w] at hne; split_ifs at hne; exact absurd rfl hne,
              fun h ↦ absurd h hi⟩
        rw [hsupp, card_filter_Ico (by omega)]
        omega
      have hw_notMem : w ∉ hierarchyAnticode q 0 ε k n := by
        intro hmem
        rw [mem_hierarchyAnticode] at hmem
        have hz : w ⟨0, by omega⟩ ≠ 0 :=
          hmem.2.2 ⟨0, by omega⟩ (Nat.zero_le _) (by dsimp; omega)
        exact hz (by simp [w])
      have hssub : hierarchyAnticode q 0 ε k n ⊂ weightShell (Fin n) (ZMod q) k :=
        ssubset_iff_of_subset hsub |>.mpr ⟨w, hw_shell, hw_notMem⟩
      have hlt := Finset.card_lt_card hssub
      simpa [card_weightShell, Fintype.card_fin, ZMod.card] using hlt
  have hc := sxk23_first_anticode_props (q := 3) (ε := 1) (k := 2) (n := 4)
    (by decide) (by decide) (by decide)
  have hg := hgen (q := 3) (ε := 1) (k := 2) (n := 4) le_rfl (by decide) (by decide) (by decide)
  have hcard12 : #(hierarchyAnticode 3 0 1 2 4) = 12 := by
    rw [hc.2.2.2]
    decide
  refine ⟨⟨inferInstance, hc.2.2.1, hg.1, hcard12, ?_⟩, hgen⟩
  rw [hcard12]
  decide

private lemma card_filter_zero_prefix {q t k n : ℕ} [NeZero q] (htn : t ≤ n) :
    #((weightShell (Fin n) (ZMod q) k).filter fun x ↦
        ∀ i : Fin n, i.val < t → x i = 0) = (n - t).choose k * (q - 1) ^ k := by
  let S : Finset (Fin n → ZMod q) :=
    (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i : Fin n, i.val < t → x i = 0
  have hbij : #S = #(weightShell (Fin (n - t)) (ZMod q) k) := by
    refine Finset.card_bij'
      (fun x _ j ↦ x ⟨t + j.val, by omega⟩)
      (fun y _ i ↦ if hi : i.val < t then 0 else y ⟨i.val - t, by omega⟩)
      ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_filter, mem_weightShell] at hx
      rw [mem_weightShell, hammingNorm_eq_card_support]
      have htail : #(Finset.univ.filter fun j : Fin (n - t) ↦ x ⟨t + j.val, by omega⟩ ≠ 0) =
          #(Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) := by
        refine Finset.card_bij (fun j _ ↦ ⟨t + j.val, by omega⟩) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun i hi ↦ ?_)
        · rw [mem_filter] at hj ⊢
          exact ⟨mem_univ _, hj.2⟩
        · rw [mem_filter] at hi
          have hit : ¬ i.val < t := fun hlt ↦ hi.2 (hx.2 i hlt)
          refine ⟨⟨i.val - t, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          convert hi.2 using 2
          exact Fin.ext (by dsimp; omega)
      rw [htail, ← hammingNorm_eq_card_support, hx.1]
    · intro y hy
      rw [mem_weightShell] at hy
      rw [mem_filter, mem_weightShell]
      refine ⟨?_, fun i hi ↦ by simp [hi]⟩
      rw [hammingNorm_eq_card_support]
      have hlift : #(Finset.univ.filter fun i : Fin n ↦
          (if hi : i.val < t then (0 : ZMod q) else y ⟨i.val - t, by omega⟩) ≠ 0) =
          #(Finset.univ.filter fun j : Fin (n - t) ↦ y j ≠ 0) := by
        symm
        refine Finset.card_bij (fun j _ ↦ ⟨t + j.val, by omega⟩) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun i hi ↦ ?_)
        · rw [mem_filter] at hj ⊢
          refine ⟨mem_univ _, ?_⟩
          have hnot : ¬ t + j.val < t := by omega
          simp only [dite_false, hnot]
          convert hj.2 using 2
          exact Fin.ext (by dsimp; omega)
        · rw [mem_filter] at hi
          have hit : ¬ i.val < t := fun hlt ↦ hi.2 (by simp [hlt])
          refine ⟨⟨i.val - t, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          simpa [hit] using hi.2
      rw [hlift, ← hammingNorm_eq_card_support, hy]
    · intro x hx
      rw [mem_filter] at hx
      ext i
      dsimp only
      split_ifs with hi
      · exact (hx.2 i hi).symm
      · congr 1
        exact Fin.ext (by dsimp; omega)
    · intro y _
      ext j
      dsimp only
      have hnot : ¬ t + j.val < t := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
  change #S = _
  rw [hbij, card_weightShell, Fintype.card_fin, ZMod.card]

/-- For `t + k ≤ n` and `2 < q`, the second Shi–Xia–Krotov (2023) zero-prefix code
`S := {x ∈ weightShell (Fin n) (ZMod q) k | ∀ i : Fin n, i.val < t → x i = 0}` has cardinality
`(n - t).choose k * (q - 1) ^ k`, is an `(n, min (2 * k) (n - t), k)_q` (hence `(n, n - t, k)_q`)
constant-weight anticode, has exact Hamming diameter `min (2 * k) (n - t)`, and in particular has
exact Hamming diameter `n - t` whenever `n - t ≤ 2 * k`. -/
theorem sxk23_second_anticode_props {q t k n : ℕ} [NeZero q]
    (hn : t + k ≤ n) (hq : 2 < q) :
    let S : Finset (Fin n → ZMod q) :=
      (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i : Fin n, i.val < t → x i = 0;
    #S = (n - t).choose k * (q - 1) ^ k ∧
      IsCWAnticode S (min (2 * k) (n - t)) k ∧
      IsCWAnticode S (n - t) k ∧
      HasHammingDiameter S (min (2 * k) (n - t)) ∧
      (n - t ≤ 2 * k → HasHammingDiameter S (n - t)) := by
  dsimp only
  let S : Finset (Fin n → ZMod q) :=
    (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i : Fin n, i.val < t → x i = 0
  have htn : t ≤ n := by omega
  have hSsub : S ⊆ weightShell (Fin n) (ZMod q) k := filter_subset _ _
  have hcard : #S = (n - t).choose k * (q - 1) ^ k := card_filter_zero_prefix htn
  have hanti_2k : IsAnticode S (2 * k) := by
    have h0 : IsWordTIntersecting S 0 := isWordTIntersecting_iff.mpr fun _ _ _ _ ↦ Nat.zero_le _
    simpa [Nat.sub_zero] using h0.isAnticode hSsub
  have hanti_nt : IsAnticode S (n - t) := by
    rw [isAnticode_iff]
    intro x hx y hy
    rw [mem_filter] at hx hy
    have hdiff_sub : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) ⊆
        Finset.univ.filter fun i : Fin n ↦ t ≤ i.val := by
      intro i hi
      rw [mem_filter] at hi ⊢
      refine ⟨mem_univ _, ?_⟩
      by_contra hlt
      exact hi.2 ((hx.2 i (Nat.lt_of_not_le hlt)).trans (hy.2 i (Nat.lt_of_not_le hlt)).symm)
    rw [hammingDist_eq_card_diff]
    exact (card_le_card hdiff_sub).trans (card_filter_ge).le
  have hanti_min : IsAnticode S (min (2 * k) (n - t)) := by
    rw [isAnticode_iff]
    intro x hx y hy
    exact le_min (isAnticode_iff.mp hanti_2k x hx y hy)
      (isAnticode_iff.mp hanti_nt x hx y hy)
  have hdiam_min : HasHammingDiameter S (min (2 * k) (n - t)) := by
    refine hasHammingDiameter_iff.mpr ⟨hanti_min, ?_⟩
    have h1 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero (by omega)
    have h2 : (2 : ZMod q) ≠ 0 := zmod_two_ne_zero hq
    have h12 : (1 : ZMod q) ≠ 2 := zmod_one_ne_two hq
    let x : Fin n → ZMod q := fun i ↦ if t ≤ i.val ∧ i.val < t + k then 1 else 0
    have hx_norm : hammingNorm x = k := by
      rw [hammingNorm_eq_card_support]
      have hsupp : (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) =
          Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < t + k := by
        ext i
        simp only [x, mem_filter, mem_univ, true_and]
        split_ifs with hi <;> simp [hi, h1]
      rw [hsupp, card_filter_Ico hn]
      omega
    have hx_mem : x ∈ S := by
      rw [mem_filter, mem_weightShell]
      exact ⟨hx_norm, fun i hi ↦ by simp [x, show ¬ t ≤ i.val by omega]⟩
    rcases le_total (2 * k) (n - t) with hle | hle
    · rw [Nat.min_eq_left hle]
      let y : Fin n → ZMod q := fun i ↦ if t + k ≤ i.val ∧ i.val < t + 2 * k then 1 else 0
      have hy_norm : hammingNorm y = k := by
        rw [hammingNorm_eq_card_support]
        have hsupp : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) =
            Finset.univ.filter fun i : Fin n ↦ t + k ≤ i.val ∧ i.val < t + 2 * k := by
          ext i
          simp only [y, mem_filter, mem_univ, true_and]
          split_ifs with hi <;> simp [hi, h1]
        rw [hsupp, card_filter_Ico (by omega)]
        omega
      have hy_mem : y ∈ S := by
        rw [mem_filter, mem_weightShell]
        exact ⟨hy_norm, fun i hi ↦ by simp [y, show ¬ t + k ≤ i.val by omega]⟩
      have hdist : hammingDist x y = 2 * k := by
        rw [hammingDist_eq_card_diff]
        have hdiff : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
            Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < t + 2 * k := by
          ext i
          simp only [x, y, mem_filter, mem_univ, true_and]
          by_cases h1i : i.val < t
          · simp [show ¬ t ≤ i.val by omega, show ¬ t + k ≤ i.val by omega]
          · by_cases h2i : i.val < t + k
            · simp [show t ≤ i.val by omega, h2i, show ¬ t + k ≤ i.val by omega,
                show i.val < t + 2 * k by omega, h1]
            · by_cases h3i : i.val < t + 2 * k
              · simp [show t ≤ i.val by omega, h2i, show t + k ≤ i.val by omega, h3i, h1.symm]
              · simp [h2i, h3i]
        rw [hdiff, card_filter_Ico (by omega)]
        omega
      exact ⟨x, hx_mem, y, hy_mem, hdist⟩
    · rw [Nat.min_eq_right hle]
      let m : ℕ := 2 * k + 2 * t - n
      let y : Fin n → ZMod q := fun i ↦
        if t ≤ i.val ∧ i.val < m then 2
        else if t + k ≤ i.val then 1
        else 0
      have hy_norm : hammingNorm y = k := by
        rw [hammingNorm_eq_card_support]
        have hsupp : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) =
            (Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < m) ∪
              (Finset.univ.filter fun i : Fin n ↦ t + k ≤ i.val) := by
          ext i
          simp only [y, mem_filter, mem_univ, true_and, mem_union]
          by_cases hi1 : t ≤ i.val ∧ i.val < m
          · simp [hi1, h2]
          · by_cases hi2 : t + k ≤ i.val <;> simp [hi1, hi2, h1]
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < m)
            (Finset.univ.filter fun i : Fin n ↦ t + k ≤ i.val) :=
          Finset.disjoint_left.mpr fun i hA hB ↦ by
            have := (mem_filter.mp hA).2
            have := (mem_filter.mp hB).2
            omega
        rw [hsupp, card_union_of_disjoint hdisj, card_filter_Ico (by omega), card_filter_ge]
        omega
      have hy_mem : y ∈ S := by
        rw [mem_filter, mem_weightShell]
        exact ⟨hy_norm, fun i hi ↦ by
          simp [y, show ¬ t ≤ i.val by omega, show ¬ t + k ≤ i.val by omega]⟩
      have hdist : hammingDist x y = n - t := by
        rw [hammingDist_eq_card_diff]
        have hdiff : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
            Finset.univ.filter fun i : Fin n ↦ t ≤ i.val := by
          ext i
          simp only [x, y, mem_filter, mem_univ, true_and]
          by_cases hit : i.val < t
          · simp [show ¬ t ≤ i.val by omega, show ¬ t + k ≤ i.val by omega]
          · by_cases him : i.val < m
            · simp [show t ≤ i.val by omega, him, show i.val < t + k by omega, h12]
            · by_cases hik : i.val < t + k
              · simp [show t ≤ i.val by omega, him, hik, show ¬ t + k ≤ i.val by omega, h1]
              · simp [show t ≤ i.val by omega, him, hik, show t + k ≤ i.val by omega, h1.symm]
        rw [hdiff, card_filter_ge]
      exact ⟨x, hx_mem, y, hy_mem, hdist⟩
  exact ⟨hcard, isCWAnticode_iff.mpr ⟨hSsub, hanti_min⟩,
    isCWAnticode_iff.mpr ⟨hSsub, hanti_nt⟩, hdiam_min,
    fun hle ↦ (Nat.min_eq_right hle) ▸ hdiam_min⟩

/-- Diameter sharpness for the second Shi–Xia–Krotov (2023) anticode: when `t + k ≤ n`, `2 < q`,
and `2 * k < n - t`, the `t`-zero-prefix code of weight `k` fails to attain Hamming diameter
`n - t` (its exact Hamming diameter is `2 * k < n - t`). -/
theorem not_sxk23_second_anticode_hasHammingDiameter_of_lt {q t k n : ℕ} [NeZero q]
    (hn : t + k ≤ n) (hq : 2 < q) (hlt : 2 * k < n - t) :
    let S : Finset (Fin n → ZMod q) :=
      (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i : Fin n, i.val < t → x i = 0
    ¬ HasHammingDiameter S (n - t) := by
  dsimp only
  intro hnt
  have hmin := (sxk23_second_anticode_props (q := q) (t := t) (k := k) (n := n) hn hq).2.2.2.1
  rw [Nat.min_eq_left (le_of_lt hlt)] at hmin
  have heq := hmin.eq hnt
  omega

end ShiXiaKrotovComparisons

/-! ### 4. Concrete `[Nontrivial]` witness for all three literature constructions -/

section Witnesses

/-- Concrete `[Nontrivial]` witness exercising all three literature anticode families over `ZMod 3`:
1. Etzion (2022) anticode `E3` on `Fin 8 → ZMod 3` (`ε = 2, k = 4, n = 8`): equivalent to
   `hierarchyAnticode 3 2 2 4 8`, exact Hamming diameter `2`, cardinality `4`;
2. First Shi–Xia–Krotov (2023) anticode `hierarchyAnticode 3 0 1 2 4` on `Fin 4 → ZMod 3`: exact
   Hamming diameter `3` (`≠ 4`) and cardinality `12` (`≠ 24`);
3. Second Shi–Xia–Krotov (2023) zero-prefix anticode in both regimes: `S3_short` on
   `Fin 6 → ZMod 3` (`t = 1, k = 4`, `n - t = 5 ≤ 8`, exact diameter `5`, cardinality `80`) and
   `S3_long` on `Fin 4 → ZMod 3` (`t = 1, k = 1`, `2 * k = 2 < 3 = n - t`, exact diameter `2`, not
   `3`, cardinality `6`). -/
theorem literature_anticodes_witness :
    let E3 : Finset (Fin 8 → ZMod 3) :=
      (weightShell (Fin 8) (ZMod 3) 4).filter fun x ↦
        (∀ i : Fin 8, i.val < 2 → x i ≠ 0) ∧ (∀ i : Fin 8, 2 ≤ i.val → i.val < 4 → x i = 1)
    let F3 : Finset (Fin 4 → ZMod 3) := hierarchyAnticode 3 0 1 2 4
    let S3_short : Finset (Fin 6 → ZMod 3) :=
      (weightShell (Fin 6) (ZMod 3) 4).filter fun x ↦ ∀ i : Fin 6, i.val < 1 → x i = 0
    let S3_long : Finset (Fin 4 → ZMod 3) :=
      (weightShell (Fin 4) (ZMod 3) 1).filter fun x ↦ ∀ i : Fin 4, i.val < 1 → x i = 0
    Nontrivial (Fin 8 → ZMod 3) ∧ Nontrivial (Fin 6 → ZMod 3) ∧ Nontrivial (Fin 4 → ZMod 3) ∧
      (AreCodesEquiv E3 (hierarchyAnticode 3 2 2 4 8) ∧
        IsCWAnticode E3 2 4 ∧ HasHammingDiameter E3 2 ∧ #E3 = 4) ∧
      (IsCWAnticode F3 3 2 ∧ HasHammingDiameter F3 3 ∧ ¬ HasHammingDiameter F3 4 ∧ #F3 = 12) ∧
      (IsCWAnticode S3_short 5 4 ∧ HasHammingDiameter S3_short 5 ∧ #S3_short = 80) ∧
      (IsCWAnticode S3_long 3 1 ∧ HasHammingDiameter S3_long 2 ∧
        ¬ HasHammingDiameter S3_long 3 ∧ #S3_long = 6) := by
  dsimp only
  have hEtz := etzion22_anticode_equiv (q := 3) (ε := 2) (k := 4) (n := 8)
    (by decide) (by decide) (by decide) (by decide)
  have hF := sxk23_first_anticode_props (q := 3) (ε := 1) (k := 2) (n := 4)
    (by decide) (by decide) (by decide)
  have hF_typo := not_sxk23_first_anticode_line867_typo.1
  have hSshort := sxk23_second_anticode_props (q := 3) (t := 1) (k := 4) (n := 6)
    (by decide) (by decide)
  have hSlong := sxk23_second_anticode_props (q := 3) (t := 1) (k := 1) (n := 4)
    (by decide) (by decide)
  have hSlong_neg := not_sxk23_second_anticode_hasHammingDiameter_of_lt
    (q := 3) (t := 1) (k := 1) (n := 4) (by decide) (by decide) (by decide)
  refine ⟨inferInstance, inferInstance, inferInstance,
    ⟨hEtz.1, hEtz.2.1, hEtz.2.2.1, by simpa using hEtz.2.2.2⟩,
    ⟨hF.2.1, hF.2.2.1, hF_typo.2.2.1, hF_typo.2.2.2.1⟩,
    ⟨hSshort.2.2.1, hSshort.2.2.2.2 (by decide), by rw [hSshort.1]; decide⟩,
    ⟨hSlong.2.2.1, by simpa using hSlong.2.2.2.1, hSlong_neg, by rw [hSlong.1]; decide⟩⟩

end Witnesses

end Papers.arxiv_2503_15116
