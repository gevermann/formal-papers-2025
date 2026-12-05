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

public import Papers.arxiv_2503_15116.Defs

/-!
# Extremal Intersecting Families and Hierarchy Anticodes

This module defines the canonical extremal constructions $\mathcal{F}_q(t, k, n)$ (`wordTStar`),
$\mathcal{A}_q(t, \epsilon, k, n)$ (`hierarchyAnticode`), $\mathcal{A}_q(t, k, n)$ (`anticodeA`),
and $\mathcal{A}'_q(t, k, n)$ (`anticodeA'`) from Xuan Wang, Tuvi Etzion, Denis S. Krotov, and
Minjia Shi, *Maximum Size $t$-Intersecting Families and Anticodes* (`arXiv:2503.15116`,
`main.tex`), formalized under standard Lean axioms:

1. **Extremal star family $\mathcal{F}_q(t, k, n)$ (`wordTStar`) and fixed-core equivalence**:
   `wordTStar`, weight-shell and $(t, k)_q$-intersection membership, exact cardinality, and
   monomial equivalence to fixed nonzero $t$-core slices (`areCodesEquiv_wordTStar_of_fixed_core`).
2. **Hierarchy anticodes $\mathcal{A}_q(t, \epsilon, k, n)$, $\mathcal{A}_q(t, k, n)$, and
   $\mathcal{A}'_q(t, k, n)$**: `hierarchyAnticode`, `anticodeA`, and `anticodeA'`, specializing at
   $\epsilon = 0$ and $\epsilon = 1$, with exact cardinalities, anticode diameter bounds, and
   monomial equivalence of fixed-core slices (`areCodesEquiv_anticodeA_of_fixed_core`).
3. **Concrete `[Nontrivial]` witness on `Fin 5 → ZMod 3`**: certifies `wordTStar`, `anticodeA`,
   `HasHammingDiameter`, `AreCodesEquiv`, and negative diameter/intersection bounds.

## Main declarations

- `Papers.arxiv_2503_15116.wordTStar`, `Papers.arxiv_2503_15116.card_wordTStar`,
  `Papers.arxiv_2503_15116.isKTQIntersecting_wordTStar`,
  `Papers.arxiv_2503_15116.areCodesEquiv_wordTStar_of_fixed_core`: canonical star family
  $\mathcal{F}_q(t, k, n)$ and fixed-core monomial equivalence.
- `Papers.arxiv_2503_15116.hierarchyAnticode`, `Papers.arxiv_2503_15116.card_hierarchyAnticode`,
  `Papers.arxiv_2503_15116.isCWAnticode_hierarchyAnticode`: hierarchy anticodes
  $\mathcal{A}_q(t, \epsilon, k, n)$.
- `Papers.arxiv_2503_15116.anticodeA`, `Papers.arxiv_2503_15116.anticodeA'`,
  `Papers.arxiv_2503_15116.card_anticodeA`, `Papers.arxiv_2503_15116.card_anticodeA'`,
  `Papers.arxiv_2503_15116.isCWAnticode_anticodeA`,
  `Papers.arxiv_2503_15116.isCWAnticode_anticodeA'`,
  `Papers.arxiv_2503_15116.areCodesEquiv_anticodeA_of_fixed_core`: odd- and even-diameter
  extremal anticodes and monomial equivalence.
- `Papers.arxiv_2503_15116.cwAnticodes_witness_fin_five_zmod_three`: nontrivial concrete witness.

## Source correspondence

- `main.tex`:
  - Section `\label{sec:intersect}`: `wordTStar`, `anticodeA`, `anticodeA'`,
    `areCodesEquiv_wordTStar_of_fixed_core`, `areCodesEquiv_anticodeA_of_fixed_core`.
  - Section `\label{sec:hierarchy}`:
    `hierarchyAnticode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15116

open Finset Function TauCeti InformationTheory

/-! ### 1. Private arithmetic and coordinate-slice helpers -/

section Helpers

private lemma zmod_one_ne_zero {q : ℕ} (hq : 2 ≤ q) : (1 : ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  simp [ZMod.val_one, ZMod.val_zero] at hv

private def prefixFinset (t n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < t

private lemma mem_prefixFinset {t n : ℕ} {i : Fin n} :
    i ∈ prefixFinset t n ↔ i.val < t := by
  simp [prefixFinset]

private lemma card_prefixFinset {t n : ℕ} (htn : t ≤ n) : #(prefixFinset t n) = t := by
  have hbij : #(prefixFinset t n) = #(Finset.range t) := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · exact Finset.mem_range.mpr (mem_prefixFinset.mp hi)
    · have hmt : m < t := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, mem_prefixFinset.mpr hmt, rfl⟩
  rw [hbij, Finset.card_range]

private def intervalFinset (t ε n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < t + ε

private lemma mem_intervalFinset {t ε n : ℕ} {i : Fin n} :
    i ∈ intervalFinset t ε n ↔ t ≤ i.val ∧ i.val < t + ε := by
  simp [intervalFinset]

private lemma disjoint_prefixFinset_intervalFinset (t ε n : ℕ) :
    Disjoint (prefixFinset t n) (intervalFinset t ε n) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    by have := mem_prefixFinset.mp h₁; have := mem_intervalFinset.mp h₂; omega

private lemma card_intervalFinset {t ε n : ℕ} (hn : t + ε ≤ n) :
    #(intervalFinset t ε n) = ε := by
  have hbij : #(intervalFinset t ε n) = #(Finset.Ico t (t + ε)) := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · exact Finset.mem_Ico.mpr (mem_intervalFinset.mp hi)
    · have hm' := Finset.mem_Ico.mp hm
      exact ⟨⟨m, by omega⟩, mem_intervalFinset.mpr hm', rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

end Helpers

/-! ### 2. The star family $\mathcal{F}_q(t, k, n)$ (`wordTStar`) and fixed-core equivalence -/

section WordTStar

/-- The canonical word $t$-intersecting star family $\mathcal{F}_q(t, k, n)$: all weight-`k`
words in `Fin n → ZMod q` taking value `1` on the first `t` coordinates. -/
noncomputable def wordTStar (q t k n : ℕ) [NeZero q] : Finset (Fin n → ZMod q) :=
  (weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i : Fin n, i.val < t → x i = 1

/-- Definitional expansion of `wordTStar`. -/
theorem wordTStar_def (q t k n : ℕ) [NeZero q] :
    wordTStar q t k n =
      (weightShell (Fin n) (ZMod q) k).filter fun x ↦
        ∀ i : Fin n, i.val < t → x i = 1 := by rfl

/-- Membership characterization of `wordTStar`. -/
@[simp, grind =] theorem mem_wordTStar {q t k n : ℕ} [NeZero q] {x : Fin n → ZMod q} :
    x ∈ wordTStar q t k n ↔ hammingNorm x = k ∧ ∀ i : Fin n, i.val < t → x i = 1 := by
  simp [wordTStar_def]

/-- Every codeword in `wordTStar q t k n` has Hamming weight `k`. -/
theorem subset_weightShell_wordTStar (q t k n : ℕ) [NeZero q] :
    wordTStar q t k n ⊆ weightShell (Fin n) (ZMod q) k := by
  rw [wordTStar_def]; exact filter_subset _ _

/-- For `2 ≤ q` and `t ≤ n`, `wordTStar q t k n` is word `t`-intersecting. -/
theorem isWordTIntersecting_wordTStar {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htn : t ≤ n) :
    IsWordTIntersecting (wordTStar q t k n) t := by
  rw [isWordTIntersecting_iff]
  intro x hx y hy
  rw [mem_wordTStar] at hx hy
  have h1 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero hq
  have hsub : prefixFinset t n ⊆ Finset.univ.filter fun i : Fin n ↦ x i = y i ∧ x i ≠ 0 :=
    fun i hi ↦ mem_filter.mpr ⟨mem_univ i,
      (hx.2 i (mem_prefixFinset.mp hi)).trans (hy.2 i (mem_prefixFinset.mp hi)).symm,
      (hx.2 i (mem_prefixFinset.mp hi)).symm ▸ h1⟩
  rw [nonzeroAgreeCount_def, ← card_prefixFinset htn]
  exact card_le_card hsub

/-- For `2 ≤ q` and `t ≤ n`, `wordTStar q t k n` is `(t, k)_q`-intersecting. -/
theorem isKTQIntersecting_wordTStar {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htn : t ≤ n) :
    IsKTQIntersecting (wordTStar q t k n) t k :=
  isKTQIntersecting_iff.mpr ⟨subset_weightShell_wordTStar q t k n,
    isWordTIntersecting_wordTStar hq htn⟩

/-- Exact cardinality of `wordTStar q t k n` for `2 ≤ q`, `t ≤ k`, and `t ≤ n`:
`(n - t).choose (k - t) * (q - 1) ^ (k - t)`. -/
theorem card_wordTStar {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htk : t ≤ k) (htn : t ≤ n) :
    #(wordTStar q t k n) = (n - t).choose (k - t) * (q - 1) ^ (k - t) := by
  have hcongr : wordTStar q t k n = (weightShell (Fin n) (ZMod q) k).filter
      fun x ↦ ∀ i ∈ prefixFinset t n, x i = (1 : ZMod q) := by
    ext x; simp [mem_wordTStar, mem_prefixFinset]
  rw [hcongr]
  have hk_le : #(prefixFinset t n) ≤ k := by rw [card_prefixFinset htn]; exact htk
  have hcard := card_filter_weightShell_fixed (k := k) (prefixFinset t n)
    (fun _ ↦ (1 : ZMod q)) (fun _ _ ↦ zmod_one_ne_zero hq) hk_le
  rw [card_prefixFinset htn, Fintype.card_fin, ZMod.card] at hcard
  convert hcard

/-- Every fixed nonzero `t`-core slice `(weightShell (Fin n) (ZMod q) k).filter (fun x ↦ ∀ i ∈ T,
x i = c i)` with `#T = t` and `∀ i ∈ T, c i ≠ 0` is monomially equivalent to `wordTStar q t k n`
whenever `2 ≤ q` and `t ≤ n`. -/
theorem areCodesEquiv_wordTStar_of_fixed_core {q t k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (htn : t ≤ n) {T : Finset (Fin n)} (hT : #T = t)
    {c : Fin n → ZMod q} (hc : ∀ i ∈ T, c i ≠ 0) :
    AreCodesEquiv (wordTStar q t k n)
      ((weightShell (Fin n) (ZMod q) k).filter fun x ↦ ∀ i ∈ T, x i = c i) := by
  classical
  let S := prefixFinset t n
  have hS : #S = t := card_prefixFinset htn
  have hTS : Fintype.card {i : Fin n // i ∈ T} = Fintype.card {i : Fin n // i ∈ S} := by
    simp [Fintype.card_coe, hT, hS]
  have hTS_compl :
      Fintype.card {i : Fin n // i ∉ T} = Fintype.card {i : Fin n // i ∉ S} := by
    have h1 : Fintype.card {i : Fin n // i ∉ T} = Tᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    have h2 : Fintype.card {i : Fin n // i ∉ S} = Sᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    rw [h1, h2, card_compl, card_compl, hT, hS]
  let e₁ : {i : Fin n // i ∈ T} ≃ {i : Fin n // i ∈ S} := Fintype.equivOfCardEq hTS
  let e₂ : {i : Fin n // i ∉ T} ≃ {i : Fin n // i ∉ S} := Fintype.equivOfCardEq hTS_compl
  let e : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ T)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
  have he_mem : ∀ j : Fin n, j ∈ T → e j ∈ S := fun j hj ↦ by
    change
      (Equiv.sumCompl (· ∈ S)) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ T)).symm j)) ∈ S
    rw [Equiv.sumCompl_symm_apply_of_pos hj]
    exact (e₁ ⟨j, hj⟩).2
  have he_notMem : ∀ j : Fin n, j ∉ T → e j ∉ S := fun j hj ↦ by
    change
      (Equiv.sumCompl (· ∈ S)) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ T)).symm j)) ∉ S
    rw [Equiv.sumCompl_symm_apply_of_neg hj]
    exact (e₂ ⟨j, hj⟩).2
  let σ : Fin n → Equiv.Perm (ZMod q) :=
    fun j ↦ if j ∈ T then Equiv.swap (1 : ZMod q) (c j) else Equiv.refl (ZMod q)
  have hσ0 : ∀ j, σ j 0 = 0 := fun j ↦ by
    dsimp [σ]
    split_ifs with hj
    · exact Equiv.swap_apply_of_ne_of_ne (zmod_one_ne_zero hq).symm (hc j hj).symm
    · rfl
  refine areCodesEquiv_iff.mpr ⟨e, σ, hσ0, ?_⟩
  let Φ := hammingIsometry e σ
  ext y
  simp only [mem_filter, mem_weightShell, mem_image, mem_wordTStar]
  constructor
  · rintro ⟨hyk, hyT⟩
    refine ⟨Φ.symm y, ⟨?_, fun i hi ↦ ?_⟩, Φ.apply_symm_apply y⟩
    · have hnorm : hammingNorm (Φ (Φ.symm y)) = hammingNorm (Φ.symm y) :=
        hammingNorm_hammingIsometry e σ hσ0 (Φ.symm y)
      rw [Φ.apply_symm_apply, hyk] at hnorm
      exact hnorm.symm
    · have hiS : i ∈ S := mem_prefixFinset.mpr hi
      have hjT : e.symm i ∈ T := by
        by_contra hnot
        exact he_notMem (e.symm i) hnot (by simpa using hiS)
      simp only [Φ, hammingIsometry_symm_apply, σ, hjT, ↓reduceIte, hyT _ hjT,
        Equiv.symm_swap, Equiv.swap_apply_right]
  · rintro ⟨x, ⟨hxk, hxS⟩, rfl⟩
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hammingNorm_hammingIsometry e σ hσ0, hxk]
    · have hej : (e j).val < t := mem_prefixFinset.mp (he_mem j hj)
      simp only [hammingIsometry_apply, σ, hj, ↓reduceIte, hxS (e j) hej, Equiv.swap_apply_left]

/-- For `2 ≤ q` and `t ≤ n`, `wordTStar q t k n` is a `2 * (k - t)`-anticode. -/
theorem isAnticode_wordTStar {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htn : t ≤ n) :
    IsAnticode (wordTStar q t k n) (2 * (k - t)) :=
  (isWordTIntersecting_wordTStar hq htn).isAnticode (subset_weightShell_wordTStar q t k n)

/-- For `2 ≤ q` and `t ≤ n`, `wordTStar q t k n` is a constant-weight
`(n, 2 * (k - t), k)_q` anticode. -/
theorem isCWAnticode_wordTStar {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htn : t ≤ n) :
    IsCWAnticode (wordTStar q t k n) (2 * (k - t)) k :=
  IsCWAnticode.of_isWordTIntersecting (subset_weightShell_wordTStar q t k n)
    (isWordTIntersecting_wordTStar hq htn)

end WordTStar

/-! ### 3. Hierarchy anticodes $\mathcal{A}_q(t, \epsilon, k, n)$, $\mathcal{A}_q(t, k, n)$, and
$\mathcal{A}'_q(t, k, n)$ -/

section HierarchyAnticodes

/-- The hierarchy anticode $\mathcal{A}_q(t, \epsilon, k, n)$: all weight-`k` words in
`Fin n → ZMod q` equal to `1` on the first `t` coordinates (`i.val < t`) and nonzero on the next
`ε` coordinates (`t ≤ i.val < t + ε`). -/
noncomputable def hierarchyAnticode (q t ε k n : ℕ) [NeZero q] : Finset (Fin n → ZMod q) :=
  (weightShell (Fin n) (ZMod q) k).filter fun x ↦
    (∀ i : Fin n, i.val < t → x i = 1) ∧ (∀ i : Fin n, t ≤ i.val → i.val < t + ε → x i ≠ 0)

/-- Definitional expansion of `hierarchyAnticode`. -/
theorem hierarchyAnticode_def (q t ε k n : ℕ) [NeZero q] :
    hierarchyAnticode q t ε k n =
      (weightShell (Fin n) (ZMod q) k).filter fun x ↦
        (∀ i : Fin n, i.val < t → x i = 1) ∧
          (∀ i : Fin n, t ≤ i.val → i.val < t + ε → x i ≠ 0) := by rfl

/-- Membership characterization of `hierarchyAnticode`. -/
@[simp, grind =] theorem mem_hierarchyAnticode {q t ε k n : ℕ} [NeZero q] {x : Fin n → ZMod q} :
    x ∈ hierarchyAnticode q t ε k n ↔
      hammingNorm x = k ∧ (∀ i : Fin n, i.val < t → x i = 1) ∧
        (∀ i : Fin n, t ≤ i.val → i.val < t + ε → x i ≠ 0) := by
  simp [hierarchyAnticode_def]

/-- Every codeword in `hierarchyAnticode q t ε k n` has Hamming weight `k`. -/
theorem subset_weightShell_hierarchyAnticode (q t ε k n : ℕ) [NeZero q] :
    hierarchyAnticode q t ε k n ⊆ weightShell (Fin n) (ZMod q) k := by
  rw [hierarchyAnticode_def]; exact filter_subset _ _

/-- Exact cardinality of `hierarchyAnticode q t ε k n` for `2 ≤ q`, `t + ε ≤ k`, and
`t + ε ≤ n`: `(n - t - ε).choose (k - t - ε) * (q - 1) ^ (k - t)`. -/
theorem card_hierarchyAnticode {q t ε k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hk : t + ε ≤ k) (hn : t + ε ≤ n) :
    #(hierarchyAnticode q t ε k n) = (n - t - ε).choose (k - t - ε) * (q - 1) ^ (k - t) := by
  have hcongr : hierarchyAnticode q t ε k n = (weightShell (Fin n) (ZMod q) k).filter
      fun x ↦ (∀ i ∈ prefixFinset t n, x i = (1 : ZMod q)) ∧
        (∀ i ∈ intervalFinset t ε n, x i ≠ 0) := by
    ext x; simp [mem_hierarchyAnticode, mem_prefixFinset, mem_intervalFinset]
  rw [hcongr]
  have hk_le : #(prefixFinset t n) + #(intervalFinset t ε n) ≤ k := by
    rw [card_prefixFinset (by omega), card_intervalFinset hn]; exact hk
  have hcard := card_filter_weightShell_fixed_and_nonzero
    (disjoint_prefixFinset_intervalFinset t ε n)
    (fun _ ↦ (1 : ZMod q)) (fun _ _ ↦ zmod_one_ne_zero hq) (k := k) hk_le
  simpa [card_prefixFinset (by omega : t ≤ n), card_intervalFinset hn,
    Fintype.card_fin, ZMod.card] using hcard

/-- For `2 ≤ q` and `t + ε ≤ n`, `hierarchyAnticode q t ε k n` is a
`(2 * k - 2 * t - ε)`-anticode. -/
theorem isAnticode_hierarchyAnticode {q t ε k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hn : t + ε ≤ n) :
    IsAnticode (hierarchyAnticode q t ε k n) (2 * k - 2 * t - ε) := by
  rw [isAnticode_iff]
  intro x hx y hy
  rw [mem_hierarchyAnticode] at hx hy
  have h1 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero hq
  have hagree : prefixFinset t n ⊆ Finset.univ.filter fun i : Fin n ↦ x i = y i ∧ x i ≠ 0 :=
    fun i hi ↦ mem_filter.mpr ⟨mem_univ i,
      (hx.2.1 i (mem_prefixFinset.mp hi)).trans (hy.2.1 i (mem_prefixFinset.mp hi)).symm,
      (hx.2.1 i (mem_prefixFinset.mp hi)).symm ▸ h1⟩
  have hcomm : prefixFinset t n ∪ intervalFinset t ε n ⊆
      Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0 := fun i hi ↦ by
    rw [mem_filter]
    refine ⟨mem_univ i, ?_⟩
    rcases mem_union.mp hi with hiT | hiM
    · have hit := mem_prefixFinset.mp hiT
      exact ⟨(hx.2.1 i hit).symm ▸ h1, (hy.2.1 i hit).symm ▸ h1⟩
    · have him := mem_intervalFinset.mp hiM
      exact ⟨hx.2.2 i him.1 him.2, hy.2.2 i him.1 him.2⟩
  have hnu : t ≤ nonzeroAgreeCount x y := by
    rw [nonzeroAgreeCount_def, ← card_prefixFinset (by omega : t ≤ n)]
    exact card_le_card hagree
  have hcs : t + ε ≤ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0).card := by
    have hcard_union : #(prefixFinset t n ∪ intervalFinset t ε n) = t + ε := by
      rw [card_union_of_disjoint (disjoint_prefixFinset_intervalFinset t ε n),
        card_prefixFinset (by omega : t ≤ n), card_intervalFinset hn]
    exact hcard_union ▸ card_le_card hcomm
  have hdec := hammingDist_add_card_commonSupport_add_nonzeroAgreeCount x y
  rw [hx.1, hy.1] at hdec
  omega

/-- For `2 ≤ q` and `t + ε ≤ n`, `hierarchyAnticode q t ε k n` is a constant-weight
`(n, 2 * k - 2 * t - ε, k)_q` anticode. -/
theorem isCWAnticode_hierarchyAnticode {q t ε k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hn : t + ε ≤ n) :
    IsCWAnticode (hierarchyAnticode q t ε k n) (2 * k - 2 * t - ε) k :=
  isCWAnticode_iff.mpr ⟨subset_weightShell_hierarchyAnticode q t ε k n,
    isAnticode_hierarchyAnticode hq hn⟩

/-- The odd-diameter extremal anticode $\mathcal{A}_q(t, k, n)$: all weight-`k` words in
`Fin n → ZMod q` equal to `1` on the first `t` coordinates (`i.val < t`) and nonzero at
coordinate `t` (`i.val = t`). -/
noncomputable def anticodeA (q t k n : ℕ) [NeZero q] : Finset (Fin n → ZMod q) :=
  (weightShell (Fin n) (ZMod q) k).filter fun x ↦
    (∀ i : Fin n, i.val < t → x i = 1) ∧ (∀ i : Fin n, i.val = t → x i ≠ 0)

/-- Definitional expansion of `anticodeA`. -/
theorem anticodeA_def (q t k n : ℕ) [NeZero q] :
    anticodeA q t k n =
      (weightShell (Fin n) (ZMod q) k).filter fun x ↦
        (∀ i : Fin n, i.val < t → x i = 1) ∧ (∀ i : Fin n, i.val = t → x i ≠ 0) := by rfl

/-- Membership characterization of `anticodeA`. -/
@[simp, grind =] theorem mem_anticodeA {q t k n : ℕ} [NeZero q] {x : Fin n → ZMod q} :
    x ∈ anticodeA q t k n ↔
      hammingNorm x = k ∧ (∀ i : Fin n, i.val < t → x i = 1) ∧
        (∀ i : Fin n, i.val = t → x i ≠ 0) := by
  simp [anticodeA_def]

/-- Every slice of `weightShell (Fin n) (ZMod q) k` fixing nonzero values `c` on a `t`-subset `T`
and requiring a nonzero value at `j₀ ∉ T` is monomially equivalent to `anticodeA q t k n` whenever
`2 ≤ q` and `t + 1 ≤ n`. -/
theorem areCodesEquiv_anticodeA_of_fixed_core {q t k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (htn : t + 1 ≤ n) {T : Finset (Fin n)} (hT : #T = t) {j₀ : Fin n}
    (hj₀ : j₀ ∉ T) {c : Fin n → ZMod q} (hc : ∀ i ∈ T, c i ≠ 0) :
    AreCodesEquiv (anticodeA q t k n)
      ((weightShell (Fin n) (ZMod q) k).filter fun x ↦
        (∀ i ∈ T, x i = c i) ∧ x j₀ ≠ 0) := by
  classical
  let S := prefixFinset t n
  let s₀ : Fin n := ⟨t, htn⟩
  have hs₀ : s₀ ∉ S := by simp [S, mem_prefixFinset, s₀]
  have hS : #S = t := card_prefixFinset (by omega)
  have hTS : Fintype.card {i : Fin n // i ∈ T} = Fintype.card {i : Fin n // i ∈ S} := by
    simp [Fintype.card_coe, hT, hS]
  let T' : Finset (Fin n) := insert j₀ T
  let S' : Finset (Fin n) := insert s₀ S
  have hT' : #T' = t + 1 := by rw [card_insert_of_notMem hj₀, hT]
  have hS' : #S' = t + 1 := by rw [card_insert_of_notMem hs₀, hS]
  have hcompl : Fintype.card {i : Fin n // i ∉ T'} = Fintype.card {i : Fin n // i ∉ S'} := by
    have h1 : Fintype.card {i : Fin n // i ∉ T'} = T'ᶜ.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    have h2 : Fintype.card {i : Fin n // i ∉ S'} = S'ᶜ.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    rw [h1, h2, card_compl, card_compl, hT', hS']
  let eT : {i : Fin n // i ∈ T} ≃ {i : Fin n // i ∈ S} := Fintype.equivOfCardEq hTS
  let eC : {i : Fin n // i ∉ T'} ≃ {i : Fin n // i ∉ S'} := Fintype.equivOfCardEq hcompl
  let toFun : Fin n → Fin n := fun i ↦
    if hiT : i ∈ T then (eT ⟨i, hiT⟩).1
    else if hij : i = j₀ then s₀
    else (eC ⟨i, fun h ↦ (mem_insert.mp h).elim hij hiT⟩).1
  let invFun : Fin n → Fin n := fun i ↦
    if hiS : i ∈ S then (eT.symm ⟨i, hiS⟩).1
    else if his : i = s₀ then j₀
    else (eC.symm ⟨i, fun h ↦ (mem_insert.mp h).elim his hiS⟩).1
  have hleft : Function.LeftInverse invFun toFun := fun i ↦ by
    by_cases hiT : i ∈ T
    · have hmem : (eT ⟨i, hiT⟩).1 ∈ S := (eT ⟨i, hiT⟩).2
      simp [toFun, invFun, hiT, hmem]
    · by_cases hij : i = j₀
      · subst hij; simp [toFun, invFun, hiT, hs₀]
      · have hiT' : i ∉ T' := fun h ↦ (mem_insert.mp h).elim hij hiT
        have hnS' : (eC ⟨i, hiT'⟩).1 ∉ S' := (eC ⟨i, hiT'⟩).2
        have hnS : (eC ⟨i, hiT'⟩).1 ∉ S := fun h ↦ hnS' (mem_insert_of_mem h)
        have hns : (eC ⟨i, hiT'⟩).1 ≠ s₀ := fun h ↦ hnS' (h ▸ mem_insert_self s₀ S)
        simp [toFun, invFun, hiT, hij, hnS, hns]
  have hright : Function.RightInverse invFun toFun := fun i ↦ by
    by_cases hiS : i ∈ S
    · have hmem : (eT.symm ⟨i, hiS⟩).1 ∈ T := (eT.symm ⟨i, hiS⟩).2
      simp [toFun, invFun, hiS, hmem]
    · by_cases his : i = s₀
      · subst his; simp [toFun, invFun, hs₀, hj₀]
      · have hiS' : i ∉ S' := fun h ↦ (mem_insert.mp h).elim his hiS
        have hnT' : (eC.symm ⟨i, hiS'⟩).1 ∉ T' := (eC.symm ⟨i, hiS'⟩).2
        have hnT : (eC.symm ⟨i, hiS'⟩).1 ∉ T := fun h ↦ hnT' (mem_insert_of_mem h)
        have hnj : (eC.symm ⟨i, hiS'⟩).1 ≠ j₀ := fun h ↦ hnT' (h ▸ mem_insert_self j₀ T)
        simp [toFun, invFun, hiS, his, hnT, hnj]
  let e : Equiv.Perm (Fin n) := ⟨toFun, invFun, hleft, hright⟩
  let σ : Fin n → Equiv.Perm (ZMod q) :=
    fun j ↦ if j ∈ T then Equiv.swap (1 : ZMod q) (c j) else Equiv.refl (ZMod q)
  have hσ0 : ∀ j, σ j 0 = 0 := fun j ↦ by
    dsimp [σ]
    split_ifs with hj
    · exact Equiv.swap_apply_of_ne_of_ne (zmod_one_ne_zero hq).symm (hc j hj).symm
    · rfl
  refine areCodesEquiv_iff.mpr ⟨e, σ, hσ0, ?_⟩
  let Φ := hammingIsometry e σ
  ext y
  simp only [mem_filter, mem_weightShell, mem_image, mem_anticodeA]
  constructor
  · rintro ⟨hyk, hyT, hyj⟩
    refine ⟨Φ.symm y, ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩, Φ.apply_symm_apply y⟩
    · have hnorm := hammingNorm_hammingIsometry e σ hσ0 (Φ.symm y)
      rw [Φ.apply_symm_apply, hyk] at hnorm; exact hnorm.symm
    · have hiS : i ∈ S := mem_prefixFinset.mpr hi
      have hjT : e.symm i ∈ T := by
        change invFun i ∈ T; simp only [invFun, hiS, ↓reduceDIte]; exact (eT.symm ⟨i, hiS⟩).2
      simp [Φ, hammingIsometry_symm_apply, σ, hjT, hyT _ hjT]
    · have his : i = s₀ := Fin.ext hi
      subst his
      have hsymm_s : e.symm s₀ = j₀ := by change invFun s₀ = j₀; simp [invFun, hs₀]
      simp [Φ, hammingIsometry_symm_apply, hsymm_s, σ, hj₀, hyj]
  · rintro ⟨x, ⟨hxk, hxS, hxs⟩, rfl⟩
    refine ⟨by rw [hammingNorm_hammingIsometry e σ hσ0, hxk], fun j hj ↦ ?_, ?_⟩
    · have hej : (e j).val < t := by
        have hmem : e j ∈ S := by
          change toFun j ∈ S; simp only [toFun, hj, ↓reduceDIte]; exact (eT ⟨j, hj⟩).2
        exact mem_prefixFinset.mp hmem
      simp [hammingIsometry_apply, σ, hj, hxS (e j) hej]
    · have hej₀ : e j₀ = s₀ := by change toFun j₀ = s₀; simp [toFun, hj₀]
      simp [hammingIsometry_apply, σ, hj₀, hej₀, hxs s₀ rfl]

/-- The even-diameter extremal anticode $\mathcal{A}'_q(t, k, n) := \mathcal{F}_q(t, k, n)$. -/
noncomputable def anticodeA' (q t k n : ℕ) [NeZero q] : Finset (Fin n → ZMod q) :=
  wordTStar q t k n

/-- Definitional expansion of `anticodeA'`. -/
theorem anticodeA'_def (q t k n : ℕ) [NeZero q] :
    anticodeA' q t k n = wordTStar q t k n := by rfl

/-- Membership characterization of `anticodeA'`. -/
@[simp, grind =] theorem mem_anticodeA' {q t k n : ℕ} [NeZero q] {x : Fin n → ZMod q} :
    x ∈ anticodeA' q t k n ↔ hammingNorm x = k ∧ ∀ i : Fin n, i.val < t → x i = 1 := by
  rw [anticodeA'_def, mem_wordTStar]

/-- At $\epsilon = 0$, `hierarchyAnticode q t 0 k n` coincides with `wordTStar q t k n`. -/
theorem hierarchyAnticode_zero (q t k n : ℕ) [NeZero q] :
    hierarchyAnticode q t 0 k n = wordTStar q t k n := by
  ext x
  simp only [mem_hierarchyAnticode, mem_wordTStar, add_zero, and_congr_right_iff]
  intro _
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ h1 h2 ↦ absurd h1 (Nat.not_le_of_lt h2)⟩⟩

/-- At $\epsilon = 1$, `hierarchyAnticode q t 1 k n` coincides with `anticodeA q t k n`. -/
theorem hierarchyAnticode_one (q t k n : ℕ) [NeZero q] :
    hierarchyAnticode q t 1 k n = anticodeA q t k n := by
  ext x
  simp only [mem_hierarchyAnticode, mem_anticodeA]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h i hi ↦ h i (by omega) (by omega), fun h i hi1 hi2 ↦ h i (by omega)⟩

/-- `anticodeA' q t k n` coincides with `wordTStar q t k n`. -/
theorem anticodeA'_eq_wordTStar (q t k n : ℕ) [NeZero q] :
    anticodeA' q t k n = wordTStar q t k n := by rfl

/-- Every codeword in `anticodeA q t k n` has Hamming weight `k`. -/
theorem subset_weightShell_anticodeA (q t k n : ℕ) [NeZero q] :
    anticodeA q t k n ⊆ weightShell (Fin n) (ZMod q) k := by
  rw [anticodeA_def]; exact filter_subset _ _

/-- Every codeword in `anticodeA' q t k n` has Hamming weight `k`. -/
theorem subset_weightShell_anticodeA' (q t k n : ℕ) [NeZero q] :
    anticodeA' q t k n ⊆ weightShell (Fin n) (ZMod q) k := by
  rw [anticodeA'_def]; exact subset_weightShell_wordTStar q t k n

/-- Exact cardinality of `anticodeA q t k n` for `2 ≤ q`, `t + 1 ≤ k`, and `t + 1 ≤ n`:
`(n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t)`. -/
theorem card_anticodeA {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (hk : t + 1 ≤ k) (hn : t + 1 ≤ n) :
    #(anticodeA q t k n) = (n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t) := by
  rw [← hierarchyAnticode_one]
  exact card_hierarchyAnticode hq hk hn

/-- Exact cardinality of `anticodeA' q t k n` for `2 ≤ q`, `t ≤ k`, and `t ≤ n`:
`(n - t).choose (k - t) * (q - 1) ^ (k - t)`. -/
theorem card_anticodeA' {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htk : t ≤ k) (htn : t ≤ n) :
    #(anticodeA' q t k n) = (n - t).choose (k - t) * (q - 1) ^ (k - t) := by
  rw [anticodeA'_eq_wordTStar]
  exact card_wordTStar hq htk htn

/-- For `2 ≤ q` and `t + 1 ≤ n`, `anticodeA q t k n` is a `(2 * (k - t) - 1)`-anticode. -/
theorem isAnticode_anticodeA {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (hn : t + 1 ≤ n) :
    IsAnticode (anticodeA q t k n) (2 * (k - t) - 1) := by
  rw [← hierarchyAnticode_one, show 2 * (k - t) - 1 = 2 * k - 2 * t - 1 by omega]
  exact isAnticode_hierarchyAnticode hq hn

/-- For `2 ≤ q` and `t ≤ n`, `anticodeA' q t k n` is a `(2 * (k - t))`-anticode. -/
theorem isAnticode_anticodeA' {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htn : t ≤ n) :
    IsAnticode (anticodeA' q t k n) (2 * (k - t)) := by
  rw [anticodeA'_eq_wordTStar]
  exact (isWordTIntersecting_wordTStar hq htn).isAnticode (subset_weightShell_wordTStar q t k n)

/-- For `2 ≤ q` and `t + 1 ≤ n`, `anticodeA q t k n` is a constant-weight
`(n, 2 * (k - t) - 1, k)_q` anticode. -/
theorem isCWAnticode_anticodeA {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (hn : t + 1 ≤ n) :
    IsCWAnticode (anticodeA q t k n) (2 * (k - t) - 1) k :=
  isCWAnticode_iff.mpr ⟨subset_weightShell_anticodeA q t k n, isAnticode_anticodeA hq hn⟩

/-- For `2 ≤ q` and `t ≤ n`, `anticodeA' q t k n` is a constant-weight
`(n, 2 * (k - t), k)_q` anticode. -/
theorem isCWAnticode_anticodeA' {q t k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htn : t ≤ n) :
    IsCWAnticode (anticodeA' q t k n) (2 * (k - t)) k :=
  isCWAnticode_iff.mpr ⟨subset_weightShell_anticodeA' q t k n, isAnticode_anticodeA' hq htn⟩

end HierarchyAnticodes

/-! ### 4. Concrete `[Nontrivial]` witness on `Fin 5 → ZMod 3` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 5 → ZMod 3` (`q = 3, t = 1, k = 3, n = 5`): certifies
`wordTStar 3 1 3 5` (size `24`, `(1, 3)_3`-intersecting, equivalent to a fixed core slice),
`anticodeA 3 1 3 5` (size `12`, exact Hamming diameter `3`, equivalent to a fixed core + nonzero
slice), and negative diameter/intersection bounds. -/
theorem cwAnticodes_witness_fin_five_zmod_three :
    let F := wordTStar 3 1 3 5
    let A := anticodeA 3 1 3 5
    let F_core := (weightShell (Fin 5) (ZMod 3) 3).filter
      fun x ↦ ∀ i ∈ ({2} : Finset (Fin 5)), x i = (2 : ZMod 3)
    let A_core := (weightShell (Fin 5) (ZMod 3) 3).filter
      fun x ↦ (∀ i ∈ ({2} : Finset (Fin 5)), x i = (2 : ZMod 3)) ∧ x 4 ≠ 0
    Nontrivial (Fin 5 → ZMod 3) ∧
      IsKTQIntersecting F 1 3 ∧ #F = 24 ∧ IsCWAnticode F 4 3 ∧ AreCodesEquiv F F_core ∧
      #A = 12 ∧ IsCWAnticode A 3 3 ∧ HasHammingDiameter A 3 ∧ AreCodesEquiv A A_core ∧
      ¬ IsCWAnticode A 2 3 ∧ ¬ IsWordTIntersecting A 2 ∧ ¬ AreCodesEquiv F A := by
  dsimp only
  let F := wordTStar 3 1 3 5
  let A := anticodeA 3 1 3 5
  let c₁ : Fin 5 → ZMod 3 := ![1, 1, 1, 0, 0]
  let c₂ : Fin 5 → ZMod 3 := ![1, 2, 0, 1, 0]
  have hc₁ : c₁ ∈ A := by
    rw [mem_anticodeA]; refine ⟨by rw [hammingNorm]; decide, ?_, ?_⟩ <;> decide
  have hc₂ : c₂ ∈ A := by
    rw [mem_anticodeA]; refine ⟨by rw [hammingNorm]; decide, ?_, ?_⟩ <;> decide
  have hdist : hammingDist c₁ c₂ = 3 := by rw [hammingDist]; decide
  have hF_card : #F = 24 := by rw [card_wordTStar (by decide) (by decide) (by decide)]; decide
  have hA_card : #A = 12 := by rw [card_anticodeA (by decide) (by decide) (by decide)]; decide
  have hA_cw : IsCWAnticode A 3 3 := isCWAnticode_anticodeA (by decide) (by decide)
  have hA_diam : HasHammingDiameter A 3 := hasHammingDiameter_iff.mpr
    ⟨hA_cw.isAnticode, c₁, hc₁, c₂, hc₂, hdist⟩
  refine ⟨inferInstance, isKTQIntersecting_wordTStar (by decide) (by decide), hF_card,
    isCWAnticode_anticodeA' (by decide) (by decide),
    areCodesEquiv_wordTStar_of_fixed_core (by decide) (by decide)
      (T := ({2} : Finset (Fin 5))) (by decide) (c := fun _ ↦ (2 : ZMod 3))
      (fun _ _ ↦ by decide),
    hA_card, hA_cw, hA_diam,
    areCodesEquiv_anticodeA_of_fixed_core (by decide) (by decide)
      (T := ({2} : Finset (Fin 5))) (by decide) (j₀ := 4) (by decide)
      (c := fun _ ↦ (2 : ZMod 3)) (fun _ _ ↦ by decide),
    ?_, ?_, ?_⟩
  · intro h2
    have hle := isAnticode_iff.mp h2.isAnticode c₁ hc₁ c₂ hc₂
    omega
  · intro h2
    have hle := isWordTIntersecting_iff.mp h2 c₁ hc₁ c₂ hc₂
    have hnu : nonzeroAgreeCount c₁ c₂ = 1 := by rw [nonzeroAgreeCount_def]; decide
    omega
  · intro heq
    exact absurd (hF_card.symm.trans (heq.card_eq.trans hA_card)) (by decide)

end Witnesses

end Papers.arxiv_2503_15116
