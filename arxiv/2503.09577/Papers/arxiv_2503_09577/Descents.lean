module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Inagaki, Tanya Khovanova, Austin Luo,
   "Permutation-based Strategies for Labeled Chip-Firing on $k$-ary Trees", arXiv:2503.09577,
   https://arxiv.org/abs/2503.09577, DOI: https://doi.org/10.46298/dmtcs.16108. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09577.Defs
public import PaperLib.GroupTheory.Perm.LehmerSpectrum
public import Mathlib.Order.PiLex

import Papers.arxiv_2503_09577.Inversions

/-!
# Counting Descents in Stable Configurations of Permutation-Based Strategies

Formalization of Section 5 (`sec:descents`) of `Inagaki_Khovanova_Luo_dmtcs-episciences.tex`
(`arXiv:2503.09577`):

1. **Right-to-left minima and Lehmer support**: `lehmerCode_eq_zero_iff_forall_lt`,
   `mem_lehmerSupport_iff_exists_lt`, `val_add_one_lt_of_mem_lehmerSupport`, and
   `image_lehmerSupport_eq_powerset`.
2. **Descent set of $\mathcal{C}_{k,n,w}$ (`thm:DescentSets`, `eq:DescentSet`)**: via a base-$k$
   successor-carry identity (`stablePerm_lt_pred_iff`), `mem_paperDescentSet_stablePerm_iff` and
   `paperDescentSet_stablePerm` characterize `paperDescentSet (stablePerm k n w)` by the last
   nonzero digit belonging to `lehmerSupport w`.
3. **Possible descent positions**: `dvd_and_pos_and_lt_of_mem_paperDescentSet`,
   `exists_perm_mem_paperDescentSet_iff`, and `biUnion_paperDescentSet_stablePerm` show the union
   of descent sets over all strategies is `{k, 2k, ..., k^n - k}`.
4. **Descent count formula (`thm:DescentNumbers`) and examples**: `desCount_eq_sum`,
   `image_desCount_two` (`ex:descents2`), `image_desCount_three`, Stanley sequence A005836
   (`IsStanleyNumber`, `isStanleyNumber_iff_exists_sum_pow_three`,
   `no_three_ap_of_isStanleyNumber`, `exists_three_ap_of_not_isStanleyNumber`),
   `ex_desCount_three_n_digits_counterexample`, Table 1 (`tab:DecsentsInversions`), and the
   `1324` vs `3124` and `34125` vs `14523` examples.
5. **Reversed-support lexicographic order**: `revSupportVec`, `desCount_lt_iff_lex_revSupportVec`,
   `desCount_lt_lex_revSupportVec`, and `ex_revSupportVec_five`.

## Main declarations

- `lehmerCode_eq_zero_iff_forall_lt`, `mem_lehmerSupport_iff_exists_lt`,
  `image_lehmerSupport_eq_powerset`
- `stablePerm_lt_pred_iff`, `mem_paperDescentSet_stablePerm_iff`, `paperDescentSet_stablePerm`
- `exists_perm_mem_paperDescentSet_iff`, `biUnion_paperDescentSet_stablePerm`
- `desCount_eq_sum`, `image_desCount_eq`, `image_desCount_two`, `image_desCount_three`,
  `mem_image_desCount_three_iff`, `mem_image_desCount_three_iff_msbDigit`,
  `ex_desCount_three_n_digits_counterexample`
- `IsStanleyNumber`, `isStanleyNumber_iff_exists_sum_pow_three`,
  `no_three_ap_of_isStanleyNumber`, `exists_three_ap_of_not_isStanleyNumber`
- `revSupportVec`, `desCount_lt_iff_lex_revSupportVec`, `desCount_lt_lex_revSupportVec`
- `table_descents_inversions_two_three`, `ex_descents_vs_inversions_four`,
  `ex_permutations_five`, `ex_revSupportVec_five`

## Source correspondence

- `Inagaki_Khovanova_Luo_dmtcs-episciences.tex`
  (`arXiv:2503.09577`):
  - `\label{sec:descents}` (L485–490): `lehmerCode_eq_zero_iff_forall_lt`,
    `mem_lehmerSupport_iff_exists_lt`.
  - `\label{thm:DescentSets}`, `\label{eq:DescentSet}` (L492–503): `stablePerm_lt_pred_iff`,
    `mem_paperDescentSet_stablePerm_iff`, `paperDescentSet_stablePerm`.
  - Corollary (L506–512): `dvd_and_pos_and_lt_of_mem_paperDescentSet`,
    `exists_perm_mem_paperDescentSet_iff`, `biUnion_paperDescentSet_stablePerm`.
  - `\label{thm:DescentNumbers}` (L516–523): `desCount_eq_sum`.
  - `\label{ex:descents2}`, Stanley sequence (L529–536): `image_desCount_two`,
    `image_desCount_three`, `mem_image_desCount_three_iff`,
    `mem_image_desCount_three_iff_msbDigit`, `ex_desCount_three_n_digits_counterexample`,
    `IsStanleyNumber`, `isStanleyNumber_iff_exists_sum_pow_three`,
    `no_three_ap_of_isStanleyNumber`, `exists_three_ap_of_not_isStanleyNumber`.
  - `\label{tab:DecsentsInversions}` (L538–557): `table_descents_inversions_two_three`.
  - Example (L560–562): `ex_descents_vs_inversions_four`.
  - `\label{ex:Permutations}`, Theorem, Example (L566–582): `ex_permutations_five`,
    `revSupportVec`, `desCount_lt_iff_lex_revSupportVec`, `desCount_lt_lex_revSupportVec`,
    `ex_revSupportVec_five`.

## Formalization Notes

- Discrepancy at `Inagaki_Khovanova_Luo_dmtcs-episciences.tex:534–536` ($k = 3$ example): the
  text states that base-`3` integers with digits in $\{0, 2\}$ and *"not more than $n$ digits"*
  occur, whereas $n \notin \mathrm{supp}(c_w)$ restricts attainable descent counts to at most
  `n - 1` digits ($< 3^{n-1}$). Refuted by `ex_desCount_three_n_digits_counterexample` and
  repaired in `mem_image_desCount_three_iff_msbDigit` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2503_09577

/-! ### 1. Right-to-Left Minima and Lehmer Support -/

section LehmerSupport

/-- A permutation `w : Equiv.Perm (Fin n)` has `w.lehmerCode i = 0` if and only if `w i` is a
right-to-left minimum (`∀ j > i, w i < w j`). -/
theorem lehmerCode_eq_zero_iff_forall_lt {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    w.lehmerCode i = 0 ↔ ∀ j : Fin n, i < j → w i < w j := by
  rw [Equiv.Perm.lehmerCode_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h j hij
    have hnot := h (Finset.mem_univ j)
    simp only [hij, true_and, not_lt] at hnot
    exact lt_of_le_of_ne hnot fun heq ↦ hij.ne (w.injective heq)
  · intro h j _ hj
    exact (lt_asymm (h j hj.1) hj.2).elim

/-- An index `i : Fin n` lies in `lehmerSupport w` if and only if `i` is not a right-to-left
minimum of `w`. -/
theorem mem_lehmerSupport_iff_exists_lt {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ lehmerSupport w ↔ ∃ j : Fin n, i < j ∧ w j < w i := by
  rw [mem_lehmerSupport_iff, Nat.pos_iff_ne_zero, ne_eq, lehmerCode_eq_zero_iff_forall_lt]
  push Not
  refine exists_congr fun j ↦ and_congr_right fun hij ↦ ?_
  exact ⟨fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hij.ne' (w.injective heq), le_of_lt⟩

/-- Every index in `lehmerSupport w` satisfies `i.val + 1 < n`. -/
theorem val_add_one_lt_of_mem_lehmerSupport {n : ℕ} {w : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : i ∈ lehmerSupport w) : i.val + 1 < n := by
  rw [mem_lehmerSupport_iff] at hi
  have hlt := w.lehmerCode_lt i
  omega

/-- The final index `Fin.last n` never belongs to `lehmerSupport w`. -/
theorem notMem_lehmerSupport_last {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) :
    Fin.last n ∉ lehmerSupport w := fun h ↦ by
  have hlt := val_add_one_lt_of_mem_lehmerSupport h
  simp only [Fin.val_last] at hlt
  omega

/-- The image of `lehmerSupport` over `Equiv.Perm (Fin n)` consists precisely of all subsets of
`{i : Fin n | i.val + 1 < n}`. -/
theorem image_lehmerSupport_eq_powerset (n : ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image lehmerSupport =
      (Finset.univ.filter fun j : Fin n ↦ j.val + 1 < n).powerset := by
  ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_iff, Finset.mem_filter]
  constructor
  · rintro ⟨w, rfl⟩ j hj
    exact val_add_one_lt_of_mem_lehmerSupport hj
  · intro hS
    let c : Fin n → ℕ := fun j ↦ if j ∈ S then 1 else 0
    have hc : ∀ j : Fin n, c j < n - j.val := fun j ↦ by
      dsimp [c]
      split_ifs with hj
      · have := hS hj
        omega
      · omega
    refine ⟨(Equiv.Perm.lehmerCodeEquiv n).symm ⟨c, hc⟩, ?_⟩
    ext j
    rw [mem_lehmerSupport_iff, Equiv.Perm.lehmerCode_lehmerCodeEquiv_symm]
    dsimp [c]
    split_ifs with hj <;> simp [hj]

end LehmerSupport

/-! ### 2. Descent Set of $\mathcal{C}_{k,n,w}$ -/

section DescentSets

private lemma sum_pred_mul_pow_add_one (k r : ℕ) (hk : 1 ≤ k) :
    (∑ m ∈ Finset.range r, (k - 1) * k ^ m) + 1 = k ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hmul : (k - 1) * k ^ r + k ^ r = k * k ^ r := by
      have : k - 1 + 1 = k := by omega
      calc
        (k - 1) * k ^ r + k ^ r = (k - 1 + 1) * k ^ r := by rw [add_one_mul]
        _ = k * k ^ r := by rw [this]
    omega

private lemma sum_msb_split {n : ℕ} (f : Fin n → ℕ) (s : Fin n) :
    (∑ i : Fin n, f i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < s), f i) + f s +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i), f i := by
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i < s) f
  have h2 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun i : Fin n ↦ ¬ i < s) (fun i : Fin n ↦ i = s) f
  have heq : (Finset.univ.filter fun i : Fin n ↦ ¬ i < s).filter (fun i ↦ i = s) = {s} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨And.right, fun hj ↦ ⟨hj ▸ lt_irrefl s, hj⟩⟩
  have hgt : (Finset.univ.filter fun i : Fin n ↦ ¬ i < s).filter (fun i ↦ i ≠ s) =
      Finset.univ.filter fun i : Fin n ↦ s < i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [heq, hgt, Finset.sum_singleton] at h2
  omega

private lemma sum_msb_split_le {n : ℕ} (f : Fin n → ℕ) (s : Fin n) :
    (∑ i : Fin n, f i) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ s), f i) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i), f i := by
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ≤ s) f
  have hgt : Finset.univ.filter (fun i : Fin n ↦ ¬ i ≤ s) =
      Finset.univ.filter (fun i : Fin n ↦ s < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [hgt] at h
  exact h.symm

private lemma exists_last_nonzero_msbDigit {k n m : ℕ} (hm0 : 0 < m) (hm : m < k ^ n) :
    ∃ s : Fin n, (msbDigit k n ⟨m, hm⟩ s).val ≠ 0 ∧
      ∀ t : Fin n, s < t → (msbDigit k n ⟨m, hm⟩ t).val = 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (msbDigit k n ⟨m, hm⟩ i).val ≠ 0
  have hS : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hall : ∀ i : Fin n, (msbDigit k n ⟨m, hm⟩ i).val = 0 := fun i ↦ by
      by_contra hne
      have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [h] at this
      exact Finset.notMem_empty i this
    have hval := val_eq_sum_msbDigit k n ⟨m, hm⟩
    simp only [hall, zero_mul, Finset.sum_const_zero] at hval
    omega
  refine ⟨S.max' hS, (Finset.mem_filter.mp (S.max'_mem hS)).2, fun t ht ↦ ?_⟩
  by_contra hne
  exact (not_le_of_gt ht) (S.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩))

private lemma msbDigit_pred_of_last_nonzero {k n m : ℕ} (hk : 2 ≤ k) (hm0 : 0 < m)
    (hm : m < k ^ n) {s : Fin n} (hs : (msbDigit k n ⟨m, hm⟩ s).val ≠ 0)
    (ht : ∀ t : Fin n, s < t → (msbDigit k n ⟨m, hm⟩ t).val = 0) :
    (∀ i : Fin n, i < s →
      msbDigit k n ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩ i =
        msbDigit k n ⟨m, hm⟩ i) ∧
    (msbDigit k n ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩ s).val + 1 =
      (msbDigit k n ⟨m, hm⟩ s).val ∧
    (∀ i : Fin n, s < i →
      (msbDigit k n ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩ i).val = k - 1) := by
  let g : Fin n → Fin k := fun i ↦
    if i < s then msbDigit k n ⟨m, hm⟩ i
    else if i = s then ⟨(msbDigit k n ⟨m, hm⟩ s).val - 1, by omega⟩
    else ⟨k - 1, by omega⟩
  have hm_sum := val_eq_sum_msbDigit k n ⟨m, hm⟩
  have hm_split := sum_msb_split
    (fun i : Fin n ↦ (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) s
  have hm_tail :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i),
        (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [ht i (Finset.mem_filter.mp hi).2, zero_mul]
  have hg_val := val_msbDigitEquiv k n g
  have hg_split := sum_msb_split (fun i : Fin n ↦ (g i).val * k ^ (n - 1 - i.val)) s
  have hg_pref :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < s), (g i).val * k ^ (n - 1 - i.val)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < s),
          (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val) :=
    Finset.sum_congr rfl fun i hi ↦ by
      dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hi).2)]
  have hg_mid :
      (g s).val * k ^ (n - 1 - s.val) =
        ((msbDigit k n ⟨m, hm⟩ s).val - 1) * k ^ (n - 1 - s.val) := by
    simp [g]
  have hg_tail :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i), (g i).val * k ^ (n - 1 - i.val)) =
        ∑ r ∈ Finset.range (n - 1 - s.val), (k - 1) * k ^ r := by
    refine Finset.sum_bij (fun i _ ↦ n - 1 - i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
      simp only [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi₁ hi₂
      exact Fin.ext (by omega)
    · intro r hr
      simp only [Finset.mem_range] at hr
      refine ⟨⟨n - 1 - r, by omega⟩, ?_, by dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
    · intro i hi
      have hsi : s < i := (Finset.mem_filter.mp hi).2
      have h1 : ¬ i < s := not_lt_of_gt hsi
      have h2 : i ≠ s := hsi.ne'
      simp [g, h1, h2]
  have hgeo := sum_pred_mul_pow_add_one k (n - 1 - s.val) (by omega)
  have hmid_add :
      ((msbDigit k n ⟨m, hm⟩ s).val - 1) * k ^ (n - 1 - s.val) + k ^ (n - 1 - s.val) =
        (msbDigit k n ⟨m, hm⟩ s).val * k ^ (n - 1 - s.val) := by
    have hs1 : 1 ≤ (msbDigit k n ⟨m, hm⟩ s).val := Nat.pos_of_ne_zero hs
    calc
      ((msbDigit k n ⟨m, hm⟩ s).val - 1) * k ^ (n - 1 - s.val) + k ^ (n - 1 - s.val)
          = ((msbDigit k n ⟨m, hm⟩ s).val - 1 + 1) * k ^ (n - 1 - s.val) := by rw [add_one_mul]
      _ = (msbDigit k n ⟨m, hm⟩ s).val * k ^ (n - 1 - s.val) := by rw [Nat.sub_add_cancel hs1]
  have hval_add : (msbDigitEquiv k n g).val + 1 = m := by
    calc
      (msbDigitEquiv k n g).val + 1
          = (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < s),
              (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) +
              (((msbDigit k n ⟨m, hm⟩ s).val - 1) * k ^ (n - 1 - s.val) +
              ((∑ r ∈ Finset.range (n - 1 - s.val), (k - 1) * k ^ r) + 1)) := by
            rw [hg_val, hg_split, hg_pref, hg_mid, hg_tail]; ring
      _ = (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < s),
              (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) +
              (msbDigit k n ⟨m, hm⟩ s).val * k ^ (n - 1 - s.val) + 0 := by
            rw [hgeo, hmid_add, add_zero]
      _ = m := by
            dsimp only at hm_sum
            rw [← hm_tail, ← hm_split, ← hm_sum]
  have hg_eq_pred :
      msbDigitEquiv k n g = ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩ :=
    Fin.ext (by dsimp only; omega)
  have hg_msb :
      msbDigit k n ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩ = g := by
    rw [← hg_eq_pred]
    funext i
    exact msbDigit_msbDigitEquiv k n g i
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [hg_msb]; simp [g, hi]
  · rw [hg_msb]
    have hlt : ¬ s < s := lt_irrefl s
    simp only [g, hlt, ↓reduceIte]
    omega
  · rw [hg_msb]
    have h1 : ¬ i < s := not_lt_of_gt hi
    have h2 : i ≠ s := hi.ne'
    simp [g, h1, h2]

/-- Exact base-$k$ descent condition for `stablePerm k n w`: when `0 < m < k ^ n` and `s` is
the index of the last nonzero base-$k$ digit of `m`, chip `stablePerm k n w m` is strictly less
than `stablePerm k n w (m - 1)` if and only if `s ∈ lehmerSupport w`. -/
theorem stablePerm_lt_pred_iff {k n m : ℕ} (hk : 2 ≤ k) (hm0 : 0 < m) (hm : m < k ^ n)
    (w : Equiv.Perm (Fin n)) {s : Fin n} (hs : (msbDigit k n ⟨m, hm⟩ s).val ≠ 0)
    (ht : ∀ t : Fin n, s < t → (msbDigit k n ⟨m, hm⟩ t).val = 0) :
    stablePerm k n w ⟨m, hm⟩ <
        stablePerm k n w ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩ ↔
      s ∈ lehmerSupport w := by
  let c₂ : Fin (k ^ n) := ⟨m, hm⟩
  let c₁ : Fin (k ^ n) := ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm⟩
  obtain ⟨hpref, hmid, htail⟩ := msbDigit_pred_of_last_nonzero hk hm0 hm hs ht
  let T : Finset (Fin n) := (Finset.univ.filter fun q : Fin n ↦ s ≤ q).image w
  have hws : w s ∈ T :=
    Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, le_rfl⟩, rfl⟩
  have hT : T.Nonempty := ⟨w s, hws⟩
  let pos₀ : Fin n := T.min' hT
  let q₀ : Fin n := w.symm pos₀
  obtain ⟨q₀', hq₀'_mem, hq₀'_eq⟩ := Finset.mem_image.mp (T.min'_mem hT)
  have hq₀_eq : q₀ = q₀' := by dsimp only [q₀, pos₀]; rw [← hq₀'_eq]; simp
  have hs_le_q₀ : s ≤ q₀ := hq₀_eq ▸ (Finset.mem_filter.mp hq₀'_mem).2
  have hpos₀_pref : ∀ pos : Fin n, pos < pos₀ →
      msbDigit k n (stablePerm k n w c₂) pos = msbDigit k n (stablePerm k n w c₁) pos := by
    intro pos hpos
    rw [msbDigit_stablePerm, msbDigit_stablePerm]
    have hlt_s : w.symm pos < s := by
      by_contra hnot
      have hmem : pos ∈ T := Finset.mem_image.mpr
        ⟨w.symm pos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩,
          w.apply_symm_apply pos⟩
      exact not_lt_of_ge (T.min'_le pos hmem) hpos
    exact (hpref (w.symm pos) hlt_s).symm
  have hpos₀_lt : pos₀ ≤ w s := T.min'_le (w s) hws
  rcases eq_or_lt_of_le hs_le_q₀ with hsq | hsq
  · have hc_gt : stablePerm k n w c₁ < stablePerm k n w c₂ := by
      rw [lt_iff_lex_msbDigit]
      change Pi.Lex (· < ·) (· < ·)
        (msbDigit k n (stablePerm k n w c₁)) (msbDigit k n (stablePerm k n w c₂))
      refine ⟨pos₀, fun pos hpos ↦ (hpos₀_pref pos hpos).symm, ?_⟩
      rw [msbDigit_stablePerm, msbDigit_stablePerm, show w.symm pos₀ = s from hsq.symm]
      change (msbDigit k n c₁ s).val < (msbDigit k n c₂ s).val
      dsimp only [c₁, c₂]
      omega
    have hnot_lt : ¬ stablePerm k n w c₂ < stablePerm k n w c₁ := lt_asymm hc_gt
    have hnot_supp : s ∉ lehmerSupport w := by
      rw [mem_lehmerSupport_iff_exists_lt]
      rintro ⟨q, hsq_lt, hwq⟩
      have hmem : w q ∈ T :=
        Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hsq_lt.le⟩, rfl⟩
      have hle := T.min'_le (w q) hmem
      have hpos₀_ws : pos₀ = w s := by simpa [q₀] using congrArg w hsq.symm
      change pos₀ ≤ w q at hle
      rw [hpos₀_ws] at hle
      exact (not_lt_of_ge hle hwq).elim
    exact iff_of_false hnot_lt hnot_supp
  · have hc_lt : stablePerm k n w c₂ < stablePerm k n w c₁ := by
      rw [lt_iff_lex_msbDigit]
      change Pi.Lex (· < ·) (· < ·)
        (msbDigit k n (stablePerm k n w c₂)) (msbDigit k n (stablePerm k n w c₁))
      refine ⟨pos₀, hpos₀_pref, ?_⟩
      rw [msbDigit_stablePerm, msbDigit_stablePerm]
      change (msbDigit k n c₂ q₀).val < (msbDigit k n c₁ q₀).val
      rw [ht q₀ hsq, htail q₀ hsq]
      omega
    have hsupp : s ∈ lehmerSupport w := by
      rw [mem_lehmerSupport_iff_exists_lt]
      refine ⟨q₀, hsq, ?_⟩
      have hne : pos₀ ≠ w s := fun heq ↦ by
        have : q₀ = s := by simp [q₀, heq]
        exact hsq.ne' this
      simpa [q₀] using lt_of_le_of_ne hpos₀_lt hne
    exact iff_of_true hc_lt hsupp

/-- **Theorem (`thm:DescentSets`, digit form)**: for `2 ≤ k`, `m` lies in the 1-indexed descent
set of `stablePerm k n w` if and only if `m < k ^ n` and the last nonzero base-$k$ digit of `m`
lies at an index `s ∈ lehmerSupport w`. -/
theorem mem_paperDescentSet_stablePerm_iff {k n m : ℕ} (hk : 2 ≤ k) (w : Equiv.Perm (Fin n)) :
    m ∈ paperDescentSet (stablePerm k n w) ↔
      ∃ hm : m < k ^ n, ∃ s ∈ lehmerSupport w,
        (msbDigit k n ⟨m, hm⟩ s).val ≠ 0 ∧
          ∀ t : Fin n, s < t → (msbDigit k n ⟨m, hm⟩ t).val = 0 := by
  constructor
  · intro hm
    rw [mem_paperDescentSet_iff] at hm
    rcases hm with ⟨hm0, hm, hlt⟩
    obtain ⟨s, hs, ht⟩ := exists_last_nonzero_msbDigit hm0 hm
    have hs_supp := (stablePerm_lt_pred_iff hk hm0 hm w hs ht).mp hlt
    exact ⟨hm, s, hs_supp, hs, ht⟩
  · rintro ⟨hm, s, hs_supp, hs, ht⟩
    have hm0 : 0 < m := by
      have hval := val_eq_sum_msbDigit k n ⟨m, hm⟩
      have hs_pos : 0 < (msbDigit k n ⟨m, hm⟩ s).val := Nat.pos_of_ne_zero hs
      have hpow : 1 ≤ k ^ (n - 1 - s.val) := Nat.one_le_pow _ _ (by omega)
      have hle_sum : (msbDigit k n ⟨m, hm⟩ s).val * k ^ (n - 1 - s.val) ≤
          ∑ i : Fin n, (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val) :=
        Finset.single_le_sum
          (fun i _ ↦ Nat.zero_le ((msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)))
          (Finset.mem_univ s)
      have hterm : 1 ≤ (msbDigit k n ⟨m, hm⟩ s).val * k ^ (n - 1 - s.val) :=
        Nat.mul_pos hs_pos hpow
      dsimp only at hval
      omega
    rw [mem_paperDescentSet_iff]
    exact ⟨hm0, hm, (stablePerm_lt_pred_iff hk hm0 hm w hs ht).mpr hs_supp⟩

private lemma val_msbDigitEquiv_extend {k n : ℕ} (hk : 0 < k) (s : Fin n)
    (d : Fin (s.val + 1) → Fin k) :
    (msbDigitEquiv k n fun i : Fin n ↦
        if hi : i.val ≤ s.val then d ⟨i.val, Nat.lt_succ_of_le hi⟩ else ⟨0, hk⟩).val =
      ∑ i : Fin (s.val + 1), (d i).val * k ^ (n - 1 - i.val) := by
  let f : Fin n → Fin k := fun i ↦
    if hi : i.val ≤ s.val then d ⟨i.val, Nat.lt_succ_of_le hi⟩ else ⟨0, hk⟩
  change (msbDigitEquiv k n f).val = _
  rw [val_msbDigitEquiv, sum_msb_split_le (fun i : Fin n ↦ (f i).val * k ^ (n - 1 - i.val)) s]
  have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i),
      (f i).val * k ^ (n - 1 - i.val)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hnot : ¬ i.val ≤ s.val := not_le_of_gt (Fin.lt_def.mp (Finset.mem_filter.mp hi).2)
    dsimp [f]
    rw [dite_eq_right hnot]
    simp
  rw [htail, add_zero]
  symm
  refine Finset.sum_bij (fun i _ ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt s.isLt⟩) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt)⟩
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; exact this)
  · intro i hi
    have hle : i.val ≤ s.val := Fin.le_def.mp (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro i _
    dsimp [f]
    split_ifs with h_le
    · rfl
    · exact absurd (Nat.le_of_lt_succ i.isLt) h_le

private def descentBranch (k n : ℕ) (s : Fin n) : Finset ℕ :=
  (Finset.univ.filter fun d : Fin (s.val + 1) → Fin k ↦
    0 < (d (Fin.last s.val)).val).image
    fun d ↦ ∑ i : Fin (s.val + 1), (d i).val * k ^ (n - 1 - i.val)

private lemma mem_descentBranch_iff {k n : ℕ} (hk : 0 < k) (s : Fin n) (m : ℕ) :
    m ∈ descentBranch k n s ↔
      ∃ hm : m < k ^ n, (msbDigit k n ⟨m, hm⟩ s).val ≠ 0 ∧
        ∀ t : Fin n, s < t → (msbDigit k n ⟨m, hm⟩ t).val = 0 := by
  simp only [descentBranch, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, hd, rfl⟩
    let f : Fin n → Fin k := fun i ↦
      if hi : i.val ≤ s.val then d ⟨i.val, Nat.lt_succ_of_le hi⟩ else ⟨0, hk⟩
    have hval_eq := val_msbDigitEquiv_extend hk s d
    change (msbDigitEquiv k n f).val = _ at hval_eq
    have hm : (∑ i : Fin (s.val + 1), (d i).val * k ^ (n - 1 - i.val)) < k ^ n := by
      rw [← hval_eq]
      exact (msbDigitEquiv k n f).isLt
    have hmsb : msbDigit k n ⟨_, hm⟩ = f := by
      rw [msbDigit_eq_iff]
      exact Fin.ext hval_eq.symm
    refine ⟨hm, ?_, fun t ht ↦ ?_⟩
    · rw [hmsb]
      dsimp [f]
      rw [dite_eq_left (le_rfl : s.val ≤ s.val)]
      have hfin : (⟨s.val, Nat.lt_succ_of_le le_rfl⟩ : Fin (s.val + 1)) = Fin.last s.val := rfl
      rw [hfin]
      exact Nat.ne_of_gt hd
    · rw [hmsb]
      dsimp [f]
      rw [dite_eq_right (not_le_of_gt (Fin.lt_def.mp ht))]
  · rintro ⟨hm, hs, ht⟩
    let d : Fin (s.val + 1) → Fin k := fun i ↦
      msbDigit k n ⟨m, hm⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt s.isLt⟩
    refine ⟨d, ?_, ?_⟩
    · have : (⟨(Fin.last s.val).val, Nat.lt_of_lt_of_le (Fin.last s.val).isLt s.isLt⟩ : Fin n) =
          s := Fin.ext rfl
      simpa [d, this] using Nat.pos_of_ne_zero hs
    · have hm_val := val_eq_sum_msbDigit k n ⟨m, hm⟩
      have hsplit := sum_msb_split_le
        (fun i : Fin n ↦ (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) s
      have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i),
          (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ht i (Finset.mem_filter.mp hi).2, zero_mul]
      have hpref : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≤ s),
          (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) =
          ∑ i : Fin (s.val + 1), (d i).val * k ^ (n - 1 - i.val) := by
        symm
        refine Finset.sum_bij
          (fun i _ ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt s.isLt⟩) ?_ ?_ ?_ ?_
        · intro i _
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt)⟩
        · intro i₁ _ i₂ _ heq
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; exact this)
        · intro i hi
          have hle : i.val ≤ s.val := Fin.le_def.mp (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.val, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro _ _
          rfl
      dsimp only at hm_val
      omega

/-- **Theorem (`thm:DescentSets`, `eq:DescentSet`)**: exact union-set formula for the descent set
of $\mathcal{C}_{k,n,w}$. -/
theorem paperDescentSet_stablePerm {k n : ℕ} (hk : 2 ≤ k) (w : Equiv.Perm (Fin n)) :
    paperDescentSet (stablePerm k n w) =
      (lehmerSupport w).biUnion fun s : Fin n ↦
        (Finset.univ.filter fun d : Fin (s.val + 1) → Fin k ↦
          0 < (d (Fin.last s.val)).val).image
          fun d ↦ ∑ i : Fin (s.val + 1), (d i).val * k ^ (n - 1 - i.val) := by
  ext m
  rw [mem_paperDescentSet_stablePerm_iff hk w, Finset.mem_biUnion]
  constructor
  · rintro ⟨hm, s, hs_supp, hs, ht⟩
    exact ⟨s, hs_supp, (mem_descentBranch_iff (by omega : 0 < k) s m).mpr ⟨hm, hs, ht⟩⟩
  · rintro ⟨s, hs_supp, hm⟩
    obtain ⟨hm, hs, ht⟩ := (mem_descentBranch_iff (by omega : 0 < k) s m).mp hm
    exact ⟨hm, s, hs_supp, hs, ht⟩

end DescentSets

/-! ### 3. Possible Descent Positions -/

section PossibleDescents

/-- Every element of `paperDescentSet (stablePerm k n w)` is a positive multiple of `k` strictly
below `k ^ n`. -/
theorem dvd_and_pos_and_lt_of_mem_paperDescentSet {k n m : ℕ} (hk : 2 ≤ k)
    (w : Equiv.Perm (Fin n)) (hm : m ∈ paperDescentSet (stablePerm k n w)) :
    k ∣ m ∧ 0 < m ∧ m < k ^ n := by
  rw [mem_paperDescentSet_stablePerm_iff hk w] at hm
  rcases hm with ⟨hlt, s, hs_supp, hs, ht⟩
  have hm0 : 0 < m := by
    have hval := val_eq_sum_msbDigit k n ⟨m, hlt⟩
    have hs_pos : 0 < (msbDigit k n ⟨m, hlt⟩ s).val := Nat.pos_of_ne_zero hs
    have hpow : 1 ≤ k ^ (n - 1 - s.val) := Nat.one_le_pow _ _ (by omega)
    have hle_sum : (msbDigit k n ⟨m, hlt⟩ s).val * k ^ (n - 1 - s.val) ≤
        ∑ i : Fin n, (msbDigit k n ⟨m, hlt⟩ i).val * k ^ (n - 1 - i.val) :=
      Finset.single_le_sum
        (fun i _ ↦ Nat.zero_le ((msbDigit k n ⟨m, hlt⟩ i).val * k ^ (n - 1 - i.val)))
        (Finset.mem_univ s)
    have hterm : 1 ≤ (msbDigit k n ⟨m, hlt⟩ s).val * k ^ (n - 1 - s.val) :=
      Nat.mul_pos hs_pos hpow
    dsimp only at hval
    omega
  have hs_lt : s.val + 1 < n := val_add_one_lt_of_mem_lehmerSupport hs_supp
  have hdvd : k ∣ m := by
    have hval := val_eq_sum_msbDigit k n ⟨m, hlt⟩
    dsimp only at hval
    rw [hval]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases lt_trichotomy i.val (n - 1) with hi | hi | hi
    · have hexp : 1 ≤ n - 1 - i.val := by omega
      exact dvd_mul_of_dvd_right (dvd_pow_self k (by omega)) _
    · have hsi : s < i := Fin.lt_def.mpr (by omega)
      rw [ht i hsi, zero_mul]
      exact dvd_zero k
    · omega
  exact ⟨hdvd, hm0, hlt⟩

/-- **Corollary (L506–512)**: an integer `m` appears in the descent set of `stablePerm k n w` for
some permutation `w : Equiv.Perm (Fin n)` if and only if `k ∣ m`, `0 < m`, and `m < k ^ n`. -/
theorem exists_perm_mem_paperDescentSet_iff {k n m : ℕ} (hk : 2 ≤ k) :
    (∃ w : Equiv.Perm (Fin n), m ∈ paperDescentSet (stablePerm k n w)) ↔
      k ∣ m ∧ 0 < m ∧ m < k ^ n := by
  constructor
  · rintro ⟨w, hw⟩
    exact dvd_and_pos_and_lt_of_mem_paperDescentSet hk w hw
  · rintro ⟨hdvd, hm0, hm⟩
    have hn0 : 0 < n := by
      by_contra hn
      have : n = 0 := by omega
      subst this; simp at hm; omega
    obtain ⟨s, hs, ht⟩ := exists_last_nonzero_msbDigit hm0 hm
    have hs_lt : s.val + 1 < n := by
      by_contra hnot
      have hs_eq : s.val = n - 1 := by omega
      have hval := val_eq_sum_msbDigit k n ⟨m, hm⟩
      dsimp only at hval
      have hsplit := sum_msb_split
        (fun i : Fin n ↦ (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) s
      have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s < i),
          (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have : s.val < i.val := Fin.lt_def.mp (Finset.mem_filter.mp hi).2
        omega
      have hdvd_pref : k ∣
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < s),
            (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val) := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hlt_i : i.val < s.val := Fin.lt_def.mp (Finset.mem_filter.mp hi).2
        exact dvd_mul_of_dvd_right (dvd_pow_self k (by omega)) _
      have hpow0 : k ^ (n - 1 - s.val) = 1 := by
        rw [show n - 1 - s.val = 0 by omega, pow_zero]
      rw [hsplit, htail, add_zero, hpow0, mul_one] at hval
      have hdvd_digit : k ∣ (msbDigit k n ⟨m, hm⟩ s).val := by
        have hsum_dvd : k ∣
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < s),
              (msbDigit k n ⟨m, hm⟩ i).val * k ^ (n - 1 - i.val)) +
              (msbDigit k n ⟨m, hm⟩ s).val := hval ▸ hdvd
        exact (Nat.dvd_add_right hdvd_pref).mp hsum_dvd
      have hs_pos : 0 < (msbDigit k n ⟨m, hm⟩ s).val := Nat.pos_of_ne_zero hs
      have hs_lt_k : (msbDigit k n ⟨m, hm⟩ s).val < k := (msbDigit k n ⟨m, hm⟩ s).isLt
      have hle_k : k ≤ (msbDigit k n ⟨m, hm⟩ s).val := Nat.le_of_dvd hs_pos hdvd_digit
      omega
    refine ⟨Fin.revPerm, (mem_paperDescentSet_stablePerm_iff hk Fin.revPerm).mpr ?_⟩
    refine ⟨hm, s, ?_, hs, ht⟩
    rw [mem_lehmerSupport_iff_exists_lt]
    refine ⟨⟨n - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
    simp only [Fin.revPerm_apply, Fin.lt_def, Fin.val_rev]
    omega

/-- The union of `paperDescentSet (stablePerm k n w)` over all `w : Equiv.Perm (Fin n)` equals
`{k, 2k, ..., k^n - k}`, i.e. `(Finset.Ico 1 (k ^ (n - 1))).image (k * ·)`. -/
theorem biUnion_paperDescentSet_stablePerm {k n : ℕ} (hk : 2 ≤ k) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion
        (fun w ↦ paperDescentSet (stablePerm k n w)) =
      (Finset.Ico 1 (k ^ (n - 1))).image (k * ·) := by
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
    exists_perm_mem_paperDescentSet_iff hk, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨q, rfl⟩, hm0, hm⟩
    have hq0 : 1 ≤ q := by
      by_contra h
      have : q = 0 := by omega
      subst this; simp at hm0
    rcases n with _ | n'
    · simp at hm; omega
    · rw [pow_succ'] at hm
      exact ⟨q, ⟨hq0, by rw [Nat.add_sub_cancel]; exact Nat.lt_of_mul_lt_mul_left hm⟩, rfl⟩
  · rintro ⟨q, ⟨hq0, hq_lt⟩, rfl⟩
    refine ⟨dvd_mul_right k q, Nat.mul_pos (by omega) hq0, ?_⟩
    rcases n with _ | n'
    · simp at hq_lt; omega
    · rw [Nat.add_sub_cancel] at hq_lt
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hq_lt (by omega)

end PossibleDescents

/-! ### 4. Descent Count Formula, Stanley Sequence, and Examples -/

section DescentNumbers

private lemma pairwise_disjoint_descentBranch (k n : ℕ) (hk : 0 < k) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (descentBranch k n) := by
  intro s₁ _ s₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [mem_descentBranch_iff hk] at hm₁ hm₂
  rcases hm₁ with ⟨hm₁_lt, hs₁, ht₁⟩
  rcases hm₂ with ⟨hm₂_lt, hs₂, ht₂⟩
  rcases lt_trichotomy s₁ s₂ with h12 | rfl | h21
  · have hdig := ht₁ s₂ h12
    have heq : (⟨m, hm₁_lt⟩ : Fin (k ^ n)) = ⟨m, hm₂_lt⟩ := rfl
    rw [heq] at hdig
    exact hs₂ hdig
  · exact hne rfl
  · have hdig := ht₂ s₁ h21
    have heq : (⟨m, hm₂_lt⟩ : Fin (k ^ n)) = ⟨m, hm₁_lt⟩ := rfl
    rw [heq] at hdig
    exact hs₁ hdig

private lemma card_descentBranch {k n : ℕ} (hk : 1 ≤ k) (s : Fin n) :
    (descentBranch k n s).card = (k - 1) * k ^ s.val := by
  have hinj : Function.Injective
      (fun d : Fin (s.val + 1) → Fin k ↦
        ∑ i : Fin (s.val + 1), (d i).val * k ^ (n - 1 - i.val)) := by
    intro d₁ d₂ hsum
    let f : (Fin (s.val + 1) → Fin k) → (Fin n → Fin k) := fun d i ↦
      if hi : i.val ≤ s.val then d ⟨i.val, Nat.lt_succ_of_le hi⟩ else ⟨0, hk⟩
    have heq_msb : msbDigitEquiv k n (f d₁) = msbDigitEquiv k n (f d₂) := by
      apply Fin.ext
      rw [val_msbDigitEquiv_extend hk s d₁, val_msbDigitEquiv_extend hk s d₂]
      exact hsum
    have heq_f : f d₁ = f d₂ := (msbDigitEquiv k n).injective heq_msb
    ext i
    have hi : i.val ≤ s.val := Nat.le_of_lt_succ i.isLt
    have h1 := congrFun heq_f ⟨i.val, Nat.lt_of_lt_of_le i.isLt s.isLt⟩
    dsimp [f] at h1
    simp only [hi, ↓reduceIte] at h1
    exact congrArg Fin.val h1
  rw [descentBranch, Finset.card_image_of_injective _ hinj]
  let e : (Fin (s.val + 1) → Fin k) ≃ (Fin s.val → Fin k) × Fin k :=
    { toFun := fun d ↦ (Fin.init d, d (Fin.last s.val))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun d ↦ Fin.snoc_init_self d
      right_inv := fun p ↦ Prod.ext (by ext i; simp) (by simp) }
  have hbij : (Finset.univ.filter fun d : Fin (s.val + 1) → Fin k ↦
      0 < (d (Fin.last s.val)).val).card =
      ((Finset.univ : Finset (Fin s.val → Fin k)) ×ˢ
        (Finset.univ.filter fun x : Fin k ↦ 0 < x.val)).card := by
    refine Finset.card_bij (fun d _ ↦ e d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hd ⊢
      exact hd
    · intro d₁ _ d₂ _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      simpa [e] using hp
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  have hfilt : Finset.univ.filter (fun x : Fin k ↦ 0 < x.val) =
      (Finset.univ : Finset (Fin k)).erase ⟨0, hk⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    constructor
    · intro hx h; subst h; simp at hx
    · intro hx; exact Nat.pos_of_ne_zero fun h0 ↦ hx (Fin.ext h0)
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    mul_comm]

/-- **Theorem (`thm:DescentNumbers`)**: for `2 ≤ k` and `w : Equiv.Perm (Fin n)`, the number of
descents of $\mathcal{C}_{k,n,w}$ is $\sum_{j \in \mathrm{supp}(c_w)} (k - 1) k^{j}$. -/
theorem desCount_eq_sum {k n : ℕ} (hk : 2 ≤ k) (w : Equiv.Perm (Fin n)) :
    desCount k n w = ∑ j ∈ lehmerSupport w, (k - 1) * k ^ j.val := by
  rw [desCount_def, ← card_paperDescentSet, paperDescentSet_stablePerm hk w]
  change ((lehmerSupport w).biUnion (descentBranch k n)).card =
    ∑ j ∈ lehmerSupport w, (k - 1) * k ^ j.val
  rw [Finset.card_biUnion
    ((pairwise_disjoint_descentBranch k n (by omega)).subset (Set.subset_univ _))]
  exact Finset.sum_congr rfl fun s _ ↦ card_descentBranch (by omega) s

/-- Image of `desCount k n` over `Equiv.Perm (Fin n)` expressed via subsets of
`{j : Fin n | j.val + 1 < n}`. -/
theorem image_desCount_eq {k n : ℕ} (hk : 2 ≤ k) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image (desCount k n) =
      ((Finset.univ.filter fun j : Fin n ↦ j.val + 1 < n).powerset).image
        fun S ↦ ∑ j ∈ S, (k - 1) * k ^ j.val := by
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_iff, Finset.mem_filter]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨lehmerSupport w, fun j hj ↦ val_add_one_lt_of_mem_lehmerSupport hj,
      (desCount_eq_sum hk w).symm⟩
  · rintro ⟨S, hS, rfl⟩
    have hmem : S ∈ (Finset.univ.filter fun j : Fin n ↦ j.val + 1 < n).powerset :=
      Finset.mem_powerset.mpr fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hS hj⟩
    rw [← image_lehmerSupport_eq_powerset n, Finset.mem_image] at hmem
    rcases hmem with ⟨w, _, hw⟩
    exact ⟨w, by rw [desCount_eq_sum hk w, hw]⟩

private lemma image_sum_two_pow_powerset (m : ℕ) :
    (Finset.univ : Finset (Fin m)).powerset.image (fun S ↦ ∑ j ∈ S, 2 ^ j.val) =
      Finset.range (2 ^ m) := by
  induction m with
  | zero => ext x; simp
  | succ m ih =>
    ext x
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨S, rfl⟩
      have hle : ∑ j ∈ S, 2 ^ j.val ≤ ∑ j : Fin (m + 1), 2 ^ j.val :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hgeom : ∑ j : Fin (m + 1), 2 ^ j.val = 2 ^ (m + 1) - 1 := by
        have := sum_pred_mul_pow_add_one 2 (m + 1) (by omega)
        simp only [Nat.reduceSub, one_mul] at this
        rw [Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ 2 ^ r) (m + 1)]
        omega
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    · intro hx
      by_cases hlt : x < 2 ^ m
      · obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (ih.symm ▸ Finset.mem_range.mpr hlt)
        refine ⟨S.map Fin.castSuccEmb, by rw [Finset.sum_map]; exact hS⟩
      · have hx_sub : x - 2 ^ m < 2 ^ m := by rw [pow_succ'] at hx; omega
        obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (ih.symm ▸ Finset.mem_range.mpr hx_sub)
        refine ⟨insert (Fin.last m) (S.map Fin.castSuccEmb), ?_⟩
        have hnot : Fin.last m ∉ S.map Fin.castSuccEmb := by
          simp only [Finset.mem_map, Fin.coe_castSuccEmb, not_exists, not_and]
          intro j _
          exact (Fin.castSucc_lt_last j).ne
        rw [Finset.sum_insert hnot, Finset.sum_map]
        change 2 ^ m + ∑ j ∈ S, 2 ^ j.val = x
        omega

/-- **Example (`ex:descents2`, L530–532)**: for `k = 2` and any `n : ℕ`, `desCount 2 n` attains
every value in `{0, 1, ..., 2 ^ (n - 1) - 1}`. -/
theorem image_desCount_two (n : ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image (desCount 2 n) =
      Finset.range (2 ^ (n - 1)) := by
  rw [image_desCount_eq (by decide)]
  simp only [Nat.reduceSub, one_mul]
  rcases n with _ | m
  · ext x; simp
  · rw [Nat.add_sub_cancel, ← image_sum_two_pow_powerset m]
    ext x
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨S, hS, rfl⟩
      rw [Finset.subset_iff] at hS
      refine ⟨Finset.univ.filter fun j : Fin m ↦ Fin.castSucc j ∈ S, ?_⟩
      refine Finset.sum_bij (fun j _ ↦ Fin.castSucc j) ?_ ?_ ?_ ?_
      · intro j hj; exact (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ h; exact Fin.castSucc_injective m h
      · intro a ha
        have ha_lt : a.val < m := by
          have := (Finset.mem_filter.mp (hS ha)).2; omega
        have heq : (⟨a.val, ha_lt⟩ : Fin m).castSucc = a := Fin.ext rfl
        exact ⟨⟨a.val, ha_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ ha⟩, heq⟩
      · intro _ _; rfl
    · rintro ⟨S, rfl⟩
      refine ⟨S.map Fin.castSuccEmb, Finset.subset_iff.mpr fun a ha ↦ ?_,
        by rw [Finset.sum_map]; rfl⟩
      rcases Finset.mem_map.mp ha with ⟨j, _, rfl⟩
      simp [j.isLt]

/-- **Example (L534–536, `k = 3`)**: the set of descent counts for `k = 3` is twice the set of
subset sums of `{3 ^ 0, ..., 3 ^ (n - 2)}`. -/
theorem image_desCount_three (n : ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin n))).image (desCount 3 n) =
      ((Finset.univ.filter fun j : Fin n ↦ j.val + 1 < n).powerset).image
        fun S ↦ 2 * ∑ j ∈ S, 3 ^ j.val := by
  rw [image_desCount_eq (by decide)]
  ext m
  simp only [Finset.mem_image, Finset.mem_powerset]
  constructor <;> rintro ⟨S, hS, rfl⟩ <;> refine ⟨S, hS, ?_⟩ <;> rw [Finset.mul_sum]

/-- Predicate characterizing integers whose base-`3` representation uses only digits `0` and `1`
(the Stanley sequence A005836). -/
def IsStanleyNumber (q : ℕ) : Prop :=
  ∀ d : ℕ, (q / 3 ^ d) % 3 ≤ 1

theorem isStanleyNumber_def (q : ℕ) :
    IsStanleyNumber q ↔ ∀ d : ℕ, (q / 3 ^ d) % 3 ≤ 1 := by
  rfl

@[simp, grind =]
theorem isStanleyNumber_iff (q : ℕ) :
    IsStanleyNumber q ↔ ∀ d : ℕ, (q / 3 ^ d) % 3 ≤ 1 := by
  rfl

private lemma isStanleyNumber_div_three {q : ℕ} (hq : IsStanleyNumber q) :
    IsStanleyNumber (q / 3) := fun d ↦ by
  rw [Nat.div_div_eq_div_mul, ← pow_succ']
  exact hq (d + 1)

private lemma isStanleyNumber_three_mul_add {q r : ℕ} (hq : IsStanleyNumber q) (hr : r ≤ 1) :
    IsStanleyNumber (3 * q + r) := by
  intro d
  rcases d with _ | d
  · simp only [pow_zero, Nat.div_one]; omega
  · rw [pow_succ', ← Nat.div_div_eq_div_mul, show (3 * q + r) / 3 = q by omega]
    exact hq d

/-- A natural number belongs to the Stanley sequence (`IsStanleyNumber q`) if and only if it is
a sum of distinct powers of `3`. -/
theorem isStanleyNumber_iff_exists_sum_pow_three (q : ℕ) :
    IsStanleyNumber q ↔ ∃ S : Finset ℕ, q = ∑ j ∈ S, 3 ^ j := by
  constructor
  · induction q using Nat.strong_induction_on with
    | ind q ih =>
      intro hq
      rcases eq_or_ne q 0 with rfl | hq0
      · exact ⟨∅, by simp⟩
      · have hq3 : q / 3 < q := Nat.div_lt_self (Nat.pos_of_ne_zero hq0) (by decide)
        obtain ⟨S', hS'⟩ := ih (q / 3) hq3 (isStanleyNumber_div_three hq)
        have hrem : q % 3 ≤ 1 := by simpa using hq 0
        have hq_decomp : q = 3 * (q / 3) + q % 3 := (Nat.div_add_mod q 3).symm
        let Sshift : Finset ℕ := S'.image (· + 1)
        have hsum_shift : ∑ j ∈ Sshift, 3 ^ j = 3 * ∑ j ∈ S', 3 ^ j := by
          rw [Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrem with h0 | h1
        · refine ⟨Sshift, ?_⟩
          conv_lhs => rw [hq_decomp, h0, add_zero, hS', ← hsum_shift]
        · refine ⟨insert 0 Sshift, ?_⟩
          have hnot0 : 0 ∉ Sshift := by
            simp only [Sshift, Finset.mem_image, not_exists, not_and]
            intro a _ h; omega
          rw [Finset.sum_insert hnot0, pow_zero, hsum_shift, ← hS']
          conv_lhs => rw [hq_decomp, h1, add_comm]
  · rintro ⟨S, rfl⟩ d
    let Slow := S.filter fun j ↦ j < d
    let Shigh := S.filter fun j ↦ d ≤ j
    have hsplit : ∑ j ∈ S, 3 ^ j = (∑ j ∈ Slow, 3 ^ j) + ∑ j ∈ Shigh, 3 ^ j := by
      have h := Finset.sum_filter_add_sum_filter_not S (fun j ↦ j < d) (fun j ↦ 3 ^ j)
      have hnot : S.filter (fun j ↦ ¬ j < d) = Shigh := by
        ext j; simp only [Finset.mem_filter, Shigh, not_lt]
      rw [hnot] at h; exact h.symm
    have hlow_lt : ∑ j ∈ Slow, 3 ^ j < 3 ^ d := by
      have hle1 : ∑ j ∈ Slow, 3 ^ j ≤ ∑ j ∈ Finset.range d, 3 ^ j :=
        Finset.sum_le_sum_of_subset fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      have hgeo := sum_pred_mul_pow_add_one 3 d (by omega)
      simp only [Nat.reduceSub] at hgeo
      have hle2 : ∑ j ∈ Finset.range d, 3 ^ j ≤ ∑ j ∈ Finset.range d, 2 * 3 ^ j :=
        Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (3 ^ j) (by decide)
      omega
    let Q := ∑ j ∈ Shigh, 3 ^ (j - d)
    have hhigh_eq : ∑ j ∈ Shigh, 3 ^ j = 3 ^ d * Q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_filter.mp hj).2]
    have hdiv : (∑ j ∈ S, 3 ^ j) / 3 ^ d = Q := by
      rw [hsplit, hhigh_eq, mul_comm (3 ^ d) Q,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlow_lt, zero_add]
    rw [hdiv]
    have hQ_split := Finset.sum_filter_add_sum_filter_not Shigh (fun j ↦ j = d)
      (fun j ↦ 3 ^ (j - d))
    have h1 : ∑ j ∈ Shigh.filter (fun j ↦ j = d), 3 ^ (j - d) ≤ 1 := by
      by_cases hd : d ∈ Shigh
      · have hfilt : Shigh.filter (fun j ↦ j = d) = {d} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨And.right, fun hj ↦ ⟨hj ▸ hd, hj⟩⟩
        rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero]
      · have hfilt : Shigh.filter (fun j ↦ j = d) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hj heq; exact hd (heq ▸ hj)
        rw [hfilt, Finset.sum_empty]; decide
    have h2 : 3 ∣ ∑ j ∈ Shigh.filter (fun j ↦ ¬ j = d), 3 ^ (j - d) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hdj : d ≤ j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have hne : j ≠ d := (Finset.mem_filter.mp hj).2
      exact dvd_pow_self 3 (by omega)
    rcases h2 with ⟨t, ht⟩
    have hQ_eq : Q = (∑ j ∈ Shigh.filter (fun j ↦ j = d), 3 ^ (j - d)) + 3 * t := by
      dsimp [Q]; rw [← hQ_split, ht]
    rw [hQ_eq, Nat.add_mul_mod_self_left]
    exact le_trans (Nat.mod_le _ 3) h1

/-- The Stanley sequence `IsStanleyNumber` contains no non-trivial 3-term arithmetic progression:
if `a + c = 2 * b` with `a, b, c` in the sequence, then `a = b ∧ b = c`. -/
theorem no_three_ap_of_isStanleyNumber {a b c : ℕ} (ha : IsStanleyNumber a)
    (hb : IsStanleyNumber b) (hc : IsStanleyNumber c) (hap : a + c = 2 * b) :
    a = b ∧ b = c := by
  suffices h : ∀ s a b c : ℕ, a + b + c = s → IsStanleyNumber a → IsStanleyNumber b →
      IsStanleyNumber c → a + c = 2 * b → a = b ∧ b = c from
    h (a + b + c) a b c rfl ha hb hc hap
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rintro a b c rfl ha hb hc hap
    rcases eq_or_ne (a + b + c) 0 with h0 | hpos
    · omega
    · have ha0 : a % 3 ≤ 1 := by simpa using ha 0
      have hb0 : b % 3 ≤ 1 := by simpa using hb 0
      have hc0 : c % 3 ≤ 1 := by simpa using hc 0
      have hmod : (a % 3 + c % 3) % 3 = (2 * (b % 3)) % 3 := by omega
      have hdigits : a % 3 = b % 3 ∧ c % 3 = b % 3 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha0 with h₁ | h₁ <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb0 with h₂ | h₂ <;>
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0 with h₃ | h₃ <;> omega
      have hlt : a / 3 + b / 3 + c / 3 < a + b + c := by omega
      have hstep := ih (a / 3 + b / 3 + c / 3) hlt (a / 3) (b / 3) (c / 3) rfl
        (isStanleyNumber_div_three ha) (isStanleyNumber_div_three hb)
        (isStanleyNumber_div_three hc) (by omega)
      omega

/-- Any integer `c` outside the Stanley sequence completes a nontrivial 3-term arithmetic
progression `a < b < c` with `a, b` in the Stanley sequence (proving the sequence is
lexicographically earliest 3-AP-free). -/
theorem exists_three_ap_of_not_isStanleyNumber {c : ℕ} (hc : ¬ IsStanleyNumber c) :
    ∃ a b : ℕ, a < b ∧ b < c ∧ IsStanleyNumber a ∧ IsStanleyNumber b ∧ a + c = 2 * b := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    have hc0 : c ≠ 0 := by rintro rfl; exact hc (fun _ ↦ by simp)
    by_cases hdiv : IsStanleyNumber (c / 3)
    · have hc_rem : ¬ c % 3 ≤ 1 := fun hle ↦
        hc ((Nat.div_add_mod c 3).symm ▸ isStanleyNumber_three_mul_add hdiv hle)
      have hrem2 : c % 3 = 2 := by omega
      refine ⟨3 * (c / 3), 3 * (c / 3) + 1, by omega, by omega, ?_, ?_, by omega⟩
      · simpa using isStanleyNumber_three_mul_add hdiv (show (0 : ℕ) ≤ 1 by decide)
      · exact isStanleyNumber_three_mul_add hdiv (by decide)
    · have hc3 : c / 3 < c := Nat.div_lt_self (Nat.pos_of_ne_zero hc0) (by decide)
      obtain ⟨a', b', hab, hbc, ha', hb', hap⟩ := ih (c / 3) hc3 hdiv
      by_cases hrem : c % 3 ≤ 1
      · refine ⟨3 * a' + c % 3, 3 * b' + c % 3, by omega, by omega,
          isStanleyNumber_three_mul_add ha' hrem,
          isStanleyNumber_three_mul_add hb' hrem, by omega⟩
      · have hrem2 : c % 3 = 2 := by omega
        refine ⟨3 * a', 3 * b' + 1, by omega, by omega, ?_,
          isStanleyNumber_three_mul_add hb' (by decide), by omega⟩
        simpa using isStanleyNumber_three_mul_add ha' (show (0 : ℕ) ≤ 1 by decide)

/-- Characterization of possible values of `desCount 3 n` via `IsStanleyNumber`:
`m = 2 * q` with `q < 3 ^ (n - 1)` and `IsStanleyNumber q`. -/
theorem mem_image_desCount_three_iff (n m : ℕ) :
    m ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image (desCount 3 n) ↔
      ∃ q < 3 ^ (n - 1), m = 2 * q ∧ IsStanleyNumber q := by
  rw [image_desCount_three n, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hS
    refine ⟨∑ j ∈ S, 3 ^ j.val, ?_, rfl, ?_⟩
    · have hlt : ∀ j ∈ S, j.val < n - 1 := fun j hj ↦ by
        have := (Finset.mem_filter.mp (hS hj)).2; omega
      let S' : Finset ℕ := S.image Fin.val
      have hsum_eq : ∑ j ∈ S, 3 ^ j.val = ∑ r ∈ S', 3 ^ r :=
        (Finset.sum_image fun a _ b _ h ↦ Fin.ext h).symm
      have hsub : S' ⊆ Finset.range (n - 1) := fun r hr ↦ by
        rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩; exact Finset.mem_range.mpr (hlt j hj)
      have hle1 : ∑ r ∈ S', 3 ^ r ≤ ∑ r ∈ Finset.range (n - 1), 3 ^ r :=
        Finset.sum_le_sum_of_subset hsub
      have hgeo := sum_pred_mul_pow_add_one 3 (n - 1) (by omega)
      simp only [Nat.reduceSub] at hgeo
      have hle2 : ∑ r ∈ Finset.range (n - 1), 3 ^ r ≤
          ∑ r ∈ Finset.range (n - 1), 2 * 3 ^ r :=
        Finset.sum_le_sum fun r _ ↦ Nat.le_mul_of_pos_left (3 ^ r) (by decide)
      omega
    · rw [isStanleyNumber_iff_exists_sum_pow_three]
      exact ⟨S.image Fin.val, (Finset.sum_image fun a _ b _ h ↦ Fin.ext h).symm⟩
  · rintro ⟨q, hq, rfl, hstan⟩
    rw [isStanleyNumber_iff_exists_sum_pow_three] at hstan
    rcases hstan with ⟨T, hT⟩
    have hT_lt : ∀ r ∈ T, r < n - 1 := fun r hr ↦ by
      by_contra hnot
      have hle_pow : 3 ^ (n - 1) ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
      have hle_sum : 3 ^ r ≤ ∑ j ∈ T, 3 ^ j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hr
      omega
    let S : Finset (Fin n) := T.attach.image fun r ↦ ⟨r.1, by have := hT_lt r.1 r.2; omega⟩
    refine ⟨S, Finset.mem_powerset.mpr fun j hj ↦ ?_, ?_⟩
    · simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hj
      rcases hj with ⟨r, hr, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := hT_lt r hr; omega⟩
    · congr 1
      rw [hT, Finset.sum_image]
      · refine Finset.sum_bij (fun r _ ↦ r.1) (fun r _ ↦ r.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun r hr ↦ ⟨⟨r, hr⟩, Finset.mem_attach T _, rfl⟩) (fun _ _ ↦ rfl)
      · intro r₁ _ r₂ _ h; exact Subtype.ext (congrArg Fin.val h)

/-- Base-`3` digit form of `mem_image_desCount_three_iff` (L534): `m` is an attainable descent
count for `k = 3` iff `m < 3 ^ (n - 1)` and every base-`3` digit of `m` is `0` or `2`. -/
theorem mem_image_desCount_three_iff_msbDigit (n m : ℕ) :
    m ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image (desCount 3 n) ↔
      ∃ hm : m < 3 ^ (n - 1),
        ∀ i : Fin (n - 1),
          (msbDigit 3 (n - 1) ⟨m, hm⟩ i).val = 0 ∨ (msbDigit 3 (n - 1) ⟨m, hm⟩ i).val = 2 := by
  rw [image_desCount_three n, Finset.mem_image]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hS
    have hS_lt : ∀ j ∈ S, j.val < n - 1 := fun j hj ↦ by
      have := (Finset.mem_filter.mp (hS hj)).2; omega
    let f : Fin (n - 1) → Fin 3 := fun i ↦
      if ⟨(Fin.rev i).val, Nat.lt_of_lt_of_le (Fin.rev i).isLt (Nat.sub_le n 1)⟩ ∈ S then
        ⟨2, by decide⟩
      else ⟨0, by decide⟩
    have hf_val : (msbDigitEquiv 3 (n - 1) f).val = 2 * ∑ j ∈ S, 3 ^ j.val := by
      rw [val_msbDigitEquiv, ← Equiv.sum_comp Fin.revPerm
        (fun i : Fin (n - 1) ↦ (f i).val * 3 ^ (n - 1 - 1 - i.val))]
      have hre : (∑ i : Fin (n - 1),
          (f (Fin.revPerm i)).val * 3 ^ (n - 1 - 1 - (Fin.revPerm i).val)) =
          ∑ i : Fin (n - 1),
            if (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n) ∈ S then
              2 * 3 ^ i.val
            else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hexp : n - 1 - 1 - (Fin.revPerm i).val = i.val := by
          simp only [Fin.revPerm_apply, Fin.val_rev]; omega
        have hmem_iff : (⟨(Fin.rev (Fin.revPerm i)).val,
            Nat.lt_of_lt_of_le (Fin.rev (Fin.revPerm i)).isLt (Nat.sub_le n 1)⟩ : Fin n) ∈ S ↔
            (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n) ∈ S := by
          have hfin : (⟨(Fin.rev (Fin.revPerm i)).val,
              Nat.lt_of_lt_of_le (Fin.rev (Fin.revPerm i)).isLt
                (Nat.sub_le n 1)⟩ : Fin n) =
              ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ := Fin.ext (by simp)
          rw [hfin]
        rw [hexp]
        change (if (⟨(Fin.rev (Fin.revPerm i)).val,
            Nat.lt_of_lt_of_le (Fin.rev (Fin.revPerm i)).isLt (Nat.sub_le n 1)⟩ : Fin n) ∈ S
            then (⟨2, by decide⟩ : Fin 3) else ⟨0, by decide⟩).val * 3 ^ i.val =
          if (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n) ∈ S then
            2 * 3 ^ i.val
          else 0
        by_cases hmem : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n) ∈ S
        · have hmem' : (⟨(Fin.rev (Fin.revPerm i)).val,
              Nat.lt_of_lt_of_le (Fin.rev (Fin.revPerm i)).isLt
                (Nat.sub_le n 1)⟩ : Fin n) ∈ S := hmem_iff.mpr hmem
          simp only [hmem, hmem', ↓reduceIte]
        · have hmem' : (⟨(Fin.rev (Fin.revPerm i)).val,
              Nat.lt_of_lt_of_le (Fin.rev (Fin.revPerm i)).isLt
                (Nat.sub_le n 1)⟩ : Fin n) ∉ S := fun h ↦ hmem (hmem_iff.mp h)
          simp only [hmem, hmem', ↓reduceIte]; simp
      rw [hre, ← Finset.sum_filter, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, hS_lt j hj⟩) ?_ ?_ ?_ ?_
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        convert hj
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin (n - 1) → ℕ) heq)
      · intro i hi
        have hmem := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩, hmem, Fin.ext rfl⟩
      · intro _ _; rfl
    have hm : 2 * ∑ j ∈ S, 3 ^ j.val < 3 ^ (n - 1) := by
      rw [← hf_val]; exact (msbDigitEquiv 3 (n - 1) f).isLt
    have hmsb : msbDigit 3 (n - 1) ⟨_, hm⟩ = f := by
      rw [msbDigit_eq_iff]; exact Fin.ext hf_val.symm
    refine ⟨hm, fun i ↦ ?_⟩
    rw [hmsb]; dsimp [f]; split_ifs <;> simp
  · rintro ⟨hm, hdig⟩
    let T : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i : Fin (n - 1) ↦ (msbDigit 3 (n - 1) ⟨m, hm⟩ i).val = 2
    let emb : Fin (n - 1) ↪ Fin n :=
      ⟨fun i ↦ ⟨(Fin.rev i).val, Nat.lt_of_lt_of_le (Fin.rev i).isLt (Nat.sub_le n 1)⟩,
        fun a b h ↦ Fin.rev_injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
    refine ⟨T.map emb, Finset.mem_powerset.mpr fun j hj ↦ ?_, ?_⟩
    · rcases Finset.mem_map.mp hj with ⟨i, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (Fin.rev i).val + 1 < n
      have := (Fin.rev i).isLt
      omega
    · have hm_val := val_eq_sum_msbDigit 3 (n - 1) ⟨m, hm⟩
      dsimp only at hm_val
      rw [Finset.mul_sum, Finset.sum_map]
      have hexp : ∀ i : Fin (n - 1), n - 1 - 1 - i.val = (Fin.rev i).val := fun i ↦ by
        rw [Fin.val_rev]; omega
      have hm_rev : m = ∑ i : Fin (n - 1),
          (msbDigit 3 (n - 1) ⟨m, hm⟩ i).val * 3 ^ (Fin.rev i).val := by
        conv_lhs => rw [hm_val]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hexp i]
      have hterm : ∀ i : Fin (n - 1),
          (msbDigit 3 (n - 1) ⟨m, hm⟩ i).val * 3 ^ (Fin.rev i).val =
            if i ∈ T then 2 * 3 ^ (Fin.rev i).val else 0 := fun i ↦ by
        rcases hdig i with h0 | h2
        · have hnot : i ∉ T := by simp [T, h0]
          simp [h0, hnot]
        · have hmem : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩
          simp [h2, hmem]
      rw [hm_rev, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin (n - 1) ↦ i ∈ T) = T := by
        ext i; simp
      rw [hfilt]
      rfl

/-- Counterexample to the literal "`≤ n` digits" wording in the `k = 3` Stanley-sequence example
(`sec:descents`, `L534–536`): for every `1 ≤ n`, `2 * 3 ^ (n - 1) < 3 ^ n` has an `n`-digit
base-`3` expansion using only digits `0` and `2`, yet does not occur as `desCount 3 n w` (e.g.,
`6 = (20)_3` is unattainable at `n = 2`). -/
theorem ex_desCount_three_n_digits_counterexample {n : ℕ} (hn : 1 ≤ n) :
    ∃ hm : 2 * 3 ^ (n - 1) < 3 ^ n,
      (∀ i : Fin n,
        (msbDigit 3 n ⟨2 * 3 ^ (n - 1), hm⟩ i).val = 0 ∨
          (msbDigit 3 n ⟨2 * 3 ^ (n - 1), hm⟩ i).val = 2) ∧
      2 * 3 ^ (n - 1) ∉ (Finset.univ : Finset (Equiv.Perm (Fin n))).image (desCount 3 n) ∧
      6 ∉ (Finset.univ : Finset (Equiv.Perm (Fin 2))).image (desCount 3 2) := by
  have hm : 2 * 3 ^ (n - 1) < 3 ^ n := by
    have hpow : 3 ^ n = 3 * 3 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hpos : 0 < 3 ^ (n - 1) := by positivity
    omega
  refine ⟨hm, fun i ↦ ?_, ?_, ?_⟩
  · let f : Fin n → Fin 3 := fun j ↦ if j.val = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩
    have hf : (msbDigitEquiv 3 n f).val = 2 * 3 ^ (n - 1) := by
      rw [val_msbDigitEquiv]
      let i0 : Fin n := ⟨0, hn⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have h0 : (f i0).val * 3 ^ (n - 1 - i0.val) = 2 * 3 ^ (n - 1) := by
        simp [f, i0]
      have hrest : ∑ j ∈ Finset.univ.erase i0, (f j).val * 3 ^ (n - 1 - j.val) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ i0 := (Finset.mem_erase.mp hj).1
        have hval : j.val ≠ 0 := fun h0' ↦ hne (Fin.ext h0')
        simp [f, hval]
      rw [h0, hrest, add_zero]
    have hmsb : msbDigit 3 n ⟨2 * 3 ^ (n - 1), hm⟩ = f := by
      rw [msbDigit_eq_iff]; exact Fin.ext hf.symm
    rw [hmsb]
    dsimp [f]
    split_ifs <;> simp
  · intro hmem
    rcases (mem_image_desCount_three_iff_msbDigit n _).mp hmem with ⟨hlt, _⟩
    have hpos : 0 < 3 ^ (n - 1) := by positivity
    omega
  · intro hmem
    rcases (mem_image_desCount_three_iff_msbDigit 2 6).mp hmem with ⟨hlt, _⟩
    norm_num at hlt

/-! ### 4b. Concrete Tables and Counterexamples in Section 5 -/

/-- Indicator vector of the reversal of `lehmerSupport w`: entry `i : Fin n` is `1` if
`Fin.rev i ∈ lehmerSupport w`, and `0` otherwise. -/
def revSupportVec {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  if Fin.rev i ∈ lehmerSupport w then 1 else 0

theorem revSupportVec_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    revSupportVec w = fun i : Fin n ↦ if Fin.rev i ∈ lehmerSupport w then 1 else 0 := by
  rfl

@[simp, grind =]
theorem revSupportVec_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    revSupportVec w i = if Fin.rev i ∈ lehmerSupport w then 1 else 0 := by
  rfl

private def expDigit2 (n : ℕ) (c : Fin (2 ^ n)) (i : Fin n) : Fin 2 :=
  ⟨(c.val / 2 ^ (n - 1 - i.val)) % 2, Nat.mod_lt _ (by decide)⟩

private lemma msbDigit_two_three (c : Fin 8) : msbDigit 2 3 c = expDigit2 3 c := by
  rw [msbDigit_eq_iff]
  apply Fin.ext
  rw [val_msbDigitEquiv]
  revert c
  decide

private lemma val_stablePerm_two_three (w : Equiv.Perm (Fin 3)) (c : Fin 8) :
    (stablePerm 2 3 w c).val =
      ∑ i : Fin 3, (expDigit2 3 c (w.symm i)).val * 2 ^ (2 - i.val) := by
  rw [val_eq_sum_msbDigit]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [msbDigit_stablePerm, msbDigit_two_three]

private lemma invCount_two_three (w : Equiv.Perm (Fin 3)) :
    invCount 2 3 w =
      (Finset.univ.filter fun p : Fin 8 × Fin 8 ↦
        p.1 < p.2 ∧
          (∑ i : Fin 3, (expDigit2 3 p.2 (w.symm i)).val * 2 ^ (2 - i.val)) <
            ∑ i : Fin 3, (expDigit2 3 p.1 (w.symm i)).val * 2 ^ (2 - i.val)).card := by
  rw [invCount_def, Finset.inversions_univ]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, val_stablePerm_two_three]

/-- **Table 1 (`tab:DecsentsInversions`, L538–557)**: exact Lehmer codes, reversed supports, stable
configurations $\mathcal{C}_{2,3,w}$, inversion counts, descent counts, and descent sets for all
six permutations of `Fin 3`. -/
theorem table_descents_inversions_two_three :
    let w123 : Equiv.Perm (Fin 3) := 1
    let w132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let w213 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let w231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let w312 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    let w321 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    (w123.lehmerCode = ![0, 0, 0] ∧ revSupportVec w123 = ![0, 0, 0] ∧
      List.ofFn (fun i : Fin 8 ↦ (stablePerm 2 3 w123 i).val) = [0, 1, 2, 3, 4, 5, 6, 7] ∧
      invCount 2 3 w123 = 0 ∧ desCount 2 3 w123 = 0 ∧
      paperDescentSet (stablePerm 2 3 w123) = ∅) ∧
    (w132.lehmerCode = ![0, 1, 0] ∧ revSupportVec w132 = ![0, 1, 0] ∧
      List.ofFn (fun i : Fin 8 ↦ (stablePerm 2 3 w132 i).val) = [0, 2, 1, 3, 4, 6, 5, 7] ∧
      invCount 2 3 w132 = 2 ∧ desCount 2 3 w132 = 2 ∧
      paperDescentSet (stablePerm 2 3 w132) = {2, 6}) ∧
    (w213.lehmerCode = ![1, 0, 0] ∧ revSupportVec w213 = ![0, 0, 1] ∧
      List.ofFn (fun i : Fin 8 ↦ (stablePerm 2 3 w213 i).val) = [0, 1, 4, 5, 2, 3, 6, 7] ∧
      invCount 2 3 w213 = 4 ∧ desCount 2 3 w213 = 1 ∧
      paperDescentSet (stablePerm 2 3 w213) = {4}) ∧
    (w231.lehmerCode = ![1, 1, 0] ∧ revSupportVec w231 = ![0, 1, 1] ∧
      List.ofFn (fun i : Fin 8 ↦ (stablePerm 2 3 w231 i).val) = [0, 4, 1, 5, 2, 6, 3, 7] ∧
      invCount 2 3 w231 = 6 ∧ desCount 2 3 w231 = 3 ∧
      paperDescentSet (stablePerm 2 3 w231) = {2, 4, 6}) ∧
    (w312.lehmerCode = ![2, 0, 0] ∧ revSupportVec w312 = ![0, 0, 1] ∧
      List.ofFn (fun i : Fin 8 ↦ (stablePerm 2 3 w312 i).val) = [0, 2, 4, 6, 1, 3, 5, 7] ∧
      invCount 2 3 w312 = 6 ∧ desCount 2 3 w312 = 1 ∧
      paperDescentSet (stablePerm 2 3 w312) = {4}) ∧
    (w321.lehmerCode = ![2, 1, 0] ∧ revSupportVec w321 = ![0, 1, 1] ∧
      List.ofFn (fun i : Fin 8 ↦ (stablePerm 2 3 w321 i).val) = [0, 4, 2, 6, 1, 5, 3, 7] ∧
      invCount 2 3 w321 = 8 ∧ desCount 2 3 w321 = 3 ∧
      paperDescentSet (stablePerm 2 3 w321) = {2, 4, 6}) := by
  dsimp only
  refine ⟨⟨by decide, ?_, ?_, ?_, ?_, ?_⟩, ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩, ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩, ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | (ext i; rw [revSupportVec_apply, lehmerSupport_def]; revert i; decide)
    | (simp only [val_stablePerm_two_three]; decide)
    | (rw [invCount_two_three]; decide)
    | (rw [desCount_eq_sum (by decide), lehmerSupport_def]; decide)
    | (rw [paperDescentSet_stablePerm (by decide), lehmerSupport_def]; decide)

/-- **Example (L560–562)**: for `k = 2, n = 4`, `1324` has `2` descents and `8` inversions,
whereas `3124` has `1` descent and `24` inversions, showing fewer descents need not imply fewer
inversions. -/
theorem ex_descents_vs_inversions_four :
    let w1324 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let w3124 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 2
    w1324.lehmerCode = ![0, 1, 0, 0] ∧
      w3124.lehmerCode = ![2, 0, 0, 0] ∧
      desCount 2 4 w1324 = 2 ∧ invCount 2 4 w1324 = 8 ∧
      desCount 2 4 w3124 = 1 ∧ invCount 2 4 w3124 = 24 ∧
      desCount 2 4 w3124 < desCount 2 4 w1324 ∧
      invCount 2 4 w1324 < invCount 2 4 w3124 := by
  dsimp only
  have hc1 : (Equiv.swap (1 : Fin 4) 2).lehmerCode = ![0, 1, 0, 0] := by decide
  have hc2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 2).lehmerCode = ![2, 0, 0, 0] := by decide
  have hd1 : desCount 2 4 (Equiv.swap (1 : Fin 4) 2) = 2 := by
    rw [desCount_eq_sum (by decide), lehmerSupport_def]; decide
  have hi1 : invCount 2 4 (Equiv.swap (1 : Fin 4) 2) = 8 := by
    have h4 := four_mul_invCount_eq (by decide : 2 ≤ 2) 4 (Equiv.swap (1 : Fin 4) 2)
    rw [hc1, Fin.sum_univ_four] at h4
    norm_num at h4
    omega
  have hd2 : desCount 2 4 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 2) = 1 := by
    rw [desCount_eq_sum (by decide), lehmerSupport_def]; decide
  have hi2 : invCount 2 4 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 2) = 24 := by
    have h4 := four_mul_invCount_eq (by decide : 2 ≤ 2) 4
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 2)
    rw [hc2, Fin.sum_univ_four] at h4
    norm_num at h4
    omega
  exact ⟨hc1, hc2, hd1, hi1, hd2, hi2, by omega, by omega⟩

/-- **Example (`ex:Permutations`, L566–568)**: permutations `34125` and `14523` (`Fin 5`) have
Lehmer codes `22000` and `02200`, supports `{0, 1}` and `{1, 2}`, and for every `2 ≤ k`,
`desCount k 5 (34125) = (k - 1) + (k - 1) * k < (k - 1) * k + (k - 1) * k ^ 2 =
desCount k 5 (14523)` (with `13425` having the same support and descent count). -/
theorem ex_permutations_five :
    let w34125 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3
    let w14523 : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 2 4
    let w13425 : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3
    w34125.lehmerCode = ![2, 2, 0, 0, 0] ∧
      w14523.lehmerCode = ![0, 2, 2, 0, 0] ∧
      lehmerSupport w34125 = {0, 1} ∧
      lehmerSupport w14523 = {1, 2} ∧
      lehmerSupport w13425 = {1, 2} ∧
      toLex (fun i : Fin 5 ↦ if i ∈ lehmerSupport w14523 then (1 : ℕ) else 0) <
        toLex (fun i : Fin 5 ↦ if i ∈ lehmerSupport w34125 then (1 : ℕ) else 0) ∧
      ∀ k : ℕ, 2 ≤ k →
        desCount k 5 w34125 = (k - 1) + (k - 1) * k ∧
        desCount k 5 w14523 = (k - 1) * k + (k - 1) * k ^ 2 ∧
        desCount k 5 w13425 = (k - 1) * k + (k - 1) * k ^ 2 ∧
        desCount k 5 w34125 < desCount k 5 w14523 := by
  dsimp only
  have hs1 : lehmerSupport (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3) = {0, 1} := by
    rw [lehmerSupport_def]; decide
  have hs2 : lehmerSupport (Equiv.swap (1 : Fin 5) 3 * Equiv.swap 2 4) = {1, 2} := by
    rw [lehmerSupport_def]; decide
  have hs3 : lehmerSupport (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3) = {1, 2} := by
    rw [lehmerSupport_def]; decide
  have hlex :
      toLex (fun i : Fin 5 ↦
          if i ∈ lehmerSupport (Equiv.swap (1 : Fin 5) 3 * Equiv.swap 2 4)
            then (1 : ℕ) else 0) <
        toLex (fun i : Fin 5 ↦
          if i ∈ lehmerSupport (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3)
            then (1 : ℕ) else 0) := by
    rw [hs1, hs2]
    refine ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by decide⟩
  refine ⟨by decide, by decide, hs1, hs2, hs3, hlex, fun k hk ↦ ?_⟩
  have hd1 : desCount k 5 (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3) =
      (k - 1) + (k - 1) * k := by
    rw [desCount_eq_sum hk, hs1, Finset.sum_pair (by decide)]; simp
  have hd2 : desCount k 5 (Equiv.swap (1 : Fin 5) 3 * Equiv.swap 2 4) =
      (k - 1) * k + (k - 1) * k ^ 2 := by
    rw [desCount_eq_sum hk, hs2, Finset.sum_pair (by decide)]; simp
  have hd3 : desCount k 5 (Equiv.swap (1 : Fin 5) 2 * Equiv.swap 2 3) =
      (k - 1) * k + (k - 1) * k ^ 2 := by
    rw [desCount_eq_sum hk, hs3, Finset.sum_pair (by decide)]; simp
  have hk1 : 1 ≤ k - 1 := by omega
  have hpow : 1 < k ^ 2 := one_lt_pow₀ (by omega) (by decide)
  have hmul : (k - 1) * 1 < (k - 1) * k ^ 2 := Nat.mul_lt_mul_of_pos_left hpow hk1
  exact ⟨hd1, hd2, hd3, by omega⟩

end DescentNumbers

/-! ### 5. Reversed-Support Lexicographic Order -/

section ReversedSupportLex

/-- Sharp equivalence form of the Section 5 reversed-support theorem (L572–578): for `2 ≤ k`,
`desCount k n w' < desCount k n w` holds if and only if `toLex (revSupportVec w')` is
lexicographically earlier than `toLex (revSupportVec w)`. -/
theorem desCount_lt_iff_lex_revSupportVec {k n : ℕ} (hk : 2 ≤ k)
    (w w' : Equiv.Perm (Fin n)) :
    desCount k n w' < desCount k n w ↔
      toLex (revSupportVec w') < toLex (revSupportVec w) := by
  let dig (u : Equiv.Perm (Fin n)) : Fin n → Fin k := fun i ↦
    ⟨revSupportVec u i, by rw [revSupportVec_apply]; split_ifs <;> omega⟩
  have hval : ∀ u : Equiv.Perm (Fin n),
      desCount k n u = (k - 1) * (msbDigitEquiv k n (dig u)).val := by
    intro u
    rw [desCount_eq_sum hk u, val_msbDigitEquiv, ← Finset.mul_sum]
    congr 1
    rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin n ↦ (dig u j).val * k ^ (n - 1 - j.val))]
    have hre : (∑ i : Fin n, (dig u (Fin.revPerm i)).val * k ^ (n - 1 - (Fin.revPerm i).val)) =
        ∑ i : Fin n, if i ∈ lehmerSupport u then k ^ i.val else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hexp : n - 1 - (Fin.revPerm i).val = i.val := by
        simp only [Fin.revPerm_apply, Fin.val_rev]; omega
      rw [hexp]
      dsimp [dig]
      rw [revSupportVec_apply, Fin.revPerm_apply, Fin.rev_rev]
      split_ifs <;> simp
    rw [hre, ← Finset.sum_filter]
    congr 1; ext i; simp
  have hk_pos : 0 < k - 1 := by omega
  rw [hval w', hval w, Nat.mul_lt_mul_left hk_pos]
  change msbDigitEquiv k n (dig w') < msbDigitEquiv k n (dig w) ↔
    toLex (revSupportVec w') < toLex (revSupportVec w)
  rw [msbDigitEquiv_lt_iff]
  constructor
  · rintro ⟨i, hpref, hlt⟩
    exact ⟨i, fun j hj ↦ congrArg Fin.val (hpref j hj), hlt⟩
  · rintro ⟨i, hpref, hlt⟩
    exact ⟨i, fun j hj ↦ Fin.ext (hpref j hj), hlt⟩

/-- **Theorem (L572–574)**: if `desCount k n w' < desCount k n w`, then
`toLex (revSupportVec w') < toLex (revSupportVec w)`. -/
theorem desCount_lt_lex_revSupportVec {k n : ℕ} (hk : 2 ≤ k)
    (w w' : Equiv.Perm (Fin n)) (hlt : desCount k n w' < desCount k n w) :
    toLex (revSupportVec w') < toLex (revSupportVec w) :=
  (desCount_lt_iff_lex_revSupportVec hk w w').mp hlt

/-- **Example (L580–582)**: for `34125` and `14523`, the reversed support vectors are `00011` and
`00110`, matching the descent-count order `desCount k 5 (34125) < desCount k 5 (14523)`. -/
theorem ex_revSupportVec_five :
    let w34125 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 1 3
    let w14523 : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 2 4
    revSupportVec w34125 = ![0, 0, 0, 1, 1] ∧
      revSupportVec w14523 = ![0, 0, 1, 1, 0] ∧
      toLex (revSupportVec w34125) < toLex (revSupportVec w14523) ∧
      ∀ k : ℕ, 2 ≤ k → desCount k 5 w34125 < desCount k 5 w14523 := by
  dsimp only
  have h1 : revSupportVec (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3) = ![0, 0, 0, 1, 1] := by
    ext i; rw [revSupportVec_apply, lehmerSupport_def]; revert i; decide
  have h2 : revSupportVec (Equiv.swap (1 : Fin 5) 3 * Equiv.swap 2 4) = ![0, 0, 1, 1, 0] := by
    ext i; rw [revSupportVec_apply, lehmerSupport_def]; revert i; decide
  have hlex : toLex (revSupportVec (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3)) <
      toLex (revSupportVec (Equiv.swap (1 : Fin 5) 3 * Equiv.swap 2 4)) := by
    rw [h1, h2]
    refine ⟨2, fun j hj ↦ ?_, by decide⟩
    fin_cases j <;> simp at hj <;> decide
  exact ⟨h1, h2, hlex, fun k hk ↦ (desCount_lt_iff_lex_revSupportVec hk _ _).mpr hlex⟩

end ReversedSupportLex

end Papers.arxiv_2503_09577
