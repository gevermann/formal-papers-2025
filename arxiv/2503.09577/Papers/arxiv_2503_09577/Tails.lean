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
public import Papers.arxiv_2503_09577.Descents
public import Papers.arxiv_2503_09577.Inversions

import Mathlib.Tactic

/-!
# Extremal Permutations and Tail Bounds for Descents and Inversions

Formalization of the extremal-value remarks and Section 6 (`sec:TailsExamples`, L585–635) of
`Inagaki_Khovanova_Luo_dmtcs-episciences.tex` (`arXiv:2503.09577`):

1. **Unique minimum and permutations ending in `1`**: `desCount_eq_zero_iff` and
   `invCount_eq_zero_iff` characterize zero descents and zero inversions by the identity
   permutation; `desCount_le_max`, `desCount_eq_max_iff`, and `card_perm_last_zero` show that the
   maximum descent count $k^{n-1} - 1$ is attained precisely by the $(n - 1)!$ permutations ending
   in `0` (1-indexed `1`).
2. **Valley permutations**: `IsValleyPerm`, `lehmerCode_of_isValleyPerm_lt`,
   `lehmerCode_of_isValleyPerm_ge`, `desCount_of_isValleyPerm`, and
   `invCount_of_isValleyPerm_rat`.
3. **Increasing tail bound and tightness (`prop:IncreasingTail`)**:
   `desCount_le_of_increasingTail`, `invCount_le_of_increasingTail`, and the tight extremal family
   `valleyTightPerm` (`desCount_valleyTightPerm`, `invCount_valleyTightPerm`).
4. **Decreasing tail bound and tightness (`prop:DecreasingTail`)**:
   `le_desCount_of_decreasingTail`, `le_four_mul_invCount_of_decreasingTail`,
   `le_invCount_of_decreasingTail_rat`, and the tight extremal family `decTailTightPerm`
   (`desCount_decTailTightPerm`, `four_mul_invCount_decTailTightPerm`,
   `invCount_decTailTightPerm_rat`).

## Main declarations

- `desCount_eq_zero_iff`, `invCount_eq_zero_iff`, `desCount_le_max`, `desCount_eq_max_iff`,
  `card_perm_last_zero`
- `IsValleyPerm`, `apply_eq_zero_of_isValleyPerm`, `lehmerCode_of_isValleyPerm_lt`,
  `val_le_of_isValleyPerm_lt`, `lehmerCode_of_isValleyPerm_ge`, `desCount_of_isValleyPerm`,
  `invCount_of_isValleyPerm_rat`
- `desCount_le_of_increasingTail`, `invCount_le_of_increasingTail`, `valleyTightPerm`,
  `isValleyPerm_valleyTightPerm`, `desCount_valleyTightPerm`, `invCount_valleyTightPerm`
- `le_desCount_of_decreasingTail`, `le_four_mul_invCount_of_decreasingTail`,
  `le_invCount_of_decreasingTail_rat`, `decTailTightPerm`, `desCount_decTailTightPerm`,
  `four_mul_invCount_decTailTightPerm`, `invCount_decTailTightPerm_rat`,
  `ex_tails_tightness_typo_counterexamples`

## Source correspondence

- `Inagaki_Khovanova_Luo_dmtcs-episciences.tex`
  (`arXiv:2503.09577`):
  - `\label{sec:TailsExamples}` (L588): `desCount_eq_zero_iff`, `invCount_eq_zero_iff`,
    `desCount_le_max`, `desCount_eq_max_iff`, `card_perm_last_zero`.
  - Valley example (L592–594): `IsValleyPerm`, `lehmerCode_of_isValleyPerm_lt`,
    `lehmerCode_of_isValleyPerm_ge`, `desCount_of_isValleyPerm`, `invCount_of_isValleyPerm_rat`.
  - `\label{prop:IncreasingTail}` & tightness example (L598–617):
    `desCount_le_of_increasingTail`, `invCount_le_of_increasingTail`, `valleyTightPerm`,
    `desCount_valleyTightPerm`, `invCount_valleyTightPerm`.
  - `\label{prop:DecreasingTail}` & tightness example (L620–634):
    `le_desCount_of_decreasingTail`, `le_four_mul_invCount_of_decreasingTail`,
    `le_invCount_of_decreasingTail_rat`, `decTailTightPerm`, `desCount_decTailTightPerm`,
    `four_mul_invCount_decTailTightPerm`, `invCount_decTailTightPerm_rat`,
    `ex_tails_tightness_typo_counterexamples`.

## Formalization Notes

- Discrepancies in the `sec:TailsExamples` tightness examples
  (`Inagaki_Khovanova_Luo_dmtcs-episciences.tex:615–616, 633`): `L633` literally writes
  $\mathrm{supp}(c_w) = \{i_0, \dots, n\}$ (omitting the upper bound $< n$), and both `L616` and
  `L633` write the summand exponent $k^{k-1}$ instead of $k^{i-1}$. Refuted by
  `ex_tails_tightness_typo_counterexamples` and repaired in `desCount_valleyTightPerm`,
  `lehmerSupport_decTailTightPerm`, and `desCount_decTailTightPerm`
  (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2503_09577

/-! ### 1. Unique Minimum and Permutations Ending in `1` -/

section MinimumAndMaximum

/-- For `2 ≤ k`, `desCount k n w = 0` if and only if `w = 1`. -/
theorem desCount_eq_zero_iff {k n : ℕ} (hk : 2 ≤ k) (w : Equiv.Perm (Fin n)) :
    desCount k n w = 0 ↔ w = 1 := by
  rw [desCount_eq_sum hk w, Finset.sum_eq_zero_iff]
  have hpos : ∀ j : Fin n, 0 < (k - 1) * k ^ j.val := fun j ↦
    Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  constructor
  · intro h
    rw [← Equiv.Perm.lehmerCode_eq_zero_iff]
    intro i
    by_contra hi
    have hmem : i ∈ lehmerSupport w := (mem_lehmerSupport_iff w i).mpr (Nat.pos_of_ne_zero hi)
    have h0 := h i hmem
    have := hpos i
    omega
  · rintro rfl j hj
    simp [mem_lehmerSupport_iff] at hj

/-- For `2 ≤ k`, `invCount k n w = 0` if and only if `w = 1`. -/
theorem invCount_eq_zero_iff {k n : ℕ} (hk : 2 ≤ k) (w : Equiv.Perm (Fin n)) :
    invCount k n w = 0 ↔ w = 1 := by
  constructor
  · intro h
    have h4 := four_mul_invCount_eq hk n w
    rw [h, mul_zero] at h4
    have hkpos : 0 < k ^ n * (k - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hsum :
        (∑ i : Fin n, (k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - w.lehmerCode i))) = 0 := by
      by_contra hne
      have hpos := Nat.mul_pos hkpos (Nat.pos_of_ne_zero hne)
      omega
    rw [Finset.sum_eq_zero_iff] at hsum
    rw [← Equiv.Perm.lehmerCode_eq_zero_iff]
    intro i
    have h0 := hsum i (Finset.mem_univ i)
    by_contra hne
    have hlt_c := w.lehmerCode_lt i
    have hlt_exp : n - 1 - i.val - w.lehmerCode i < n - 1 - i.val := by omega
    have hlt_pow : k ^ (n - 1 - i.val - w.lehmerCode i) < k ^ (n - 1 - i.val) :=
      Nat.pow_lt_pow_right (by omega) hlt_exp
    omega
  · rintro rfl
    exact invCount_one k n

private lemma sum_pred_mul_pow_add_one (k r : ℕ) (hk : 1 ≤ k) :
    (∑ m ∈ Finset.range r, (k - 1) * k ^ m) + 1 = k ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hmul : (k - 1) * k ^ r + k ^ r = k * k ^ r := by
      calc
        (k - 1) * k ^ r + k ^ r = (k - 1 + 1) * k ^ r := (add_one_mul _ _).symm
        _ = k * k ^ r := by rw [Nat.sub_add_cancel hk]
    omega

private lemma sum_filter_lt_sub_one {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - 1), (k - 1) * k ^ j.val) =
      k ^ (n - 1) - 1 := by
  have hbij :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - 1), (k - 1) * k ^ j.val) =
        ∑ m ∈ Finset.range (n - 1), (k - 1) * k ^ m := by
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro m hm
      have hm' : m < n - 1 := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    · intro _ _; rfl
  have hgeo := sum_pred_mul_pow_add_one k (n - 1) hk
  omega

private lemma lehmerSupport_subset_filter_lt_sub_one {n : ℕ} (w : Equiv.Perm (Fin n)) :
    lehmerSupport w ⊆ Finset.univ.filter fun j : Fin n ↦ j.val < n - 1 := by
  intro j hj
  have hlt := val_add_one_lt_of_mem_lehmerSupport hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩

/-- Upper bound on the descent count: for `2 ≤ k`, `desCount k n w ≤ k ^ (n - 1) - 1`. -/
theorem desCount_le_max {k n : ℕ} (hk : 2 ≤ k) (w : Equiv.Perm (Fin n)) :
    desCount k n w ≤ k ^ (n - 1) - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(desCount_eq_zero_iff hk w).mpr (Subsingleton.elim w 1)]
    simp
  · rw [desCount_eq_sum hk w, ← sum_filter_lt_sub_one (by omega) hn]
    exact Finset.sum_le_sum_of_subset (lehmerSupport_subset_filter_lt_sub_one w)

/-- For `2 ≤ k` and `1 ≤ n`, `desCount k n w` attains its maximum `k ^ (n - 1) - 1` if and only
if `w` ends in `0` (1-indexed `1`), i.e., `w ⟨n - 1, _⟩ = ⟨0, _⟩`. -/
theorem desCount_eq_max_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) (w : Equiv.Perm (Fin n)) :
    desCount k n w = k ^ (n - 1) - 1 ↔ w ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  let S₀ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < n - 1
  have hsub : lehmerSupport w ⊆ S₀ := lehmerSupport_subset_filter_lt_sub_one w
  have hS₀ : ∑ j ∈ S₀, (k - 1) * k ^ j.val = k ^ (n - 1) - 1 :=
    sum_filter_lt_sub_one (by omega) hn
  have hsum_iff : desCount k n w = k ^ (n - 1) - 1 ↔ lehmerSupport w = S₀ := by
    rw [desCount_eq_sum hk w, ← hS₀, ← Finset.sum_sdiff hsub]
    constructor
    · intro heq
      have hrem : ∑ j ∈ S₀ \ lehmerSupport w, (k - 1) * k ^ j.val = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at hrem
      have hempty : S₀ \ lehmerSupport w = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have h0 := hrem j hj
        have hpos : 0 < (k - 1) * k ^ j.val := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
        omega
      rw [Finset.sdiff_eq_empty_iff_subset] at hempty
      exact Finset.Subset.antisymm hsub hempty
    · intro heq
      rw [heq, Finset.sdiff_self, Finset.sum_empty, zero_add]
  rw [hsum_iff]
  constructor
  · intro hsupp
    let i₀ : Fin n := w.symm ⟨0, by omega⟩
    have hi₀_ge : n - 1 ≤ i₀.val := by
      by_contra hlt
      have hlt' : i₀.val < n - 1 := not_le.mp hlt
      have himem : i₀ ∈ lehmerSupport w := by
        rw [hsupp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩
      obtain ⟨j, _, hj⟩ := (mem_lehmerSupport_iff_exists_lt w i₀).mp himem
      have hwi₀ : w i₀ = ⟨0, by omega⟩ := w.apply_symm_apply _
      rw [hwi₀, Fin.lt_def] at hj
      dsimp only at hj
      omega
    have hi₀_eq : i₀ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
    rw [← hi₀_eq]
    exact w.apply_symm_apply ⟨0, by omega⟩
  · intro hw
    refine Finset.Subset.antisymm hsub fun j hj ↦ ?_
    have hj_lt : j.val < n - 1 := (Finset.mem_filter.mp hj).2
    rw [mem_lehmerSupport_iff_exists_lt]
    refine ⟨⟨n - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
    rw [hw, Fin.lt_def]
    dsimp only
    have hne : w j ≠ ⟨0, by omega⟩ := fun h0 ↦ by
      have heq := congrArg Fin.val (w.injective (h0.trans hw.symm))
      dsimp at heq
      omega
    exact Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv)

private def liftLastZero {m : ℕ} (u : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun i := if h : i.val < m then (u ⟨i.val, h⟩).succ else 0
  invFun x :=
    Fin.cases ⟨m, Nat.lt_succ_self m⟩
      (fun j ↦ ⟨(u.symm j).val, Nat.lt_succ_of_lt (u.symm j).isLt⟩) x
  left_inv i := by
    dsimp only
    by_cases h : i.val < m
    · rw [dite_eq_left h, Fin.cases_succ]
      ext; simp
    · rw [dite_eq_right h, Fin.cases_zero]
      ext; dsimp; omega
  right_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro j
      have hlt : (u.symm j).val < m := (u.symm j).isLt
      simp [hlt]

/-- For `1 ≤ n`, there are `(n - 1)!` permutations `w : Equiv.Perm (Fin n)` ending in `0`
(1-indexed `1`), i.e., `w ⟨n - 1, _⟩ = ⟨0, _⟩`. -/
theorem card_perm_last_zero {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦
        w ⟨n - 1, by omega⟩ = ⟨0, by omega⟩).card =
      (n - 1).factorial := by
  rcases n with _ | m
  · omega
  · simp only [Nat.add_sub_cancel]
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = m.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [← hcard]
    symm
    refine Finset.card_bij (fun u _ ↦ liftLastZero u) ?_ ?_ ?_
    · intro u _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change liftLastZero u ⟨m, Nat.lt_succ_self m⟩ = 0
      simp [liftLastZero]
    · intro u₁ _ u₂ _ heq
      ext j
      have hj := congrFun (congrArg DFunLike.coe heq) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      simp only [liftLastZero, Equiv.coe_fn_mk, j.isLt, ↓reduceDIte] at hj
      exact congrArg Fin.val (Fin.succ_injective _ hj)
    · intro w hw
      have hw0 : w ⟨m, Nat.lt_succ_self m⟩ = 0 := (Finset.mem_filter.mp hw).2
      have hne0 : ∀ j : Fin m, w j.castSucc ≠ 0 := fun j hj ↦ by
        have := congrArg Fin.val (w.injective (hj.trans hw0.symm))
        simp at this
        omega
      have hsymm_lt : ∀ y : Fin m, (w.symm y.succ).val < m := fun y ↦ by
        have hne : w.symm y.succ ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h ↦ by
          have hy := congrArg w h
          rw [w.apply_symm_apply, hw0] at hy
          exact Fin.succ_ne_zero y hy
        have hval : (w.symm y.succ).val ≠ m := fun hv ↦ hne (Fin.ext hv)
        have := (w.symm y.succ).isLt
        omega
      let u : Equiv.Perm (Fin m) :=
        { toFun := fun j ↦ (w j.castSucc).pred (hne0 j)
          invFun := fun y ↦ ⟨(w.symm y.succ).val, hsymm_lt y⟩
          left_inv := fun j ↦ by
            apply Fin.ext
            simp only [Fin.succ_pred, Equiv.symm_apply_apply, Fin.val_castSucc]
          right_inv := fun y ↦ by
            apply Fin.ext
            have hfin : (⟨(w.symm y.succ).val, Nat.lt_succ_of_lt (hsymm_lt y)⟩ : Fin (m + 1)) =
                w.symm y.succ := Fin.ext rfl
            change ((w ⟨(w.symm y.succ).val, Nat.lt_succ_of_lt (hsymm_lt y)⟩).pred _).val = y.val
            simp [hfin] }
      refine ⟨u, Finset.mem_univ u, ?_⟩
      ext i
      by_cases hi : i.val < m
      · simp only [liftLastZero, Equiv.coe_fn_mk, hi, ↓reduceDIte, u]
        have hfin : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
        simp [hfin]
      · have := i.isLt
        have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        simp [liftLastZero, him, hw0]

end MinimumAndMaximum

/-! ### 2. Valley Permutations (`sec:TailsExamples`, L592–594) -/

section ValleyPermutations

/-- A permutation `w : Equiv.Perm (Fin n)` is a *valley permutation* with global minimum at
`i₀ : Fin n` when `w` is strictly decreasing up to `i₀` and strictly increasing from `i₀` onward.
-/
def IsValleyPerm {n : ℕ} (w : Equiv.Perm (Fin n)) (i₀ : Fin n) : Prop :=
  (∀ i j : Fin n, i < j → j ≤ i₀ → w j < w i) ∧
    (∀ i j : Fin n, i₀ ≤ i → i < j → w i < w j)

theorem isValleyPerm_def {n : ℕ} (w : Equiv.Perm (Fin n)) (i₀ : Fin n) :
    IsValleyPerm w i₀ ↔
      (∀ i j : Fin n, i < j → j ≤ i₀ → w j < w i) ∧
        (∀ i j : Fin n, i₀ ≤ i → i < j → w i < w j) := by
  rfl

@[simp, grind =]
theorem isValleyPerm_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (i₀ : Fin n) :
    IsValleyPerm w i₀ ↔
      (∀ i j : Fin n, i < j → j ≤ i₀ → w j < w i) ∧
        (∀ i j : Fin n, i₀ ≤ i → i < j → w i < w j) := by
  rfl

/-- A valley permutation with minimum at `i₀` satisfies `(w i₀).val = 0`
(`w i₀ = ⟨0, _⟩`). -/
theorem apply_eq_zero_of_isValleyPerm {n : ℕ} {w : Equiv.Perm (Fin n)} {i₀ : Fin n}
    (hw : IsValleyPerm w i₀) : w i₀ = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt⟩ := by
  have hmin : ∀ j : Fin n, w i₀ ≤ w j := fun j ↦ by
    rcases lt_trichotomy j i₀ with hj | rfl | hj
    · exact (hw.1 j i₀ hj le_rfl).le
    · exact le_rfl
    · exact (hw.2 i₀ j le_rfl hj).le
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have h0 := hmin (w.symm ⟨0, hpos⟩)
  rw [w.apply_symm_apply] at h0
  exact Fin.ext (Nat.eq_zero_of_le_zero h0)

/-- For a valley permutation `w` with minimum at `i₀`, each Lehmer code entry before `i₀` equals
`(w i).val` (corresponding to `w_i - 1` in 1-indexed notation). -/
theorem lehmerCode_of_isValleyPerm_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {i₀ : Fin n}
    (hw : IsValleyPerm w i₀) {i : Fin n} (hi : i < i₀) : w.lehmerCode i = (w i).val := by
  rw [Equiv.Perm.lehmerCode_def]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ i < j ∧ w j < w i) =
      Finset.univ.filter fun j : Fin n ↦ w j < w i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hwj
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hji
    · exact lt_irrefl _ hwj
    · exact lt_asymm hwj (hw.1 j i hji hi.le)
  rw [hfilt]
  have hbij : (Finset.univ.filter fun j : Fin n ↦ w j < w i).card =
      (Finset.Iio (w i)).card := by
    refine Finset.card_bij (fun j _ ↦ w j) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ heq
      exact w.injective heq
    · intro x hx
      refine ⟨w.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, w.apply_symm_apply x⟩
      simpa using Finset.mem_Iio.mp hx
  rw [hbij, Fin.card_Iio]

/-- For a valley permutation `w` with minimum at `i₀` and `i < i₀`, `(w i).val ≤ n - 1 - i.val`.
-/
theorem val_le_of_isValleyPerm_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {i₀ : Fin n}
    (hw : IsValleyPerm w i₀) {i : Fin n} (hi : i < i₀) : (w i).val ≤ n - 1 - i.val := by
  have hlt := w.lehmerCode_lt i
  rw [lehmerCode_of_isValleyPerm_lt hw hi] at hlt
  omega

/-- For a valley permutation `w` with minimum at `i₀`, every Lehmer code entry at or after `i₀`
is `0`. -/
theorem lehmerCode_of_isValleyPerm_ge {n : ℕ} {w : Equiv.Perm (Fin n)} {i₀ : Fin n}
    (hw : IsValleyPerm w i₀) {i : Fin n} (hi : i₀ ≤ i) : w.lehmerCode i = 0 :=
  (lehmerCode_eq_zero_iff_forall_lt w i).mpr fun j hij ↦ hw.2 i j hi hij

/-- The Lehmer support of a valley permutation with minimum at `i₀` is `{i : Fin n | i < i₀}`. -/
theorem lehmerSupport_of_isValleyPerm {n : ℕ} {w : Equiv.Perm (Fin n)} {i₀ : Fin n}
    (hw : IsValleyPerm w i₀) : lehmerSupport w = Finset.univ.filter (· < i₀) := by
  ext i
  simp only [mem_lehmerSupport_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi
    by_contra hnot
    rw [lehmerCode_of_isValleyPerm_ge hw (not_lt.mp hnot)] at hi
    omega
  · intro hi
    rw [lehmerCode_of_isValleyPerm_lt hw hi]
    have h0 := apply_eq_zero_of_isValleyPerm hw
    have hlt := hw.1 i i₀ hi le_rfl
    rw [h0] at hlt
    exact hlt

/-- Descent count formula for a valley permutation (`sec:TailsExamples`, L593):
`desCount k n w = ∑ i ∈ Finset.univ.filter (· < i₀), (k - 1) * k ^ i.val`. -/
theorem desCount_of_isValleyPerm {k n : ℕ} (hk : 2 ≤ k) {w : Equiv.Perm (Fin n)} {i₀ : Fin n}
    (hw : IsValleyPerm w i₀) :
    desCount k n w = ∑ i ∈ Finset.univ.filter (· < i₀), (k - 1) * k ^ i.val := by
  rw [desCount_eq_sum hk w, lehmerSupport_of_isValleyPerm hw]

/-- Rational inversion count formula for a valley permutation (`sec:TailsExamples`, L593). -/
theorem invCount_of_isValleyPerm_rat {k n : ℕ} (hk : 2 ≤ k) {w : Equiv.Perm (Fin n)}
    {i₀ : Fin n} (hw : IsValleyPerm w i₀) :
    (invCount k n w : ℚ) =
      (k : ℚ) ^ n * ((k : ℚ) - 1) / 4 *
        ∑ i ∈ Finset.univ.filter (· < i₀),
          ((k : ℚ) ^ (n - 1 - i.val) - (k : ℚ) ^ (n - 1 - i.val - (w i).val)) := by
  rw [invCount_eq_rat hk n w]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i < i₀)
    (fun i : Fin n ↦
      (k : ℚ) ^ (n - 1 - i.val) - (k : ℚ) ^ (n - 1 - i.val - w.lehmerCode i))
  have hge :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i < i₀),
        ((k : ℚ) ^ (n - 1 - i.val) - (k : ℚ) ^ (n - 1 - i.val - w.lehmerCode i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hle : i₀ ≤ i := not_lt.mp (Finset.mem_filter.mp hi).2
    rw [lehmerCode_of_isValleyPerm_ge hw hle, Nat.sub_zero, sub_self]
  have hlt :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < i₀),
        ((k : ℚ) ^ (n - 1 - i.val) - (k : ℚ) ^ (n - 1 - i.val - w.lehmerCode i))) =
      ∑ i ∈ Finset.univ.filter (· < i₀),
        ((k : ℚ) ^ (n - 1 - i.val) - (k : ℚ) ^ (n - 1 - i.val - (w i).val)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [lehmerCode_of_isValleyPerm_lt hw (Finset.mem_filter.mp hi).2]
  rw [← hsplit, hge, add_zero, hlt]

end ValleyPermutations

/-! ### 3. Increasing Tail Bound and Tightness (`prop:IncreasingTail`, L598–617) -/

section IncreasingTail

/-- Every Lehmer code entry from `i₀` onward vanishes when `w` is increasing from `i₀`. -/
theorem lehmerCode_eq_zero_of_increasingTail {n : ℕ} (i₀ : ℕ) {w : Equiv.Perm (Fin n)}
    (hw : ∀ i j : Fin n, i₀ ≤ i.val → i < j → w i < w j) {i : Fin n} (hi : i₀ ≤ i.val) :
    w.lehmerCode i = 0 :=
  (lehmerCode_eq_zero_iff_forall_lt w i).mpr fun j hij ↦ hw i j hi hij

/-- **Proposition (`prop:IncreasingTail`, L598–600, descent bound)**: if `w` is strictly
increasing from `i₀` onward, then
`desCount k n w ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i₀), (k - 1) * k ^ j.val`.
-/
theorem desCount_le_of_increasingTail {k n : ℕ} (hk : 2 ≤ k) (i₀ : ℕ) {w : Equiv.Perm (Fin n)}
    (hw : ∀ i j : Fin n, i₀ ≤ i.val → i < j → w i < w j) :
    desCount k n w ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i₀), (k - 1) * k ^ j.val := by
  rw [desCount_eq_sum hk w]
  refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  rw [mem_lehmerSupport_iff] at hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
  by_contra hnot
  rw [lehmerCode_eq_zero_of_increasingTail i₀ hw (not_lt.mp hnot)] at hj
  omega

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, ih]
    cases r with
    | zero => simp
    | succ r' => simp only [Nat.add_sub_cancel]; ring

private lemma choose_lehmer_term_le {k n : ℕ} (hk : 1 ≤ k) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    Nat.choose (k ^ w.lehmerCode i) 2 * k ^ (2 * n - (i.val + 1) - 2 * w.lehmerCode i - 1) ≤
      k ^ i.val * Nat.choose (k ^ (n - 1 - i.val)) 2 := by
  set c := w.lehmerCode i
  have hci : c ≤ n - 1 - i.val := by have := w.lehmerCode_lt i; omega
  set d := n - 1 - i.val - c
  have hdc : d + c = n - 1 - i.val := by omega
  have hexp : 2 * n - (i.val + 1) - 2 * c - 1 = 2 * d + i.val := by omega
  have h2 : 1 ≤ k ^ d := Nat.one_le_pow d k hk
  have hle2 :
      2 * (Nat.choose (k ^ c) 2 * k ^ (2 * n - (i.val + 1) - 2 * c - 1)) ≤
        2 * (k ^ i.val * Nat.choose (k ^ (n - 1 - i.val)) 2) := by
    calc
      2 * (Nat.choose (k ^ c) 2 * k ^ (2 * n - (i.val + 1) - 2 * c - 1))
          = (2 * Nat.choose (k ^ c) 2) * k ^ (2 * d + i.val) := by rw [hexp]; ring
      _ = (k ^ c * (k ^ c - 1)) * (k ^ d * k ^ d * k ^ i.val) := by
            rw [two_mul_choose_two, two_mul, pow_add, pow_add]
      _ = k ^ i.val * (k ^ d * k ^ c) * (k ^ d * (k ^ c - 1)) := by ring
      _ = k ^ i.val * k ^ (d + c) * (k ^ (d + c) - k ^ d) := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add k d c]
      _ = k ^ i.val * k ^ (n - 1 - i.val) * (k ^ (n - 1 - i.val) - k ^ d) := by rw [hdc]
      _ ≤ k ^ i.val * k ^ (n - 1 - i.val) * (k ^ (n - 1 - i.val) - 1) :=
            Nat.mul_le_mul_left _ (Nat.sub_le_sub_left h2 _)
      _ = k ^ i.val * (2 * Nat.choose (k ^ (n - 1 - i.val)) 2) := by
            rw [two_mul_choose_two]; ring
      _ = 2 * (k ^ i.val * Nat.choose (k ^ (n - 1 - i.val)) 2) := by ring
  omega

/-- **Proposition (`prop:IncreasingTail`, L598–600, inversion bound)**: if `w` is strictly
increasing from `i₀` onward, then
`invCount k n w ≤ Nat.choose k 2 * ∑ i ∈ {i : Fin n | i.val < i₀}, k ^ i.val * C(k^(n-1-i), 2)`.
-/
theorem invCount_le_of_increasingTail {k n : ℕ} (hk : 2 ≤ k) (i₀ : ℕ) {w : Equiv.Perm (Fin n)}
    (hw : ∀ i j : Fin n, i₀ ≤ i.val → i < j → w i < w j) :
    invCount k n w ≤
      Nat.choose k 2 *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < i₀),
          k ^ i.val * Nat.choose (k ^ (n - 1 - i.val)) 2 := by
  rw [invCount_eq_choose_sum hk n w]
  refine Nat.mul_le_mul_left _ ?_
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < i₀)
    (fun i : Fin n ↦
      Nat.choose (k ^ w.lehmerCode i) 2 * k ^ (2 * n - (i.val + 1) - 2 * w.lehmerCode i - 1))
  have hzero :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < i₀),
        Nat.choose (k ^ w.lehmerCode i) 2 * k ^ (2 * n - (i.val + 1) - 2 * w.lehmerCode i - 1)) =
        0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hle : i₀ ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
    rw [lehmerCode_eq_zero_of_increasingTail i₀ hw hle]
    simp
  rw [← hsplit, hzero, add_zero]
  exact Finset.sum_le_sum fun i _ ↦ choose_lehmer_term_le (by omega) w i

/-- Extremal permutation attaining equality in `prop:IncreasingTail` (L613–617):
`valleyTightPerm n i₀ hi₀` maps `i < i₀` to `n - 1 - i` and `i₀ ≤ i` to `i - i₀`. -/
def valleyTightPerm (n i₀ : ℕ) (hi₀ : i₀ ≤ n) : Equiv.Perm (Fin n) where
  toFun i := if h : i.val < i₀ then ⟨n - 1 - i.val, by omega⟩ else ⟨i.val - i₀, by omega⟩
  invFun y := if h : y.val < n - i₀ then ⟨y.val + i₀, by omega⟩ else ⟨n - 1 - y.val, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h : i.val < i₀
    · rw [dite_eq_left h]
      have hn : ¬ n - 1 - i.val < n - i₀ := by omega
      rw [dite_eq_right hn]
      exact Fin.ext (by dsimp; omega)
    · rw [dite_eq_right h]
      have hn : i.val - i₀ < n - i₀ := by omega
      rw [dite_eq_left hn]
      exact Fin.ext (by dsimp; omega)
  right_inv y := by
    dsimp only
    by_cases h : y.val < n - i₀
    · rw [dite_eq_left h]
      have hn : ¬ y.val + i₀ < i₀ := by omega
      rw [dite_eq_right hn]
      exact Fin.ext (by dsimp; omega)
    · rw [dite_eq_right h]
      have hn : n - 1 - y.val < i₀ := by omega
      rw [dite_eq_left hn]
      exact Fin.ext (by dsimp; omega)

theorem valleyTightPerm_def (n i₀ : ℕ) (hi₀ : i₀ ≤ n) :
    ⇑(valleyTightPerm n i₀ hi₀) =
      fun i : Fin n ↦
        if h : i.val < i₀ then ⟨n - 1 - i.val, by omega⟩ else ⟨i.val - i₀, by omega⟩ := by
  rfl

@[simp]
theorem valleyTightPerm_apply_lt {n i₀ : ℕ} (hi₀ : i₀ ≤ n) {i : Fin n} (hi : i.val < i₀) :
    valleyTightPerm n i₀ hi₀ i = ⟨n - 1 - i.val, by omega⟩ := by
  simp only [valleyTightPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte]

@[simp]
theorem valleyTightPerm_apply_ge {n i₀ : ℕ} (hi₀ : i₀ ≤ n) {i : Fin n} (hi : i₀ ≤ i.val) :
    valleyTightPerm n i₀ hi₀ i = ⟨i.val - i₀, by omega⟩ := by
  have hnot : ¬ i.val < i₀ := not_lt.mpr hi
  simp only [valleyTightPerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte]

/-- `valleyTightPerm n i₀ hi₀` is strictly increasing from index `i₀` onward. -/
theorem valleyTightPerm_increasing_tail (n i₀ : ℕ) (hi₀ : i₀ ≤ n) :
    ∀ i j : Fin n, i₀ ≤ i.val → i < j →
      valleyTightPerm n i₀ hi₀ i < valleyTightPerm n i₀ hi₀ j := by
  intro i j hi hij
  have hj : i₀ ≤ j.val := le_trans hi hij.le
  rw [valleyTightPerm_apply_ge hi₀ hi, valleyTightPerm_apply_ge hi₀ hj, Fin.lt_def]
  dsimp only
  have : i.val < j.val := hij
  omega

/-- For `i₀ < n`, `valleyTightPerm n i₀ hi₀.le` is a valley permutation with global minimum at
`⟨i₀, hi₀⟩`. -/
theorem isValleyPerm_valleyTightPerm {n i₀ : ℕ} (hi₀ : i₀ < n) :
    IsValleyPerm (valleyTightPerm n i₀ hi₀.le) ⟨i₀, hi₀⟩ := by
  refine (isValleyPerm_iff _ _).mpr ⟨fun i j hij hj ↦ ?_, fun i j hi hij ↦ ?_⟩
  · have hi_lt : i.val < i₀ := lt_of_lt_of_le hij hj
    rw [valleyTightPerm_apply_lt hi₀.le hi_lt]
    by_cases hj_lt : j.val < i₀
    · rw [valleyTightPerm_apply_lt hi₀.le hj_lt, Fin.lt_def]
      dsimp only
      have : i.val < j.val := hij
      omega
    · have hj_ge : i₀ ≤ j.val := not_lt.mp hj_lt
      rw [valleyTightPerm_apply_ge hi₀.le hj_ge, Fin.lt_def]
      dsimp only
      have hj_le : j.val ≤ i₀ := hj
      omega
  · exact valleyTightPerm_increasing_tail n i₀ hi₀.le i j hi hij

/-- For `i.val < i₀`, `(valleyTightPerm n i₀ hi₀).lehmerCode i = n - 1 - i.val`. -/
theorem lehmerCode_valleyTightPerm_lt {n i₀ : ℕ} (hi₀ : i₀ ≤ n) {i : Fin n} (hi : i.val < i₀) :
    (valleyTightPerm n i₀ hi₀).lehmerCode i = n - 1 - i.val := by
  rw [Equiv.Perm.lehmerCode_def]
  have hfilt :
      (Finset.univ.filter fun j : Fin n ↦
        i < j ∧ valleyTightPerm n i₀ hi₀ j < valleyTightPerm n i₀ hi₀ i) =
        Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
      and_iff_left_iff_imp]
    intro hij
    rw [valleyTightPerm_apply_lt hi₀ hi]
    by_cases hj : j.val < i₀
    · rw [valleyTightPerm_apply_lt hi₀ hj, Fin.lt_def]
      dsimp only
      have : i.val < j.val := hij
      omega
    · rw [valleyTightPerm_apply_ge hi₀ (not_lt.mp hj), Fin.lt_def]
      dsimp only
      have : j.val < n := j.isLt
      omega
  rw [hfilt, Fin.card_Ioi]

/-- For `i₀ ≤ i.val`, `(valleyTightPerm n i₀ hi₀).lehmerCode i = 0`. -/
theorem lehmerCode_valleyTightPerm_ge {n i₀ : ℕ} (hi₀ : i₀ ≤ n) {i : Fin n} (hi : i₀ ≤ i.val) :
    (valleyTightPerm n i₀ hi₀).lehmerCode i = 0 :=
  lehmerCode_eq_zero_of_increasingTail i₀ (valleyTightPerm_increasing_tail n i₀ hi₀) hi

/-- For `i₀ < n`, the Lehmer support of `valleyTightPerm` is `{i : Fin n | i.val < i₀}`. -/
theorem lehmerSupport_valleyTightPerm {n i₀ : ℕ} (hi₀ : i₀ < n) :
    lehmerSupport (valleyTightPerm n i₀ hi₀.le) =
      Finset.univ.filter fun i : Fin n ↦ i.val < i₀ := by
  ext i
  simp only [mem_lehmerSupport_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i.val < i₀
  · rw [lehmerCode_valleyTightPerm_lt hi₀.le hi]
    exact iff_of_true (by omega) hi
  · rw [lehmerCode_valleyTightPerm_ge hi₀.le (not_lt.mp hi)]
    exact iff_of_false (by omega) hi

/-- Tightness of the descent bound in `prop:IncreasingTail` (L616): for `2 ≤ k` and `i₀ < n`,
`desCount k n (valleyTightPerm n i₀ hi₀.le)` equals the upper bound. -/
theorem desCount_valleyTightPerm {k n i₀ : ℕ} (hk : 2 ≤ k) (hi₀ : i₀ < n) :
    desCount k n (valleyTightPerm n i₀ hi₀.le) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < i₀), (k - 1) * k ^ j.val := by
  rw [desCount_eq_sum hk, lehmerSupport_valleyTightPerm hi₀]

/-- Tightness of the inversion bound in `prop:IncreasingTail` (L614): for `2 ≤ k` and `i₀ ≤ n`,
`invCount k n (valleyTightPerm n i₀ hi₀)` equals the upper bound. -/
theorem invCount_valleyTightPerm {k n i₀ : ℕ} (hk : 2 ≤ k) (hi₀ : i₀ ≤ n) :
    invCount k n (valleyTightPerm n i₀ hi₀) =
      Nat.choose k 2 *
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < i₀),
          k ^ i.val * Nat.choose (k ^ (n - 1 - i.val)) 2 := by
  rw [invCount_eq_choose_sum hk]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < i₀)
    (fun i : Fin n ↦
      Nat.choose (k ^ (valleyTightPerm n i₀ hi₀).lehmerCode i) 2 *
        k ^ (2 * n - (i.val + 1) - 2 * (valleyTightPerm n i₀ hi₀).lehmerCode i - 1))
  have hzero :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < i₀),
        Nat.choose (k ^ (valleyTightPerm n i₀ hi₀).lehmerCode i) 2 *
          k ^ (2 * n - (i.val + 1) - 2 * (valleyTightPerm n i₀ hi₀).lehmerCode i - 1)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [lehmerCode_valleyTightPerm_ge hi₀ (not_lt.mp (Finset.mem_filter.mp hi).2)]
    simp
  rw [← hsplit, hzero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hilt : i.val < i₀ := (Finset.mem_filter.mp hi).2
  rw [lehmerCode_valleyTightPerm_lt hi₀ hilt]
  have hexp : 2 * n - (i.val + 1) - 2 * (n - 1 - i.val) - 1 = i.val := by
    have := i.isLt
    omega
  rw [hexp, mul_comm]

end IncreasingTail

/-! ### 4. Decreasing Tail Bound and Tightness (`prop:DecreasingTail`, L620–634) -/

section DecreasingTail

/-- Every Lehmer code entry from `i₀` onward equals `n - 1 - i.val` when `w` is decreasing from
`i₀`. -/
theorem lehmerCode_of_decreasingTail {n : ℕ} (i₀ : ℕ) {w : Equiv.Perm (Fin n)}
    (hw : ∀ i j : Fin n, i₀ ≤ i.val → i < j → w j < w i) {i : Fin n} (hi : i₀ ≤ i.val) :
    w.lehmerCode i = n - 1 - i.val := by
  rw [Equiv.Perm.lehmerCode_def]
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ i < j ∧ w j < w i) = Finset.Ioi i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi,
      and_iff_left_iff_imp]
    exact fun hij ↦ hw i j hi hij
  rw [hfilt, Fin.card_Ioi]

/-- **Proposition (`prop:DecreasingTail`, L620–622, descent bound)**: if `w` is strictly
decreasing from `i₀` onward, then
`∑ j ∈ Finset.Ico i₀ (n - 1), (k - 1) * k ^ j ≤ desCount k n w`. -/
theorem le_desCount_of_decreasingTail {k n : ℕ} (hk : 2 ≤ k) (i₀ : ℕ) {w : Equiv.Perm (Fin n)}
    (hw : ∀ i j : Fin n, i₀ ≤ i.val → i < j → w j < w i) :
    ∑ j ∈ Finset.Ico i₀ (n - 1), (k - 1) * k ^ j ≤ desCount k n w := by
  rw [desCount_eq_sum hk w]
  have hbij :
      (∑ j ∈ Finset.Ico i₀ (n - 1), (k - 1) * k ^ j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i₀ ≤ j.val ∧ j.val < n - 1),
          (k - 1) * k ^ j.val := by
    symm
    refine Finset.sum_bij (fun j _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Ico.mpr hj'
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro m hm
      have hm' := Finset.mem_Ico.mp hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
  have hj' := (Finset.mem_filter.mp hj).2
  rw [mem_lehmerSupport_iff, lehmerCode_of_decreasingTail i₀ hw hj'.1]
  omega

/-- **Proposition (`prop:DecreasingTail`, L620–622, $\mathbb{N}$ inversion bound)**: if `w` is
strictly decreasing from `i₀` onward, then
`k ^ n * (k - 1) * ∑ i ∈ Finset.Ico i₀ n, (k ^ (n - 1 - i) - 1) ≤ 4 * invCount k n w`. -/
theorem le_four_mul_invCount_of_decreasingTail {k n : ℕ} (hk : 2 ≤ k) (i₀ : ℕ)
    {w : Equiv.Perm (Fin n)} (hw : ∀ i j : Fin n, i₀ ≤ i.val → i < j → w j < w i) :
    k ^ n * (k - 1) * ∑ i ∈ Finset.Ico i₀ n, (k ^ (n - 1 - i) - 1) ≤ 4 * invCount k n w := by
  rw [four_mul_invCount_eq hk n w]
  refine Nat.mul_le_mul_left _ ?_
  have hbij :
      (∑ i ∈ Finset.Ico i₀ n, (k ^ (n - 1 - i) - 1)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i₀ ≤ i.val),
          (k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - w.lehmerCode i)) := by
    symm
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
    · intro i₁ _ i₂ _ heq
      exact Fin.ext heq
    · intro m hm
      have hm' := Finset.mem_Ico.mp hm
      exact ⟨⟨m, hm'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.1⟩, rfl⟩
    · intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      rw [lehmerCode_of_decreasingTail i₀ hw hge, Nat.sub_self, pow_zero]
  rw [hbij]
  exact Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _

private lemma sum_ico_pow_sub_one_rat {k n i₀ : ℕ} (hk : 2 ≤ k) (hi₀ : i₀ ≤ n) :
    (∑ i ∈ Finset.Ico i₀ n, ((k : ℚ) ^ (n - 1 - i) - 1)) =
      ((k : ℚ) ^ (n - i₀) - 1) / ((k : ℚ) - 1) - (n - i₀ : ℚ) := by
  have hbij :
      (∑ i ∈ Finset.Ico i₀ n, ((k : ℚ) ^ (n - 1 - i) - 1)) =
        ∑ r ∈ Finset.range (n - i₀), ((k : ℚ) ^ r - 1) := by
    refine Finset.sum_bij (fun i _ ↦ n - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' := Finset.mem_Ico.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have hi₁' := Finset.mem_Ico.mp hi₁
      have hi₂' := Finset.mem_Ico.mp hi₂
      omega
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      refine ⟨n - 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hgeo : ∀ m : ℕ, ((k : ℚ) - 1) * ∑ r ∈ Finset.range m, (k : ℚ) ^ r = (k : ℚ) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hk1 : (k : ℚ) - 1 ≠ 0 := by
    have hk2 : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have hsum_pow : (∑ r ∈ Finset.range (n - i₀), (k : ℚ) ^ r) =
      ((k : ℚ) ^ (n - i₀) - 1) / ((k : ℚ) - 1) := by
    rw [eq_div_iff hk1, mul_comm]
    exact hgeo (n - i₀)
  rw [hbij, Finset.sum_sub_distrib, hsum_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, Nat.cast_sub hi₀]

/-- **Proposition (`prop:DecreasingTail`, L620–622, $\mathbb{Q}$ inversion bound)**: if `i₀ ≤ n`
and `w` is strictly decreasing from `i₀` onward, then
`(k ^ n * (k - 1) / 4) * ((k ^ (n - i₀) - 1) / (k - 1) - (n - i₀)) ≤ invCount k n w`. -/
theorem le_invCount_of_decreasingTail_rat {k n : ℕ} (hk : 2 ≤ k) {i₀ : ℕ} (hi₀ : i₀ ≤ n)
    {w : Equiv.Perm (Fin n)} (hw : ∀ i j : Fin n, i₀ ≤ i.val → i < j → w j < w i) :
    (k : ℚ) ^ n * ((k : ℚ) - 1) / 4 *
        (((k : ℚ) ^ (n - i₀) - 1) / ((k : ℚ) - 1) - (n - i₀ : ℚ)) ≤
      (invCount k n w : ℚ) := by
  have hnat := le_four_mul_invCount_of_decreasingTail hk i₀ hw
  have hq :
      ((k ^ n * (k - 1) * ∑ i ∈ Finset.Ico i₀ n, (k ^ (n - 1 - i) - 1) : ℕ) : ℚ) ≤
        ((4 * invCount k n w : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hk1 : 1 ≤ k := by omega
  have hsub :
      ((∑ i ∈ Finset.Ico i₀ n, (k ^ (n - 1 - i) - 1) : ℕ) : ℚ) =
        ∑ i ∈ Finset.Ico i₀ n, ((k : ℚ) ^ (n - 1 - i) - 1) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (Nat.one_le_pow _ k hk1), Nat.cast_pow, Nat.cast_one]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hk1, Nat.cast_one, Nat.cast_ofNat] at hq
  rw [hsub, sum_ico_pow_sub_one_rat hk hi₀] at hq
  linarith

private lemma decTail_bound {n i₀ : ℕ} (hi₀ : i₀ ≤ n) {i : Fin n} (h : ¬ i.val < i₀) :
    n - 1 + i₀ - i.val < n := by
  have h1 : n - 1 + i₀ - i.val < i₀ + (n - i₀) := by omega
  rwa [Nat.add_sub_cancel' hi₀] at h1

/-- Extremal permutation attaining equality in `prop:DecreasingTail` (L631–634):
`decTailTightPerm n i₀ hi₀` fixes `i < i₀` and reverses `i₀ ≤ i` via `n - 1 + i₀ - i`. -/
def decTailTightPerm (n i₀ : ℕ) (hi₀ : i₀ ≤ n) : Equiv.Perm (Fin n) where
  toFun i := if h : i.val < i₀ then i else ⟨n - 1 + i₀ - i.val, decTail_bound hi₀ h⟩
  invFun i := if h : i.val < i₀ then i else ⟨n - 1 + i₀ - i.val, decTail_bound hi₀ h⟩
  left_inv i := by
    dsimp only
    by_cases h : i.val < i₀
    · simp [h]
    · have hn : ¬ n - 1 + i₀ - i.val < i₀ := by omega
      rw [dite_eq_right h, dite_eq_right hn]
      exact Fin.ext (by dsimp; omega)
  right_inv i := by
    dsimp only
    by_cases h : i.val < i₀
    · simp [h]
    · have hn : ¬ n - 1 + i₀ - i.val < i₀ := by omega
      rw [dite_eq_right h, dite_eq_right hn]
      exact Fin.ext (by dsimp; omega)

theorem decTailTightPerm_def (n i₀ : ℕ) (hi₀ : i₀ ≤ n) :
    ⇑(decTailTightPerm n i₀ hi₀) =
      fun i : Fin n ↦ if h : i.val < i₀ then i else ⟨n - 1 + i₀ - i.val, by omega⟩ := by
  rfl

@[simp]
theorem decTailTightPerm_apply_lt {n i₀ : ℕ} (hi₀ : i₀ ≤ n) {i : Fin n} (hi : i.val < i₀) :
    decTailTightPerm n i₀ hi₀ i = i := by
  simp only [decTailTightPerm, Equiv.coe_fn_mk, hi, ↓reduceDIte]

@[simp]
theorem decTailTightPerm_apply_ge {n i₀ : ℕ} (hi₀ : i₀ ≤ n) {i : Fin n} (hi : i₀ ≤ i.val) :
    decTailTightPerm n i₀ hi₀ i = ⟨n - 1 + i₀ - i.val, by omega⟩ := by
  have hnot : ¬ i.val < i₀ := not_lt.mpr hi
  simp only [decTailTightPerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte]

theorem decTailTightPerm_symm (n i₀ : ℕ) (hi₀ : i₀ ≤ n) :
    (decTailTightPerm n i₀ hi₀).symm = decTailTightPerm n i₀ hi₀ := by
  rfl

/-- `decTailTightPerm n i₀ hi₀` is strictly decreasing from index `i₀` onward. -/
theorem decTailTightPerm_decreasing_tail (n i₀ : ℕ) (hi₀ : i₀ ≤ n) :
    ∀ i j : Fin n, i₀ ≤ i.val → i < j →
      decTailTightPerm n i₀ hi₀ j < decTailTightPerm n i₀ hi₀ i := by
  intro i j hi hij
  have hj : i₀ ≤ j.val := le_trans hi hij.le
  rw [decTailTightPerm_apply_ge hi₀ hi, decTailTightPerm_apply_ge hi₀ hj, Fin.lt_def]
  dsimp only
  have : i.val < j.val := hij
  omega

/-- For `i.val < i₀`, `(decTailTightPerm n i₀ hi₀).lehmerCode i = 0`. -/
theorem lehmerCode_decTailTightPerm_lt {n i₀ : ℕ} (hi₀ : i₀ ≤ n) {i : Fin n} (hi : i.val < i₀) :
    (decTailTightPerm n i₀ hi₀).lehmerCode i = 0 := by
  refine (lehmerCode_eq_zero_iff_forall_lt _ i).mpr fun j hij ↦ ?_
  rw [decTailTightPerm_apply_lt hi₀ hi]
  by_cases hj : j.val < i₀
  · rw [decTailTightPerm_apply_lt hi₀ hj]
    exact hij
  · rw [decTailTightPerm_apply_ge hi₀ (not_lt.mp hj), Fin.lt_def]
    dsimp only
    have := j.isLt
    omega

/-- For `i₀ ≤ i.val`, `(decTailTightPerm n i₀ hi₀).lehmerCode i = n - 1 - i.val`. -/
theorem lehmerCode_decTailTightPerm_ge {n i₀ : ℕ} (hi₀ : i₀ ≤ n) {i : Fin n} (hi : i₀ ≤ i.val) :
    (decTailTightPerm n i₀ hi₀).lehmerCode i = n - 1 - i.val :=
  lehmerCode_of_decreasingTail i₀ (decTailTightPerm_decreasing_tail n i₀ hi₀) hi

/-- The Lehmer support of `decTailTightPerm n i₀ hi₀` is
`{i : Fin n | i₀ ≤ i.val ∧ i.val < n - 1}`. -/
theorem lehmerSupport_decTailTightPerm {n i₀ : ℕ} (hi₀ : i₀ ≤ n) :
    lehmerSupport (decTailTightPerm n i₀ hi₀) =
      Finset.univ.filter fun i : Fin n ↦ i₀ ≤ i.val ∧ i.val < n - 1 := by
  ext i
  simp only [mem_lehmerSupport_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i.val < i₀
  · rw [lehmerCode_decTailTightPerm_lt hi₀ hi]
    exact iff_of_false (by omega) (by omega)
  · have hge : i₀ ≤ i.val := not_lt.mp hi
    rw [lehmerCode_decTailTightPerm_ge hi₀ hge]
    have := i.isLt
    omega

/-- Tightness of the descent bound in `prop:DecreasingTail` (L633): for `2 ≤ k` and `i₀ ≤ n`,
`desCount k n (decTailTightPerm n i₀ hi₀)` equals the lower bound. -/
theorem desCount_decTailTightPerm {k n i₀ : ℕ} (hk : 2 ≤ k) (hi₀ : i₀ ≤ n) :
    desCount k n (decTailTightPerm n i₀ hi₀) =
      ∑ j ∈ Finset.Ico i₀ (n - 1), (k - 1) * k ^ j := by
  rw [desCount_eq_sum hk, lehmerSupport_decTailTightPerm hi₀]
  refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
  · intro i₁ _ i₂ _ heq
    exact Fin.ext heq
  · intro m hm
    have hm' := Finset.mem_Ico.mp hm
    exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
  · intro _ _; rfl

/-- Tightness of the $\mathbb{N}$ inversion bound in `prop:DecreasingTail`: for `2 ≤ k` and
`i₀ ≤ n`, `4 * invCount k n (decTailTightPerm n i₀ hi₀)` equals the lower bound. -/
theorem four_mul_invCount_decTailTightPerm {k n i₀ : ℕ} (hk : 2 ≤ k) (hi₀ : i₀ ≤ n) :
    4 * invCount k n (decTailTightPerm n i₀ hi₀) =
      k ^ n * (k - 1) * ∑ i ∈ Finset.Ico i₀ n, (k ^ (n - 1 - i) - 1) := by
  rw [four_mul_invCount_eq hk n]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < i₀)
    (fun i : Fin n ↦
      k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - (decTailTightPerm n i₀ hi₀).lehmerCode i))
  have hzero :
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < i₀),
        (k ^ (n - 1 - i.val) -
          k ^ (n - 1 - i.val - (decTailTightPerm n i₀ hi₀).lehmerCode i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [lehmerCode_decTailTightPerm_lt hi₀ (Finset.mem_filter.mp hi).2,
      Nat.sub_zero, Nat.sub_self]
  rw [← hsplit, hzero, zero_add]
  refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Ico.mpr ⟨not_lt.mp (Finset.mem_filter.mp hi).2, i.isLt⟩
  · intro i₁ _ i₂ _ heq
    exact Fin.ext heq
  · intro m hm
    have hm' := Finset.mem_Ico.mp hm
    exact ⟨⟨m, hm'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr hm'.1⟩, rfl⟩
  · intro i hi
    have hge : i₀ ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
    rw [lehmerCode_decTailTightPerm_ge hi₀ hge, Nat.sub_self, pow_zero]

/-- Tightness of the $\mathbb{Q}$ inversion bound in `prop:DecreasingTail` (L631): for `2 ≤ k`
and `i₀ ≤ n`, `(invCount k n (decTailTightPerm n i₀ hi₀) : ℚ)` equals the lower bound. -/
theorem invCount_decTailTightPerm_rat {k n i₀ : ℕ} (hk : 2 ≤ k) (hi₀ : i₀ ≤ n) :
    (invCount k n (decTailTightPerm n i₀ hi₀) : ℚ) =
      (k : ℚ) ^ n * ((k : ℚ) - 1) / 4 *
        (((k : ℚ) ^ (n - i₀) - 1) / ((k : ℚ) - 1) - (n - i₀ : ℚ)) := by
  have hq := congrArg (Nat.cast : ℕ → ℚ) (four_mul_invCount_decTailTightPerm hk hi₀)
  have hk1 : 1 ≤ k := by omega
  have hsub :
      ((∑ i ∈ Finset.Ico i₀ n, (k ^ (n - 1 - i) - 1) : ℕ) : ℚ) =
        ∑ i ∈ Finset.Ico i₀ n, ((k : ℚ) ^ (n - 1 - i) - 1) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (Nat.one_le_pow _ k hk1), Nat.cast_pow, Nat.cast_one]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub hk1, Nat.cast_one] at hq
  rw [hsub, sum_ico_pow_sub_one_rat hk hi₀] at hq
  linarith

/-- Counterexamples to the literal typographical formulas in the `sec:TailsExamples` tightness
examples (`L616`, `L633`): for `k = 2, n = 4` with 1-indexed `i₀ = 3` (`valleyTightPerm 4 2 _`)
and `i₀ = 2` (`decTailTightPerm 4 1 _`), `Fin.last 3 ∉ lehmerSupport (decTailTightPerm 4 1 _)`
(refuting `supp(c_w) = {i₀, ..., n}` at `L633`), while the literal `k ^ (k - 1)` summand in `L616`
and `L633` disagrees with the true descent counts (`3 ≠ 4` and `6 ≠ 4`). -/
theorem ex_tails_tightness_typo_counterexamples :
    Fin.last 3 ∉ lehmerSupport (decTailTightPerm 4 1 (by decide)) ∧
    desCount 2 4 (valleyTightPerm 4 2 (by decide)) = 3 ∧
      ∑ _i ∈ Finset.Ico 1 3, (2 - 1) * 2 ^ (2 - 1) = 4 ∧
    desCount 2 4 (decTailTightPerm 4 1 (by decide)) = 6 ∧
      ∑ _i ∈ Finset.Ico 2 4, (2 - 1) * 2 ^ (2 - 1) = 4 := by
  have hlast : Fin.last 3 ∉ lehmerSupport (decTailTightPerm 4 1 (by decide)) := by
    rw [lehmerSupport_decTailTightPerm]
    simp
  have hv : desCount 2 4 (valleyTightPerm 4 2 (by decide)) = 3 := by
    rw [desCount_valleyTightPerm (by decide) (by decide)]
    decide
  have hd : desCount 2 4 (decTailTightPerm 4 1 (by decide)) = 6 := by
    rw [desCount_decTailTightPerm (by decide) (by decide)]
    decide
  exact ⟨hlast, hv, by decide, hd, by decide⟩

end DecreasingTail

end Papers.arxiv_2503_09577
