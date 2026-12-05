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

public import PaperLib.GroupTheory.Perm.LehmerSpectrum
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2503_09577.Defs

import Mathlib.Tactic

/-!
# Inversions in Permutation-Based Stable Configurations

Formalization of the inversion formulas, domination monotonicity, divisibility, and binary
arithmetic progression characterization, plus prefix/gap structure for permutation-based labeled
chip-firing on $k$-ary trees (`sec:inversions` of `Inagaki_Khovanova_Luo_dmtcs-episciences.tex`,
`arXiv:2503.09577`).

## Main declarations

- `lehmerCode_ex_45312`, `toLex_lt_iff_toLex_lehmerCode_lt`: Lehmer code example and
  lexicographic-order preservation.
- `invCount_zero`, `invCount_succ`: base case and recursive relation (`eq:RecursiveRelation`).
- `invCount_eq_choose_sum`, `four_mul_invCount_eq`, `invCount_eq_rat`: closed-form Lehmer code
  inversion formulas (`thm:Lehmer`).
- `invCount_one`, `invCount_ex_132`, `invCount_two_three_ex_132`, `msbDigit_stablePerm_revPerm`,
  `lehmerCode_revPerm`, `four_mul_invCount_revPerm`, `invCount_revPerm_rat`,
  `invCount_le_invCount_revPerm`, `four_mul_invCount_two_swap`, `invCount_ex_2413_gt_3124`:
  concrete examples and radix-$k$ digit-reversal maximality (`ex:Radixk`).
- `invCount_le_of_lehmerDom`, `denom_dvd_four_mul_invCount`, `invCount_rat_eq_nat_mul`:
  domination-order monotonicity (`thm:inversionorder`) and divisibility
  (`cor:CorollaryNumInveresions`).
- `image_invCount_two`, `image_invCount_two_set`: binary arithmetic progression characterization
  (`prop:k2caseInversionsArithmeticProgression`).
- `liftZeroPerm`, `invCount_liftZeroPerm`, `image_invCount_three_three`,
  `image_invCount_three_four`, `mul_invCount_lt_of_notMem`, `invCount_lt_div_of_notMem_rat`,
  `normInv`, `image_normInv_subset_succ`, `normInv_lt_of_notMem`, `image_normInv_three_four`,
  `image_normInv_four_four`: $k$-scaling, gap/prefix property, and normalized sequence witnesses
  (`prop:kAResult`).

## Source correspondence

- `Inagaki_Khovanova_Luo_dmtcs-episciences.tex`
  (`arXiv:2503.09577`):
  - `\label{ex:LehmerCode}`, `\label{sec:inversions}`: `lehmerCode_ex_45312`,
    `toLex_lt_iff_toLex_lehmerCode_lt`.
  - `\label{eq:RecursiveRelation}`, `\label{thm:Lehmer}`: `invCount_zero`, `invCount_succ`,
    `invCount_eq_choose_sum`, `four_mul_invCount_eq`, `invCount_eq_rat`.
  - `\label{ex:Radixk}` and $n = 2$ example: `msbDigit_stablePerm_revPerm`,
    `four_mul_invCount_revPerm`, `invCount_revPerm_rat`, `invCount_le_invCount_revPerm`,
    `four_mul_invCount_two_swap`, `ex_two_swap_exponent_typo_counterexample`.
  - `\label{thm:inversionorder}`, `\label{cor:CorollaryNumInveresions}`:
    `invCount_le_of_lehmerDom`, `denom_dvd_four_mul_invCount`, `invCount_rat_eq_nat_mul`.
  - `\label{prop:k2caseInversionsArithmeticProgression}`: `image_invCount_two`,
    `image_invCount_two_set`.
  - `\label{prop:kAResult}`: `liftZeroPerm`, `invCount_liftZeroPerm`, `mul_invCount_lt_of_notMem`,
    `invCount_lt_div_of_notMem_rat`, `normInv`, `image_normInv_subset_succ`,
    `normInv_lt_of_notMem`.

## Formalization Notes

- Discrepancy at `Inagaki_Khovanova_Luo_dmtcs-episciences.tex:384` ($n = 2$ example): the displayed
  numerator reads $k^4 - 2k^{3+1} + k^2$ (a typographical exponent $k^{3+1}$ for $k^{2+1}$, giving
  $-3 \neq 1$ at $k = 2$). Refuted by `ex_two_swap_exponent_typo_counterexample` and repaired in
  `four_mul_invCount_two_swap` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2503_09577

/-! ### 1. Lehmer Code Examples and Lexicographic Order Preservation -/

section LehmerCodeProperties

/-- Example (`ex:LehmerCode`): the permutation `45312` (`![3, 4, 2, 0, 1]`) has Lehmer code
`33200` (`![3, 3, 2, 0, 0]`). -/
theorem lehmerCode_ex_45312 :
    let w : Equiv.Perm (Fin 5) :=
      ⟨![3, 4, 2, 0, 1], ![3, 4, 2, 0, 1], by decide, by decide⟩
    w.lehmerCode = ![3, 3, 2, 0, 0] := by
  intro w
  ext i
  fin_cases i <;> decide

private lemma remainingVals_eq_of_prefix_eq {n : ℕ} {w w' : Equiv.Perm (Fin n)} {m : ℕ}
    (hpref : ∀ j : Fin n, j.val < m → w j = w' j) :
    w.remainingVals m = w'.remainingVals m := by
  ext x
  rw [Equiv.Perm.mem_remainingVals_iff, Equiv.Perm.mem_remainingVals_iff]
  have hlt_iff : ∀ ρ : Equiv.Perm (Fin n),
      (ρ.symm x).val < m ↔ ∃ j : Fin n, j.val < m ∧ ρ j = x := fun ρ ↦
    ⟨fun h ↦ ⟨ρ.symm x, h, ρ.apply_symm_apply x⟩,
      fun ⟨j, hj, heq⟩ ↦ by simpa [← heq] using hj⟩
  have hiff : (w.symm x).val < m ↔ (w'.symm x).val < m := by
    rw [hlt_iff w, hlt_iff w']
    exact exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [hpref j hj]
  omega

private lemma toLex_lehmerCode_lt_of_toLex_lt {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (hab : toLex (⇑u) < toLex (⇑v)) :
    toLex u.lehmerCode < toLex v.lehmerCode := by
  obtain ⟨i₀, hpref, hlt⟩ := (show Pi.Lex (· < ·) (· < ·) (⇑u) (⇑v) from hab)
  have hrem : ∀ j : Fin n, j ≤ i₀ → u.remainingVals j.val = v.remainingVals j.val := by
    intro j hj
    exact remainingVals_eq_of_prefix_eq fun m hm ↦
      hpref m (lt_of_lt_of_le (Fin.lt_def.mpr hm) hj)
  change Pi.Lex (· < ·) (· < ·) u.lehmerCode v.lehmerCode
  refine ⟨i₀, ?_, ?_⟩
  · intro j hj
    rw [Equiv.Perm.lehmerCode_eq_card_lt_remainingVals u j,
      Equiv.Perm.lehmerCode_eq_card_lt_remainingVals v j,
      hrem j hj.le, hpref j hj]
  · rw [Equiv.Perm.lehmerCode_eq_card_lt_remainingVals u i₀,
      Equiv.Perm.lehmerCode_eq_card_lt_remainingVals v i₀, hrem i₀ le_rfl]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ?_)
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_trans hx.2 hlt⟩
    · refine ⟨u i₀, Finset.mem_filter.mpr ⟨?_, hlt⟩, ?_⟩
      · exact hrem i₀ le_rfl ▸ (Equiv.Perm.apply_mem_remainingVals_iff u i₀.val i₀).mpr le_rfl
      · simp [Finset.mem_filter]

/-- The Lehmer code map preserves strict lexicographic order on permutations of `Fin n`. -/
theorem toLex_lt_iff_toLex_lehmerCode_lt {n : ℕ} (w w' : Equiv.Perm (Fin n)) :
    toLex (⇑w) < toLex (⇑w') ↔ toLex w.lehmerCode < toLex w'.lehmerCode := by
  constructor
  · exact toLex_lehmerCode_lt_of_toLex_lt
  · intro hlt
    rcases lt_trichotomy (toLex (⇑w)) (toLex (⇑w')) with h | heq | hgt
    · exact h
    · have hww' : w = w' := DFunLike.coe_injective ((Equiv.injective toLex) heq)
      subst hww'
      exact absurd hlt (lt_irrefl _)
    · exact absurd (lt_trans hlt (toLex_lehmerCode_lt_of_toLex_lt hgt)) (lt_irrefl _)

end LehmerCodeProperties

/-! ### 2. Recursive Relation and Closed-Form Lehmer Code Formulas -/

section RecursiveAndClosedForm

/-- Base case of `thm:Lehmer`: for `n = 0`, there is only one chip, so `invCount k 0 w = 0`. -/
@[simp]
theorem invCount_zero (k : ℕ) (w : Equiv.Perm (Fin 0)) : invCount k 0 w = 0 := by
  rw [invCount_def]
  have hsub : Subsingleton (Fin (k ^ 0)) := by
    rw [pow_zero]
    infer_instance
  have hmono : Monotone (stablePerm k 0 w) := fun a b _ ↦ le_of_eq (Subsingleton.elim _ _)
  rw [Finset.inversions_eq_empty_of_monotone hmono, Finset.card_empty]

private lemma card_fin_pair_lt (M : ℕ) :
    (Finset.univ.filter fun p : Fin M × Fin M ↦ p.2 < p.1).card = Nat.choose M 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hterm : ∀ i : Fin M, (∑ j : Fin M, if j < i then 1 else 0) = i.val := fun i ↦ by
    rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j) M, Finset.sum_range_id,
    Nat.choose_two_right]

private lemma card_fin_pair_lt_fst (k : ℕ) :
    (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 < p.2).card =
      ∑ j ∈ Finset.range k, (k - 1 - j) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hterm : ∀ j : Fin k, (∑ j' : Fin k, if j < j' then 1 else 0) = k - 1 - j.val := by
    intro j
    rw [← Finset.card_filter, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun j ↦ k - 1 - j) k]

private def splitDigitEquiv (k : ℕ) {n : ℕ} (p : Fin (n + 1)) :
    Fin (k ^ (n + 1)) ≃ Fin k × Fin (k ^ p.val) × Fin (k ^ (n - p.val)) where
  toFun c :=
    (msbDigit k (n + 1) c p,
      msbDigitEquiv k p.val fun i : Fin p.val ↦ msbDigit k (n + 1) c ⟨i.val, by omega⟩,
      msbDigitEquiv k (n - p.val) fun i : Fin (n - p.val) ↦
        msbDigit k (n + 1) c ⟨p.val + 1 + i.val, by omega⟩)
  invFun t :=
    let pf := msbDigit k p.val t.2.1
    let sf := msbDigit k (n - p.val) t.2.2
    msbDigitEquiv k (n + 1) fun pos : Fin (n + 1) ↦
      if h1 : pos.val < p.val then pf ⟨pos.val, h1⟩
      else if _ : pos.val = p.val then t.1
      else sf ⟨pos.val - (p.val + 1), by omega⟩
  left_inv c := by
    apply (msbDigit_injective k (n + 1))
    ext pos
    dsimp only
    rw [msbDigit_msbDigitEquiv]
    split_ifs with h1 h2
    · rw [msbDigit_msbDigitEquiv]
    · have : pos = p := Fin.ext h2
      subst this; rfl
    · rw [msbDigit_msbDigitEquiv]
      exact congrArg (Fin.val ∘ msbDigit k (n + 1) c) (Fin.ext (by dsimp; omega))
  right_inv t := by
    rcases t with ⟨j, u, s⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [msbDigit_msbDigitEquiv]
      split_ifs <;> first | rfl | omega
    · apply (msbDigit_injective k p.val)
      ext i
      dsimp only
      rw [msbDigit_msbDigitEquiv, msbDigit_msbDigitEquiv]
      simp [i.isLt]
    · apply (msbDigit_injective k (n - p.val))
      ext i
      rw [msbDigit_msbDigitEquiv, msbDigit_msbDigitEquiv]
      have h1 : ¬ p.val + 1 + i.val < p.val := by omega
      have h2 : ¬ p.val + 1 + i.val = p.val := by omega
      simp only [h1, ↓reduceDIte, h2]
      exact congrArg (Fin.val ∘ msbDigit k (n - p.val) s) (Fin.ext (by dsimp; omega))

private lemma splitDigitEquiv_fst {k n : ℕ} (p : Fin (n + 1)) (c : Fin (k ^ (n + 1))) :
    (splitDigitEquiv k p c).1 = msbDigit k (n + 1) c p := rfl

private lemma msbDigit_splitDigitEquiv_pref {k n : ℕ} (p : Fin (n + 1)) (c : Fin (k ^ (n + 1)))
    (i : Fin p.val) :
    msbDigit k p.val (splitDigitEquiv k p c).2.1 i =
      msbDigit k (n + 1) c ⟨i.val, by omega⟩ := by
  change msbDigit k p.val
    (msbDigitEquiv k p.val fun i : Fin p.val ↦ msbDigit k (n + 1) c ⟨i.val, by omega⟩) i = _
  rw [msbDigit_msbDigitEquiv]

private lemma splitDigitEquiv_lt_iff {k n : ℕ} {p : Fin (n + 1)}
    {c₁ c₂ : Fin (k ^ (n + 1))}
    (hj : (splitDigitEquiv k p c₁).1 < (splitDigitEquiv k p c₂).1) :
    c₂ < c₁ ↔ (splitDigitEquiv k p c₂).2.1 < (splitDigitEquiv k p c₁).2.1 := by
  have hj' : msbDigit k (n + 1) c₁ p < msbDigit k (n + 1) c₂ p := by
    simpa [splitDigitEquiv_fst] using hj
  rw [lt_iff_lex_msbDigit, lt_iff_lex_msbDigit]
  change Pi.Lex (· < ·) (· < ·) (msbDigit k (n + 1) c₂) (msbDigit k (n + 1) c₁) ↔
    Pi.Lex (· < ·) (· < ·)
      (msbDigit k p.val (splitDigitEquiv k p c₂).2.1)
      (msbDigit k p.val (splitDigitEquiv k p c₁).2.1)
  constructor
  · intro hlt
    obtain ⟨q, hpref, hql⟩ := hlt
    have hq_lt : q.val < p.val := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · have hqp : q = p := Fin.ext heq.symm
        subst hqp
        exact lt_asymm hj' hql
      · have hpq : p < q := Fin.lt_def.mpr hgt
        exact hj'.ne (hpref p hpq).symm
    refine ⟨⟨q.val, hq_lt⟩, ?_, ?_⟩
    · intro r hr
      rw [msbDigit_splitDigitEquiv_pref, msbDigit_splitDigitEquiv_pref]
      exact hpref ⟨r.val, by omega⟩ (Fin.lt_def.mpr hr)
    · rw [msbDigit_splitDigitEquiv_pref, msbDigit_splitDigitEquiv_pref]
      exact hql
  · intro hlt
    obtain ⟨q, hpref, hql⟩ := hlt
    refine ⟨⟨q.val, by omega⟩, ?_, ?_⟩
    · intro r hr
      have hrp : r.val < p.val := lt_trans (Fin.lt_def.mp hr) q.isLt
      have h1 := hpref ⟨r.val, hrp⟩ hr
      rwa [msbDigit_splitDigitEquiv_pref, msbDigit_splitDigitEquiv_pref] at h1
    · rw [msbDigit_splitDigitEquiv_pref, msbDigit_splitDigitEquiv_pref] at hql
      exact hql

private def headTailEquiv (k n : ℕ) : Fin (k ^ (n + 1)) ≃ Fin k × Fin (k ^ n) where
  toFun v :=
    (msbDigit k (n + 1) v 0,
      msbDigitEquiv k n fun i : Fin n ↦ msbDigit k (n + 1) v i.succ)
  invFun p := msbDigitEquiv k (n + 1) (Fin.cases p.1 (msbDigit k n p.2))
  left_inv v := by
    apply msbDigit_injective k (n + 1)
    ext i
    dsimp only
    rw [msbDigit_msbDigitEquiv]
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      simp only [Fin.cases_succ]
      rw [msbDigit_msbDigitEquiv]
  right_inv p := by
    rcases p with ⟨j, u⟩
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [msbDigit_msbDigitEquiv]
      rfl
    · apply msbDigit_injective k n
      ext i
      dsimp only
      rw [msbDigit_msbDigitEquiv, msbDigit_msbDigitEquiv]
      rfl

private lemma headTailEquiv_fst {k n : ℕ} (v : Fin (k ^ (n + 1))) :
    (headTailEquiv k n v).1 = msbDigit k (n + 1) v 0 := rfl

private lemma msbDigit_headTailEquiv_snd {k n : ℕ} (v : Fin (k ^ (n + 1))) (i : Fin n) :
    msbDigit k n (headTailEquiv k n v).2 i = msbDigit k (n + 1) v i.succ := by
  change msbDigit k n (msbDigitEquiv k n fun i : Fin n ↦ msbDigit k (n + 1) v i.succ) i = _
  rw [msbDigit_msbDigitEquiv]

private lemma headTailEquiv_lt_iff_of_fst_eq {k n : ℕ} {v₁ v₂ : Fin (k ^ (n + 1))}
    (hfst : (headTailEquiv k n v₁).1 = (headTailEquiv k n v₂).1) :
    v₁ < v₂ ↔ (headTailEquiv k n v₁).2 < (headTailEquiv k n v₂).2 := by
  have h0 : msbDigit k (n + 1) v₁ 0 = msbDigit k (n + 1) v₂ 0 := hfst
  rw [lt_iff_lex_msbDigit, lt_iff_lex_msbDigit]
  change Pi.Lex (· < ·) (· < ·) (msbDigit k (n + 1) v₁) (msbDigit k (n + 1) v₂) ↔
    Pi.Lex (· < ·) (· < ·)
      (msbDigit k n (headTailEquiv k n v₁).2)
      (msbDigit k n (headTailEquiv k n v₂).2)
  constructor
  · intro hlt
    obtain ⟨q, hpref, hql⟩ := hlt
    refine Fin.cases ?_ ?_ q hpref hql
    · intro _ h0lt; exact absurd h0 h0lt.ne
    · intro q' hpref' hql'
      refine ⟨q', fun r hr ↦ ?_, ?_⟩
      · rw [msbDigit_headTailEquiv_snd, msbDigit_headTailEquiv_snd]
        exact hpref' r.succ (Fin.succ_lt_succ_iff.mpr hr)
      · rw [msbDigit_headTailEquiv_snd, msbDigit_headTailEquiv_snd]
        exact hql'
  · intro hlt
    obtain ⟨q', hpref, hql⟩ := hlt
    refine ⟨q'.succ, ?_, ?_⟩
    · intro r hr
      refine Fin.cases ?_ ?_ r hr
      · intro _; exact h0
      · intro r' hr'
        have h1 := hpref r' (Fin.succ_lt_succ_iff.mp hr')
        rwa [msbDigit_headTailEquiv_snd, msbDigit_headTailEquiv_snd] at h1
    · rw [msbDigit_headTailEquiv_snd, msbDigit_headTailEquiv_snd] at hql
      exact hql

private lemma stablePerm_lt_iff_residual {k n : ℕ} (w : Equiv.Perm (Fin (n + 1)))
    {v₁ v₂ : Fin (k ^ (n + 1))}
    (hfst : msbDigit k (n + 1) v₁ 0 = msbDigit k (n + 1) v₂ 0) :
    stablePerm k (n + 1) w v₂ < stablePerm k (n + 1) w v₁ ↔
      stablePerm k n (w.residualPerm (m := 1) (by omega)) (headTailEquiv k n v₂).2 <
        stablePerm k n (w.residualPerm (m := 1) (by omega)) (headTailEquiv k n v₁).2 := by
  have h1 : 1 ≤ n + 1 := by omega
  set w' : Equiv.Perm (Fin n) := w.residualPerm (m := 1) h1
  set u₁ := (headTailEquiv k n v₁).2
  set u₂ := (headTailEquiv k n v₂).2
  let a₁ := msbDigit k (n + 1) (stablePerm k (n + 1) w v₁)
  let a₂ := msbDigit k (n + 1) (stablePerm k (n + 1) w v₂)
  let b₁ := msbDigit k n (stablePerm k n w' u₁)
  let b₂ := msbDigit k n (stablePerm k n w' u₂)
  have ha_w0 : a₂ (w 0) = a₁ (w 0) := by
    dsimp [a₁, a₂]
    rw [msbDigit_stablePerm_apply, msbDigit_stablePerm_apply]
    exact hfst.symm
  have hb_eq : ∀ (v : Fin (k ^ (n + 1))) (r : Fin n),
      msbDigit k (n + 1) (stablePerm k (n + 1) w v) (w.remainingVal h1 r) =
        msbDigit k n (stablePerm k n w' (headTailEquiv k n v).2) r := by
    intro v r
    have hr : r = w' (w'.symm r) := (w'.apply_symm_apply r).symm
    conv_lhs => rw [hr, Equiv.Perm.remainingVal_residualPerm w h1 (w'.symm r)]
    have hsucc : (⟨1 + (w'.symm r).val, by omega⟩ : Fin (n + 1)) = (w'.symm r).succ :=
      Fin.ext (by dsimp; omega)
    rw [hsucc, msbDigit_stablePerm_apply, msbDigit_stablePerm, msbDigit_headTailEquiv_snd]
  have hmem_rem : ∀ q : Fin (n + 1), q ≠ w 0 → q ∈ w.remainingVals 1 := by
    intro q hq
    rw [Equiv.Perm.mem_remainingVals_iff]
    by_contra hlt
    have h0 : w.symm q = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact hq (by rw [← h0, w.apply_symm_apply])
  have hrem_surj : ∀ q : Fin (n + 1), q ≠ w 0 → ∃ r : Fin n, w.remainingVal h1 r = q := by
    intro q hq
    have hmem : q ∈ (w.remainingVals 1 : Set (Fin (n + 1))) := hmem_rem q hq
    rw [← Equiv.Perm.range_remainingVal w h1] at hmem
    exact hmem
  rw [lt_iff_lex_msbDigit, lt_iff_lex_msbDigit]
  change Pi.Lex (· < ·) (· < ·) a₂ a₁ ↔ Pi.Lex (· < ·) (· < ·) b₂ b₁
  have ha_eq_b : ∀ r : Fin n, a₂ (w.remainingVal h1 r) = b₂ r ∧ a₁ (w.remainingVal h1 r) = b₁ r :=
    fun r ↦ ⟨hb_eq v₂ r, hb_eq v₁ r⟩
  constructor
  · intro hlt
    obtain ⟨q, hpref, hql⟩ := hlt
    have hqne : q ≠ w 0 := fun hq ↦ by rw [hq] at hql; exact lt_irrefl _ (ha_w0 ▸ hql)
    obtain ⟨r, rfl⟩ := hrem_surj q hqne
    refine ⟨r, ?_, ?_⟩
    · intro r' hr'
      have hlt' : w.remainingVal h1 r' < w.remainingVal h1 r :=
        (w.remainingVal_strictMono h1) hr'
      rw [← (ha_eq_b r').1, ← (ha_eq_b r').2]
      exact hpref _ hlt'
    · rw [← (ha_eq_b r).1, ← (ha_eq_b r).2]
      exact hql
  · intro hlt
    obtain ⟨r, hpref, hql⟩ := hlt
    refine ⟨w.remainingVal h1 r, ?_, ?_⟩
    · intro q hq
      by_cases hqw : q = w 0
      · subst hqw; exact ha_w0
      · obtain ⟨r', rfl⟩ := hrem_surj q hqw
        have hr' : r' < r := (w.remainingVal h1).lt_iff_lt.mp hq
        rw [(ha_eq_b r').1, (ha_eq_b r').2]
        exact hpref r' hr'
    · rw [(ha_eq_b r).1, (ha_eq_b r).2]
      exact hql

private lemma lehmerCode_zero_eq_val {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) :
    w.lehmerCode 0 = (w 0).val := by
  rw [Equiv.Perm.lehmerCode_def]
  have heq : (Finset.univ.filter fun j : Fin (n + 1) ↦ 0 < j ∧ w j < w 0) =
      (Finset.univ.filter fun x : Fin (n + 1) ↦ x < w 0).image w.symm := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hj, hlt⟩
      exact ⟨w j, hlt, w.symm_apply_apply j⟩
    · rintro ⟨x, hlt, rfl⟩
      have hne : w.symm x ≠ 0 := fun h ↦ by
        have hx : x = w 0 := by rw [← h, w.apply_symm_apply]
        exact lt_irrefl _ (hx ▸ hlt)
      exact ⟨Fin.pos_of_ne_zero hne, by simpa using hlt⟩
  rw [heq, Finset.card_image_of_injective _ w.symm.injective, Finset.filter_gt_eq_Iio,
    Fin.card_Iio]

private lemma lehmerCode_residualPerm_succ {n : ℕ} (w : Equiv.Perm (Fin (n + 1))) (i : Fin n) :
    (w.residualPerm (m := 1) (by omega)).lehmerCode i = w.lehmerCode i.succ := by
  have h1 : 1 ≤ n + 1 := by omega
  have hsucc : ∀ x : Fin n, (⟨1 + x.val, by omega⟩ : Fin (n + 1)) = x.succ :=
    fun x ↦ Fin.ext (by dsimp; omega)
  rw [Equiv.Perm.lehmerCode_def, Equiv.Perm.lehmerCode_def]
  refine Finset.card_bij (fun j _ ↦ j.succ) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨Fin.succ_lt_succ_iff.mpr hj.1, ?_⟩
    have hlt := (w.remainingVal_strictMono h1) hj.2
    rw [Equiv.Perm.remainingVal_residualPerm, Equiv.Perm.remainingVal_residualPerm,
      hsucc, hsucc] at hlt
    exact hlt
  · intro j₁ _ j₂ _ h; exact Fin.succ_injective n h
  · intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    have hpos : 0 < j'.val := by have := Fin.lt_def.mp hj'.1; dsimp at this; omega
    let j : Fin n := ⟨j'.val - 1, by omega⟩
    have hj_succ : j.succ = j' := Fin.ext (by dsimp [j]; omega)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj_succ⟩
    have hij : i.succ < j.succ := hj_succ ▸ hj'.1
    have hval : w j.succ < w i.succ := hj_succ ▸ hj'.2
    refine ⟨Fin.succ_lt_succ_iff.mp hij, (w.remainingVal h1).lt_iff_lt.mp ?_⟩
    rw [Equiv.Perm.remainingVal_residualPerm, Equiv.Perm.remainingVal_residualPerm, hsucc, hsucc]
    exact hval

/-- Recursive relation (`eq:RecursiveRelation`) for `invCount k (n + 1) w` in terms of
`w.residualPerm`. -/
theorem invCount_succ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    invCount k (n + 1) w =
      (∑ j ∈ Finset.range k,
        (k - 1 - j) * Nat.choose (k ^ (w 0).val) 2 * (k ^ (n - (w 0).val)) ^ 2) +
        k * invCount k n (w.residualPerm (m := 1) (by omega)) := by
  have hk0 : 0 < k := by omega
  have h1 : 1 ≤ n + 1 := by omega
  rw [invCount_def, invCount_def]
  set σ := stablePerm k (n + 1) w
  set w' : Equiv.Perm (Fin n) := w.residualPerm (m := 1) h1
  set σ' := stablePerm k n w'
  set S := Finset.univ.inversions σ
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    (fun p : Fin (k ^ (n + 1)) × Fin (k ^ (n + 1)) ↦
      msbDigit k (n + 1) p.1 0 < msbDigit k (n + 1) p.2 0)
  rw [← hsplit]
  congr 1
  · let p0 := w 0
    let T := Finset.univ.filter fun t : (Fin k × Fin k) ×
        (Fin (k ^ p0.val) × Fin (k ^ p0.val)) ×
        (Fin (k ^ (n - p0.val)) × Fin (k ^ (n - p0.val))) ↦
      t.1.1 < t.1.2 ∧ t.2.1.2 < t.2.1.1
    have hT_card : T.card =
        ∑ j ∈ Finset.range k,
          (k - 1 - j) * Nat.choose (k ^ p0.val) 2 * (k ^ (n - p0.val)) ^ 2 := by
      have hT_eq : T =
          (Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 < q.2) ×ˢ
            ((Finset.univ.filter fun q : Fin (k ^ p0.val) × Fin (k ^ p0.val) ↦ q.2 < q.1) ×ˢ
              (Finset.univ : Finset (Fin (k ^ (n - p0.val)) × Fin (k ^ (n - p0.val))))) := by
        ext t
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          and_true]
      rw [hT_eq, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, ← sq, card_fin_pair_lt_fst, card_fin_pair_lt, ← mul_assoc,
        Finset.sum_mul, Finset.sum_mul]
    rw [← hT_card]
    refine Finset.card_bij
      (fun p _ ↦
        let s1 := splitDigitEquiv k p0 (σ p.1)
        let s2 := splitDigitEquiv k p0 (σ p.2)
        ((s1.1, s2.1), (s1.2.1, s2.2.1), (s1.2.2, s2.2.2))) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_inversions, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨_, hσ⟩, h0⟩
      have hj : (splitDigitEquiv k p0 (σ p.1)).1 < (splitDigitEquiv k p0 (σ p.2)).1 := by
        rw [splitDigitEquiv_fst, splitDigitEquiv_fst]
        simpa [σ, p0, msbDigit_stablePerm_apply] using h0
      have hu : (splitDigitEquiv k p0 (σ p.2)).2.1 < (splitDigitEquiv k p0 (σ p.1)).2.1 :=
        (splitDigitEquiv_lt_iff hj).mp hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hj, hu⟩⟩
    · intro p₁ _ p₂ _ heq
      have h1_eq : splitDigitEquiv k p0 (σ p₁.1) = splitDigitEquiv k p0 (σ p₂.1) := by
        refine Prod.ext (congrArg (fun t ↦ t.1.1) heq) (Prod.ext ?_ ?_)
        · exact congrArg (fun t ↦ t.2.1.1) heq
        · exact congrArg (fun t ↦ t.2.2.1) heq
      have h2_eq : splitDigitEquiv k p0 (σ p₁.2) = splitDigitEquiv k p0 (σ p₂.2) := by
        refine Prod.ext (congrArg (fun t ↦ t.1.2) heq) (Prod.ext ?_ ?_)
        · exact congrArg (fun t ↦ t.2.1.2) heq
        · exact congrArg (fun t ↦ t.2.2.2) heq
      exact Prod.ext (σ.injective ((splitDigitEquiv k p0).injective h1_eq))
        (σ.injective ((splitDigitEquiv k p0).injective h2_eq))
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      let c₁ := (splitDigitEquiv k p0).symm (t.1.1, t.2.1.1, t.2.2.1)
      let c₂ := (splitDigitEquiv k p0).symm (t.1.2, t.2.1.2, t.2.2.2)
      let v₁ := σ.symm c₁
      let v₂ := σ.symm c₂
      have hc₁ : splitDigitEquiv k p0 (σ v₁) = (t.1.1, t.2.1.1, t.2.2.1) := by
        simp [v₁, c₁]
      have hc₂ : splitDigitEquiv k p0 (σ v₂) = (t.1.2, t.2.1.2, t.2.2.2) := by
        simp [v₂, c₂]
      have hj : (splitDigitEquiv k p0 (σ v₁)).1 < (splitDigitEquiv k p0 (σ v₂)).1 := by
        rw [hc₁, hc₂]; exact ht.1
      have h0 : msbDigit k (n + 1) v₁ 0 < msbDigit k (n + 1) v₂ 0 := by
        have h' : msbDigit k (n + 1) (σ v₁) (w 0) < msbDigit k (n + 1) (σ v₂) (w 0) := by
          simpa [splitDigitEquiv_fst, p0] using hj
        simpa [σ, msbDigit_stablePerm_apply] using h'
      have hv : v₁ < v₂ := by
        rw [lt_iff_lex_msbDigit]
        exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), h0⟩
      have hc : σ v₂ < σ v₁ :=
        (splitDigitEquiv_lt_iff hj).mpr (by rw [hc₁, hc₂]; exact ht.2)
      refine ⟨(v₁, v₂), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_inversions, Finset.mem_univ, true_and]
        exact ⟨⟨hv, hc⟩, h0⟩
      · rw [hc₁, hc₂]
  · have hprod : ((Finset.univ : Finset (Fin k)) ×ˢ Finset.univ.inversions σ').card =
        k * (Finset.univ.inversions σ').card := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [← hprod]
    refine Finset.card_bij
      (fun p _ ↦ ((headTailEquiv k n p.1).1,
        ((headTailEquiv k n p.1).2, (headTailEquiv k n p.2).2))) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_inversions, Finset.mem_univ, true_and,
        Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨hpv, hpc⟩, hnlt⟩
      have hle : msbDigit k (n + 1) p.1 0 ≤ msbDigit k (n + 1) p.2 0 := by
        by_contra hgt
        have hgt' : msbDigit k (n + 1) p.2 0 < msbDigit k (n + 1) p.1 0 := not_le.mp hgt
        have hlt2 : p.2 < p.1 := lt_iff_lex_msbDigit.mpr
          ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hgt'⟩
        exact lt_asymm hpv hlt2
      have hfst : (headTailEquiv k n p.1).1 = (headTailEquiv k n p.2).1 :=
        le_antisymm hle (not_lt.mp hnlt)
      exact ⟨(headTailEquiv_lt_iff_of_fst_eq hfst).mp hpv,
        (stablePerm_lt_iff_residual w hfst).mp hpc⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_inversions, Finset.mem_univ,
        true_and] at hp₁ hp₂
      have hfst₁ : (headTailEquiv k n p₁.1).1 = (headTailEquiv k n p₁.2).1 := by
        have hle : msbDigit k (n + 1) p₁.1 0 ≤ msbDigit k (n + 1) p₁.2 0 := by
          by_contra hgt
          exact lt_asymm hp₁.1.1 (lt_iff_lex_msbDigit.mpr
            ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), not_le.mp hgt⟩)
        exact le_antisymm hle (not_lt.mp hp₁.2)
      have hfst₂ : (headTailEquiv k n p₂.1).1 = (headTailEquiv k n p₂.2).1 := by
        have hle : msbDigit k (n + 1) p₂.1 0 ≤ msbDigit k (n + 1) p₂.2 0 := by
          by_contra hgt
          exact lt_asymm hp₂.1.1 (lt_iff_lex_msbDigit.mpr
            ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), not_le.mp hgt⟩)
        exact le_antisymm hle (not_lt.mp hp₂.2)
      have heq1 : headTailEquiv k n p₁.1 = headTailEquiv k n p₂.1 :=
        Prod.ext_iff.mpr ⟨congrArg (fun t ↦ t.1) heq, congrArg (fun t ↦ t.2.1) heq⟩
      have heq2 : headTailEquiv k n p₁.2 = headTailEquiv k n p₂.2 :=
        Prod.ext_iff.mpr ⟨hfst₁.symm.trans ((congrArg (fun t ↦ t.1) heq).trans hfst₂),
          congrArg (fun t ↦ t.2.2) heq⟩
      exact Prod.ext ((headTailEquiv k n).injective heq1)
        ((headTailEquiv k n).injective heq2)
    · intro q hq
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_inversions, true_and] at hq
      let v₁ := (headTailEquiv k n).symm (q.1, q.2.1)
      let v₂ := (headTailEquiv k n).symm (q.1, q.2.2)
      have hv₁ : headTailEquiv k n v₁ = (q.1, q.2.1) := (headTailEquiv k n).apply_symm_apply _
      have hv₂ : headTailEquiv k n v₂ = (q.1, q.2.2) := (headTailEquiv k n).apply_symm_apply _
      have hfst : (headTailEquiv k n v₁).1 = (headTailEquiv k n v₂).1 := by
        rw [hv₁, hv₂]
      have hv : v₁ < v₂ :=
        (headTailEquiv_lt_iff_of_fst_eq hfst).mpr (by rw [hv₁, hv₂]; exact hq.1)
      have hc : σ v₂ < σ v₁ :=
        (stablePerm_lt_iff_residual w hfst).mpr (by rw [hv₁, hv₂]; exact hq.2)
      refine ⟨(v₁, v₂), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_inversions, Finset.mem_univ, true_and]
        have hfst' : msbDigit k (n + 1) v₁ 0 = msbDigit k (n + 1) v₂ 0 := by
          simpa [headTailEquiv_fst] using hfst
        exact ⟨⟨hv, hc⟩, not_lt.mpr hfst'.symm.le⟩
      · rw [hv₁, hv₂]

private lemma sum_range_sub_eq_choose (k : ℕ) :
    (∑ j ∈ Finset.range k, (k - 1 - j)) = Nat.choose k 2 := by
  rw [Finset.sum_range_reflect (fun j ↦ j) k, Finset.sum_range_id, Nat.choose_two_right]

/-- First closed-form Lehmer code inversion formula (`thm:Lehmer`, $\mathbb{N}$ form). -/
theorem invCount_eq_choose_sum {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (w : Equiv.Perm (Fin n)) :
    invCount k n w =
      Nat.choose k 2 * ∑ i : Fin n,
        Nat.choose (k ^ w.lehmerCode i) 2 *
          k ^ (2 * n - (i.val + 1) - 2 * w.lehmerCode i - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [invCount_succ hk m w, ih, Fin.sum_univ_succ, ← Finset.sum_mul, ← Finset.sum_mul,
      sum_range_sub_eq_choose, ← lehmerCode_zero_eq_val w]
    have hc0 : w.lehmerCode 0 ≤ m := by
      have := w.lehmerCode_lt 0; simp only [Fin.val_zero, Nat.sub_zero] at this; omega
    have hexp0 : (k ^ (m - w.lehmerCode 0)) ^ 2 =
        k ^ (2 * (m + 1) - ((0 : Fin (m + 1)).val + 1) - 2 * w.lehmerCode 0 - 1) := by
      rw [← pow_mul]; congr 1; simp only [Fin.val_zero]; omega
    rw [hexp0, mul_add (Nat.choose k 2)]
    congr 1
    · rw [mul_assoc]
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lehmerCode_residualPerm_succ]
      have hci : w.lehmerCode i.succ ≤ m - 1 - i.val := by
        have := w.lehmerCode_lt i.succ; simp only [Fin.val_succ] at this; omega
      have hexpi :
          k * (Nat.choose (k ^ w.lehmerCode i.succ) 2 *
            k ^ (2 * m - (i.val + 1) - 2 * w.lehmerCode i.succ - 1)) =
          Nat.choose (k ^ w.lehmerCode i.succ) 2 *
            k ^ (2 * (m + 1) - (i.succ.val + 1) - 2 * w.lehmerCode i.succ - 1) := by
        rw [mul_left_comm, ← pow_succ']
        congr 2; simp only [Fin.val_succ]; omega
      rw [mul_left_comm k, hexpi]

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right, mul_add, ih]
    cases r with
    | zero => simp
    | succ r' => simp only [Nat.add_sub_cancel]; ring

/-- Cleared-denominator closed-form Lehmer code inversion formula (`thm:Lehmer`, $\mathbb{N}$
form). -/
theorem four_mul_invCount_eq {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (w : Equiv.Perm (Fin n)) :
    4 * invCount k n w =
      k ^ n * (k - 1) * ∑ i : Fin n,
        (k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - w.lehmerCode i)) := by
  rw [invCount_eq_choose_sum hk n w, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set c := w.lehmerCode i
  have hci : c ≤ n - 1 - i.val := by have := w.lehmerCode_lt i; omega
  have h1 : 1 ≤ k ^ c := Nat.one_le_pow c k (by omega)
  have hterm :
      4 * Nat.choose k 2 * (Nat.choose (k ^ c) 2 *
        k ^ (2 * n - (i.val + 1) - 2 * c - 1)) =
      (2 * Nat.choose k 2) * (2 * Nat.choose (k ^ c) 2) *
        k ^ (2 * n - (i.val + 1) - 2 * c - 1) := by ring
  rw [hterm, two_mul_choose_two k, two_mul_choose_two (k ^ c)]
  have hexp1 : 1 + c + (2 * n - (i.val + 1) - 2 * c - 1) = n + (n - 1 - i.val - c) := by omega
  have hexp2 : (n - 1 - i.val - c) + c = n - 1 - i.val := by omega
  calc
    k * (k - 1) * (k ^ c * (k ^ c - 1)) * k ^ (2 * n - (i.val + 1) - 2 * c - 1)
        = (k - 1) * (k ^ 1 * k ^ c * k ^ (2 * n - (i.val + 1) - 2 * c - 1)) * (k ^ c - 1) := by
          rw [pow_one]; ring
    _ = (k - 1) * k ^ (1 + c + (2 * n - (i.val + 1) - 2 * c - 1)) * (k ^ c - 1) := by
          rw [pow_add, pow_add]
    _ = k ^ n * (k - 1) * (k ^ (n - 1 - i.val - c) * (k ^ c - 1)) := by
          rw [hexp1, pow_add]; ring
    _ = k ^ n * (k - 1) * (k ^ (n - 1 - i.val - c) * k ^ c - k ^ (n - 1 - i.val - c) * 1) := by
          congr 1; rw [Nat.mul_sub_left_distrib]
    _ = k ^ n * (k - 1) * (k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - c)) := by
          rw [← pow_add, hexp2, mul_one]

/-- Rational closed-form Lehmer code inversion formula (`thm:Lehmer`, $\mathbb{Q}$ form). -/
theorem invCount_eq_rat {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (invCount k n w : ℚ) =
      (k : ℚ) ^ n * ((k : ℚ) - 1) / 4 *
        ∑ i : Fin n,
          ((k : ℚ) ^ (n - 1 - i.val) - (k : ℚ) ^ (n - 1 - i.val - w.lehmerCode i)) := by
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (four_mul_invCount_eq hk n w)
  have hk1 : 1 ≤ k := by omega
  have hle : ∀ i : Fin n,
      k ^ (n - 1 - i.val - w.lehmerCode i) ≤ k ^ (n - 1 - i.val) := fun i ↦
    Nat.pow_le_pow_right hk1 (by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sum, Nat.cast_sub hk1,
    Nat.cast_one] at hnat
  have hsub : (∑ i : Fin n, ((k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - w.lehmerCode i) : ℕ) :
      ℚ)) = ∑ i : Fin n,
        ((k : ℚ) ^ (n - 1 - i.val) - (k : ℚ) ^ (n - 1 - i.val - w.lehmerCode i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (hle i), Nat.cast_pow, Nat.cast_pow]
  rw [hsub] at hnat
  linarith

end RecursiveAndClosedForm

/-! ### 3. Inversion Examples and Radix-$k$ Digit-Reversal Maximality -/

section ExamplesAndRadixK

/-- The identity permutation produces zero inversions in `stablePerm k n 1 = 1`. -/
@[simp]
theorem invCount_one (k n : ℕ) : invCount k n 1 = 0 := by
  rw [invCount_def, stablePerm_one, Equiv.Perm.coe_one, Finset.inversions_id, Finset.card_empty]

/-- Example: permutation `132` (`![0, 2, 1]`) gives `Nat.choose k 2 * k * Nat.choose k 2`
inversions. -/
theorem invCount_ex_132 {k : ℕ} (hk : 2 ≤ k) :
    let w : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
    invCount k 3 w = Nat.choose k 2 * k * Nat.choose k 2 := by
  intro w
  have hc : w.lehmerCode = ![0, 1, 0] := by ext i; fin_cases i <;> decide
  rw [invCount_eq_choose_sum hk 3 w, hc, Fin.sum_univ_three]
  simp
  ring

/-- Concrete `k = 2` evaluation of Example `132`: `invCount 2 3 w = 2`. -/
theorem invCount_two_three_ex_132 :
    let w : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
    invCount 2 3 w = 2 := by
  intro w
  rw [invCount_ex_132 (by omega)]
  decide

/-- Example (`ex:Radixk`): `stablePerm k n Fin.revPerm` reverses the base-$k$ digits of every
chip index. -/
theorem msbDigit_stablePerm_revPerm (k n : ℕ) (v : Fin (k ^ n)) (i : Fin n) :
    msbDigit k n (stablePerm k n Fin.revPerm v) i = msbDigit k n v (Fin.rev i) := by
  rw [msbDigit_stablePerm]
  rfl

/-- The reversal permutation `Fin.revPerm` has maximal Lehmer code entries `n - 1 - i.val`. -/
@[simp]
theorem lehmerCode_revPerm (n : ℕ) (i : Fin n) :
    (Fin.revPerm : Equiv.Perm (Fin n)).lehmerCode i = n - 1 - i.val := by
  rw [Equiv.Perm.lehmerCode_def]
  have heq : (Finset.univ.filter fun j : Fin n ↦
      i < j ∧ (Fin.revPerm : Equiv.Perm (Fin n)) j < Fin.revPerm i) =
      Finset.univ.filter fun j : Fin n ↦ i < j := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.lt_def,
      Fin.val_rev]
    omega
  rw [heq, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]

private lemma mul_sum_range_pow_rat (k n : ℕ) :
    ((k : ℚ) - 1) * ∑ j ∈ Finset.range n, (k : ℚ) ^ j = (k : ℚ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma mul_sum_pow_rat (k n : ℕ) :
    ((k : ℚ) - 1) * ∑ i : Fin n, (k : ℚ) ^ (n - 1 - i.val) = (k : ℚ) ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (k : ℚ) ^ (n - 1 - j)) n,
    Finset.sum_range_reflect (fun j ↦ (k : ℚ) ^ j) n, mul_sum_range_pow_rat]

/-- Rational inversion count formula (`ex:Radixk`) for the radix-$k$ digit-reversal permutation
`Fin.revPerm`, valid for all `n : ℕ` and `2 ≤ k`. -/
theorem invCount_revPerm_rat {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (invCount k n Fin.revPerm : ℚ) =
      ((k : ℚ) ^ (2 * n) - (n : ℚ) * (k : ℚ) ^ (n + 1) + ((n : ℚ) - 1) * (k : ℚ) ^ n) / 4 := by
  rw [invCount_eq_rat hk n Fin.revPerm]
  have hsum :
      (∑ i : Fin n, ((k : ℚ) ^ (n - 1 - i.val) -
        (k : ℚ) ^ (n - 1 - i.val - (Fin.revPerm : Equiv.Perm (Fin n)).lehmerCode i))) =
      (∑ i : Fin n, (k : ℚ) ^ (n - 1 - i.val)) - (n : ℚ) := by
    simp only [lehmerCode_revPerm, Nat.sub_self, pow_zero, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum]
  calc
    (k : ℚ) ^ n * ((k : ℚ) - 1) / 4 * ((∑ i : Fin n, (k : ℚ) ^ (n - 1 - i.val)) - (n : ℚ))
        = (k : ℚ) ^ n * (((k : ℚ) - 1) * (∑ i : Fin n, (k : ℚ) ^ (n - 1 - i.val)) -
            ((k : ℚ) - 1) * (n : ℚ)) / 4 := by ring
    _ = (k : ℚ) ^ n * (((k : ℚ) ^ n - 1) - ((k : ℚ) - 1) * (n : ℚ)) / 4 := by
          rw [mul_sum_pow_rat]
    _ = ((k : ℚ) ^ (2 * n) - (n : ℚ) * (k : ℚ) ^ (n + 1) + ((n : ℚ) - 1) * (k : ℚ) ^ n) / 4 := by
          rw [two_mul, pow_add, pow_succ]; ring

private lemma mul_le_pow_of_pos {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) : n * k ≤ k ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · simp
    · calc
        (m' + 1 + 1) * k = (m' + 1) * k + k := by ring
        _ ≤ k ^ (m' + 1) + k ^ (m' + 1) :=
          add_le_add (ih (by omega)) (le_self_pow₀ (by omega) (by omega))
        _ = 2 * k ^ (m' + 1) := by ring
        _ ≤ k * k ^ (m' + 1) := Nat.mul_le_mul_right _ hk
        _ = k ^ (m' + 1 + 1) := (pow_succ' k (m' + 1)).symm

/-- Exact $\mathbb{N}$ inversion count formula (`ex:Radixk`) for `Fin.revPerm` when `1 ≤ n` and
`2 ≤ k`. -/
theorem four_mul_invCount_revPerm {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 1 ≤ n) :
    4 * invCount k n Fin.revPerm = k ^ (2 * n) - n * k ^ (n + 1) + (n - 1) * k ^ n := by
  have hle : n * k ^ (n + 1) ≤ k ^ (2 * n) := by
    calc
      n * k ^ (n + 1) = (n * k) * k ^ n := by rw [pow_succ']; ring
      _ ≤ k ^ n * k ^ n := Nat.mul_le_mul_right _ (mul_le_pow_of_pos hk hn)
      _ = k ^ (2 * n) := by rw [← pow_add, two_mul]
  have hrat := congrArg (4 * ·) (invCount_revPerm_rat hk n)
  have hq :
      ((4 * invCount k n Fin.revPerm : ℕ) : ℚ) =
        ((k ^ (2 * n) - n * k ^ (n + 1) + (n - 1) * k ^ n : ℕ) : ℚ) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hn,
      Nat.cast_pow, Nat.cast_one]
    linarith
  exact Nat.cast_injective hq

/-- Concrete `n = 2` example: `Equiv.swap 0 1` yields `k ^ 2 * (k - 1) ^ 2 / 4` inversions. -/
theorem four_mul_invCount_two_swap {k : ℕ} (hk : 2 ≤ k) :
    4 * invCount k 2 (Equiv.swap (0 : Fin 2) 1) = k ^ 2 * (k - 1) ^ 2 := by
  have hrev : Equiv.swap (0 : Fin 2) 1 = Fin.revPerm := by ext i; fin_cases i <;> decide
  rw [hrev, four_mul_invCount_revPerm hk (by omega)]
  have hle : 2 * k ^ (2 + 1) ≤ k ^ (2 * 2) := by
    calc
      2 * k ^ (2 + 1) = (2 * k) * k ^ 2 := by ring
      _ ≤ k ^ 2 * k ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = k ^ (2 * 2) := by ring
  have hq :
      ((k ^ (2 * 2) - 2 * k ^ (2 + 1) + (2 - 1) * k ^ 2 : ℕ) : ℚ) =
        ((k ^ 2 * (k - 1) ^ 2 : ℕ) : ℚ) := by
    simp only [Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  exact Nat.cast_injective hq

/-- Counterexample to the literal display `(k^4 - 2 k^(3+1) + k^2)/4 = k^2 (k - 1)^2 / 4` in the
`n = 2` example (`sec:inversions`, `L384`; typo `k^{3+1}` for `k^{2+1}`): the two rational
expressions disagree for all `2 ≤ k`, and at `k = 2` the left-hand side equals `-3 ≠ 1`. -/
theorem ex_two_swap_exponent_typo_counterexample {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℚ) ^ 4 - 2 * (k : ℚ) ^ (3 + 1) + (k : ℚ) ^ 2) / 4 ≠
      (k : ℚ) ^ 2 * ((k : ℚ) - 1) ^ 2 / 4 ∧
    ((2 : ℚ) ^ 4 - 2 * (2 : ℚ) ^ (3 + 1) + (2 : ℚ) ^ 2) / 4 = -3 ∧
    (2 : ℚ) ^ 2 * ((2 : ℚ) - 1) ^ 2 / 4 = 1 := by
  have hk2 : (2 : ℚ) ≤ k := by exact_mod_cast hk
  refine ⟨fun h ↦ ?_, by norm_num, by norm_num⟩
  have hmul := congrArg (· * (4 : ℚ)) h
  rw [div_mul_cancel₀ _ (by norm_num), div_mul_cancel₀ _ (by norm_num)] at hmul
  change (k : ℚ) ^ 4 - 2 * (k : ℚ) ^ 4 + (k : ℚ) ^ 2 = (k : ℚ) ^ 2 * ((k : ℚ) - 1) ^ 2 at hmul
  have hdiff : 2 * (k : ℚ) ^ 3 * ((k : ℚ) - 1) = 0 := by
    have hid : (k : ℚ) ^ 2 * ((k : ℚ) - 1) ^ 2 -
        ((k : ℚ) ^ 4 - 2 * (k : ℚ) ^ 4 + (k : ℚ) ^ 2) =
        2 * (k : ℚ) ^ 3 * ((k : ℚ) - 1) := by ring
    linarith
  have hk0 : (0 : ℚ) < k := by linarith
  have hk1 : (0 : ℚ) < (k : ℚ) - 1 := by linarith
  have hpos : 0 < 2 * (k : ℚ) ^ 3 * ((k : ℚ) - 1) := by positivity
  linarith

/-- Remark (`sec:inversions`): lexicographic order of permutations does not imply inversion-count
order; for `k = 2` and `n = 4`, `2413 < 3124` lexicographically, yet
`invCount 2 4 2413 = 28 > 24 = invCount 2 4 3124`. -/
theorem invCount_ex_2413_gt_3124 :
    let w₁ : Equiv.Perm (Fin 4) := ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
    let w₂ : Equiv.Perm (Fin 4) := ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩
    toLex (⇑w₁) < toLex (⇑w₂) ∧
      invCount 2 4 w₁ = 28 ∧ invCount 2 4 w₂ = 24 ∧ invCount 2 4 w₂ < invCount 2 4 w₁ := by
  intro w₁ w₂
  have hlex : toLex (⇑w₁) < toLex (⇑w₂) :=
    ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), by decide⟩
  have hc₁ : w₁.lehmerCode = ![1, 2, 0, 0] := by ext i; fin_cases i <;> decide
  have hc₂ : w₂.lehmerCode = ![2, 0, 0, 0] := by ext i; fin_cases i <;> decide
  have h1 : invCount 2 4 w₁ = 28 := by
    have hf := four_mul_invCount_eq (k := 2) (by omega) 4 w₁
    rw [hc₁, Fin.sum_univ_four] at hf; norm_num at hf; omega
  have h2 : invCount 2 4 w₂ = 24 := by
    have hf := four_mul_invCount_eq (k := 2) (by omega) 4 w₂
    rw [hc₂, Fin.sum_univ_four] at hf; norm_num at hf; omega
  exact ⟨hlex, h1, h2, by omega⟩

end ExamplesAndRadixK

/-! ### 4. Domination Order, Divisibility, and Binary Arithmetic Progression -/

section DominationAndBinaryAP

/-- Monotonicity (`thm:inversionorder`): if `w` is dominated by `w'` in Lehmer code (`lehmerDom`),
then `invCount k n w ≤ invCount k n w'`. -/
theorem invCount_le_of_lehmerDom {k n : ℕ} (hk : 2 ≤ k) {w w' : Equiv.Perm (Fin n)}
    (h : lehmerDom w w') : invCount k n w ≤ invCount k n w' := by
  rw [lehmerDom_iff] at h
  have h4 : 4 * invCount k n w ≤ 4 * invCount k n w' := by
    rw [four_mul_invCount_eq hk n w, four_mul_invCount_eq hk n w']
    refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ ↦ ?_)
    exact Nat.sub_le_sub_left (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (h i) _)) _
  omega

/-- Maximality (`ex:Radixk`): among all `w : Equiv.Perm (Fin n)`, `Fin.revPerm` maximizes
`invCount k n w`. -/
theorem invCount_le_invCount_revPerm {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (w : Equiv.Perm (Fin n)) :
    invCount k n w ≤ invCount k n Fin.revPerm := by
  refine invCount_le_of_lehmerDom hk ((lehmerDom_iff _ _).mpr fun i ↦ ?_)
  rw [lehmerCode_revPerm]
  have := w.lehmerCode_lt i
  omega

private lemma sub_one_dvd_pow_sub_one (k c : ℕ) (hk : 1 ≤ k) : k - 1 ∣ k ^ c - 1 := by
  induction c with
  | zero => simp
  | succ r ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨k * q + 1, ?_⟩
    have h1 : 1 ≤ k ^ r := Nat.one_le_pow r k (by omega)
    calc
      k ^ (r + 1) - 1 = k * (k ^ r - 1) + (k - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
        have hkpow : k ≤ k * k ^ r := Nat.le_mul_of_pos_right k h1
        omega
      _ = k * ((k - 1) * q) + (k - 1) := by rw [hq]
      _ = (k - 1) * (k * q + 1) := by ring

/-- Divisibility (`cor:CorollaryNumInveresions`): `(k - 1) ^ 2 * k ^ n` always divides
`4 * invCount k n w`. -/
theorem denom_dvd_four_mul_invCount {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (k - 1) ^ 2 * k ^ n ∣ 4 * invCount k n w := by
  rw [four_mul_invCount_eq hk n w]
  have hdvd : k - 1 ∣ ∑ i : Fin n,
      (k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - w.lehmerCode i)) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    have hci : w.lehmerCode i ≤ n - 1 - i.val := by have := w.lehmerCode_lt i; omega
    have hexp : (n - 1 - i.val - w.lehmerCode i) + w.lehmerCode i = n - 1 - i.val := by omega
    have hfac : k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - w.lehmerCode i) =
        k ^ (n - 1 - i.val - w.lehmerCode i) * (k ^ w.lehmerCode i - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, hexp]
    rw [hfac]
    exact dvd_mul_of_dvd_right (sub_one_dvd_pow_sub_one k (w.lehmerCode i) (by omega)) _
  rcases hdvd with ⟨m, hm⟩
  exact ⟨m, by rw [hm]; ring⟩

/-- Rational integer-multiple corollary (`cor:CorollaryNumInveresions`):
`(invCount k n w : ℚ) = m * (((k - 1 : ℚ) ^ 2 * (k : ℚ) ^ n) / 4)` for some `m : ℕ`. -/
theorem invCount_rat_eq_nat_mul {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (w : Equiv.Perm (Fin n)) :
    ∃ m : ℕ, (invCount k n w : ℚ) = m * (((k - 1 : ℚ) ^ 2 * (k : ℚ) ^ n) / 4) := by
  rcases denom_dvd_four_mul_invCount hk n w with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hq := congrArg (Nat.cast : ℕ → ℚ) hm
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ k),
    Nat.cast_one] at hq
  linarith

private lemma sum_two_pow_fin (n : ℕ) : (∑ i : Fin n, 2 ^ (n - 1 - i.val)) = 2 ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ 2 ^ (n - 1 - j)) n,
    Finset.sum_range_reflect (fun j ↦ 2 ^ j) n]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega

private lemma add_one_le_two_pow (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => simp
  | succ s ih => rw [pow_succ']; omega

private lemma invCount_two_eq_mul {n : ℕ} (hn : 2 ≤ n) (w : Equiv.Perm (Fin n)) :
    invCount 2 n w =
      2 ^ (n - 2) * (2 ^ n - 1 - ∑ i : Fin n, 2 ^ (n - 1 - i.val - w.lehmerCode i)) := by
  have h4 := four_mul_invCount_eq (k := 2) (by omega) n w
  have hsub :
      (∑ i : Fin n, (2 ^ (n - 1 - i.val) - 2 ^ (n - 1 - i.val - w.lehmerCode i))) =
      2 ^ n - 1 - ∑ i : Fin n, 2 ^ (n - 1 - i.val - w.lehmerCode i) := by
    have hadd :
        (∑ i : Fin n, (2 ^ (n - 1 - i.val) - 2 ^ (n - 1 - i.val - w.lehmerCode i))) +
          ∑ i : Fin n, 2 ^ (n - 1 - i.val - w.lehmerCode i) =
        ∑ i : Fin n, 2 ^ (n - 1 - i.val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦
        Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (by omega))
    rw [sum_two_pow_fin] at hadd
    omega
  rw [hsub] at h4
  have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have : n = 2 + (n - 2) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  have hfac : 2 ^ n * (2 - 1) = 4 * 2 ^ (n - 2) := by rw [hpow]; simp
  have h4' : 4 * invCount 2 n w = 4 * (2 ^ (n - 2) *
      (2 ^ n - 1 - ∑ i : Fin n, 2 ^ (n - 1 - i.val - w.lehmerCode i))) := by
    calc
      4 * invCount 2 n w = 2 ^ n * (2 - 1) *
          (2 ^ n - 1 - ∑ i : Fin n, 2 ^ (n - 1 - i.val - w.lehmerCode i)) := h4
      _ = 4 * 2 ^ (n - 2) *
          (2 ^ n - 1 - ∑ i : Fin n, 2 ^ (n - 1 - i.val - w.lehmerCode i)) := by rw [hfac]
      _ = _ := by ring
  omega

private lemma exists_pow_two_sum (n : ℕ) :
    ∀ d : ℕ, n ≤ d → d < 2 ^ n →
      ∃ e : Fin n → ℕ, (∀ i : Fin n, e i ≤ n - 1 - i.val) ∧ ∑ i : Fin n, 2 ^ (e i) = d := by
  induction n with
  | zero =>
    intro d _ hlt
    have : d = 0 := by simpa using hlt
    subst this
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ m ih =>
    intro d hd hlt
    have ha_ex : ∃ a ≤ m, m ≤ d - 2 ^ a ∧ d - 2 ^ a < 2 ^ m ∧ 2 ^ a ≤ d := by
      rcases m with _ | m'
      · have hd1 : d = 1 := by omega
        subst hd1
        exact ⟨0, le_rfl, by simp, by simp, by simp⟩
      · have hle_m : m' + 1 ≤ 2 ^ m' := by have := add_one_le_two_pow m'; omega
        have h2m : 2 * 2 ^ m' = 2 ^ (m' + 1) := (pow_succ' 2 m').symm
        by_cases hc1 : d ≤ 2 ^ (m' + 1)
        · exact ⟨0, by omega, by simp; omega, by simp; omega, by simp; omega⟩
        · by_cases hc2 : 2 ^ (m' + 1) + (m' + 1) ≤ d
          · refine ⟨m' + 1, le_rfl, by omega, ?_, by omega⟩
            rw [pow_succ'] at hlt; omega
          · exact ⟨m', by omega, by omega, by omega, by omega⟩
    rcases ha_ex with ⟨a, ham, hm_le, hlt_m, h2a_le⟩
    obtain ⟨e', he'_bound, he'_sum⟩ := ih (d - 2 ^ a) hm_le hlt_m
    refine ⟨Fin.cons a e', fun i ↦ ?_, ?_⟩
    · refine Fin.cases (by simpa using ham) (fun j ↦ ?_) i
      simp only [Fin.cons_succ, Fin.val_succ]
      have := he'_bound j; omega
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, he'_sum]; omega

/-- Binary arithmetic progression characterization (`prop:k2caseInversionsArithmeticProgression`):
`Finset.univ.image (invCount 2 n)` equals `(Finset.range (2 ^ n - n)).image (2 ^ (n - 2) * ·)`.
-/
theorem image_invCount_two (n : ℕ) :
    Finset.univ.image (invCount 2 n) =
      (Finset.range (2 ^ n - n)).image fun m ↦ 2 ^ (n - 2) * m := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this; ext x; simp
  · ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      have hw : w = 1 := Subsingleton.elim w 1
      subst hw; exact ⟨0, by norm_num, by simp⟩
    · rintro ⟨m, hm, rfl⟩
      have : m = 0 := by norm_num at hm; omega
      subst this; exact ⟨1, by simp⟩
  · have hn2' : 2 ≤ n := by omega
    have hpos : n + 1 ≤ 2 ^ n := add_one_le_two_pow n
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨2 ^ n - 1 - ∑ i : Fin n, 2 ^ (n - 1 - i.val - w.lehmerCode i), ?_,
        (invCount_two_eq_mul hn2' w).symm⟩
      have hge : n ≤ ∑ i : Fin n, 2 ^ (n - 1 - i.val - w.lehmerCode i) := by
        calc
          n = ∑ _i : Fin n, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow _ 2 (by omega)
      omega
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨e, he_bound, he_sum⟩ := exists_pow_two_sum n (2 ^ n - 1 - m) (by omega) (by omega)
      let c : Fin n → ℕ := fun i ↦ n - 1 - i.val - e i
      have hc_lt : ∀ i : Fin n, c i < n - i.val := fun i ↦ by dsimp [c]; have := i.isLt; omega
      let w : Equiv.Perm (Fin n) := (Equiv.Perm.lehmerCodeEquiv n).symm ⟨c, hc_lt⟩
      refine ⟨w, ?_⟩
      rw [invCount_two_eq_mul hn2' w, Equiv.Perm.lehmerCode_lehmerCodeEquiv_symm]
      have he_eq : (∑ i : Fin n, 2 ^ (n - 1 - i.val - c i)) = ∑ i : Fin n, 2 ^ (e i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          congr 1; dsimp [c]; have := he_bound i; omega
      rw [he_eq, he_sum]; congr 1; omega

/-- Set-image form of `prop:k2caseInversionsArithmeticProgression`. -/
theorem image_invCount_two_set (n : ℕ) :
    invCount 2 n '' Set.univ = {2 ^ (n - 2) * m | m ≤ 2 ^ n - 1 - n} := by
  ext x
  have h := congrArg (x ∈ ·) (image_invCount_two n)
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range] at h
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  have hle : n + 1 ≤ 2 ^ n := add_one_le_two_pow n
  rw [h]
  exact ⟨fun ⟨m, hm, hmx⟩ ↦ ⟨m, by omega, hmx⟩, fun ⟨m, hm, hmx⟩ ↦ ⟨m, by omega, hmx⟩⟩

end DominationAndBinaryAP

/-! ### 5. Scaling by `k`, Prefix/Gap Property, and Normalized OEIS Witnesses -/

section ScalingAndPrefixGap

/-- Extend a permutation `w : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` by fixing `0`
and shifting `w` upward on successor indices. -/
def liftZeroPerm {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 fun i ↦ (w i).succ
  invFun := Fin.cases 0 fun i ↦ (w.symm i).succ
  left_inv := Fin.cases rfl fun i ↦ by simp
  right_inv := Fin.cases rfl fun i ↦ by simp

@[simp]
theorem liftZeroPerm_zero {n : ℕ} (w : Equiv.Perm (Fin n)) : liftZeroPerm w 0 = 0 := by rfl

@[simp]
theorem liftZeroPerm_succ {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    liftZeroPerm w i.succ = (w i).succ := by rfl

private lemma liftZeroPerm_symm_succ {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    (liftZeroPerm w).symm i.succ = (w.symm i).succ := by rfl

@[simp]
theorem residualPerm_liftZeroPerm {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (liftZeroPerm w).residualPerm (m := 1) (by omega) = w := by
  have h1 : 1 ≤ n + 1 := by omega
  let emb : Fin (n + 1 - 1) ↪o Fin (n + 1) :=
    OrderEmbedding.ofStrictMono Fin.succ fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h
  have hrem_mem : ∀ i : Fin (n + 1 - 1), emb i ∈ (liftZeroPerm w).remainingVals 1 := by
    intro i
    rw [Equiv.Perm.mem_remainingVals_iff]
    change 1 ≤ ((liftZeroPerm w).symm (Fin.succ i)).val
    rw [liftZeroPerm_symm_succ]
    simp
  have hemb : emb = (liftZeroPerm w).remainingVal h1 :=
    Finset.orderEmbOfFin_unique' ((liftZeroPerm w).card_remainingVals h1) hrem_mem
  ext j
  have hrem := (liftZeroPerm w).remainingVal_residualPerm h1 j
  have hsucc : (⟨1 + j.val, by omega⟩ : Fin (n + 1)) = j.succ := Fin.ext (by dsimp; omega)
  rw [hsucc, liftZeroPerm_succ, ← hemb] at hrem
  have hval := congrArg Fin.val hrem
  change (Fin.succ ((liftZeroPerm w).residualPerm h1 j)).val = (w j).val + 1 at hval
  simp only [Fin.val_succ] at hval
  omega

private lemma invCount_succ_of_lehmerCode_zero {k : ℕ} (hk : 2 ≤ k) {n : ℕ}
    {w : Equiv.Perm (Fin (n + 1))} (hc0 : w.lehmerCode 0 = 0) :
    invCount k (n + 1) w = k * invCount k n (w.residualPerm (m := 1) (by omega)) := by
  have hw0 : (w 0).val = 0 := by rw [← lehmerCode_zero_eq_val, hc0]
  rw [invCount_succ hk n w, hw0]
  simp

/-- Scaling proposition (`prop:kAResult`): `invCount k (n + 1) (liftZeroPerm w)` equals
`k * invCount k n w`. -/
theorem invCount_liftZeroPerm {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (w : Equiv.Perm (Fin n)) :
    invCount k (n + 1) (liftZeroPerm w) = k * invCount k n w := by
  have hc0 : (liftZeroPerm w).lehmerCode 0 = 0 := by
    rw [lehmerCode_zero_eq_val, liftZeroPerm_zero, Fin.val_zero]
  rw [invCount_succ_of_lehmerCode_zero hk hc0, residualPerm_liftZeroPerm]

/-- Gap proposition (`sec:inversions`): for `2 ≤ k` and `1 ≤ n`, every `k * a` with `a ∈ A(k, n)`
is strictly smaller than every `b ∈ A(k, n + 1) \ k * A(k, n)`. -/
theorem mul_invCount_lt_of_notMem {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {a b : ℕ} (ha : a ∈ Finset.univ.image (invCount k n))
    (hb : b ∈ Finset.univ.image (invCount k (n + 1)))
    (hnot : b ∉ (Finset.univ.image (invCount k n)).image (k * ·)) :
    k * a < b := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [image_invCount_two n] at ha
    rw [image_invCount_two (n + 1)] at hb
    simp only [Finset.mem_image, Finset.mem_range] at ha hb
    rcases ha with ⟨m₁, hm₁, rfl⟩
    rcases hb with ⟨m₂, hm₂, rfl⟩
    rcases Nat.eq_or_lt_of_le (show 1 ≤ n from hn) with rfl | hn2
    · have hm1_0 : m₁ = 0 := by norm_num at hm₁; omega
      subst hm1_0
      have hm2_ne : m₂ ≠ 0 := by
        intro hm20; subst hm20; apply hnot
        refine Finset.mem_image.mpr ⟨0, ?_, by simp⟩
        rw [image_invCount_two 1]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by norm_num), by simp⟩
      simp only [Nat.sub_self, pow_zero, mul_zero, one_mul]
      exact Nat.pos_of_ne_zero hm2_ne
    · have hpow : 2 * 2 ^ (n - 2) = 2 ^ (n + 1 - 2) := by
        have : n + 1 - 2 = (n - 2) + 1 := by omega
        rw [this, pow_succ']
      have hm1_lt_m2 : m₁ < m₂ := by
        by_contra hle
        apply hnot
        refine Finset.mem_image.mpr ⟨2 ^ (n - 2) * m₂, ?_, by rw [← mul_assoc, hpow]⟩
        rw [image_invCount_two n]
        exact Finset.mem_image.mpr
          ⟨m₂, Finset.mem_range.mpr (lt_of_le_of_lt (not_lt.mp hle) hm₁), rfl⟩
      rw [← mul_assoc, hpow]
      exact Nat.mul_lt_mul_of_pos_left hm1_lt_m2 (Nat.pow_pos (by omega))
  · simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    rcases ha with ⟨w, rfl⟩
    rcases hb with ⟨u, rfl⟩
    have hu0 : u.lehmerCode 0 ≠ 0 := by
      intro h0; apply hnot
      exact Finset.mem_image.mpr ⟨invCount k n (u.residualPerm (m := 1) (by omega)),
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
        (invCount_succ_of_lehmerCode_zero hk h0).symm⟩
    let u₀ : Equiv.Perm (Fin (n + 1)) := liftZeroPerm w
    rw [← invCount_liftZeroPerm hk w]
    have hcoeff_nn : (0 : ℚ) ≤ (k : ℚ) ^ (n + 1) * ((k : ℚ) - 1) := by
      have hkm1 : (0 : ℚ) ≤ (k : ℚ) - 1 := by
        linarith [show (2 : ℚ) ≤ k from by exact_mod_cast hk]
      exact mul_nonneg (by positivity) hkm1
    have hq_u0 :
        4 * (invCount k (n + 1) u₀ : ℚ) ≤
          (k : ℚ) ^ (n + 1) * ((k : ℚ) - 1) *
            ((∑ j ∈ Finset.range n, (k : ℚ) ^ j) - (n : ℚ)) := by
      have hrat := invCount_eq_rat hk (n + 1) u₀
      have hsum :
          (∑ i : Fin (n + 1), ((k : ℚ) ^ (n + 1 - 1 - i.val) -
            (k : ℚ) ^ (n + 1 - 1 - i.val - u₀.lehmerCode i))) ≤
          (∑ j ∈ Finset.range n, (k : ℚ) ^ j) - (n : ℚ) := by
        rw [Fin.sum_univ_succ]
        have hu0_0 : u₀.lehmerCode 0 = 0 := by
          rw [lehmerCode_zero_eq_val, liftZeroPerm_zero, Fin.val_zero]
        simp only [Fin.val_zero, hu0_0, Nat.sub_zero, sub_self, zero_add]
        have hle_term : ∀ j : Fin n,
            (k : ℚ) ^ (n + 1 - 1 - j.succ.val) -
              (k : ℚ) ^ (n + 1 - 1 - j.succ.val - u₀.lehmerCode j.succ) ≤
            (k : ℚ) ^ (n - 1 - j.val) - 1 := fun j ↦ by
          have hexp : n + 1 - 1 - j.succ.val = n - 1 - j.val := by
            simp only [Fin.val_succ]; omega
          rw [hexp]
          have hpow1 : (1 : ℚ) ≤ (k : ℚ) ^ (n - 1 - j.val - u₀.lehmerCode j.succ) := by
            exact_mod_cast Nat.one_le_pow _ k (by omega)
          linarith
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hle_term j
        have hsum_eq : (∑ j : Fin n, ((k : ℚ) ^ (n - 1 - j.val) - 1)) =
            (∑ j ∈ Finset.range n, (k : ℚ) ^ j) - (n : ℚ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Fin.sum_univ_eq_sum_range (fun j ↦ (k : ℚ) ^ (n - 1 - j)) n,
            Finset.sum_range_reflect (fun j ↦ (k : ℚ) ^ j) n]
        linarith
      nlinarith
    have hq_u :
        (k : ℚ) ^ (n + 1) * ((k : ℚ) - 1) * (((k : ℚ) - 1) * (k : ℚ) ^ (n - 1)) ≤
          4 * (invCount k (n + 1) u : ℚ) := by
      have hrat := invCount_eq_rat hk (n + 1) u
      have hi0 : ((k : ℚ) - 1) * (k : ℚ) ^ (n - 1) ≤
          ∑ i : Fin (n + 1), ((k : ℚ) ^ (n + 1 - 1 - i.val) -
            (k : ℚ) ^ (n + 1 - 1 - i.val - u.lehmerCode i)) := by
        have h0_le : ((k : ℚ) - 1) * (k : ℚ) ^ (n - 1) ≤
            (k : ℚ) ^ (n + 1 - 1 - (0 : Fin (n + 1)).val) -
              (k : ℚ) ^ (n + 1 - 1 - (0 : Fin (n + 1)).val - u.lehmerCode 0) := by
          simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
          have hpow : (k : ℚ) ^ (n - u.lehmerCode 0) ≤ (k : ℚ) ^ (n - 1) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ k) (by omega)
          have hkn : (k : ℚ) ^ n = (k : ℚ) * (k : ℚ) ^ (n - 1) := by
            have : n = (n - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          linarith
        have hterm0 := Finset.single_le_sum (f := fun i : Fin (n + 1) ↦
          (k : ℚ) ^ (n + 1 - 1 - i.val) - (k : ℚ) ^ (n + 1 - 1 - i.val - u.lehmerCode i))
          (fun i _ ↦ by
            have : (k : ℚ) ^ (n + 1 - 1 - i.val - u.lehmerCode i) ≤
                (k : ℚ) ^ (n + 1 - 1 - i.val) := by
              exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ k) (by omega)
            linarith)
          (Finset.mem_univ (0 : Fin (n + 1)))
        linarith
      nlinarith
    have hgap :
        (∑ j ∈ Finset.range n, (k : ℚ) ^ j) - (n : ℚ) < ((k : ℚ) - 1) * (k : ℚ) ^ (n - 1) := by
      have hk3q : (3 : ℚ) ≤ k := by exact_mod_cast hk3
      have hkn_eq : (k : ℚ) ^ n = (k : ℚ) * (k : ℚ) ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hpos_pow : (1 : ℚ) ≤ (k : ℚ) ^ (n - 1) := by
        exact_mod_cast Nat.one_le_pow (n - 1) k (by omega)
      have hn_pos : (1 : ℚ) ≤ n := by exact_mod_cast hn
      have hmul :
          ((k : ℚ) - 1) * ((∑ j ∈ Finset.range n, (k : ℚ) ^ j) - (n : ℚ)) <
            ((k : ℚ) - 1) * (((k : ℚ) - 1) * (k : ℚ) ^ (n - 1)) := by
        rw [mul_sub, mul_sum_range_pow_rat]
        have hdiff :
            ((k : ℚ) - 1) * (((k : ℚ) - 1) * (k : ℚ) ^ (n - 1)) -
              ((k : ℚ) ^ n - 1 - ((k : ℚ) - 1) * (n : ℚ)) =
              ((k : ℚ) - 3) * (k : ℚ) ^ n + (k : ℚ) ^ (n - 1) +
                ((k : ℚ) - 1) * (n : ℚ) + 1 := by
          rw [hkn_eq]; ring
        have hpos1 : (0 : ℚ) ≤ ((k : ℚ) - 3) * (k : ℚ) ^ n :=
          mul_nonneg (by linarith) (by positivity)
        have hpos2 : (0 : ℚ) ≤ ((k : ℚ) - 1) * (n : ℚ) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      exact lt_of_mul_lt_mul_left hmul (by linarith)
    have hcoeff_pos : (0 : ℚ) < (k : ℚ) ^ (n + 1) * ((k : ℚ) - 1) := by
      have hkm1 : (0 : ℚ) < (k : ℚ) - 1 := by
        linarith [show (2 : ℚ) ≤ k from by exact_mod_cast hk]
      exact mul_pos (by positivity) hkm1
    have hlt_q : (invCount k (n + 1) u₀ : ℚ) < (invCount k (n + 1) u : ℚ) := by
      have hmul := mul_lt_mul_of_pos_left hgap hcoeff_pos
      linarith
    exact_mod_cast hlt_q

/-- Rational version of the gap proposition (`sec:inversions`): `(a : ℚ) < (b : ℚ) / k`. -/
theorem invCount_lt_div_of_notMem_rat {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {a b : ℕ} (ha : a ∈ Finset.univ.image (invCount k n))
    (hb : b ∈ Finset.univ.image (invCount k (n + 1)))
    (hnot : (b : ℚ) / (k : ℚ) ∉
      ((Finset.univ.image (invCount k n)).image (Nat.cast : ℕ → ℚ))) :
    (a : ℚ) < (b : ℚ) / (k : ℚ) := by
  have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
  have hnot_nat : b ∉ (Finset.univ.image (invCount k n)).image (k * ·) := by
    intro hmem
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨c, hc, rfl⟩
    apply hnot
    refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hkpos.ne']
  have hq : (k : ℚ) * (a : ℚ) < (b : ℚ) := by
    exact_mod_cast mul_invCount_lt_of_notMem hk hn ha hb hnot_nat
  exact (lt_div_iff₀ hkpos).mpr (by linarith)

/-- Normalized integer inversion count $A'(k, n)$ defined by dividing `4 * invCount k n w` by
`(k - 1) ^ 2 * k ^ n`. -/
def normInv (k n : ℕ) (w : Equiv.Perm (Fin n)) : ℕ :=
  4 * invCount k n w / ((k - 1) ^ 2 * k ^ n)

theorem normInv_def (k n : ℕ) (w : Equiv.Perm (Fin n)) :
    normInv k n w = 4 * invCount k n w / ((k - 1) ^ 2 * k ^ n) := by rfl

theorem normInv_mul_denom {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (k - 1) ^ 2 * k ^ n * normInv k n w = 4 * invCount k n w := by
  rw [normInv_def]
  exact Nat.mul_div_cancel' (denom_dvd_four_mul_invCount hk n w)

theorem normInv_cast_rat {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (w : Equiv.Perm (Fin n)) :
    (normInv k n w : ℚ) =
      4 * (invCount k n w : ℚ) / (((k : ℚ) - 1) ^ 2 * (k : ℚ) ^ n) := by
  have hq := congrArg (Nat.cast : ℕ → ℚ) (normInv_mul_denom hk n w)
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_ofNat,
    Nat.cast_one] at hq
  have hkm1 : (0 : ℚ) < (k : ℚ) - 1 := by
    linarith [show (2 : ℚ) ≤ k from by exact_mod_cast hk]
  have hden : (((k : ℚ) - 1) ^ 2 * (k : ℚ) ^ n) ≠ 0 :=
    ne_of_gt (mul_pos (pow_pos hkm1 2) (by positivity))
  exact (eq_div_iff hden).mpr (by linarith)

@[simp]
theorem normInv_liftZeroPerm {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (w : Equiv.Perm (Fin n)) :
    normInv k (n + 1) (liftZeroPerm w) = normInv k n w := by
  have hden : 0 < (k - 1) ^ 2 * k ^ (n + 1) :=
    Nat.mul_pos (pow_pos (by omega) 2) (Nat.pow_pos (by omega))
  apply Nat.eq_of_mul_eq_mul_left hden
  rw [normInv_mul_denom hk (n + 1) (liftZeroPerm w), invCount_liftZeroPerm hk w]
  calc
    4 * (k * invCount k n w) = k * (4 * invCount k n w) := by ring
    _ = k * ((k - 1) ^ 2 * k ^ n * normInv k n w) := by rw [normInv_mul_denom hk n w]
    _ = (k - 1) ^ 2 * k ^ (n + 1) * normInv k n w := by rw [pow_succ']; ring

/-- Prefix inclusion (`sec:inversions`): every value of `normInv k n` belongs to the image of
`normInv k (n + 1)`. -/
theorem image_normInv_subset_succ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Finset.univ.image (normInv k n) ⊆ Finset.univ.image (normInv k (n + 1)) := by
  intro x hx
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨w, rfl⟩
  exact ⟨liftZeroPerm w, normInv_liftZeroPerm hk w⟩

/-- Strict prefix ordering (`sec:inversions`): every value in `A'(k, n)` is strictly smaller than
every new value in `A'(k, n + 1) \ A'(k, n)`. -/
theorem normInv_lt_of_notMem {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {x y : ℕ} (hx : x ∈ Finset.univ.image (normInv k n))
    (hy : y ∈ Finset.univ.image (normInv k (n + 1)))
    (hnot : y ∉ Finset.univ.image (normInv k n)) : x < y := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  rcases hx with ⟨w, rfl⟩
  rcases hy with ⟨u, rfl⟩
  have hden : 0 < (k - 1) ^ 2 * k ^ (n + 1) :=
    Nat.mul_pos (pow_pos (by omega) 2) (Nat.pow_pos (by omega))
  have hmul_eq : ∀ z : Equiv.Perm (Fin n),
      (k - 1) ^ 2 * k ^ (n + 1) * normInv k n z = 4 * (k * invCount k n z) := fun z ↦ by
    calc
      (k - 1) ^ 2 * k ^ (n + 1) * normInv k n z
          = k * ((k - 1) ^ 2 * k ^ n * normInv k n z) := by rw [pow_succ']; ring
      _ = k * (4 * invCount k n z) := by rw [normInv_mul_denom hk n z]
      _ = 4 * (k * invCount k n z) := by ring
  have hnot_inv : invCount k (n + 1) u ∉ (Finset.univ.image (invCount k n)).image (k * ·) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨a, ha, ha_eq⟩
    rcases Finset.mem_image.mp ha with ⟨w₀, _, rfl⟩
    apply hnot
    refine Finset.mem_image.mpr ⟨w₀, Finset.mem_univ _, Nat.eq_of_mul_eq_mul_left hden ?_⟩
    rw [normInv_mul_denom hk (n + 1) u, ← ha_eq, hmul_eq w₀]
  have hlt := mul_invCount_lt_of_notMem hk hn
    (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩) hnot_inv
  have hmul :
      (k - 1) ^ 2 * k ^ (n + 1) * normInv k n w <
        (k - 1) ^ 2 * k ^ (n + 1) * normInv k (n + 1) u := by
    rw [hmul_eq w, normInv_mul_denom hk (n + 1) u]
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)

private lemma normInv_eq_sum_div_four {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (w : Equiv.Perm (Fin n)) :
    normInv k n w =
      (∑ i : Fin n, (k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - w.lehmerCode i))) / (k - 1) := by
  have h4 := four_mul_invCount_eq hk n w
  rw [← normInv_mul_denom hk n w] at h4
  have hk_pow : 0 < k ^ n * (k - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hmul :
      k ^ n * (k - 1) * ((k - 1) * normInv k n w) =
        k ^ n * (k - 1) *
          ∑ i : Fin n, (k ^ (n - 1 - i.val) - k ^ (n - 1 - i.val - w.lehmerCode i)) := by
    calc
      k ^ n * (k - 1) * ((k - 1) * normInv k n w) = (k - 1) ^ 2 * k ^ n * normInv k n w := by ring
      _ = _ := h4
  rw [← Nat.eq_of_mul_eq_mul_left hk_pow hmul, Nat.mul_div_cancel_left _ (by omega)]

private lemma image_normInv_three_eq {k : ℕ} (hk : 2 ≤ k) :
    Finset.univ.image (normInv k 3) =
      (Finset.univ : Finset (Fin 3 × Fin 2)).image fun p ↦
        ((k ^ 2 - k ^ (2 - p.1.val)) + (k - k ^ (1 - p.2.val))) / (k - 1) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(⟨w.lehmerCode 0, w.lehmerCode_lt 0⟩, ⟨w.lehmerCode 1, w.lehmerCode_lt 1⟩), ?_⟩
    rw [normInv_eq_sum_div_four hk 3 w, Fin.sum_univ_three]
    have hc2 : w.lehmerCode 2 = 0 := w.lehmerCode_eq_zero_of_eq_sub_one rfl
    simp [hc2]
  · rintro ⟨⟨a, b⟩, rfl⟩
    let cfun : Fin 3 → ℕ := ![a.val, b.val, 0]
    have hc : ∀ i : Fin 3, cfun i < 3 - i.val := fun i ↦ by
      fin_cases i <;> simp [cfun, a.isLt, b.isLt]
    let w : Equiv.Perm (Fin 3) := (Equiv.Perm.lehmerCodeEquiv 3).symm ⟨cfun, hc⟩
    refine ⟨w, ?_⟩
    rw [normInv_eq_sum_div_four hk 3 w, Equiv.Perm.lehmerCode_lehmerCodeEquiv_symm,
      Fin.sum_univ_three]
    simp [cfun]

private lemma image_normInv_four_eq {k : ℕ} (hk : 2 ≤ k) :
    Finset.univ.image (normInv k 4) =
      (Finset.univ : Finset (Fin 4 × Fin 3 × Fin 2)).image fun p ↦
        ((k ^ 3 - k ^ (3 - p.1.val)) + (k ^ 2 - k ^ (2 - p.2.1.val)) +
          (k - k ^ (1 - p.2.2.val))) / (k - 1) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(⟨w.lehmerCode 0, w.lehmerCode_lt 0⟩,
      ⟨w.lehmerCode 1, w.lehmerCode_lt 1⟩,
      ⟨w.lehmerCode 2, w.lehmerCode_lt 2⟩), ?_⟩
    rw [normInv_eq_sum_div_four hk 4 w, Fin.sum_univ_four]
    have hc3 : w.lehmerCode 3 = 0 := w.lehmerCode_eq_zero_of_eq_sub_one rfl
    simp [hc3, add_assoc]
  · rintro ⟨⟨a, b, d⟩, rfl⟩
    let cfun : Fin 4 → ℕ := ![a.val, b.val, d.val, 0]
    have hc : ∀ i : Fin 4, cfun i < 4 - i.val := fun i ↦ by
      fin_cases i <;> simp [cfun, a.isLt, b.isLt, d.isLt]
    let w : Equiv.Perm (Fin 4) := (Equiv.Perm.lehmerCodeEquiv 4).symm ⟨cfun, hc⟩
    refine ⟨w, ?_⟩
    rw [normInv_eq_sum_div_four hk 4 w, Equiv.Perm.lehmerCode_lehmerCodeEquiv_symm,
      Fin.sum_univ_four]
    simp [cfun, add_assoc]

/-- Exact initial 14 terms of `A'(3, 4)` (`A381462`). -/
theorem image_normInv_three_four :
    Finset.univ.image (normInv 3 4) =
      {0, 1, 3, 4, 5, 9, 10, 12, 13, 14, 15, 16, 17, 18} := by
  rw [image_normInv_four_eq (by omega)]
  decide

/-- Exact initial 14 terms of `A'(4, 4)` (`A381463`). -/
theorem image_normInv_four_four :
    Finset.univ.image (normInv 4 4) =
      {0, 1, 4, 5, 6, 16, 17, 20, 21, 22, 24, 25, 26, 27} := by
  rw [image_normInv_four_eq (by omega)]
  decide

/-- Concrete `k = 3, n = 3` inversion-count image (`sec:inversions`). -/
theorem image_invCount_three_three :
    Finset.univ.image (invCount 3 3) = {0, 27, 81, 108, 135} := by
  have hfn : invCount 3 3 = (27 * ·) ∘ normInv 3 3 := funext fun w ↦ by
    have h := normInv_mul_denom (k := 3) (by omega) 3 w; dsimp; omega
  rw [hfn, ← Finset.image_image, image_normInv_three_eq (by omega)]
  decide

/-- Concrete `k = 3, n = 4` inversion-count image (`sec:inversions`). -/
theorem image_invCount_three_four :
    Finset.univ.image (invCount 3 4) =
      {0, 81, 243, 324, 405, 729, 810, 972, 1053, 1134, 1215, 1296, 1377, 1458} := by
  have hfn : invCount 3 4 = (81 * ·) ∘ normInv 3 4 := funext fun w ↦ by
    have h := normInv_mul_denom (k := 3) (by omega) 4 w; dsimp; omega
  rw [hfn, ← Finset.image_image, image_normInv_three_four]
  decide

end ScalingAndPrefixGap

end Papers.arxiv_2503_09577
