module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns,
   "Shifting Zeckendorf and Chung-Graham representations", arXiv:2507.06162 (v1),
   https://arxiv.org/abs/2507.06162v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06162.Defs

/-!
# Chung–Graham Representations, Shift Identities, and Minimal-Index Classes

Formalization of the Chung–Graham representation theorem,
the golden-ratio and Fibonacci shift identities from Section 3 (`fib_mul_goldenRatio`,
`fib_mul_goldenRatio_sq` for `\label{phif}`, and `\label{sh1}`–`\label{sh4}`),
and the minimal-index partition $B_{2k} = B_{2k}^{(1)} \sqcup B_{2k}^{(2)}$
with digit decompositions from Rob Burns,
*"Shifting Zeckendorf and Chung-Graham representations"* (`arXiv:2507.06162v1`).
-/

public section

namespace Papers.arxiv_2507_06162

open Nat
open PaperLib.Nat

/-! ### 1. Private Chung–Graham finitely supported sequence helpers -/

private noncomputable def cgRestrict (a : ℕ →₀ ℕ) (p : ℕ → Prop) [DecidablePred p] : ℕ →₀ ℕ :=
  Finsupp.onFinset (a.support.filter p) (fun i ↦ if p i then a i else 0)
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by
      split_ifs at hi with h; exacts [hi, (hi rfl).elim]),
      by split_ifs at hi with h; exacts [h, (hi rfl).elim]⟩

private lemma cgRestrict_apply (a : ℕ →₀ ℕ) (p : ℕ → Prop) [DecidablePred p] (i : ℕ) :
    cgRestrict a p i = if p i then a i else 0 :=
  Finsupp.onFinset_apply

private lemma isChungGrahamRep_cgRestrict {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a)
    (p : ℕ → Prop) [DecidablePred p] (hconv : ∀ i j k, p i → p j → i < k → k < j → p k) :
    IsChungGrahamRep (cgRestrict a p) := by
  rw [isChungGrahamRep_def]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i j hie hje hai haj hij ↦ ?_⟩
  · rw [cgRestrict_apply]; split_ifs; exacts [ha.le_two i, Nat.zero_le 2]
  · rw [cgRestrict_apply]; split_ifs; exacts [ha.apply_eq_zero_of_odd hi, rfl]
  · rw [cgRestrict_apply] at hai haj
    split_ifs at hai with hpi; split_ifs at haj with hpj
    obtain ⟨k, hke, hik, hkj, hak⟩ := ha.exists_zero_between hie hje hai haj hij
    exact ⟨k, hke, hik, hkj,
      by rw [cgRestrict_apply, ite_eq_left (hconv i j k hpi hpj hik hkj)]; exact hak⟩

private lemma cg_split_at (x m : ℕ) :
    ∃ j < fib (2 * m + 2), ∃ y : ℕ, x = j + y ∧
      (∀ r < m, cgDigit y r = 0) ∧ (∀ r, m ≤ r → cgDigit y r = cgDigit x r) := by
  let a := chungGraham x
  let a_lo := cgRestrict a (· < 2 * m); let a_hi := cgRestrict a (2 * m ≤ ·)
  have ha_lo := isChungGrahamRep_cgRestrict (isChungGrahamRep_chungGraham x) (· < 2 * m)
    fun _ _ _ _ hpj _ hkj ↦ lt_trans hkj hpj
  have ha_hi := isChungGrahamRep_cgRestrict (isChungGrahamRep_chungGraham x) (2 * m ≤ ·)
    fun _ _ _ hpi _ hik _ ↦ le_of_lt (lt_of_le_of_lt hpi hik)
  have hj_lt : chungGrahamEval a_lo < fib (2 * m + 2) :=
    ha_lo.eval_lt_fib fun i hi ↦ by rw [cgRestrict_apply, ite_eq_right (not_lt.mpr hi)]
  have hadd : a_lo + a_hi = a := by
    ext i; rw [Finsupp.add_apply, cgRestrict_apply, cgRestrict_apply]; split_ifs <;> omega
  have hx_eq : x = chungGrahamEval a_lo + chungGrahamEval a_hi := by
    have hev := congrArg chungGrahamEval hadd
    rw [chungGrahamEval_add, chungGrahamEval_chungGraham] at hev; exact hev.symm
  have hy_cg : chungGraham (chungGrahamEval a_hi) = a_hi := chungGraham_unique ha_hi rfl
  refine ⟨chungGrahamEval a_lo, hj_lt, chungGrahamEval a_hi, hx_eq, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [cgDigit_def, hy_cg, cgRestrict_apply, ite_eq_right (by omega)]
  · rw [cgDigit_def, hy_cg, cgRestrict_apply, ite_eq_left (by omega), cgDigit_def]

private lemma isChungGrahamRep_add_of_split {j y m : ℕ}
    (hj_sup : ∀ i, 2 * m ≤ i → chungGraham j i = 0)
    (hy_lo : ∀ i < 2 * m, chungGraham y i = 0)
    (hmid : chungGraham y (2 * m) = 0 ∨
      (chungGraham y (2 * m) = 1 ∧ HasNoUnclosedTwo (chungGraham j) m)) :
    IsChungGrahamRep (chungGraham j + chungGraham y) := by
  have hj_rep := isChungGrahamRep_chungGraham j; have hy_rep := isChungGrahamRep_chungGraham y
  rw [isChungGrahamRep_def]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i₁ i₂ hi₁ hi₂ hc₁ hc₂ hlt ↦ ?_⟩
  · rw [Finsupp.add_apply]
    rcases lt_trichotomy i (2 * m) with hlt | rfl | hgt
    · rw [hy_lo i hlt, add_zero]; exact hj_rep.le_two i
    · rcases hmid with h0 | ⟨h1, _⟩ <;> simp [hj_sup _ le_rfl, *]
    · rw [hj_sup i hgt.le, zero_add]; exact hy_rep.le_two i
  · rw [Finsupp.add_apply, hj_rep.apply_eq_zero_of_odd hi, hy_rep.apply_eq_zero_of_odd hi]
  · rw [Finsupp.add_apply] at hc₁ hc₂
    have hmid_ne : ∀ i, (chungGraham j + chungGraham y) i = 2 → i ≠ 2 * m := by
      rintro i hi rfl; rw [Finsupp.add_apply, hj_sup _ le_rfl] at hi
      rcases hmid with h0 | ⟨h1, _⟩ <;> omega
    have hi₁_ne := hmid_ne i₁ hc₁; have hi₂_ne := hmid_ne i₂ hc₂
    by_cases h₂ : i₂ < 2 * m
    · rw [hy_lo i₁ (lt_trans hlt h₂), add_zero] at hc₁; rw [hy_lo i₂ h₂, add_zero] at hc₂
      obtain ⟨t, hte, ht1, ht2, htj⟩ := hj_rep.exists_zero_between hi₁ hi₂ hc₁ hc₂ hlt
      exact ⟨t, hte, ht1, ht2, by rw [Finsupp.add_apply, htj, hy_lo t (lt_trans ht2 h₂)]⟩
    · by_cases h₁ : 2 * m < i₁
      · rw [hj_sup i₁ h₁.le, zero_add] at hc₁
        rw [hj_sup i₂ (lt_trans h₁ hlt).le, zero_add] at hc₂
        obtain ⟨t, hte, ht1, ht2, hty⟩ := hy_rep.exists_zero_between hi₁ hi₂ hc₁ hc₂ hlt
        exact ⟨t, hte, ht1, ht2, by rw [Finsupp.add_apply, hj_sup t (lt_trans h₁ ht1).le, hty]⟩
      · have hi₁_lt : i₁ < 2 * m := by omega
        have hi₂_gt : 2 * m < i₂ := by omega
        rcases hmid with h0 | ⟨_, huncl⟩
        · exact ⟨2 * m, even_two_mul m, hi₁_lt, hi₂_gt,
            by rw [Finsupp.add_apply, hj_sup _ le_rfl, h0]⟩
        · rw [hy_lo i₁ hi₁_lt, add_zero] at hc₁
          obtain ⟨t, hte, ht1, ht2, htj⟩ :=
            (hasNoUnclosedTwo_def _ _).mp huncl i₁ hi₁ hi₁_lt hc₁
          exact ⟨t, hte, ht1, lt_trans ht2 hi₂_gt, by rw [Finsupp.add_apply, htj, hy_lo t ht2]⟩

private lemma image_cgDoubleShift_cgMinClass_gen (P : ℕ → Prop) {k : ℕ} (hk : 1 ≤ k) :
    cgDoubleShift '' {n : ℕ | 1 ≤ k ∧ P (cgDigit n (k - 1)) ∧ ∀ r < k - 1, cgDigit n r = 0} =
      {n : ℕ | 1 ≤ k + 1 ∧ P (cgDigit n k) ∧ ∀ r < k, cgDigit n r = 0} := by
  ext m; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, ⟨_, hP, hzero⟩, rfl⟩
    refine ⟨by omega, ?_, fun r hr ↦ ?_⟩
    · rw [show k = (k - 1) + 1 by omega, cgDigit_cgDoubleShift_succ]; exact hP
    · rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact cgDigit_cgDoubleShift_zero n
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [cgDigit_cgDoubleShift_succ]; exact hzero r' (by omega)
  · rintro ⟨_, hP, hzero⟩
    obtain ⟨n, rfl⟩ := mem_range_cgDoubleShift_iff.mpr (hzero 0 (by omega))
    refine ⟨n, ⟨hk, ?_, fun r hr ↦ ?_⟩, rfl⟩
    · rwa [show k = (k - 1) + 1 by omega, cgDigit_cgDoubleShift_succ] at hP
    · have := hzero (r + 1) (by omega); rwa [cgDigit_cgDoubleShift_succ] at this

private lemma isChungGrahamRep_update_zero_one {a : ℕ →₀ ℕ} (ha : IsChungGrahamRep a) :
    IsChungGrahamRep (a.update 0 1) := by
  classical
  rw [isChungGrahamRep_def]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i j hie hje hai haj hij ↦ ?_⟩
  · rw [Finsupp.update_apply]; split_ifs; exacts [by decide, ha.le_two i]
  · rw [Finsupp.update_apply]; split_ifs with hi0
    · subst hi0; exact absurd hi (by decide)
    · exact ha.apply_eq_zero_of_odd hi
  · rw [Finsupp.update_apply] at hai haj
    have hi0 : i ≠ 0 := by rintro rfl; simp at hai
    have hj0 : j ≠ 0 := by rintro rfl; simp at haj
    rw [ite_eq_right hi0] at hai; rw [ite_eq_right hj0] at haj
    obtain ⟨k, hke, hik, hkj, hak⟩ := ha.exists_zero_between hie hje hai haj hij
    exact ⟨k, hke, hik, hkj, by rw [Finsupp.update_apply, ite_eq_right (by omega)]; exact hak⟩

/-! ### 2. Chung–Graham representation theorem -/

/-- **Chung–Graham's Theorem**: every natural number `n` admits a unique valid Chung–Graham
representation `a : ℕ →₀ ℕ` with `chungGrahamEval a = n`. -/
theorem chungGraham_existsUnique_rep (n : ℕ) :
    ∃! a : ℕ →₀ ℕ, IsChungGrahamRep a ∧ chungGrahamEval a = n :=
  existsUnique_isChungGrahamRep n

/-- Finite-support sum representation of a positive natural number `n` in its Chung–Graham form:
`(chungGraham n).support` is nonempty, `∑ i ∈ (chungGraham n).support, ... = n`, every support
index `i` is even, and every nonzero coefficient is `1` or `2`. -/
theorem chungGraham_finset_sum {n : ℕ} (hn : 0 < n) :
    (chungGraham n).support.Nonempty ∧
      (∑ i ∈ (chungGraham n).support, chungGraham n i * fib (i + 2) = n) ∧
      ∀ i ∈ (chungGraham n).support, Even i ∧ (chungGraham n i = 1 ∨ chungGraham n i = 2) := by
  refine ⟨?_, ?_, fun i hi ↦ ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hz : chungGraham n = 0 := Finsupp.support_eq_empty.mp hemp
    rw [chungGraham_eq_zero_iff] at hz; omega
  · have h := chungGrahamEval_chungGraham n; rwa [chungGrahamEval_def, Finsupp.sum] at h
  · have hne := Finsupp.mem_support_iff.mp hi
    have hle := (isChungGrahamRep_chungGraham n).le_two i
    refine ⟨?_, by omega⟩
    rcases Nat.even_or_odd i with hev | hodd
    · exact hev
    · exact absurd ((isChungGrahamRep_chungGraham n).apply_eq_zero_of_odd hodd) hne

/-- Strictly increasing sorted-list form of the Chung–Graham representation of `n > 0`. -/
theorem chungGraham_sorted_sum {n : ℕ} (hn : 0 < n) :
    ((chungGraham n).support.sort (· ≤ ·)).SortedLT ∧
      (((chungGraham n).support.sort (· ≤ ·)).map fun i ↦ chungGraham n i * fib (i + 2)).sum = n ∧
      ∀ i ∈ (chungGraham n).support.sort (· ≤ ·),
        Even i ∧ (chungGraham n i = 1 ∨ chungGraham n i = 2) := by
  obtain ⟨_, hsum, hprop⟩ := chungGraham_finset_sum hn
  refine ⟨Finset.sortedLT_sort _, ?_, fun i hi ↦ hprop i ((Finset.mem_sort _).mp hi)⟩
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]; exact hsum

/-! ### 3. Golden-ratio and Fibonacci shift identities (`\label{phif}`,
  `\label{sh1}`–`\label{sh4}`) -/

/-- Fibonacci–golden ratio identity `F_m * φ = F_{m+1} - (-φ)^{-m}`. -/
theorem fib_mul_goldenRatio (m : ℕ) :
    (fib m : ℝ) * Real.goldenRatio = fib (m + 1) - (-Real.goldenRatio) ^ (-(m : ℤ)) :=
  PaperLib.Real.fib_mul_goldenRatio m

/-- Fibonacci–golden ratio square identity `F_m * φ^2 = F_{m+2} - (-φ)^{-m}`. -/
theorem fib_mul_goldenRatio_sq (m : ℕ) :
    (fib m : ℝ) * Real.goldenRatio ^ 2 = fib (m + 2) - (-Real.goldenRatio) ^ (-(m : ℤ)) :=
  PaperLib.Real.fib_mul_goldenRatio_sq m

/-- Shift formula `s(n) = ⌊(n + 1) * φ⌋₊ - 1`. -/
theorem fibSuccShift_eq_floor (n : ℕ) :
    fibSuccShift n = ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - 1 :=
  PaperLib.Nat.fibSuccShift_eq_floor n

/-- Iterated shift formula `s(s(n)) = ⌊(n + 1) * φ^2⌋₊ - 2`. -/
theorem fibSuccShift_two_eq_floor (n : ℕ) :
    fibSuccShift (fibSuccShift n) = ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ - 2 :=
  PaperLib.Nat.fibSuccShift_two_eq_floor n

/-- First Fibonacci–Beatty shift identity. -/
theorem fibSuccShift_beatty_inv_fib {n m : ℕ} (hm : 3 < m) :
    fibSuccShift ((n + 1) * fib m + fib (m - 1) * ⌊(n : ℝ) / Real.goldenRatio⌋₊) =
      (n + 1) * fib (m + 1) + fib m * ⌊(n : ℝ) / Real.goldenRatio⌋₊ :=
  PaperLib.Nat.fibSuccShift_beatty_inv_fib hm

/-- Second Fibonacci–Beatty shift identity. -/
theorem fibSuccShift_beatty_add_sq_div_fib {n m : ℕ} (hm : 2 ≤ m) :
    fibSuccShift (⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib m +
        n * fib (m + 1)) =
      ⌊((n : ℝ) + Real.goldenRatio ^ 2) / Real.goldenRatio⌋₊ * fib (m + 1) +
        n * fib (m + 2) :=
  PaperLib.Nat.fibSuccShift_beatty_add_sq_div_fib hm

/-- Third Fibonacci–Beatty shift identity. -/
theorem fibSuccShift_beatty_mul_sub_fib {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    fibSuccShift (⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib m + n * fib (m - 1) - fib (m + 1)) =
      ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib (m + 1) + n * fib m - fib (m + 2) :=
  PaperLib.Nat.fibSuccShift_beatty_mul_sub_fib hn hm

/-- Fourth Fibonacci–Beatty shift identity. -/
theorem fibSuccShift_succ_mul_add_beatty_fib {n m : ℕ} (hm : 2 ≤ m) :
    fibSuccShift ((n + 1) * fib m + ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib (m + 1)) =
      (n + 1) * fib (m + 1) + ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib (m + 2) :=
  PaperLib.Nat.fibSuccShift_succ_mul_add_beatty_fib hm

/-! ### 4. Chung–Graham minimal-index classes and decompositions -/

/-- Every element of `cgMinClass k` is strictly positive. -/
theorem pos_of_mem_cgMinClass {k n : ℕ} (hn : n ∈ cgMinClass k) : 0 < n := by
  by_contra! h0; obtain rfl : n = 0 := Nat.le_zero.mp h0
  rw [mem_cgMinClass_iff, cgDigit_zero] at hn; omega

/-- Partition `B_{2k} = B_{2k}^{(1)} ∪ B_{2k}^{(2)}`. -/
theorem cgMinClass_eq_union (k : ℕ) : cgMinClass k = cgMinClassOne k ∪ cgMinClassTwo k := by
  ext n; simp only [Set.mem_union, mem_cgMinClass_iff, mem_cgMinClassOne_iff, mem_cgMinClassTwo_iff]
  have hle := cgDigit_le_two n (k - 1)
  constructor
  · rintro ⟨hk, hpos, hzero⟩
    rcases (by omega : cgDigit n (k - 1) = 1 ∨ cgDigit n (k - 1) = 2) with h1 | h2
    exacts [Or.inl ⟨hk, h1, hzero⟩, Or.inr ⟨hk, h2, hzero⟩]
  · rintro (⟨hk, h1, hzero⟩ | ⟨hk, h2, hzero⟩) <;> exact ⟨hk, by omega, hzero⟩

/-- `cgMinClassOne k` and `cgMinClassTwo k` are disjoint. -/
theorem cgMinClassOne_disjoint_cgMinClassTwo (k : ℕ) :
    Disjoint (cgMinClassOne k) (cgMinClassTwo k) := by
  rw [Set.disjoint_left]; intro n h1 h2
  rw [mem_cgMinClassOne_iff] at h1; rw [mem_cgMinClassTwo_iff] at h2; omega

/-- Distinct Chung–Graham minimal-index classes `B_{2k₁}` and `B_{2k₂}` are disjoint. -/
theorem disjoint_cgMinClass {k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    Disjoint (cgMinClass k₁) (cgMinClass k₂) := by
  rw [Set.disjoint_left]; intro n h1 h2; rw [mem_cgMinClass_iff] at h1 h2
  rcases lt_trichotomy (k₁ - 1) (k₂ - 1) with hlt | heq | hgt
  · have := h2.2.2 (k₁ - 1) hlt; omega
  · omega
  · have := h1.2.2 (k₂ - 1) hgt; omega

/-- The classes `cgMinClass k` for `k ≥ 1` partition `Set.Ioi 0`. -/
theorem iUnion_cgMinClass_eq_Ioi : (⋃ k ≥ (1 : ℕ), cgMinClass k) = Set.Ioi 0 := by
  ext n; simp only [Set.mem_iUnion, Set.mem_Ioi, exists_prop]
  refine ⟨fun ⟨_, _, hn⟩ ↦ pos_of_mem_cgMinClass hn, fun hn ↦ ?_⟩
  classical
  have hex : ∃ r, 0 < cgDigit n r := exists_cgDigit_pos_of_pos hn
  refine ⟨Nat.find hex + 1, by omega, mem_cgMinClass_iff.mpr
    ⟨by omega, Nat.find_spec hex, fun r hr ↦ by
      have hnot : ¬ 0 < cgDigit n r := Nat.find_min hex (by omega); omega⟩⟩

/-- Double-shift action on Chung–Graham minimal-index classes: for `1 ≤ k`,
`cgDoubleShift '' cgMinClass k = cgMinClass (k + 1)`. -/
theorem image_cgDoubleShift_cgMinClass {k : ℕ} (hk : 1 ≤ k) :
    cgDoubleShift '' cgMinClass k = cgMinClass (k + 1) := by
  ext m
  have hgen := Set.ext_iff.mp (image_cgDoubleShift_cgMinClass_gen (fun c ↦ 0 < c) hk) m
  simpa only [Set.mem_image, mem_cgMinClass_iff, Set.mem_ofPred_eq, Nat.add_sub_cancel] using hgen

/-- For `1 ≤ k`, `cgDoubleShift '' cgMinClassOne k = cgMinClassOne (k + 1)`. -/
theorem image_cgDoubleShift_cgMinClassOne {k : ℕ} (hk : 1 ≤ k) :
    cgDoubleShift '' cgMinClassOne k = cgMinClassOne (k + 1) := by
  ext m
  have hgen := Set.ext_iff.mp (image_cgDoubleShift_cgMinClass_gen (fun c ↦ c = 1) hk) m
  simpa only [Set.mem_image, mem_cgMinClassOne_iff, Set.mem_ofPred_eq,
    Nat.add_sub_cancel] using hgen

/-- For `1 ≤ k`, `cgDoubleShift '' cgMinClassTwo k = cgMinClassTwo (k + 1)`. -/
theorem image_cgDoubleShift_cgMinClassTwo {k : ℕ} (hk : 1 ≤ k) :
    cgDoubleShift '' cgMinClassTwo k = cgMinClassTwo (k + 1) := by
  ext m
  have hgen := Set.ext_iff.mp (image_cgDoubleShift_cgMinClass_gen (fun c ↦ c = 2) hk) m
  simpa only [Set.mem_image, mem_cgMinClassTwo_iff, Set.mem_ofPred_eq,
    Nat.add_sub_cancel] using hgen

/-- Complement of `B_2`: `Set.Ioi 0 \ cgMinClass 1 = cgDoubleShift '' Set.Ioi 0`. -/
theorem compl_cgMinClass_two_eq :
    Set.Ioi 0 \ cgMinClass 1 = cgDoubleShift '' Set.Ioi 0 := by
  rw [image_cgDoubleShift_pos]
  ext n; simp only [Set.mem_sdiff, Set.mem_Ioi, mem_cgMinClass_iff, Nat.sub_self, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hn, hnot⟩ ↦ ⟨hn, by by_contra hpos; exact hnot ⟨le_rfl, Nat.pos_of_ne_zero hpos,
    fun r hr ↦ by omega⟩⟩, fun ⟨hn, hz⟩ ↦ ⟨hn, fun ⟨_, hpos, _⟩ ↦ by omega⟩⟩

/-- Explicit characterization of `B_2^{(1)}`: `x ∈ cgMinClassOne 1` iff `x = 1` or
`x = cgDoubleShift m + 1` for some `m ≥ 1`. -/
theorem cgMinClassOne_one_eq :
    cgMinClassOne 1 = {x : ℕ | x = 1 ∨ ∃ m ≥ (1 : ℕ), x = cgDoubleShift m + 1} := by
  ext x; rw [mem_cgMinClassOne_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hx0, _⟩
    have hx_dig : chungGraham x 0 = 1 := by simpa [cgDigit_def] using hx0
    let a := (chungGraham x).update 0 0; let y := chungGrahamEval a
    have hy_eq : x = y + 1 := by
      have hev := chungGrahamEval_eq_add_update_zero (chungGraham x) 0
      rwa [chungGrahamEval_chungGraham, hx_dig, fib_two, mul_one] at hev
    have hy_cg : chungGraham y = a :=
      chungGraham_unique ((isChungGrahamRep_chungGraham x).update_zero 0) rfl
    have hy_dig : cgDigit y 0 = 0 := by
      classical
      rw [cgDigit_def, hy_cg, mul_zero]; simp [a, Finsupp.update_apply]
    rcases Nat.eq_zero_or_pos y with hy0 | hypos
    · exact Or.inl (by omega)
    · right
      have hym : y ∈ cgDoubleShift '' Set.Ioi 0 := by
        rw [image_cgDoubleShift_pos]; exact ⟨hypos, hy_dig⟩
      rcases hym with ⟨m, hm, hm_eq⟩; exact ⟨m, hm, by omega⟩
  · rintro (rfl | ⟨m, _, rfl⟩)
    · exact ⟨le_rfl, cgDigit_small_values.2.1.1, fun r hr ↦ by omega⟩
    · let y := cgDoubleShift m; let a := (chungGraham y).update 0 1
      have hy0 : chungGraham y 0 = 0 := by
        have h := cgDigit_cgDoubleShift_zero m; rwa [cgDigit_def, mul_zero] at h
      have hev : chungGrahamEval a = y + 1 := by
        rw [chungGrahamEval_update_of_apply_eq_zero hy0 1, chungGrahamEval_chungGraham, fib_two,
          one_mul]
      have hcg : chungGraham (y + 1) = a :=
        chungGraham_unique (isChungGrahamRep_update_zero_one (isChungGrahamRep_chungGraham y)) hev
      refine ⟨le_rfl, ?_, fun r hr ↦ by omega⟩
      classical
      rw [cgDigit_def, Nat.sub_self, mul_zero, hcg]; simp [a, Finsupp.update_apply]

/-- Characterization of positive integers avoiding `F_{2k}` and `2 * F_{2k}` in their Chung–Graham
representation (`cgDigit x (k - 1) = 0`) for `1 ≤ k`. -/
theorem cgDigit_eq_zero_iff_exists_add {k x : ℕ} (hk : 1 ≤ k) :
    0 < x ∧ cgDigit x (k - 1) = 0 ↔
      (1 ≤ x ∧ x < fib (2 * k)) ∨
        ∃ m > k, ∃ j < fib (2 * k), ∃ y ∈ cgMinClass m, x = j + y := by
  constructor
  · rintro ⟨hx, hd⟩
    obtain ⟨j, hj_lt, y, hx_eq, hy_lo, hy_hi⟩ := cg_split_at x (k - 1)
    have hj_lt' : j < fib (2 * k) := by rwa [show 2 * (k - 1) + 2 = 2 * k by omega] at hj_lt
    rcases Nat.eq_zero_or_pos y with hy0 | hypos
    · left; rw [hy0, add_zero] at hx_eq; exact ⟨hx, hx_eq ▸ hj_lt'⟩
    · right
      have hy_mem : y ∈ Set.Ioi 0 := hypos
      rw [← iUnion_cgMinClass_eq_Ioi, Set.mem_iUnion] at hy_mem
      rcases hy_mem with ⟨m, hm⟩; rw [Set.mem_iUnion, exists_prop] at hm
      rcases hm with ⟨_, hym⟩
      have hym' := mem_cgMinClass_iff.mp hym
      have hmk : k < m := by
        by_contra! hle
        rcases lt_or_eq_of_le hle with hlt | heqm
        · have := hy_lo (m - 1) (by omega); have := hym'.2.1; omega
        · subst heqm; have := hy_hi (m - 1) le_rfl; have := hym'.2.1; omega
      exact ⟨m, hmk, j, hj_lt', y, hym, hx_eq⟩
  · rintro (⟨hx1, hxlt⟩ | ⟨m, hmk, j, hjlt, y, hym, rfl⟩)
    · exact ⟨hx1, cgDigit_eq_zero_of_lt_fib (by rwa [show 2 * (k - 1) + 2 = 2 * k by omega])⟩
    · have hy_pos := pos_of_mem_cgMinClass hym
      have hym' := mem_cgMinClass_iff.mp hym
      have hj_sup : ∀ i, 2 * (k - 1) ≤ i → chungGraham j i = 0 :=
        support_lt_of_chungGrahamEval_lt_fib
          (by rw [chungGrahamEval_chungGraham, show 2 * (k - 1) + 2 = 2 * k by omega]; exact hjlt)
      have hy_lo : ∀ i < 2 * (k - 1), chungGraham y i = 0 := fun i hi ↦ by
        rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · simpa [cgDigit_def, two_mul] using hym'.2.2 r (by omega)
        · exact chungGraham_two_mul_add_one y r
      have hy_mid : chungGraham y (2 * (k - 1)) = 0 := by
        simpa [cgDigit_def] using hym'.2.2 (k - 1) (by omega)
      have hc := isChungGrahamRep_add_of_split hj_sup hy_lo (Or.inl hy_mid)
      have hcg := chungGraham_unique hc
        (by rw [chungGrahamEval_add, chungGrahamEval_chungGraham, chungGrahamEval_chungGraham])
      exact ⟨by omega, by rw [cgDigit_def, hcg, Finsupp.add_apply, hj_sup _ le_rfl, hy_mid]⟩

/-- Splitting a natural number `x` with `cgDigit x (k - 1) = 1` (`1 ≤ k`) into `j + y` with
`j < fib (2 * k)` and `y ∈ cgMinClassOne k`. -/
theorem exists_add_of_cgDigit_eq_one {k x : ℕ} (hk : 1 ≤ k)
    (hd : cgDigit x (k - 1) = 1) :
    ∃ j < fib (2 * k), ∃ y ∈ cgMinClassOne k, x = j + y := by
  obtain ⟨j, hj_lt, y, hx_eq, hy_lo, hy_hi⟩ := cg_split_at x (k - 1)
  have hj_lt' : j < fib (2 * k) := by rwa [show 2 * (k - 1) + 2 = 2 * k by omega] at hj_lt
  exact ⟨j, hj_lt', y, mem_cgMinClassOne_iff.mpr ⟨hk, (hy_hi (k - 1) le_rfl).trans hd, hy_lo⟩,
    hx_eq⟩

/-- If `1 ≤ k`, `j < fib (2 * k - 1)`, and `y ∈ cgMinClassOne k`, then
`cgDigit (j + y) (k - 1) = 1`. -/
theorem cgDigit_add_eq_one_of_lt_fib_odd {k j y : ℕ} (hk : 1 ≤ k)
    (hj : j < fib (2 * k - 1)) (hy : y ∈ cgMinClassOne k) :
    cgDigit (j + y) (k - 1) = 1 := by
  have hy' := mem_cgMinClassOne_iff.mp hy
  have hj_odd : j < fib (2 * (k - 1) + 1) := by
    rwa [show 2 * (k - 1) + 1 = 2 * k - 1 by omega]
  have hj_sup : ∀ i, 2 * (k - 1) ≤ i → chungGraham j i = 0 :=
    support_lt_of_chungGrahamEval_lt_fib
      (by simpa using lt_of_lt_of_le hj_odd fib_le_fib_succ)
  have hj_uncl := (isChungGrahamRep_chungGraham j).hasNoUnclosedTwo_of_eval_lt_fib_odd
    (by simpa using hj_odd)
  have hy_lo : ∀ i < 2 * (k - 1), chungGraham y i = 0 := fun i hi ↦ by
    rcases Nat.even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simpa [cgDigit_def, two_mul] using hy'.2.2 r (by omega)
    · exact chungGraham_two_mul_add_one y r
  have hy_mid : chungGraham y (2 * (k - 1)) = 1 := by simpa [cgDigit_def] using hy'.2.1
  have hc := isChungGrahamRep_add_of_split hj_sup hy_lo (Or.inr ⟨hy_mid, hj_uncl⟩)
  have hcg := chungGraham_unique hc
    (by rw [chungGrahamEval_add, chungGrahamEval_chungGraham, chungGrahamEval_chungGraham])
  rw [cgDigit_def, hcg, Finsupp.add_apply, hj_sup _ le_rfl, hy_mid]

end Papers.arxiv_2507_06162
