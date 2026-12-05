module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04227.SubstitutionContinuity

/-!
# Shared Renormalization Helpers and Quadratic-Cut-Point Example (`ex1`)

This module provides shared renormalization calculation helpers together with the quadratic
cut-point example illustrating  in Lu, Steiner, and Zou
(`arXiv:2509.04227`).

## Main declarations

* `renormIdx_succ_eq_of_match`, `shift_periodicWord_rot`,
  `strictMono_renormSubst_periodicWord_01`, `renormSubst_rot_le_of_one`,
  `renormSplit_eq_renormIdx_pred_of_diff_lt`, `cross_admissiblePairs_of_le`,
  `shift_periodicWord_10_even_odd`, `periodicWord_10_apply`,
  `replicate_10_append_1_length`, `replicate_10_append_1_getElem`:
  shared renormalization computation and periodic-word helpers.
* `ex1SeqA`, `ex1SeqB`, `prefixList_ex1SeqA_sq_add_one`, `ex1_mem_admissiblePairs`,
  `ex1_shift_ne`, `renormIdx_ex1Seq`, `renormSplit_ex1Seq`, `renormSubst_ex1Seq_w0`,
  `renormSubst_ex1Seq_w1`, `renormSubst_ex1Seq_mem_admissiblePairs`,
  `strictMono_renormSubst_ex1Seq_01`, `toLex_renormSubst_ex1Seq_01_lt`,
  `tendsto_renormSubst_ex1Seq_01`, `renormSubst_ex1Seq_10_one`,
  `toLex_lt_renormSubst_ex1Seq_10`, `strictAnti_renormSubst_ex1Seq_10`,
  `tendsto_renormSubst_ex1Seq_10`, `continuousWithinAt_holeDim_ex1Seq`.

## Source correspondence

* `uniquehd.tex` (`arXiv:2509.04227`):
  -  (lines 900--905): `ex1SeqA`, `ex1SeqB`, `ex1_mem_admissiblePairs`,
    `renormIdx_ex1Seq`, `renormSplit_ex1Seq`, `renormSubst_ex1Seq_w0`, `renormSubst_ex1Seq_w1`,
    `renormSubst_ex1Seq_mem_admissiblePairs`, `strictMono_renormSubst_ex1Seq_01`,
    `tendsto_renormSubst_ex1Seq_01`, `renormSubst_ex1Seq_10_one`, `toLex_lt_renormSubst_ex1Seq_10`,
    `strictAnti_renormSubst_ex1Seq_10`, `tendsto_renormSubst_ex1Seq_10`,
    `continuousWithinAt_holeDim_ex1Seq`.

## Formalization Notes

* In  (`uniquehd.tex` line 903), $\varphi_k((10)^\infty) \searrow \mathbf{b}$ holds
  strictly for $k \ge 2$, whereas at $k = 1$ one has $\varphi_1 = \mathrm{id}$ and
  $\varphi_1((10)^\infty) = \mathbf{b} \prec \varphi_2((10)^\infty)$ (`renormSubst_ex1Seq_10_one`,
  `strictAnti_renormSubst_ex1Seq_10`).
-/

public section

noncomputable section

open Filter Function PiNat Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2509_04227

/-! ### 0. Shared Renormalization Calculation Helpers -/

/-- Every element of `Fin 2` equals `0` or `1`. -/
theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- Extract coordinate `x s` from a matching `prefixList x n = w`. -/
theorem eq_getElem_of_prefixList_eq {x : ℕ → Fin 2} {n : ℕ} {w : List (Fin 2)}
    (h : prefixList x n = w) {s : ℕ} (hs : s < w.length) : x s = w[s]'hs := by
  subst h; exact (getElem_prefixList x n s hs).symm

/-- Step characterization of `renormIdx a b (k + 1)` via the first prefix mismatch. -/
theorem renormIdx_succ_eq_of_match {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k N : ℕ}
    (hlt : renormIdx a b k < N) (haN : a N = 1) (hbN : b (N - renormIdx a b k) = 0)
    (hpre : ∀ r, renormIdx a b k ≤ r → r < N → a r = b (r - renormIdx a b k)) :
    renormIdx a b (k + 1) = N := by
  have hstep := renormIdx_lt_succ hW ha1 hsh_a k
  have hank1 : a (renormIdx a b (k + 1)) = 1 := apply_renormIdx_eq_one hW ha1 hsh_a (k + 1)
  rcases lt_trichotomy (renormIdx a b (k + 1)) N with h1 | h_eq | h2
  · have hm := hpre (renormIdx a b (k + 1)) hstep.1.le h1
    rw [hank1, hstep.2.2.1] at hm; exact absurd hm (by decide)
  · exact h_eq
  · have hm := hstep.2.2.2 N hlt.le h2
    rw [haN, hbN] at hm; exact absurd hm (by decide)

/-- Shifting `periodicWord (u ++ v)` by `u.length` yields `periodicWord (v ++ u)`. -/
theorem shift_periodicWord_rot (u v : List (Fin 2)) (hne : v ++ u ≠ []) :
    shift u.length (periodicWord (u ++ v)) = periodicWord (v ++ u) := by
  symm
  rw [periodicWord_eq_iff_prependWord_eq hne]
  have hp : prefixList (periodicWord (u ++ v)) u.length = u :=
    List.ext_getElem (by simp) fun s _ hs2 ↦ by
      rw [getElem_prefixList, periodicWord_apply_of_lt (by simp; omega),
        List.getElem_append_left hs2]
  have htail : prependWord u (shift u.length (periodicWord (u ++ v))) = periodicWord (u ++ v) := by
    have hps := prependWord_prefixList_shift (periodicWord (u ++ v)) u.length; rwa [hp] at hps
  have h1 : prependWord u (prependWord (v ++ u) (shift u.length (periodicWord (u ++ v)))) =
      prependWord u (shift u.length (periodicWord (u ++ v))) := by
    rw [← prependWord_append, ← List.append_assoc, prependWord_append, htail,
      prependWord_periodicWord]
  simpa only [shift_length_prependWord] using congrArg (shift u.length) h1

private theorem shift_periodicWord_prefixList_eq (a : ℕ → Fin 2) {n i : ℕ} (hi : i ≤ n) :
    shift i (periodicWord (prefixList a n)) =
      periodicWord (prefixList (shift i a) (n - i) ++ prefixList a i) := by
  have hsplit : prefixList a n = prefixList a i ++ prefixList (shift i a) (n - i) := by
    simpa [Nat.add_sub_of_le hi] using prefixList_add a i (n - i)
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : i = 0 := by omega
    simp
  · have hrot := shift_periodicWord_rot (prefixList a i) (prefixList (shift i a) (n - i))
      (List.ne_nil_of_length_pos
        (by rw [List.length_append, length_prefixList, length_prefixList]; omega))
    rwa [length_prefixList, ← hsplit] at hrot

/-- Strict lexicographic increase of `(renormSubst a b k).evalSeq (periodicWord [0, 1])`.
-/
theorem strictMono_renormSubst_periodicWord_01 {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    toLex ((renormSubst a b k₁).evalSeq (periodicWord [0, 1])) <
      toLex ((renormSubst a b k₂).evalSeq (periodicWord [0, 1])) := by
  rw [(renormSubst a b k₁).evalSeq_periodicWord (by simp),
    (renormSubst a b k₂).evalSeq_periodicWord (by simp),
    renormSubst_evalWord_01 hW ha1 hsh_a hk₁, renormSubst_evalWord_01 hW ha1 hsh_a (by omega)]
  have hn_lt : renormIdx a b k₁ < renormIdx a b k₂ := (renormIdx_strictMono hW ha1 hsh_a) hlt
  have hn_pos : 1 ≤ renormIdx a b k₁ :=
    (by omega : 1 ≤ k₁ + 1).trans (add_one_le_renormIdx hW ha1 hsh_a k₁)
  refine toLex_lt_of_prefix_eq (k := renormIdx a b k₁) (fun s hs ↦ ?_) ?_
  · rw [periodicWord_apply_of_lt (by simpa using hs),
      periodicWord_apply_of_lt (by simpa using hs.trans hn_lt), getElem_prefixList,
      getElem_prefixList]
  · have hne : prefixList a (renormIdx a b k₁) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [periodicWord_apply_of_ne_nil hne, periodicWord_apply_of_lt (by simpa using hn_lt),
      getElem_prefixList, getElem_prefixList, length_prefixList, Nat.mod_self,
      (mem_admissiblePairs_iff.mp hW).1, apply_renormIdx_eq_one hW ha1 hsh_a k₁]; decide

/-- Lower bound on `(renormSubst a b k).evalSeq (periodicWord [1, 0])` by prefix rotations.
-/
theorem renormSubst_rot_le_of_one {a b : ℕ → Fin 2} (hW : (a, b) ∈ admissiblePairs)
    (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k i : ℕ} (hk : 1 ≤ k)
    (hi_lt : i < renormIdx a b k) (hai : a i = 1) :
    toLex ((renormSubst a b k).evalSeq (periodicWord [1, 0])) ≤
      toLex (periodicWord (prefixList (shift i a) (renormIdx a b k - i) ++ prefixList a i)) := by
  obtain ⟨hA0, hB0, hA_mem, _⟩ :=
    mem_admissiblePairs_iff.mp (renormSubst_mem_admissiblePairs hW ha1 hsh_a hk)
  have hA_eq : (renormSubst a b k).evalSeq (periodicWord [0, 1]) =
      periodicWord (prefixList a (renormIdx a b k)) := by
    rw [(renormSubst a b k).evalSeq_periodicWord (by simp), renormSubst_evalWord_01 hW ha1 hsh_a hk]
  have hAi : (renormSubst a b k).evalSeq (periodicWord [0, 1]) i = 1 := by
    rw [hA_eq, periodicWord_apply_of_lt (by simpa using hi_lt), getElem_prefixList]; exact hai
  have hle := ((mem_holeShift_iff_of_zero_one hA0 hB0).mp hA_mem).2 i hAi
  rwa [hA_eq, shift_periodicWord_prefixList_eq a hi_lt.le] at hle

/-- Top block length dominance implies `renormSplit a b k = renormIdx a b (k - 1)`. -/
theorem renormSplit_eq_renormIdx_pred_of_diff_lt {a b : ℕ → Fin 2}
    (hW : (a, b) ∈ admissiblePairs) (ha1 : a 1 = 1) (hsh_a : ∀ m ≥ 1, shift m a ≠ b) {k : ℕ}
    (hk : 1 ≤ k) (hdiff : ∀ j, j + 1 < k →
      renormIdx a b (j + 1) - renormIdx a b j < renormIdx a b k - renormIdx a b (k - 1)) :
    renormSplit a b k = renormIdx a b (k - 1) := by
  obtain ⟨j, hjk, hmk⟩ := exists_lt_renormSplit_eq_renormIdx hW ha1 hsh_a hk
  rcases lt_or_eq_of_le (by omega : j ≤ k - 1) with hj_lt | rfl
  · exfalso
    have hlt_diff := hdiff j (by omega)
    set nk := renormIdx a b k; set nkm1 := renormIdx a b (k - 1)
    set nj := renormIdx a b j; set dj := renormIdx a b (j + 1) - nj
    have hstep_j := renormIdx_lt_succ hW ha1 hsh_a j
    have hstep_km1 : nkm1 < nk ∧ a nkm1 = 1 ∧ b (nk - nkm1) = 0 ∧
        ∀ r, nkm1 ≤ r → r < nk → a r = b (r - nkm1) := by
      simpa [nkm1, nk, Nat.sub_add_cancel hk] using renormIdx_lt_succ hW ha1 hsh_a (k - 1)
    have hnj1_lt_nk : renormIdx a b (j + 1) < nk := (renormIdx_strictMono hW ha1 hsh_a) (by omega)
    have hle_min := renormSubst_rot_le_of_one hW ha1 hsh_a hk hstep_km1.1 hstep_km1.2.1
    rw [(renormSubst a b k).evalSeq_periodicWord (by simp),
      renormSubst_evalWord_10 hW ha1 hsh_a hk, hmk] at hle_min
    have hlt_rot : toLex (periodicWord (prefixList (shift nkm1 a) (nk - nkm1) ++
          prefixList a nkm1)) <
        toLex (periodicWord (prefixList (shift nj a) (nk - nj) ++ prefixList a nj)) := by
      refine toLex_lt_of_prefix_eq (k := dj) (fun s hs ↦ ?_) ?_
      · rw [periodicWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          getElem_prefixList, getElem_prefixList, shift_apply, shift_apply]
        have h1 := hstep_km1.2.2.2 (nkm1 + s) (by omega) (by omega)
        have h2 := hstep_j.2.2.2 (nj + s) (by omega) (by omega)
        rw [Nat.add_sub_cancel_left] at h1 h2; exact h1.trans h2.symm
      · rw [periodicWord_apply_of_lt (by simp; omega), periodicWord_apply_of_lt (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          getElem_prefixList, getElem_prefixList, shift_apply, shift_apply]
        have h1 := hstep_km1.2.2.2 (nkm1 + dj) (by omega) (by omega)
        rw [Nat.add_sub_cancel_left, hstep_j.2.2.1] at h1
        rw [h1, show nj + dj = renormIdx a b (j + 1) by omega,
          apply_renormIdx_eq_one hW ha1 hsh_a (j + 1)]; decide
    exact hlt_rot.not_ge hle_min
  · exact hmk

/-- Cross-admissibility `(a₂, b₁) ∈ admissiblePairs` from `a₁ ≤ a₂` and `b₁ ≤ b₂`. -/
theorem cross_admissiblePairs_of_le {a₁ b₁ a₂ b₂ : ℕ → Fin 2}
    (hW1 : (a₁, b₁) ∈ admissiblePairs) (hW2 : (a₂, b₂) ∈ admissiblePairs)
    (ha : toLex a₁ ≤ toLex a₂) (hb : toLex b₁ ≤ toLex b₂) :
    (a₂, b₁) ∈ admissiblePairs := by
  obtain ⟨_, hb1_0, _, hb1_mem⟩ := mem_admissiblePairs_iff.mp hW1
  obtain ⟨ha2_0, _, ha2_mem, _⟩ := mem_admissiblePairs_iff.mp hW2
  exact mem_admissiblePairs_iff.mpr ⟨ha2_0, hb1_0,
    holeShift_mono le_rfl hb ha2_mem, holeShift_mono ha le_rfl hb1_mem⟩

/-- Parity dichotomy for shifts of `periodicWord [1, 0]`. -/
theorem shift_periodicWord_10_even_odd (n : ℕ) :
    (n % 2 = 0 ∧ shift n (periodicWord [1, 0]) = periodicWord [1, 0]) ∨
      (n % 2 = 1 ∧ shift n (periodicWord [1, 0]) = periodicWord [0, 1]) := by
  have hmul : shift (n / 2 * 2) (periodicWord [1, 0]) = periodicWord [1, 0] := by
    simpa using shift_mul_length_periodicWord [1, 0] (n / 2)
  have hdiv : shift n (periodicWord [1, 0]) = shift (n % 2) (periodicWord [1, 0]) := by
    conv_lhs => rw [← Nat.div_add_mod' n 2, shift_add, hmul]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · exact .inl ⟨hn, by rw [hdiv, hn, shift_zero]⟩
  · exact .inr ⟨hn, by rw [hdiv, hn]; exact shift_periodicWord_rot [1] [0] (by simp)⟩

/-- Explicit coordinate formula for `periodicWord [1, 0]`. -/
theorem periodicWord_10_apply (n : ℕ) :
    periodicWord [1, 0] n = if n % 2 = 0 then 1 else 0 := by
  rw [periodicWord_apply_of_ne_nil (by simp : ([1, 0] : List (Fin 2)) ≠ [])]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]

/-- Length formula for `(List.replicate j [1, 0]).flatten ++ [1]`. -/
theorem replicate_10_append_1_length (j : ℕ) :
    ((List.replicate j ([1, 0] : List (Fin 2))).flatten ++ [1]).length = 2 * j + 1 := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate]; omega

/-- Coordinate formula for `(List.replicate j [1, 0]).flatten ++ [1]`. -/
theorem replicate_10_append_1_getElem (j r : ℕ) (hr : r < 2 * j + 1) :
    ((List.replicate j ([1, 0] : List (Fin 2))).flatten ++ [1])[r]'(by
        rw [replicate_10_append_1_length]; exact hr) =
      if r % 2 = 0 then 1 else 0 := by
  induction j generalizing r with
  | zero => obtain rfl : r = 0 := (by omega); rfl
  | succ j ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
    rcases r with _ | _ | r'
    · rfl
    · rfl
    · rw [Nat.add_mod_right r' 2, ← ih r' (by omega)]; rfl

/-! ### 1. Quadratic-Cut-Point Renormalization Example (`ex1SeqA`, `ex1SeqB`) -/

/-- The binary sequence $\mathbf{a} = 0\,1\,101\,(10)^2 1\,(10)^3 1 \cdots$, whose $(j + 1)$-st
block ($j \ge 0$, starting at index $j^2 + 1$) equals $(10)^j 1$ of length $2 j + 1$. -/
def ex1SeqA (n : ℕ) : Fin 2 :=
  if n = 0 then 0 else if (n - (Nat.sqrt (n - 1) ^ 2 + 1)) % 2 = 0 then 1 else 0

theorem ex1SeqA_def (n : ℕ) :
    ex1SeqA n =
      if n = 0 then 0 else if (n - (Nat.sqrt (n - 1) ^ 2 + 1)) % 2 = 0 then 1 else 0 := by
  rfl

/-- The companion right endpoint $\mathbf{b} = (10)^\infty$ for `ex1SeqA`. -/
def ex1SeqB : ℕ → Fin 2 := periodicWord [1, 0]

theorem ex1SeqB_def : ex1SeqB = periodicWord [1, 0] := by rfl

private theorem sqrt_sq_bounds (n : ℕ) :
    Nat.sqrt n ^ 2 ≤ n ∧ n < Nat.sqrt n ^ 2 + 2 * Nat.sqrt n + 1 := by
  have h1 := Nat.sqrt_le n; have h2 := Nat.lt_succ_sqrt n
  have hr1 : n.sqrt * n.sqrt = n.sqrt ^ 2 := (sq n.sqrt).symm
  have hr2 : n.sqrt.succ * n.sqrt.succ = n.sqrt ^ 2 + 2 * n.sqrt + 1 := by
    rw [Nat.succ_eq_add_one]; ring
  exact ⟨hr1 ▸ h1, hr2 ▸ h2⟩

private theorem ex1SeqA_block (j r : ℕ) (hr : r < 2 * j + 1) :
    ex1SeqA (j ^ 2 + 1 + r) = ex1SeqB r := by
  have hne : j ^ 2 + 1 + r ≠ 0 := by omega
  have hsq : Nat.sqrt (j ^ 2 + 1 + r - 1) = j := by
    rw [show j ^ 2 + 1 + r - 1 = j ^ 2 + r by omega]
    obtain ⟨hs1, hs2⟩ := sqrt_sq_bounds (j ^ 2 + r)
    set s := Nat.sqrt (j ^ 2 + r)
    rcases lt_trichotomy s j with hlt | heq | hgt
    · have hle : (s + 1) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hring : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      omega
    · exact heq
    · have hle : (j + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hring : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      omega
  simp only [ex1SeqA_def, hne, ↓reduceIte, hsq, show j ^ 2 + 1 + r - (j ^ 2 + 1) = r by omega,
    ex1SeqB_def, periodicWord_10_apply]

private theorem ex1SeqA_init :
    ex1SeqA 0 = 0 ∧ ex1SeqA 1 = 1 ∧ ex1SeqA 2 = 1 ∧ ex1SeqA 3 = 0 ∧
      ex1SeqA 4 = 1 ∧ ex1SeqA 5 = 1 :=
  ⟨rfl, ex1SeqA_block 0 0 (by omega), ex1SeqA_block 1 0 (by omega),
    ex1SeqA_block 1 1 (by omega), ex1SeqA_block 1 2 (by omega), ex1SeqA_block 2 0 (by omega)⟩

/-- Explicit block-concatenation formula for the length-$(k^2 + 1)$ prefix of `ex1SeqA`:
`0` followed by `(10)^0 1`, `(10)^1 1`, ..., `(10)^{k-1} 1`. -/
theorem prefixList_ex1SeqA_sq_add_one (k : ℕ) :
    prefixList ex1SeqA (k ^ 2 + 1) =
      [0] ++ ((List.range k).map fun j ↦ (List.replicate j [1, 0]).flatten ++ [1]).flatten := by
  induction k with
  | zero => ext i; rcases i with _ | i <;> simp [prefixList_def, ex1SeqA_def]
  | succ k ih =>
    rw [show (k + 1) ^ 2 + 1 = (k ^ 2 + 1) + (2 * k + 1) by ring, prefixList_add, ih,
      List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, List.append_assoc]
    congr 2
    refine List.ext_getElem (by rw [length_prefixList, replicate_10_append_1_length])
      fun r hr1 _ ↦ ?_
    have hr : r < 2 * k + 1 := by simpa using hr1
    rw [getElem_prefixList, shift_apply, ex1SeqA_block k r hr, ex1SeqB_def,
      periodicWord_10_apply, replicate_10_append_1_getElem k r hr]

private theorem toLex_ex1SeqB_lt_shift_of_one {m : ℕ} (hm1 : ex1SeqA m = 1) :
    toLex ex1SeqB < toLex (shift m ex1SeqA) := by
  have hm_pos : 1 ≤ m := by
    rcases eq_or_ne m 0 with rfl | h
    · simp [ex1SeqA_def] at hm1
    · omega
  obtain ⟨hj_lo, hj_hi⟩ := sqrt_sq_bounds (m - 1)
  set j := Nat.sqrt (m - 1)
  have hjsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
  set r := m - (j ^ 2 + 1)
  have hm_eq : m = j ^ 2 + 1 + r := by omega
  have hr_lt : r < 2 * j + 1 := by omega
  have hr_even : r % 2 = 0 := by
    have hb := ex1SeqA_block j r hr_lt
    rw [← hm_eq, hm1, ex1SeqB_def, periodicWord_10_apply] at hb
    by_contra hodd; simp [hodd] at hb
  let d := 2 * j + 1 - r
  refine toLex_lt_of_prefix_eq (k := d) (fun s hs ↦ ?_) ?_
  · rw [shift_apply, hm_eq, show j ^ 2 + 1 + r + s = j ^ 2 + 1 + (r + s) by omega,
      ex1SeqA_block j (r + s) (by omega), ex1SeqB_def, periodicWord_10_apply, periodicWord_10_apply,
      show (r + s) % 2 = s % 2 by omega]
  · rw [shift_apply, show m + d = (j + 1) ^ 2 + 1 + 0 by omega,
      ex1SeqA_block (j + 1) 0 (by omega), ex1SeqB_def, periodicWord_10_apply, periodicWord_10_apply]
    simp [show d % 2 = 1 by omega]

/-- The pair `(ex1SeqA, ex1SeqB)` belongs to `admissiblePairs`. -/
theorem ex1_mem_admissiblePairs : (ex1SeqA, ex1SeqB) ∈ admissiblePairs := by
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩ := ex1SeqA_init
  have hb0 : ex1SeqB 0 = 1 := rfl
  have ha_get : ∀ i (hi : i < 6), ex1SeqA i = ([0, 1, 1, 0, 1, 1] : List (Fin 2))[i]'(by
      simp; omega) := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ha0, ha1, ha2, ha3, ha4, ha5]
  have h01_lt_a : toLex (periodicWord [0, 1]) < toLex ex1SeqA := by
    refine toLex_lt_of_prefix_eq (k := 2) (fun i hi ↦ ?_) ?_
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        (rw [ha_get _ (by omega), periodicWord_apply_of_lt (by simp)]; simp)
    · rw [ha2, periodicWord_apply_of_ne_nil (by simp)]; decide
  have ha_mem : ex1SeqA ∈ holeShift ex1SeqA ex1SeqB := by
    rw [mem_holeShift_iff_of_zero_one ha0 hb0]
    refine ⟨fun m hm0 ↦ ?_, fun m hm1 ↦ (toLex_ex1SeqB_lt_shift_of_one hm1).le⟩
    rcases eq_or_ne m 0 with rfl | hm_ne
    · simp
    · obtain ⟨hj_lo, hj_hi⟩ := sqrt_sq_bounds (m - 1)
      set j := Nat.sqrt (m - 1)
      have hjsq : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      set r := m - (j ^ 2 + 1)
      have hm_eq : m = j ^ 2 + 1 + r := by omega
      have hr_lt : r < 2 * j + 1 := by omega
      have hr_odd : r % 2 = 1 := by
        have hb := ex1SeqA_block j r hr_lt
        rw [← hm_eq, hm0, ex1SeqB_def, periodicWord_10_apply] at hb
        rcases Nat.mod_two_eq_zero_or_one r with he | ho
        · simp [he] at hb
        · exact ho
      rcases lt_or_eq_of_le (by omega : r ≤ 2 * j - 1) with hr_small | hr_last
      · refine (toLex_lt_of_prefix_eq (k := 2) (fun s hs ↦ ?_) ?_).le
        · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
          · simp [hm0, ha0]
          · rw [shift_apply, hm_eq, show j ^ 2 + 1 + r + 1 = j ^ 2 + 1 + (r + 1) by omega,
              ex1SeqA_block j (r + 1) (by omega), ex1SeqB_def, periodicWord_10_apply, ha1,
              show (r + 1) % 2 = 0 by omega]; simp
        · rw [shift_apply, hm_eq, show j ^ 2 + 1 + r + 2 = j ^ 2 + 1 + (r + 2) by omega,
            ex1SeqA_block j (r + 2) (by omega), ex1SeqB_def, periodicWord_10_apply, ha2,
            show (r + 2) % 2 = 1 by omega]; decide
      · refine (toLex_lt_of_prefix_eq (k := 5) (fun s hs ↦ ?_) ?_).le
        · rw [shift_apply, ha_get s (by omega)]
          rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with
            rfl | rfl | rfl | rfl | rfl
          · simpa using hm0
          · rw [hm_eq, show j ^ 2 + 1 + r + 1 = j ^ 2 + 1 + 2 * j by omega,
              ex1SeqA_block j (2 * j) (by omega), ex1SeqB_def, periodicWord_10_apply]; simp
          · rw [show m + 2 = (j + 1) ^ 2 + 1 + 0 by omega, ex1SeqA_block (j + 1) 0 (by omega),
              ex1SeqB_def, periodicWord_10_apply]; simp
          · rw [show m + 3 = (j + 1) ^ 2 + 1 + 1 by omega, ex1SeqA_block (j + 1) 1 (by omega),
              ex1SeqB_def, periodicWord_10_apply]; simp
          · rw [show m + 4 = (j + 1) ^ 2 + 1 + 2 by omega, ex1SeqA_block (j + 1) 2 (by omega),
              ex1SeqB_def, periodicWord_10_apply]; simp
        · rw [shift_apply, show m + 5 = (j + 1) ^ 2 + 1 + 3 by omega,
            ex1SeqA_block (j + 1) 3 (by omega), ex1SeqB_def, periodicWord_10_apply, ha5]; decide
  have hb_mem : ex1SeqB ∈ holeShift ex1SeqA ex1SeqB := by
    rw [mem_holeShift_iff_le_or_le, ex1SeqB_def]; intro n
    rcases shift_periodicWord_10_even_odd n with ⟨_, heq⟩ | ⟨_, heq⟩
    · right; rw [heq, ← ex1SeqB_def]
    · left; rw [heq]; exact h01_lt_a.le
  exact ⟨ha0, hb0, ha_mem, hb_mem⟩

/-- No shift of `ex1SeqA` equals `ex1SeqB`, and no shift of `ex1SeqB` equals `ex1SeqA`. -/
theorem ex1_shift_ne (m : ℕ) :
    shift m ex1SeqA ≠ ex1SeqB ∧ shift m ex1SeqB ≠ ex1SeqA := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases fin2_eq_zero_or_one (ex1SeqA m) with hm0 | hm1
    · have h0 := congrFun h 0; rw [shift_apply, add_zero, hm0] at h0; exact zero_ne_one h0
    · exact (toLex_ex1SeqB_lt_shift_of_one hm1).ne (congrArg toLex h.symm)
  · rw [ex1SeqB_def] at h
    rcases shift_periodicWord_10_even_odd m with ⟨_, heq⟩ | ⟨_, heq⟩
    · exact one_ne_zero (congrFun (heq.symm.trans h) 0)
    · have h2 := congrFun (heq.symm.trans h) 2
      rw [periodicWord_apply_of_ne_nil (by simp), ex1SeqA_init.2.2.1] at h2
      exact zero_ne_one h2

/-- Cut-point formula $n_k = k^2 + 1$ for `(ex1SeqA, ex1SeqB)` for all $k \ge 0$. -/
theorem renormIdx_ex1Seq (k : ℕ) : renormIdx ex1SeqA ex1SeqB k = k ^ 2 + 1 := by
  have ha1 := ex1SeqA_init.2.1
  have hsh_a : ∀ m ≥ 1, shift m ex1SeqA ≠ ex1SeqB := fun m _ ↦ (ex1_shift_ne m).1
  induction k with
  | zero => simp
  | succ k ih =>
    have hksq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    refine renormIdx_succ_eq_of_match ex1_mem_admissiblePairs ha1 hsh_a (by rw [ih]; omega) ?_ ?_ ?_
    · simpa [show ex1SeqB 0 = 1 from rfl] using ex1SeqA_block (k + 1) 0 (by omega)
    · rw [ih, show (k + 1) ^ 2 + 1 - (k ^ 2 + 1) = 2 * k + 1 by omega,
        ex1SeqB_def, periodicWord_10_apply, show (2 * k + 1) % 2 = 1 by omega]; rfl
    · intro r hr1 hr2; rw [ih] at hr1 ⊢
      conv_lhs => rw [show r = k ^ 2 + 1 + (r - (k ^ 2 + 1)) by omega]
      exact ex1SeqA_block k (r - (k ^ 2 + 1)) (by omega)

/-- Optimal split formula $m_k = (k - 1)^2 + 1$ for `(ex1SeqA, ex1SeqB)` for all $k \ge 1$. -/
theorem renormSplit_ex1Seq {k : ℕ} (hk : 1 ≤ k) :
    renormSplit ex1SeqA ex1SeqB k = (k - 1) ^ 2 + 1 := by
  rw [renormSplit_eq_renormIdx_pred_of_diff_lt ex1_mem_admissiblePairs ex1SeqA_init.2.1
    (fun m _ ↦ (ex1_shift_ne m).1) hk (fun j hj ↦ by
      simp only [renormIdx_ex1Seq]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [Nat.add_sub_cancel_left] at hj ⊢
      have h1 : (1 + m) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      have h2 : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      omega), renormIdx_ex1Seq]

/-- Formula for $\varphi_k(0)$ on `(ex1SeqA, ex1SeqB)` ($k \ge 1$):
$\varphi_k(0) = 0\,1\,101\cdots (10)^{k-2} 1$. -/
theorem renormSubst_ex1Seq_w0 {k : ℕ} (hk : 1 ≤ k) :
    (renormSubst ex1SeqA ex1SeqB k).w0 =
      [0] ++ ((List.range (k - 1)).map fun j ↦
        (List.replicate j [1, 0]).flatten ++ [1]).flatten := by
  rw [renormSubst_w0 ex1_mem_admissiblePairs ex1SeqA_init.2.1 (fun m _ ↦ (ex1_shift_ne m).1) hk,
    renormSplit_ex1Seq hk, prefixList_ex1SeqA_sq_add_one]

/-- Formula for $\varphi_k(1)$ on `(ex1SeqA, ex1SeqB)` ($k \ge 1$):
$\varphi_k(1) = (10)^{k-1} 1$. -/
theorem renormSubst_ex1Seq_w1 {k : ℕ} (hk : 1 ≤ k) :
    (renormSubst ex1SeqA ex1SeqB k).w1 = (List.replicate (k - 1) [1, 0]).flatten ++ [1] := by
  have hdiff : k ^ 2 + 1 - ((k - 1) ^ 2 + 1) = 2 * (k - 1) + 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    simp only [Nat.add_sub_cancel_left]
    have : (1 + m) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
    omega
  rw [renormSubst_w1 ex1_mem_admissiblePairs ex1SeqA_init.2.1 (fun m _ ↦ (ex1_shift_ne m).1) hk,
    renormSplit_ex1Seq hk, renormIdx_ex1Seq, hdiff]
  refine List.ext_getElem (by rw [length_prefixList, replicate_10_append_1_length]) fun r hr1 _ ↦ ?_
  have hr : r < 2 * (k - 1) + 1 := by simpa using hr1
  rw [getElem_prefixList, shift_apply, ex1SeqA_block (k - 1) r hr, ex1SeqB_def,
    periodicWord_10_apply, replicate_10_append_1_getElem (k - 1) r hr]

/-- For every $k \ge 1$, $(\varphi_k((01)^\infty), \varphi_k((10)^\infty)) \in W$ for
`(ex1SeqA, ex1SeqB)`. -/
theorem renormSubst_ex1Seq_mem_admissiblePairs {k : ℕ} (hk : 1 ≤ k) :
    ((renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [0, 1]),
      (renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [1, 0])) ∈ admissiblePairs :=
  renormSubst_mem_admissiblePairs ex1_mem_admissiblePairs ex1SeqA_init.2.1
    (fun m _ ↦ (ex1_shift_ne m).1) hk

/-- Strict lexicographic increase of $\varphi_k((01)^\infty)$ for $1 \le k_1 < k_2$. -/
theorem strictMono_renormSubst_ex1Seq_01 {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hlt : k₁ < k₂) :
    toLex ((renormSubst ex1SeqA ex1SeqB k₁).evalSeq (periodicWord [0, 1])) <
      toLex ((renormSubst ex1SeqA ex1SeqB k₂).evalSeq (periodicWord [0, 1])) :=
  strictMono_renormSubst_periodicWord_01 ex1_mem_admissiblePairs ex1SeqA_init.2.1
    (fun m _ ↦ (ex1_shift_ne m).1) hk₁ hlt

/-- Strict upper bound $\varphi_k((01)^\infty) \prec \mathbf{a}$ for $k \ge 1$. -/
theorem toLex_renormSubst_ex1Seq_01_lt {k : ℕ} (hk : 1 ≤ k) :
    toLex ((renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [0, 1])) < toLex ex1SeqA :=
  toLex_renormSubst_periodicWord_01_lt ex1_mem_admissiblePairs ex1SeqA_init.2.1
    (fun m _ ↦ (ex1_shift_ne m).1) hk

/-- Convergence $\varphi_k((01)^\infty) \to \mathbf{a}$ as $k \to \infty$. -/
theorem tendsto_renormSubst_ex1Seq_01 :
    Tendsto (fun k ↦ (renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [0, 1]))
      atTop (𝓝 ex1SeqA) :=
  tendsto_renormSubst_periodicWord_01 ex1_mem_admissiblePairs ex1SeqA_init.2.1
    (fun m _ ↦ (ex1_shift_ne m).1)

private theorem renormSubst_ex1Seq_10_prefix_and_at {k : ℕ} (hk : 2 ≤ k) :
    (∀ s < 2 * k + 1,
      (renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [1, 0]) s = ex1SeqB s) ∧
      (renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [1, 0]) (2 * k + 1) = 1 := by
  have ha1 := ex1SeqA_init.2.1; have ha2 := ex1SeqA_init.2.2.1
  set w1 := (List.replicate (k - 1) ([1, 0] : List (Fin 2))).flatten ++ [1]
  set w0 := prefixList ex1SeqA ((k - 1) ^ 2 + 1)
  have hw1_len : w1.length = 2 * k - 1 := by rw [replicate_10_append_1_length]; omega
  have hw0_len : w0.length = (k - 1) ^ 2 + 1 := length_prefixList _ _
  have hkm1 : 1 ≤ k - 1 := by omega
  have hw0_ge2 : 2 ≤ w0.length := by rw [hw0_len]; nlinarith
  have hev : (renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [1, 0]) =
      periodicWord (w1 ++ w0) := by
    rw [(renormSubst ex1SeqA ex1SeqB k).evalSeq_periodicWord (by simp), BinSubst.evalWord_cons,
      BinSubst.evalWord_cons, BinSubst.evalWord_nil, List.append_nil, BinSubst.word_one,
      BinSubst.word_zero, renormSubst_ex1Seq_w1 (by omega),
      renormSubst_w0 ex1_mem_admissiblePairs ha1 (fun m _ ↦ (ex1_shift_ne m).1) (by omega),
      renormSplit_ex1Seq (by omega)]
  rw [hev]; refine ⟨fun s hs ↦ ?_, ?_⟩
  · rw [periodicWord_apply_of_lt (by rw [List.length_append, hw1_len, hw0_len]; omega)]
    rcases lt_or_ge s w1.length with hs1 | hs1
    · rw [List.getElem_append_left hs1, replicate_10_append_1_getElem (k - 1) s (by omega),
        ex1SeqB_def, periodicWord_10_apply]
    · rw [List.getElem_append_right hs1]
      rcases (by omega : s = 2 * k - 1 ∨ s = 2 * k) with rfl | rfl
      · simp only [show 2 * k - 1 - w1.length = 0 by omega, w0, getElem_prefixList, ex1SeqB_def,
          periodicWord_10_apply, show (2 * k - 1) % 2 = 1 by omega, ex1SeqA_def]; simp
      · simp only [show 2 * k - w1.length = 1 by omega, w0, getElem_prefixList, ha1, ex1SeqB_def,
          periodicWord_10_apply]; simp
  · rcases eq_or_lt_of_le hk with rfl | hk3
    · have hlen5 : (w1 ++ w0).length = 5 := by rw [List.length_append, hw1_len, hw0_len]; rfl
      rw [periodicWord_apply_of_ne_nil (List.ne_nil_of_length_pos (by omega))]
      have hidx : (2 * 2 + 1) % (w1 ++ w0).length = 0 := by rw [hlen5]
      have hlt0 : 0 < w1.length := by omega
      have hstep : (w1 ++ w0)[(2 * 2 + 1) % (w1 ++ w0).length]'(Nat.mod_lt _ (by omega)) =
          w1[0]'hlt0 := by
        simp only [hidx, List.getElem_append_left hlt0]
      exact hstep.trans (replicate_10_append_1_getElem 1 0 (by omega))
    · have hkm2 : 2 ≤ k - 1 := by omega
      have hw0_ge3 : 3 ≤ w0.length := by rw [hw0_len]; nlinarith
      rw [periodicWord_apply_of_lt (by rw [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      simp only [show 2 * k + 1 - w1.length = 2 by omega, w0, getElem_prefixList, ha2]

/-- Boundary $k = 1$ behavior on `(ex1SeqA, ex1SeqB)`: $\varphi_1((10)^\infty) = \mathbf{b}$ and
$\varphi_1((10)^\infty) \prec \varphi_2((10)^\infty)$. -/
theorem renormSubst_ex1Seq_10_one :
    (renormSubst ex1SeqA ex1SeqB 1).evalSeq (periodicWord [1, 0]) = ex1SeqB ∧
      toLex ((renormSubst ex1SeqA ex1SeqB 1).evalSeq (periodicWord [1, 0])) <
        toLex ((renormSubst ex1SeqA ex1SeqB 2).evalSeq (periodicWord [1, 0])) := by
  have h1 : (renormSubst ex1SeqA ex1SeqB 1).evalSeq (periodicWord [1, 0]) = ex1SeqB := by
    rw [(renormSubst ex1SeqA ex1SeqB 1).evalSeq_periodicWord (by simp), BinSubst.evalWord_cons,
      BinSubst.evalWord_cons, BinSubst.evalWord_nil, List.append_nil, BinSubst.word_one,
      BinSubst.word_zero, renormSubst_ex1Seq_w1 le_rfl, renormSubst_ex1Seq_w0 le_rfl]; rfl
  refine ⟨h1, ?_⟩; rw [h1]
  obtain ⟨hpre, hat⟩ := renormSubst_ex1Seq_10_prefix_and_at (le_rfl : 2 ≤ 2)
  refine toLex_lt_of_prefix_eq (k := 5) (fun s hs ↦ (hpre s hs).symm) ?_
  rw [hat, ex1SeqB_def, periodicWord_10_apply]; decide

/-- For all $k \ge 2$, $\mathbf{b} \prec \varphi_k((10)^\infty)$ on `(ex1SeqA, ex1SeqB)`. -/
theorem toLex_lt_renormSubst_ex1Seq_10 {k : ℕ} (hk : 2 ≤ k) :
    toLex ex1SeqB < toLex ((renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [1, 0])) := by
  obtain ⟨hpre, hat⟩ := renormSubst_ex1Seq_10_prefix_and_at hk
  refine toLex_lt_of_prefix_eq (k := 2 * k + 1) (fun s hs ↦ (hpre s hs).symm) ?_
  rw [hat, ex1SeqB_def, periodicWord_10_apply, show (2 * k + 1) % 2 = 1 by omega]; decide

/-- Strict lexicographic decrease of $\varphi_k((10)^\infty)$ on `(ex1SeqA, ex1SeqB)` for
$2 \le k_1 < k_2$. -/
theorem strictAnti_renormSubst_ex1Seq_10 {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hlt : k₁ < k₂) :
    toLex ((renormSubst ex1SeqA ex1SeqB k₂).evalSeq (periodicWord [1, 0])) <
      toLex ((renormSubst ex1SeqA ex1SeqB k₁).evalSeq (periodicWord [1, 0])) := by
  obtain ⟨hpre₁, hat₁⟩ := renormSubst_ex1Seq_10_prefix_and_at hk₁
  obtain ⟨hpre₂, _⟩ := renormSubst_ex1Seq_10_prefix_and_at (by omega : 2 ≤ k₂)
  refine toLex_lt_of_prefix_eq (k := 2 * k₁ + 1)
    (fun s hs ↦ (hpre₂ s (by omega)).trans (hpre₁ s hs).symm) ?_
  rw [hpre₂ (2 * k₁ + 1) (by omega), hat₁, ex1SeqB_def, periodicWord_10_apply,
    show (2 * k₁ + 1) % 2 = 1 by omega]; decide

/-- Convergence $\varphi_k((10)^\infty) \to \mathbf{b}$ as $k \to \infty$ on
`(ex1SeqA, ex1SeqB)`. -/
theorem tendsto_renormSubst_ex1Seq_10 :
    Tendsto (fun k ↦ (renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [1, 0]))
      atTop (𝓝 ex1SeqB) := by
  rw [tendsto_pi_nhds]; intro r
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (r + 2)] with k hk
  exact ((renormSubst_ex1Seq_10_prefix_and_at (by omega : 2 ≤ k)).1 r (by omega)).symm

/-- Continuity of `holeDim q₀ q₁` at `(ex1SeqA, ex1SeqB)` deduced via outer `admissiblePairs`
approximation. -/
theorem continuousWithinAt_holeDim_ex1Seq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ContinuousWithinAt (fun ab : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ holeDim q₀ q₁ ab.1 ab.2)
      {ab | ab.1 0 = 0 ∧ ab.2 0 = 1} (ex1SeqA, ex1SeqB) := by
  refine continuousWithinAt_holeDim_of_admissible_outer hq₀ hq₁ ex1_mem_admissiblePairs
    fun U hU ↦ ?_
  rcases mem_nhds_prod_iff.mp hU with ⟨Ua, hUa, Ub, hUb, hsub⟩
  obtain ⟨k, ⟨hkA, hkB⟩, hk2⟩ :=
    (((tendsto_renormSubst_ex1Seq_01.eventually hUa).and
      (tendsto_renormSubst_ex1Seq_10.eventually hUb)).and (Filter.eventually_ge_atTop 2)).exists
  exact ⟨((renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [0, 1]),
      (renormSubst ex1SeqA ex1SeqB k).evalSeq (periodicWord [1, 0])),
    ⟨hsub ⟨hkA, hkB⟩, renormSubst_ex1Seq_mem_admissiblePairs (by omega)⟩,
    toLex_renormSubst_ex1Seq_01_lt (by omega), toLex_lt_renormSubst_ex1Seq_10 hk2⟩

end Papers.arxiv_2509_04227
