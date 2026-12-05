module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.Greedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A (Part 1): Binary String Family and Explicit LZSE Factorizations

This module defines the Appendix A binary string family `approxString m` ($T_{m-1,m-1}$ over
`Bool`, `main.tex:806-826`), proves shared `concatRange`/prefix helpers, and constructs the
alternative valid LZSE factorization `altApproxFact m` of size `m ^ 2 + 6` (`main.tex:867-878`).

The exact greedy LZSE factorization `greedyApproxFact m`, its structural lemmas, and the asymptotic
approximation-ratio theorem (`greedy_approx_ratio_tendsto_two`) live in
`Papers.arxiv_2506_20107.GreedyApproxLemmas` and `Papers.arxiv_2506_20107.GreedyApprox`.
-/

namespace Papers.arxiv_2506_20107

public section

/-! ## Binary String Family `T_{m-1, m-1}` (`main.tex:806-826`) -/

/-- `A = a^{2^{m+1}}` (`false = a`, `true = b`). -/
@[expose] def approxA (m : ℕ) : List Bool :=
  List.replicate (2 ^ (m + 1)) false

/-- `B = b^{2^{m+1}} b = b^{2^{m+1}+1}`. -/
@[expose] def approxB (m : ℕ) : List Bool :=
  List.replicate (2 ^ (m + 1) + 1) true

/-- Length of `A_i = \prod_{k=m-i+1}^m a^{2^k}` for `1 ≤ i < m`. -/
@[expose] def approxAiLen (m i : ℕ) : ℕ :=
  2 ^ (m + 1) - 2 ^ (m - i + 1)

/-- `A_i = a^{2^{m+1} - 2^{m-i+1}}` (`main.tex:810`). -/
@[expose] def approxAi (m i : ℕ) : List Bool :=
  List.replicate (approxAiLen m i) false

@[simp] theorem length_approxAi (m i : ℕ) : (approxAi m i).length = approxAiLen m i :=
  List.length_replicate

@[simp] theorem getElem_approxAi (m i p : ℕ) (hp : p < (approxAi m i).length) :
    (approxAi m i)[p]'hp = false :=
  List.getElem_replicate hp

/-- Subblock `A_i b^{2^{j+1}} b` (`main.tex:816, 821`). -/
@[expose] def approxBlock (m i j : ℕ) : List Bool :=
  approxAi m i ++ List.replicate (2 ^ (j + 1) + 1) true

/-- Block `\prod_{j=1}^{m-1} A_i b^{2^{j+1}} b` for a fixed `i`. -/
@[expose] def approxGroup (m i : ℕ) : List Bool :=
  ((List.range (m - 1)).map fun j' ↦ approxBlock m i (j' + 1)).flatten

/-- Target binary string `T_{m-1, m-1}` (`main.tex:811-826`). -/
@[expose] def approxString (m : ℕ) : List Bool :=
  approxA m ++ approxB m ++
    ((List.range (m - 1)).map fun i' ↦ approxGroup m (i' + 1)).flatten

private theorem approxAiLen_pos {m i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    0 < approxAiLen m i := by
  unfold approxAiLen
  have hlt : 2 ^ (m - i + 1) < 2 ^ (m + 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

private theorem approxAiLen_strictMono {m i₁ i₂ : ℕ} (hi₁ : 1 ≤ i₁) (h12 : i₁ < i₂)
    (hi₂ : i₂ < m) : approxAiLen m i₁ < approxAiLen m i₂ := by
  unfold approxAiLen
  have h1 : 2 ^ (m - i₂ + 1) < 2 ^ (m - i₁ + 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : 2 ^ (m - i₁ + 1) < 2 ^ (m + 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem approxAi_cons {m i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    approxAi m i = false :: List.replicate (approxAiLen m i - 1) false := by
  unfold approxAi
  have hpos := approxAiLen_pos hi1 him
  conv_lhs => rw [show approxAiLen m i = (approxAiLen m i - 1) + 1 by omega, List.replicate_succ]

theorem false_mem_approxAi_append {m i : ℕ} (hi1 : 1 ≤ i) (him : i < m)
    (s : List Bool) : false ∈ approxAi m i ++ s := by
  rw [approxAi_cons hi1 him]; simp

theorem sum_pow_two_range (k : ℕ) :
    ∑ t ∈ Finset.range k, 2 ^ t = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

/-! ## Generic `concatRange` and Prefix Helpers -/

theorem concatRange_split {α : Type*} (F : LZSEFactorization α) {l mid r : ℕ}
    (h1 : l ≤ mid) (h2 : mid < r) :
    F.concatRange l r = F.concatRange l mid ++ F.concatRange (mid + 1) r := by
  have haux : ∀ d, F.concatRange l (mid + 1 + d) =
      F.concatRange l mid ++ F.concatRange (mid + 1) (mid + 1 + d) := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero, F.concatRange_succ h1, F.concatRange_self]
    | succ d ih =>
      rw [show mid + 1 + (d + 1) = (mid + 1 + d) + 1 by omega,
        F.concatRange_succ (by omega), ih, F.concatRange_succ (by omega), List.append_assoc]
  simpa only [show mid + 1 + (r - (mid + 1)) = r by omega] using haux (r - (mid + 1))

theorem concatRange_cons {α : Type*} (F : LZSEFactorization α) {l r : ℕ} (hlr : l < r) :
    F.concatRange l r = F.factorStr l ++ F.concatRange (l + 1) r := by
  rw [concatRange_split F le_rfl hlr, F.concatRange_self]

theorem factorStr_isPrefix_concatRange {α : Type*} (F : LZSEFactorization α) {l r : ℕ}
    (hlr : l ≤ r) : F.factorStr l <+: F.concatRange l r := by
  by_cases he : l = r
  · subst he; rw [F.concatRange_self]
  · rw [concatRange_cons F (by omega)]; exact List.prefix_append _ _

theorem mem_concatRange_iff {α : Type*} (F : LZSEFactorization α) {l r : ℕ} (hlr : l ≤ r)
    (c : α) : c ∈ F.concatRange l r ↔ ∃ t, l ≤ t ∧ t ≤ r ∧ c ∈ F.factorStr t := by
  have haux : ∀ d, c ∈ F.concatRange l (l + d) ↔ ∃ t, l ≤ t ∧ t ≤ l + d ∧ c ∈ F.factorStr t := by
    intro d
    induction d with
    | zero =>
      rw [Nat.add_zero, F.concatRange_self]
      exact ⟨fun h ↦ ⟨l, le_rfl, le_rfl, h⟩, fun ⟨t, h1, h2, h⟩ ↦ by
        have : t = l := by omega
        subst this; exact h⟩
    | succ d ih =>
      rw [show l + (d + 1) = (l + d) + 1 by omega, F.concatRange_succ (by omega),
        List.mem_append, ih]
      constructor
      · rintro (⟨t, h1, h2, hc⟩ | hc)
        · exact ⟨t, h1, by omega, hc⟩
        · exact ⟨l + d + 1, by omega, le_rfl, hc⟩
      · rintro ⟨t, h1, h2, hc⟩
        by_cases ht : t = l + d + 1
        · subst ht; exact Or.inr hc
        · exact Or.inl ⟨t, h1, by omega, hc⟩
  simpa only [show l + (r - l) = r by omega] using haux (r - l)

theorem expand_drop_posL_eq_concatRange {α : Type*} (F : LZSEFactorization α) {k : ℕ}
    (hk : k < F.size) :
    F.expand.drop (F.posL k) = F.concatRange k (F.size - 1) := by
  have h1 := F.concatRange_eq_extract (l := k) (r := F.size - 1) (by omega) (by omega)
  have hposR : F.posR (F.size - 1) = F.expand.length := by
    rw [← F.posL_succ, show F.size - 1 + 1 = F.size by omega, F.posL_size]
  have hlen : (F.expand.drop (F.posL k)).length = F.posR (F.size - 1) - F.posL k := by
    rw [List.length_drop, hposR]
  rw [← hlen, List.take_length] at h1
  exact h1.symm

theorem expand_drop_posL_cons {α : Type*} (F : LZSEFactorization α) {k : ℕ}
    (hk : k < F.size) :
    F.expand.drop (F.posL k) = F.factorStr k ++ F.expand.drop (F.posL (k + 1)) := by
  by_cases hlast : k + 1 < F.size
  · rw [expand_drop_posL_eq_concatRange F hk, expand_drop_posL_eq_concatRange F hlast,
      concatRange_cons F (by omega)]
  · have heq : k + 1 = F.size := by omega
    rw [heq, F.posL_size, List.drop_length, List.append_nil,
      expand_drop_posL_eq_concatRange F hk, show F.size - 1 = k by omega, F.concatRange_self]

theorem concatRange_replicate {α : Type*} (F : LZSEFactorization α) (c : α) {l r : ℕ}
    (hlr : l ≤ r) (lenFn : ℕ → ℕ)
    (hstr : ∀ t, l ≤ t → t ≤ r → F.factorStr t = List.replicate (lenFn t) c) :
    F.concatRange l r = List.replicate (∑ t ∈ Finset.Icc l r, lenFn t) c := by
  have haux : ∀ d, (∀ t, l ≤ t → t ≤ l + d → F.factorStr t = List.replicate (lenFn t) c) →
      F.concatRange l (l + d) = List.replicate (∑ t ∈ Finset.Icc l (l + d), lenFn t) c := by
    intro d
    induction d with
    | zero =>
      intro hs
      rw [Nat.add_zero, F.concatRange_self, Finset.Icc_self, Finset.sum_singleton]
      exact hs l le_rfl le_rfl
    | succ d ih =>
      intro hs
      rw [show l + (d + 1) = (l + d) + 1 by omega, F.concatRange_succ (by omega),
        ih (fun t h1 h2 ↦ hs t h1 (by omega)), hs (l + d + 1) (by omega) (by omega),
        ← List.replicate_add]
      congr 1
      have hIcc : Finset.Icc l (l + d + 1) = insert (l + d + 1) (Finset.Icc l (l + d)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  simpa only [show l + (r - l) = r by omega] using
    haux (r - l) (fun t h1 h2 ↦ hstr t h1 (by omega))

theorem not_prefix_of_getElem_ne {α : Type*} {u v : List α} (h : u <+: v)
    {idx : ℕ} (hu : idx < u.length) (hv : idx < v.length) (hne : u[idx]'hu ≠ v[idx]'hv) :
    False := by
  rcases h with ⟨rest, rfl⟩
  exact hne (by simp [List.getElem_append_left hu])

theorem prefix_all_eq_le {α : Type*} {u rest : List α} {a b : α} {p : ℕ}
    (hab : a ≠ b) (hall : ∀ c ∈ u, c = a) (hpre : u <+: List.replicate p a ++ b :: rest) :
    u.length ≤ p := by
  by_contra hgt
  have hp : p < u.length := by omega
  have hpv : p < (List.replicate p a ++ b :: rest).length := by simp
  have hu_p : u[p]'hp = a := hall _ (List.getElem_mem hp)
  have hv_p : (List.replicate p a ++ b :: rest)[p]'hpv = b := by
    rw [List.getElem_append_right (by simp)]; simp
  exact not_prefix_of_getElem_ne hpre hp hpv (by rw [hu_p, hv_p]; exact hab)

theorem approxAi_eq_of_prefix {m i₁ i₂ : ℕ} {s₁ s₂ : List Bool}
    (hi₁ : 1 ≤ i₁) (hm₁ : i₁ < m) (hi₂ : 1 ≤ i₂) (hm₂ : i₂ < m)
    (hpre : approxAi m i₁ ++ true :: s₁ <+: approxAi m i₂ ++ true :: s₂) : i₁ = i₂ := by
  have hlen : approxAiLen m i₁ = approxAiLen m i₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hL : (approxAi m i₁ ++ true :: s₁)[approxAiLen m i₁]'(by simp [approxAi]) = true := by
        rw [List.getElem_append_right (by simp [approxAi])]; simp [approxAi]
      have hR : (approxAi m i₂ ++ true :: s₂)[approxAiLen m i₁]'(by simp [approxAi]; omega) =
          false := by
        rw [List.getElem_append_left (by rw [approxAi, List.length_replicate]; exact hlt)]
        simp [approxAi]
      exact not_prefix_of_getElem_ne hpre _ _ (by rw [hL, hR]; decide)
    · have hL : (approxAi m i₁ ++ true :: s₁)[approxAiLen m i₂]'(by simp [approxAi]; omega) =
          false := by
        rw [List.getElem_append_left (by rw [approxAi, List.length_replicate]; exact hgt)]
        simp [approxAi]
      have hR : (approxAi m i₂ ++ true :: s₂)[approxAiLen m i₂]'(by simp [approxAi]) = true := by
        rw [List.getElem_append_right (by simp [approxAi])]; simp [approxAi]
      exact not_prefix_of_getElem_ne hpre _ _ (by rw [hL, hR]; decide)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := approxAiLen_strictMono hi₁ hlt hm₂; omega
  · have := approxAiLen_strictMono hi₂ hgt hm₁; omega

/-! ## Alternative Valid LZSE Factorization of Size `m^2 + 6` (`main.tex:867-878`) -/

private def altFactorSpec (m k : ℕ) : LZSEFactor Bool :=
  if k = 0 then .char false
  else if k = 1 then .copy 0 0
  else if k ≤ m + 1 then .copy 0 (k - 1)
  else if k = m + 2 then .char true
  else if k = m + 3 then .copy (m + 2) (m + 2)
  else if k = m + 4 then .copy (m + 2) (m + 2)
  else if k = m + 5 then .copy (m + 2) (m + 3)
  else if k ≤ 2 * m + 4 then .copy (m + 3) (k - 1)
  else
    let idx := k - (2 * m + 5)
    let i := idx / (m - 1) + 1
    let j := idx % (m - 1) + 1
    .copy (m - i + 2) (m + 4 + j)

/-- Explicit alternative LZSE factorization of `approxString m` with `m ^ 2 + 6` factors
(`main.tex:867-878`), expanding to `approxString m` for `m ≥ 2`. -/
def altApproxFact (m : ℕ) : LZSEFactorization Bool where
  factors :=
    if 2 ≤ m then
      List.ofFn fun k : Fin (2 * m + 5 + (m - 1) * (m - 1)) ↦ altFactorSpec m k.1
    else []
  valid := by
    intro k hk
    by_cases hm : 2 ≤ m
    · simp only [hm, ↓reduceIte, List.length_ofFn] at hk
      simp only [hm, ↓reduceIte, List.getElem_ofFn, altFactorSpec]
      split_ifs
      · trivial
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨Nat.zero_le _, by omega⟩
      · trivial
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · dsimp only
        have hm1 : 0 < m - 1 := by omega
        have hlt_mul : k - (2 * m + 5) < (m - 1) * (m - 1) := by omega
        have hdiv : (k - (2 * m + 5)) / (m - 1) < m - 1 := Nat.div_lt_of_lt_mul hlt_mul
        have hmod : (k - (2 * m + 5)) % (m - 1) < m - 1 := Nat.mod_lt _ hm1
        generalize (k - (2 * m + 5)) / (m - 1) = q at hdiv ⊢
        generalize (k - (2 * m + 5)) % (m - 1) = r at hmod ⊢
        exact ⟨by omega, by omega⟩
    · simp only [hm, ↓reduceIte, List.length_nil] at hk; omega

theorem altApproxFact_size {m : ℕ} (hm : 2 ≤ m) :
    (altApproxFact m).size = m ^ 2 + 6 := by
  simp only [LZSEFactorization.size_eq_length_factors, altApproxFact, hm, ↓reduceIte,
    List.length_ofFn]
  have h1 : (m - 1) * (m - 1) + 2 * m = m ^ 2 + 1 := by
    zify [show 1 ≤ m by omega]; ring
  omega

private def altExpectedStr (m k : ℕ) : List Bool :=
  if k = 0 then [false]
  else if k = 1 then [false]
  else if k ≤ m + 1 then List.replicate (2 ^ (k - 1)) false
  else if k = m + 2 then [true]
  else if k = m + 3 then [true]
  else if k = m + 4 then [true]
  else if k ≤ 2 * m + 4 then List.replicate (2 ^ (k - m - 4)) true
  else
    let idx := k - (2 * m + 5)
    approxBlock m (idx / (m - 1) + 1) (idx % (m - 1) + 1)

theorem sum_Icc_pow_two_sub (a b : ℕ) (hab : 1 ≤ a) (hle : a ≤ b) :
    ∑ t ∈ Finset.Icc a b, 2 ^ (t - 1) = 2 ^ b - 2 ^ (a - 1) := by
  have hsub : Finset.range (a - 1) ⊆ Finset.range b := Finset.range_mono (by omega)
  have hdiff : Finset.range b \ Finset.range (a - 1) = Finset.Icc (a - 1) (b - 1) := by
    ext s; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]; omega
  have h1 := Finset.sum_sdiff (f := fun s ↦ 2 ^ s) hsub
  rw [hdiff, sum_pow_two_range, sum_pow_two_range] at h1
  have h2 : ∑ t ∈ Finset.Icc a b, 2 ^ (t - 1) = ∑ s ∈ Finset.Icc (a - 1) (b - 1), 2 ^ s := by
    refine Finset.sum_nbij (fun t ↦ t - 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
    · intro x hx y hy hxy; dsimp only at hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
      omega
    · intro s hs; simp only [Finset.mem_coe, Finset.mem_Icc] at hs
      exact ⟨s + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Nat.add_sub_cancel s 1⟩
    · intro _ _; rfl
  have hp1 : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow _ 2 (by omega)
  have hp2 : 2 ^ (a - 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem sum_Icc_shift_pow_two (a b : ℕ) (h : a ≤ b) :
    ∑ t ∈ Finset.Icc a b, (if t ≤ a then 1 else 2 ^ (t - a)) =
      ∑ s ∈ Finset.range (b - a + 1), 2 ^ s := by
  refine Finset.sum_nbij (fun t ↦ t - a) ?_ ?_ ?_ ?_
  · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
  · intro x hx y hy hxy; dsimp only at hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
    omega
  · intro s hs; simp only [Finset.mem_coe, Finset.mem_range] at hs
    exact ⟨a + s, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
  · intro t ht; simp only [Finset.mem_Icc] at ht
    by_cases hta : t = a
    · subst hta; simp
    · simp only [show ¬ t ≤ a by omega, ite_false]

private theorem altApproxFact_factorStr {m : ℕ} (hm : 2 ≤ m) :
    ∀ k, k < (altApproxFact m).size → (altApproxFact m).factorStr k = altExpectedStr m k := by
  have hsz : (altApproxFact m).size = 2 * m + 5 + (m - 1) * (m - 1) := by
    simp only [LZSEFactorization.size_eq_length_factors, altApproxFact, hm, ↓reduceIte,
      List.length_ofFn]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hget : (altApproxFact m).factors[k]'hk = altFactorSpec m k := by
      simp only [altApproxFact, hm, ↓reduceIte, List.getElem_ofFn]
    have hA_len : ∀ t, t ≤ m + 1 → t < k →
        (altApproxFact m).factorStr t =
          List.replicate (if t = 0 then 1 else 2 ^ (t - 1)) false := by
      intro t ht htk
      rw [ih t htk (by omega)]
      unfold altExpectedStr
      by_cases h0 : t = 0
      · simp [h0]
      · by_cases h1 : t = 1
        · simp [h1]
        · simp only [h0, h1, ht, ite_false, ite_true]
    have hB_len : ∀ t, m + 2 ≤ t → t ≤ 2 * m + 4 → t < k →
        (altApproxFact m).factorStr t =
          List.replicate (if t ≤ m + 4 then 1 else 2 ^ (t - m - 4)) true := by
      intro t ht1 ht2 htk
      rw [ih t htk (by omega)]
      unfold altExpectedStr
      split_ifs <;> first | rfl | omega
    by_cases h0 : k = 0
    · subst h0
      have hc : (altApproxFact m).factors[0]'hk = .char false := by rw [hget]; rfl
      rw [(altApproxFact m).factorStr_char hk hc]; rfl
    · by_cases h1 : k = 1
      · subst h1
        have hc : (altApproxFact m).factors[1]'hk = .copy 0 0 := by rw [hget]; rfl
        rw [(altApproxFact m).factorStr_copy hk hc, LZSEFactorization.concatRange_self,
          ih 0 (by omega) (by omega)]; rfl
      · by_cases h2 : k ≤ m + 1
        · have hc : (altApproxFact m).factors[k]'hk = .copy 0 (k - 1) := by
            rw [hget]; unfold altFactorSpec; simp only [h0, h1, h2, ite_false, ite_true]
          rw [(altApproxFact m).factorStr_copy hk hc,
            concatRange_replicate (altApproxFact m) false (Nat.zero_le _)
              (fun t ↦ if t = 0 then 1 else 2 ^ (t - 1))
              (fun t _ htr ↦ hA_len t (by omega) (by omega))]
          have hIcc : Finset.Icc 0 (k - 1) = insert 0 (Finset.Icc 1 (k - 1)) := by
            ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
          simp only [↓reduceIte]
          have hsum2 : ∑ t ∈ Finset.Icc 1 (k - 1), (if t = 0 then 1 else 2 ^ (t - 1)) =
              2 ^ (k - 1) - 1 := by
            have hcongr : ∑ t ∈ Finset.Icc 1 (k - 1), (if t = 0 then 1 else 2 ^ (t - 1)) =
                ∑ t ∈ Finset.Icc 1 (k - 1), 2 ^ (t - 1) :=
              Finset.sum_congr rfl fun t ht ↦ by
                simp only [Finset.mem_Icc] at ht; simp only [show ¬ t = 0 by omega, ite_false]
            rw [hcongr, sum_Icc_pow_two_sub 1 (k - 1) le_rfl (by omega)]; simp
          have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by omega)
          rw [hsum2, show 1 + (2 ^ (k - 1) - 1) = 2 ^ (k - 1) by omega]
          unfold altExpectedStr; simp only [h0, h1, h2, ite_false, ite_true]
        · by_cases h3 : k = m + 2
          · subst h3
            have hc : (altApproxFact m).factors[m + 2]'hk = .char true := by
              rw [hget]; unfold altFactorSpec
              simp only [show ¬ m + 2 = 0 by omega, show ¬ m + 2 = 1 by omega,
                show ¬ m + 2 ≤ m + 1 by omega, ite_false, ite_true]
            rw [(altApproxFact m).factorStr_char hk hc]
            unfold altExpectedStr
            simp only [show ¬ m + 2 = 0 by omega, show ¬ m + 2 = 1 by omega,
              show ¬ m + 2 ≤ m + 1 by omega, ite_false, ite_true]
          · by_cases h4 : k = m + 3
            · subst h4
              have hc : (altApproxFact m).factors[m + 3]'hk = .copy (m + 2) (m + 2) := by
                rw [hget]; unfold altFactorSpec
                simp only [show ¬ m + 3 = 0 by omega, show ¬ m + 3 = 1 by omega,
                  show ¬ m + 3 ≤ m + 1 by omega, show ¬ m + 3 = m + 2 by omega,
                  ite_false, ite_true]
              rw [(altApproxFact m).factorStr_copy hk hc, LZSEFactorization.concatRange_self,
                hB_len (m + 2) le_rfl (by omega) (by omega)]
              unfold altExpectedStr
              simp only [show ¬ m + 3 = 0 by omega, show ¬ m + 3 = 1 by omega,
                show ¬ m + 3 ≤ m + 1 by omega, show ¬ m + 3 = m + 2 by omega,
                show m + 2 ≤ m + 4 by omega, ite_false, ite_true]; rfl
            · by_cases h5 : k = m + 4
              · subst h5
                have hc : (altApproxFact m).factors[m + 4]'hk = .copy (m + 2) (m + 2) := by
                  rw [hget]; unfold altFactorSpec
                  simp only [show ¬ m + 4 = 0 by omega, show ¬ m + 4 = 1 by omega,
                    show ¬ m + 4 ≤ m + 1 by omega, show ¬ m + 4 = m + 2 by omega,
                    show ¬ m + 4 = m + 3 by omega, ite_false, ite_true]
                rw [(altApproxFact m).factorStr_copy hk hc, LZSEFactorization.concatRange_self,
                  hB_len (m + 2) le_rfl (by omega) (by omega)]
                unfold altExpectedStr
                simp only [show ¬ m + 4 = 0 by omega, show ¬ m + 4 = 1 by omega,
                  show ¬ m + 4 ≤ m + 1 by omega, show ¬ m + 4 = m + 2 by omega,
                  show ¬ m + 4 = m + 3 by omega, show m + 2 ≤ m + 4 by omega,
                  ite_false, ite_true]; rfl
              · by_cases h6 : k = m + 5
                · subst h6
                  have hc : (altApproxFact m).factors[m + 5]'hk = .copy (m + 2) (m + 3) := by
                    rw [hget]; unfold altFactorSpec
                    simp only [show ¬ m + 5 = 0 by omega, show ¬ m + 5 = 1 by omega,
                      show ¬ m + 5 ≤ m + 1 by omega, show ¬ m + 5 = m + 2 by omega,
                      show ¬ m + 5 = m + 3 by omega, show ¬ m + 5 = m + 4 by omega,
                      ite_false, ite_true]
                  rw [(altApproxFact m).factorStr_copy hk hc,
                    concatRange_cons (altApproxFact m) (by omega),
                    LZSEFactorization.concatRange_self,
                    hB_len (m + 2) le_rfl (by omega) (by omega),
                    hB_len (m + 3) (by omega) (by omega) (by omega)]
                  unfold altExpectedStr
                  simp only [show ¬ m + 5 = 0 by omega, show ¬ m + 5 = 1 by omega,
                    show ¬ m + 5 ≤ m + 1 by omega, show ¬ m + 5 = m + 2 by omega,
                    show ¬ m + 5 = m + 3 by omega, show ¬ m + 5 = m + 4 by omega,
                    show m + 5 ≤ 2 * m + 4 by omega, show m + 2 ≤ m + 4 by omega,
                    show m + 3 ≤ m + 4 by omega, show m + 5 - m - 4 = 1 by omega,
                    ite_false, ite_true]; rfl
                · by_cases h7 : k ≤ 2 * m + 4
                  · have hc : (altApproxFact m).factors[k]'hk = .copy (m + 3) (k - 1) := by
                      rw [hget]; unfold altFactorSpec
                      simp only [h0, h1, h2, h3, h4, h5, h6, h7, ite_false, ite_true]
                    rw [(altApproxFact m).factorStr_copy hk hc,
                      concatRange_replicate (altApproxFact m) true (by omega)
                        (fun t ↦ if t ≤ m + 4 then 1 else 2 ^ (t - m - 4))
                        (fun t ht1 ht2 ↦ hB_len t (by omega) (by omega) (by omega))]
                    have hIcc : Finset.Icc (m + 3) (k - 1) =
                        insert (m + 3) (Finset.Icc (m + 4) (k - 1)) := by
                      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
                    simp only [show m + 3 ≤ m + 4 by omega, ite_true]
                    have hcongr : ∑ t ∈ Finset.Icc (m + 4) (k - 1),
                        (if t ≤ m + 4 then 1 else 2 ^ (t - m - 4)) =
                        ∑ t ∈ Finset.Icc (m + 4) (k - 1),
                          (if t ≤ m + 4 then 1 else 2 ^ (t - (m + 4))) :=
                      Finset.sum_congr rfl fun t _ ↦ by
                        by_cases ht4 : t ≤ m + 4
                        · simp only [ht4, ite_true]
                        · simp only [ht4, ite_false, Nat.sub_sub]
                    rw [hcongr, sum_Icc_shift_pow_two (m + 4) (k - 1) (by omega),
                      sum_pow_two_range]
                    have : 1 ≤ 2 ^ (k - m - 4) := Nat.one_le_pow _ 2 (by omega)
                    rw [show k - 1 - (m + 4) + 1 = k - m - 4 by omega,
                      show 1 + (2 ^ (k - m - 4) - 1) = 2 ^ (k - m - 4) by omega]
                    unfold altExpectedStr
                    simp only [h0, h1, h2, h3, h4, h5, h7, ite_false, ite_true]
                  · have hm1 : 0 < m - 1 := by omega
                    have hidx_lt : k - (2 * m + 5) < (m - 1) * (m - 1) := by omega
                    have hdiv : (k - (2 * m + 5)) / (m - 1) < m - 1 := Nat.div_lt_of_lt_mul hidx_lt
                    have hmod : (k - (2 * m + 5)) % (m - 1) < m - 1 := Nat.mod_lt _ hm1
                    set idx := k - (2 * m + 5)
                    set i := idx / (m - 1) + 1
                    set j := idx % (m - 1) + 1
                    have hi1 : 1 ≤ i := Nat.succ_pos _
                    have hi_lt : i < m := by change idx / (m - 1) + 1 < m; omega
                    have hj1 : 1 ≤ j := Nat.succ_pos _
                    have hj_lt : j < m := by change idx % (m - 1) + 1 < m; omega
                    have hc : (altApproxFact m).factors[k]'hk = .copy (m - i + 2) (m + 4 + j) := by
                      rw [hget]; unfold altFactorSpec
                      simp only [h0, h1, h2, h3, h4, h5, h6, h7, ite_false]; rfl
                    rw [(altApproxFact m).factorStr_copy hk hc,
                      concatRange_split (altApproxFact m) (mid := m + 1) (by omega) (by omega)]
                    have hpartA : (altApproxFact m).concatRange (m - i + 2) (m + 1) =
                        approxAi m i := by
                      rw [concatRange_replicate (altApproxFact m) false (by omega)
                        (fun t ↦ if t = 0 then 1 else 2 ^ (t - 1))
                        (fun t _ ht2 ↦ hA_len t ht2 (by omega))]
                      unfold approxAi approxAiLen; congr 1
                      have hcongr : ∑ t ∈ Finset.Icc (m - i + 2) (m + 1),
                          (if t = 0 then 1 else 2 ^ (t - 1)) =
                          ∑ t ∈ Finset.Icc (m - i + 2) (m + 1), 2 ^ (t - 1) :=
                        Finset.sum_congr rfl fun t ht ↦ by
                          simp only [Finset.mem_Icc] at ht
                          simp only [show ¬ t = 0 by omega, ite_false]
                      rw [hcongr, sum_Icc_pow_two_sub (m - i + 2) (m + 1) (by omega) (by omega),
                        show m - i + 2 - 1 = m - i + 1 by omega]
                    have hpartB : (altApproxFact m).concatRange (m + 2) (m + 4 + j) =
                        List.replicate (2 ^ (j + 1) + 1) true := by
                      rw [concatRange_replicate (altApproxFact m) true (by omega)
                        (fun t ↦ if t ≤ m + 4 then 1 else 2 ^ (t - m - 4))
                        (fun t ht1 ht2 ↦ hB_len t ht1 (by omega) (by omega))]
                      congr 1
                      have hIcc : Finset.Icc (m + 2) (m + 4 + j) =
                          insert (m + 2) (insert (m + 3) (Finset.Icc (m + 4) (m + 4 + j))) := by
                        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                      rw [hIcc,
                        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
                        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
                      simp only [show m + 2 ≤ m + 4 by omega, show m + 3 ≤ m + 4 by omega, ite_true]
                      have hcongr : ∑ t ∈ Finset.Icc (m + 4) (m + 4 + j),
                          (if t ≤ m + 4 then 1 else 2 ^ (t - m - 4)) =
                          ∑ t ∈ Finset.Icc (m + 4) (m + 4 + j),
                            (if t ≤ m + 4 then 1 else 2 ^ (t - (m + 4))) :=
                        Finset.sum_congr rfl fun t _ ↦ by
                          by_cases ht4 : t ≤ m + 4
                          · simp only [ht4, ite_true]
                          · simp only [ht4, ite_false, Nat.sub_sub]
                      rw [hcongr, sum_Icc_shift_pow_two (m + 4) (m + 4 + j) (by omega),
                        sum_pow_two_range, show m + 4 + j - (m + 4) + 1 = j + 1 by omega]
                      have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ 2 (by omega)
                      omega
                    rw [hpartA, hpartB]
                    unfold altExpectedStr approxBlock
                    simp only [h0, h1, h2, h3, h4, h5, h7, ite_false]
                    rfl

theorem altApproxFact_expand {m : ℕ} (hm : 2 ≤ m) :
    (altApproxFact m).expand = approxString m := by
  have hsz : (altApproxFact m).size = 2 * m + 5 + (m - 1) * (m - 1) := by
    simp only [LZSEFactorization.size_eq_length_factors, altApproxFact, hm, ↓reduceIte,
      List.length_ofFn]
  have hsq : 1 ≤ (m - 1) * (m - 1) := Nat.mul_pos (by omega) (by omega)
  have hcr : (altApproxFact m).expand =
      (altApproxFact m).concatRange 0 (m + 1) ++
      (altApproxFact m).concatRange (m + 2) (2 * m + 4) ++
      (altApproxFact m).concatRange (2 * m + 5) ((altApproxFact m).size - 1) := by
    have h1 := expand_drop_posL_eq_concatRange (altApproxFact m) (k := 0) (by omega)
    rw [LZSEFactorization.posL_zero, List.drop_zero] at h1
    rw [h1,
      concatRange_split (altApproxFact m) (l := 0) (mid := m + 1) (Nat.zero_le _) (by omega),
      show m + 1 + 1 = m + 2 by omega,
      concatRange_split (altApproxFact m) (l := m + 2) (mid := 2 * m + 4) (by omega) (by omega),
      show 2 * m + 4 + 1 = 2 * m + 5 by omega, List.append_assoc]
  rw [hcr]
  have hA : (altApproxFact m).concatRange 0 (m + 1) = approxA m := by
    rw [concatRange_replicate (altApproxFact m) false (Nat.zero_le _)
      (fun t ↦ if t = 0 then 1 else 2 ^ (t - 1)) (fun t _ ht2 ↦ by
        rw [altApproxFact_factorStr hm t (by omega)]
        unfold altExpectedStr
        by_cases h0 : t = 0
        · simp [h0]
        · by_cases h1 : t = 1
          · simp [h1]
          · simp only [h0, h1, ht2, ite_false, ite_true])]
    unfold approxA; congr 1
    have hIcc : Finset.Icc 0 (m + 1) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [↓reduceIte]
    have hcongr : ∑ t ∈ Finset.Icc 1 (m + 1), (if t = 0 then 1 else 2 ^ (t - 1)) =
        ∑ t ∈ Finset.Icc 1 (m + 1), 2 ^ (t - 1) :=
      Finset.sum_congr rfl fun t ht ↦ by
        simp only [Finset.mem_Icc] at ht; simp only [show ¬ t = 0 by omega, ite_false]
    rw [hcongr, sum_Icc_pow_two_sub 1 (m + 1) le_rfl (by omega)]
    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by omega)
    simp only [Nat.sub_self, pow_zero]; omega
  have hB : (altApproxFact m).concatRange (m + 2) (2 * m + 4) = approxB m := by
    rw [concatRange_replicate (altApproxFact m) true (by omega)
      (fun t ↦ if t ≤ m + 4 then 1 else 2 ^ (t - m - 4)) (fun t ht1 ht2 ↦ by
        rw [altApproxFact_factorStr hm t (by omega)]
        unfold altExpectedStr; split_ifs <;> first | rfl | omega)]
    unfold approxB; congr 1
    have hIcc : Finset.Icc (m + 2) (2 * m + 4) =
        insert (m + 2) (insert (m + 3) (Finset.Icc (m + 4) (2 * m + 4))) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [show m + 2 ≤ m + 4 by omega, show m + 3 ≤ m + 4 by omega, ite_true]
    have hcongr : ∑ t ∈ Finset.Icc (m + 4) (2 * m + 4),
        (if t ≤ m + 4 then 1 else 2 ^ (t - m - 4)) =
        ∑ t ∈ Finset.Icc (m + 4) (2 * m + 4),
          (if t ≤ m + 4 then 1 else 2 ^ (t - (m + 4))) :=
      Finset.sum_congr rfl fun t _ ↦ by
        by_cases ht4 : t ≤ m + 4
        · simp only [ht4, ite_true]
        · simp only [ht4, ite_false, Nat.sub_sub]
    rw [hcongr, sum_Icc_shift_pow_two (m + 4) (2 * m + 4) (by omega), sum_pow_two_range,
      show 2 * m + 4 - (m + 4) + 1 = m + 1 by omega]
    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ 2 (by omega)
    omega
  have hBlocks : (altApproxFact m).concatRange (2 * m + 5) ((altApproxFact m).size - 1) =
      ((List.range (m - 1)).map fun i' ↦ approxGroup m (i' + 1)).flatten := by
    have hgrp : ∀ i' < m - 1,
        (altApproxFact m).concatRange (2 * m + 5 + i' * (m - 1))
          (2 * m + 5 + i' * (m - 1) + (m - 2)) = approxGroup m (i' + 1) := by
      intro i' hi'
      have hind : ∀ r, 1 ≤ r → r ≤ m - 1 →
          (altApproxFact m).concatRange (2 * m + 5 + i' * (m - 1))
            (2 * m + 5 + i' * (m - 1) + (r - 1)) =
          ((List.range r).map fun j' ↦ approxBlock m (i' + 1) (j' + 1)).flatten := by
        intro r hr1
        induction r with
        | zero => omega
        | succ r ih =>
          intro hr
          have hf_step : (altApproxFact m).factorStr (2 * m + 5 + i' * (m - 1) + r) =
              approxBlock m (i' + 1) (r + 1) := by
            have hlt : 2 * m + 5 + i' * (m - 1) + r < (altApproxFact m).size := by
              rw [hsz]
              have hmul : (i' + 1) * (m - 1) ≤ (m - 1) * (m - 1) :=
                Nat.mul_le_mul_right _ (by omega)
              have hmul' : (i' + 1) * (m - 1) = i' * (m - 1) + (m - 1) := by ring
              omega
            rw [altApproxFact_factorStr hm _ hlt]
            unfold altExpectedStr
            simp only [show ¬ 2 * m + 5 + i' * (m - 1) + r = 0 by omega,
              show ¬ 2 * m + 5 + i' * (m - 1) + r = 1 by omega,
              show ¬ 2 * m + 5 + i' * (m - 1) + r ≤ m + 1 by omega,
              show ¬ 2 * m + 5 + i' * (m - 1) + r = m + 2 by omega,
              show ¬ 2 * m + 5 + i' * (m - 1) + r = m + 3 by omega,
              show ¬ 2 * m + 5 + i' * (m - 1) + r = m + 4 by omega,
              show ¬ 2 * m + 5 + i' * (m - 1) + r ≤ 2 * m + 4 by omega, ite_false]
            have hsub : 2 * m + 5 + i' * (m - 1) + r - (2 * m + 5) = r + (m - 1) * i' := by
              have hc : i' * (m - 1) = (m - 1) * i' := Nat.mul_comm i' (m - 1)
              omega
            rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega),
              Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          by_cases hr0 : r = 0
          · subst hr0
            simp only [Nat.zero_add, Nat.add_zero, Nat.sub_self, LZSEFactorization.concatRange_self,
              List.range_one, List.map_singleton, List.flatten_singleton]
            simpa only [Nat.add_zero] using hf_step
          · rw [show 2 * m + 5 + i' * (m - 1) + (r + 1 - 1) =
                (2 * m + 5 + i' * (m - 1) + (r - 1)) + 1 by omega,
              (altApproxFact m).concatRange_succ (by omega), ih (by omega) (by omega),
              show 2 * m + 5 + i' * (m - 1) + (r - 1) + 1 = 2 * m + 5 + i' * (m - 1) + r by omega,
              hf_step, List.range_succ, List.map_append, List.map_singleton,
              List.flatten_append, List.flatten_singleton]
      exact hind (m - 1) (by omega) le_rfl
    have hall : ∀ r, 1 ≤ r → r ≤ m - 1 →
        (altApproxFact m).concatRange (2 * m + 5) (2 * m + 5 + r * (m - 1) - 1) =
        ((List.range r).map fun i' ↦ approxGroup m (i' + 1)).flatten := by
      intro r hr1
      induction r with
      | zero => omega
      | succ r ih =>
        intro hr
        by_cases hr0 : r = 0
        · subst hr0
          simp only [Nat.zero_add, Nat.one_mul, List.range_one, List.map_singleton,
            List.flatten_singleton]
          simpa only [Nat.zero_mul, Nat.add_zero, show 2 * m + 5 + (m - 1) - 1 =
              2 * m + 5 + (m - 2) by omega] using hgrp 0 (by omega)
        · have hrp : 1 ≤ r * (m - 1) := Nat.mul_pos (by omega) (by omega)
          have hmul : (r + 1) * (m - 1) = r * (m - 1) + (m - 1) := by ring
          have hlt : 2 * m + 5 + r * (m - 1) - 1 < 2 * m + 5 + (r + 1) * (m - 1) - 1 := by omega
          rw [concatRange_split (altApproxFact m) (mid := 2 * m + 5 + r * (m - 1) - 1)
            (by omega) hlt, ih (by omega) (by omega), List.range_succ, List.map_append,
            List.map_singleton, List.flatten_append, List.flatten_singleton]
          congr 1
          rw [show 2 * m + 5 + r * (m - 1) - 1 + 1 = 2 * m + 5 + r * (m - 1) by omega,
            show 2 * m + 5 + (r + 1) * (m - 1) - 1 = 2 * m + 5 + r * (m - 1) + (m - 2) by omega]
          exact hgrp r (by omega)
    rw [show (altApproxFact m).size - 1 = 2 * m + 5 + (m - 1) * (m - 1) - 1 by omega]
    exact hall (m - 1) (by omega) le_rfl
  rw [hA, hB, hBlocks]
  rfl

end

end Papers.arxiv_2506_20107
