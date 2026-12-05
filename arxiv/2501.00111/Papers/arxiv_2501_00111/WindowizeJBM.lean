module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luís Cunha, Mário Medina, "Binary Jumbled
   Indexing: Suffix tree histogram", arXiv:2501.00111, https://arxiv.org/abs/2501.00111.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2501_00111.Defs
import CslibFrontier.Foundations.Data.List.Extract
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Nat

/-!
# Windowizing, Run-Length Prefix Sums, and Cunha et al.'s `JBM2017` Algorithm

This module formalizes the two-pass `windowize` operator (`main.tex:612, 729-737`), the run-length
prefix-sum identities (`main.tex:756-766`), the exact correspondence between maximal
`b`-run-enclosing factors and odd-length `b`-starting slices of `rle w`, and Cunha et al.'s
`JBM2017` indexing algorithm (`main.tex:583-636`) with its exact pair count `ρ (ρ + 1) / 2`.
-/

public section

namespace Papers.arxiv_2501_00111

/-! ### Windowizing (`windownize`, Section 2.2 & Algorithm 1) -/

/-- Right-to-left pass of `windownize`: sets `B[i] = max(A[i], B[i + 1] - 1)` for `i = n - 1`
down to `0`, with `B[n] = A[n]` (Algorithm 1, `main.tex:731-732`). -/
@[expose]
def windowizePassDown (n : ℕ) (A : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i ≤ n then
    Nat.rec (A n) (fun k ih ↦ max (A (n - (k + 1))) (ih - 1)) (n - i)
  else 0

/-- Left-to-right pass of `windownize`: sets `C[i] = max(B[i], C[i - 1])` for `i = 1` up to `n`,
with `C[0] = B[0]` (Algorithm 1, `main.tex:734-736`). -/
@[expose]
def windowizePassUp (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => B 0
  | i + 1 => max (B (i + 1)) (windowizePassUp B i)

/-- The complete two-pass `windownize` operator completing a partial index table of size `n`
(Section 2.2, `main.tex:612`; Algorithm 1, `main.tex:729-737`). -/
@[expose]
def windowize (n : ℕ) (A : ℕ → ℕ) (i : ℕ) : ℕ :=
  windowizePassUp (windowizePassDown n A) i

/-- Boundary value `windowizePassDown n A n = A n`. -/
@[simp]
theorem windowizePassDown_self (n : ℕ) (A : ℕ → ℕ) :
    windowizePassDown n A n = A n := by
  simp [windowizePassDown]

/-- Recurrence for `windowizePassDown`: for `i < n`,
`B[i] = max(A[i], B[i + 1] - 1)`. -/
theorem windowizePassDown_step (n : ℕ) (A : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    windowizePassDown n A i = max (A i) (windowizePassDown n A (i + 1) - 1) := by
  unfold windowizePassDown
  simp only [Nat.le_of_lt hi, Nat.succ_le_of_lt hi, ↓reduceIte]
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  have hidx : n - ((n - (i + 1)) + 1) = i := by omega
  rw [hsub]
  dsimp only
  rw [hidx]

/-- Upper bound for `windowizePassDown`: if `A ≤ T` on `[0, n]` and `T` is 1-Lipschitz upward,
then `windowizePassDown n A ≤ T` on `[0, n]`. -/
theorem windowizePassDown_le {n : ℕ} {A T : ℕ → ℕ}
    (hA : ∀ j ≤ n, A j ≤ T j)
    (hT : ∀ j < n, T (j + 1) ≤ T j + 1) :
    ∀ {i : ℕ}, i ≤ n → windowizePassDown n A i ≤ T i := by
  intro i hi
  obtain ⟨k, hk⟩ : ∃ k, n - i = k := ⟨n - i, rfl⟩
  induction k generalizing i with
  | zero =>
    have heq : i = n := by omega
    rw [heq, windowizePassDown_self]
    exact hA n (le_refl n)
  | succ m ih =>
    have hilt : i < n := by omega
    rw [windowizePassDown_step n A hilt]
    have hnext : windowizePassDown n A (i + 1) ≤ T (i + 1) := ih (by omega) (by omega)
    have h1 := hA i hi
    have h2 := hT i hilt
    omega

/-- Lower bound for `windowizePassDown`: for all `i ≤ j ≤ n`,
`A j - (j - i) ≤ windowizePassDown n A i`. -/
theorem sub_le_windowizePassDown (n : ℕ) (A : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    A j - (j - i) ≤ windowizePassDown n A i := by
  obtain ⟨k, hk⟩ : ∃ k, j - i = k := ⟨j - i, rfl⟩
  induction k generalizing i with
  | zero =>
    have heq : i = j := by omega
    rw [heq, Nat.sub_self, Nat.sub_zero]
    by_cases hlt : j < n
    · rw [windowizePassDown_step n A hlt]
      exact Nat.le_max_left (A j) (windowizePassDown n A (j + 1) - 1)
    · have heqn : j = n := by omega
      rw [heqn, windowizePassDown_self]
  | succ m ih =>
    have hilt : i < n := by omega
    rw [windowizePassDown_step n A hilt]
    have hih : A j - (j - (i + 1)) ≤ windowizePassDown n A (i + 1) :=
      ih (by omega) (by omega)
    have hmax := Nat.le_max_right (A i) (windowizePassDown n A (i + 1) - 1)
    omega

/-- Upper bound for `windowizePassUp`: if `B ≤ T` on `[0, n]` and `T` is monotone on `[0, n]`,
then `windowizePassUp B ≤ T` on `[0, n]`. -/
theorem windowizePassUp_le {n : ℕ} {B T : ℕ → ℕ}
    (hB : ∀ j ≤ n, B j ≤ T j)
    (hT : ∀ j < n, T j ≤ T (j + 1)) :
    ∀ {i : ℕ}, i ≤ n → windowizePassUp B i ≤ T i := by
  intro i hi
  induction i with
  | zero => exact hB 0 (Nat.zero_le n)
  | succ m ih =>
    simp only [windowizePassUp]
    exact max_le (hB (m + 1) hi) ((ih (by omega)).trans (hT m (by omega)))

/-- Lower bound for `windowizePassUp`: for all `i₁ ≤ i₂`,
`B i₁ ≤ windowizePassUp B i₂`. -/
theorem le_windowizePassUp (B : ℕ → ℕ) {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    B i₁ ≤ windowizePassUp B i₂ := by
  induction i₂, h using Nat.le_induction with
  | base =>
    cases i₁ with
    | zero => exact le_refl _
    | succ m => exact Nat.le_max_left _ _
  | succ m _ ih =>
    exact ih.trans (Nat.le_max_right _ _)

/-- Helper: every nonempty factor containing at least one `b` can be shrunk at its endpoints to
start and end in `b` without losing any `b`s, and then extended outward to a maximal
`b`-run-enclosing factor gaining one `b` per extended character. -/
theorem exists_maximalRunFactor_of_extract (b : Bool) (w : List Bool) {s l : ℕ}
    (hsl : s + l ≤ w.length) (hpos : 0 < (w.extract s (s + l)).count b) :
    ∃ s₁ e₁ s₂ e₂,
      s ≤ s₁ ∧ s₁ < e₁ ∧ e₁ ≤ s + l ∧
      s₂ ≤ s₁ ∧ e₁ ≤ e₂ ∧
      IsMaximalRunFactor b w s₂ e₂ ∧
      (w.extract s₂ e₂).count b =
        (w.extract s (s + l)).count b + ((e₂ - s₂) - (e₁ - s₁)) := by
  let S : Finset ℕ := (Finset.Ico s (s + l)).filter fun p ↦ w[p]? = some b
  have hSne : S.Nonempty := by
    have hmem : b ∈ w.extract s (s + l) := List.count_pos_iff.mp hpos
    rw [List.mem_extract_iff_getElem?] at hmem
    rcases hmem with ⟨k, hsk, hkl, hwk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hsk, hkl⟩, hwk⟩⟩
  let s₁ := S.min' hSne
  let e₁ := S.max' hSne + 1
  have hs₁_mem : s₁ ∈ S := Finset.min'_mem S hSne
  have he₁_mem : S.max' hSne ∈ S := Finset.max'_mem S hSne
  have hs_le_s₁ : s ≤ s₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs₁_mem).1).1
  have hs₁_lt_e₁ : s₁ < e₁ := Nat.lt_succ_of_le (Finset.min'_le S _ he₁_mem)
  have he₁_le : e₁ ≤ s + l := (Finset.mem_Ico.mp (Finset.mem_filter.mp he₁_mem).1).2
  have hws₁ : w[s₁]? = some b := (Finset.mem_filter.mp hs₁_mem).2
  have hwe₁ : w[e₁ - 1]? = some b := by
    simpa [e₁] using (Finset.mem_filter.mp he₁_mem).2
  have hleft_zero : (w.extract s s₁).count b = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    rw [List.mem_extract_iff_getElem?] at hmem
    rcases hmem with ⟨k, hsk, hks₁, hwk⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hsk, by omega⟩, hwk⟩
    have := Finset.min'_le S k hkS
    omega
  have hright_zero : (w.extract e₁ (s + l)).count b = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    rw [List.mem_extract_iff_getElem?] at hmem
    rcases hmem with ⟨k, he₁k, hkl, hwk⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hkl⟩, hwk⟩
    have := Finset.le_max' S k hkS
    omega
  have hcore_count : (w.extract s₁ e₁).count b = (w.extract s (s + l)).count b := by
    have h1 : w.extract s s₁ ++ w.extract s₁ e₁ = w.extract s e₁ :=
      List.extract_append_extract w hs_le_s₁ (Nat.le_of_lt hs₁_lt_e₁)
    have h2 : w.extract s e₁ ++ w.extract e₁ (s + l) = w.extract s (s + l) :=
      List.extract_append_extract w (by omega) he₁_le
    rw [← h2, ← h1, List.count_append, List.count_append, hleft_zero, hright_zero]
    omega
  let Lset : Finset ℕ :=
    (Finset.range (s₁ + 1)).filter fun k ↦ ∀ p ∈ Finset.Ico k s₁, w[p]? = some b
  have hLne : Lset.Nonempty :=
    ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self s₁),
      fun p hp ↦ by simp at hp⟩⟩
  let s₂ := Lset.min' hLne
  have hs₂_mem : s₂ ∈ Lset := Finset.min'_mem Lset hLne
  have hs₂_le : s₂ ≤ s₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs₂_mem).1)
  have hs₂_all : ∀ p ∈ Finset.Ico s₂ s₁, w[p]? = some b := (Finset.mem_filter.mp hs₂_mem).2
  have hs₂_start : s₂ = 0 ∨ w[s₂ - 1]? ≠ some b := by
    by_cases h0 : s₂ = 0
    · exact Or.inl h0
    · right
      intro hprev
      have hmem' : s₂ - 1 ∈ Lset := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun p hp ↦ ?_⟩
        rw [Finset.mem_Ico] at hp
        by_cases hpEq : p = s₂ - 1
        · rw [hpEq]; exact hprev
        · exact hs₂_all p (Finset.mem_Ico.mpr ⟨by omega, hp.2⟩)
      have := Finset.min'_le Lset (s₂ - 1) hmem'
      omega
  let Rset : Finset ℕ :=
    (Finset.Icc e₁ w.length).filter fun k ↦ ∀ p ∈ Finset.Ico e₁ k, w[p]? = some b
  have hRne : Rset.Nonempty :=
    ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩,
      fun p hp ↦ by simp at hp⟩⟩
  let e₂ := Rset.max' hRne
  have he₂_mem : e₂ ∈ Rset := Finset.max'_mem Rset hRne
  have he₁_le_e₂ : e₁ ≤ e₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₂_mem).1).1
  have he₂_le_len : e₂ ≤ w.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₂_mem).1).2
  have he₂_all : ∀ p ∈ Finset.Ico e₁ e₂, w[p]? = some b := (Finset.mem_filter.mp he₂_mem).2
  have he₂_end : w[e₂]? ≠ some b := by
    intro hnext
    have he₂_lt : e₂ < w.length := by
      by_contra hge
      have hnone : w[e₂]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hnext
      cases hnext
    have hmem' : e₂ + 1 ∈ Rset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun p hp ↦ ?_⟩
      rw [Finset.mem_Ico] at hp
      by_cases hpEq : p = e₂
      · rw [hpEq]; exact hnext
      · exact he₂_all p (Finset.mem_Ico.mpr ⟨hp.1, by omega⟩)
    have := Finset.le_max' Rset (e₂ + 1) hmem'
    omega
  have hall_count : ∀ a c, a ≤ c → c ≤ w.length →
      (∀ p ∈ Finset.Ico a c, w[p]? = some b) →
      (w.extract a c).count b = c - a := by
    intro a c hac hc hall
    have hzero : (w.extract a c).count (!b) = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      rw [List.mem_extract_iff_getElem?] at hmem
      rcases hmem with ⟨k, hak, hkc, hwk⟩
      have hwb := hall k (Finset.mem_Ico.mpr ⟨hak, hkc⟩)
      rw [hwb] at hwk
      cases b <;> simp at hwk
    have hsum := count_add_count_not b (w.extract a c)
    rw [hzero, Nat.add_zero, length_extract_of_le w hc] at hsum
    exact hsum
  have hLcount : (w.extract s₂ s₁).count b = s₁ - s₂ :=
    hall_count s₂ s₁ hs₂_le (by omega) hs₂_all
  have hRcount : (w.extract e₁ e₂).count b = e₂ - e₁ :=
    hall_count e₁ e₂ he₁_le_e₂ he₂_le_len he₂_all
  have hws₂ : w[s₂]? = some b := by
    by_cases hlt : s₂ < s₁
    · exact hs₂_all s₂ (Finset.mem_Ico.mpr ⟨le_refl _, hlt⟩)
    · have heq : s₂ = s₁ := by omega
      rw [heq]; exact hws₁
  have hwe₂ : w[e₂ - 1]? = some b := by
    by_cases hlt : e₁ < e₂
    · exact he₂_all (e₂ - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    · have heq : e₂ = e₁ := by omega
      rw [heq]; exact hwe₁
  refine ⟨s₁, e₁, s₂, e₂, hs_le_s₁, hs₁_lt_e₁, he₁_le, hs₂_le, he₁_le_e₂,
    ⟨by omega, he₂_le_len, hws₂, hs₂_start, hwe₂, he₂_end⟩, ?_⟩
  have h1 : w.extract s₂ s₁ ++ w.extract s₁ e₁ = w.extract s₂ e₁ :=
    List.extract_append_extract w hs₂_le (Nat.le_of_lt hs₁_lt_e₁)
  have h2 : w.extract s₂ e₁ ++ w.extract e₁ e₂ = w.extract s₂ e₂ :=
    List.extract_append_extract w (by omega) he₁_le_e₂
  rw [← h2, ← h1, List.count_append, List.count_append, hLcount, hRcount, hcore_count]
  omega

/-- Exactness of `windowize`: if a partial table `A` is bounded above by `maxCount b w` and
records at least `(w.extract i j).count b` at length `j - i` for every maximal `b`-run-enclosing
factor `(i, j)`, then `windowize w.length A` reproduces `maxCount b w` identically on
`[0, w.length]` (Section 2.2, `main.tex:601-612`; Algorithm 1, `main.tex:729-737`). -/
theorem windowize_eq_maxCount (b : Bool) (w : List Bool) {A : ℕ → ℕ}
    (hupper : ∀ l ≤ w.length, A l ≤ maxCount b w l)
    (hcover : ∀ i j, IsMaximalRunFactor b w i j → (w.extract i j).count b ≤ A (j - i)) :
    ∀ l ≤ w.length, windowize w.length A l = maxCount b w l := by
  intro l hl
  apply le_antisymm
  · refine windowizePassUp_le (n := w.length) (T := maxCount b w) ?_ ?_ hl
    · intro j hj
      exact windowizePassDown_le (n := w.length) (T := maxCount b w) hupper
        (fun k hk ↦ maxCount_succ_le_succ b w hk) hj
    · intro j hj
      exact maxCount_le_succ b w hj
  · by_cases hzero : maxCount b w l = 0
    · rw [hzero]; exact Nat.zero_le _
    · obtain ⟨s, hsl, hscount⟩ := exists_extract_count_eq_maxCount b w hl
      have hpos : 0 < (w.extract s (s + l)).count b := by omega
      obtain ⟨s₁, e₁, s₂, e₂, hs_s₁, hs₁_e₁, he₁_sl, hs₂_s₁, he₁_e₂, hmaxf, hcount_eq⟩ :=
        exists_maximalRunFactor_of_extract b w hsl hpos
      have hA_ge : (w.extract s₂ e₂).count b ≤ A (e₂ - s₂) := hcover s₂ e₂ hmaxf
      have hdown : A (e₂ - s₂) - ((e₂ - s₂) - (e₁ - s₁)) ≤
          windowizePassDown w.length A (e₁ - s₁) :=
        sub_le_windowizePassDown w.length A (by omega) (by have := hmaxf.2.1; omega)
      have hup : windowizePassDown w.length A (e₁ - s₁) ≤ windowize w.length A l :=
        le_windowizePassUp (windowizePassDown w.length A) (by omega)
      omega

/-! ### Prefix Sums over `rle w` and Correspondence with Maximal Run-Enclosing Factors -/

/-- Prefix sum of run lengths (`summed[k][0]` in Algorithm 1, `main.tex:756-766`). -/
@[expose]
def rlePrefixLen (rs : List (Bool × ℕ)) (k : ℕ) : ℕ :=
  ((rs.take k).map Prod.snd).sum

/-- Prefix sum of occurrences of bit `b` (`summed[k][1]` in Algorithm 1, `main.tex:756-766`). -/
@[expose]
def rlePrefixCount (b : Bool) (rs : List (Bool × ℕ)) (k : ℕ) : ℕ :=
  ((rs.take k).map fun p ↦ if p.1 = b then p.2 else 0).sum

/-- `rlePrefixLen rs` is monotone in `k`. -/
theorem rlePrefixLen_mono (rs : List (Bool × ℕ)) {a b : ℕ} (hab : a ≤ b) :
    rlePrefixLen rs a ≤ rlePrefixLen rs b := by
  have h1 := List.take_eq_take_append_extract rs hab
  unfold rlePrefixLen
  rw [h1, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

/-- `rlePrefixLen rs (k + 1) = rlePrefixLen rs k + rs[k].2`. -/
theorem rlePrefixLen_succ (rs : List (Bool × ℕ)) {k : ℕ} (hk : k < rs.length) :
    rlePrefixLen rs (k + 1) = rlePrefixLen rs k + (rs[k]'hk).2 := by
  unfold rlePrefixLen
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append]
  simp

/-- `rlePrefixLen (rle w) (rle w).length = w.length`. -/
theorem rlePrefixLen_length (w : List Bool) :
    rlePrefixLen (rle w) (rle w).length = w.length := by
  unfold rlePrefixLen
  rw [List.take_length, ← length_decodeRle, decodeRle_rle]

/-- Decoding a slice of `rle w` yields the corresponding slice of `w` between prefix lengths. -/
theorem extract_rlePrefixLen (w : List Bool) {u v : ℕ} (huv : u ≤ v) :
    w.extract (rlePrefixLen (rle w) u) (rlePrefixLen (rle w) v) =
      decodeRle ((rle w).extract u v) := by
  have h1 : (rle w).take v = (rle w).take u ++ (rle w).extract u v :=
    List.take_eq_take_append_extract (rle w) huv
  have h2 : (rle w).take v ++ (rle w).drop v = rle w := List.take_append_drop v (rle w)
  have hdec : w = decodeRle ((rle w).take u) ++
      (decodeRle ((rle w).extract u v) ++ decodeRle ((rle w).drop v)) := by
    conv_lhs => rw [← decodeRle_rle w, ← h2, h1]
    rw [decodeRle_append, decodeRle_append, List.append_assoc]
  have hlen_u : (decodeRle ((rle w).take u)).length = rlePrefixLen (rle w) u :=
    length_decodeRle ((rle w).take u)
  have hlen_mid : (decodeRle ((rle w).extract u v)).length =
      rlePrefixLen (rle w) v - rlePrefixLen (rle w) u := by
    have hsum : (decodeRle ((rle w).take v)).length =
        (decodeRle ((rle w).take u)).length + (decodeRle ((rle w).extract u v)).length := by
      rw [h1, decodeRle_append, List.length_append]
    rw [length_decodeRle, length_decodeRle] at hsum
    dsimp only [rlePrefixLen]
    omega
  rw [List.extract_eq_take_drop, ← hlen_mid, ← hlen_u]
  conv_lhs => arg 2; arg 2; rw [hdec]
  rw [List.drop_left, List.take_left]

/-- Total binary length of a factor of `rle w` equals the prefix-length difference
(Algorithm 1, `main.tex:718`). -/
theorem length_decodeRle_extract (rs : List (Bool × ℕ)) {u v : ℕ} (huv : u ≤ v) :
    (decodeRle (rs.extract u v)).length = rlePrefixLen rs v - rlePrefixLen rs u := by
  have h1 := List.take_eq_take_append_extract rs huv
  have hsum : (decodeRle (rs.take v)).length =
      (decodeRle (rs.take u)).length + (decodeRle (rs.extract u v)).length := by
    rw [h1, decodeRle_append, List.length_append]
  rw [length_decodeRle, length_decodeRle] at hsum
  dsimp only [rlePrefixLen]
  omega

/-- Total `b`-count of a factor of `rle w` equals the prefix-count difference
(Algorithm 1, `main.tex:719`). -/
theorem count_decodeRle_extract (b : Bool) (rs : List (Bool × ℕ)) {u v : ℕ} (huv : u ≤ v) :
    (decodeRle (rs.extract u v)).count b =
      rlePrefixCount b rs v - rlePrefixCount b rs u := by
  have h1 := List.take_eq_take_append_extract rs huv
  have hsum : (decodeRle (rs.take v)).count b =
      (decodeRle (rs.take u)).count b + (decodeRle (rs.extract u v)).count b := by
    rw [h1, decodeRle_append, List.count_append]
  rw [count_decodeRle, count_decodeRle] at hsum
  dsimp only [rlePrefixCount]
  omega

/-- Strict alternation of bits in `rle w`: the bit of run `u + k` is determined by parity. -/
theorem rle_getElem_fst_xor (w : List Bool) {u k : ℕ} (hu : u + k < (rle w).length) :
    ((rle w)[u + k]'hu).1 = xor ((rle w)[u]'(by omega)).1 (k % 2 == 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hchain := isChain_rle w
    have hrel : ((rle w)[u + m]'(by omega)).1 ≠ ((rle w)[u + m + 1]'hu).1 :=
      List.isChain_iff_getElem.mp hchain (u + m) (by omega)
    have hih := ih (by omega)
    cases h_u : ((rle w)[u]'(by omega)).1 <;>
      cases h_m : ((rle w)[u + m]'(by omega)).1 <;>
      cases h_s : ((rle w)[u + m + 1]'hu).1 <;>
      simp [h_u, h_m, h_s] at hrel hih ⊢ <;> omega

/-- Every position `p` inside run `k` (`rlePrefixLen (rle w) k ≤ p < rlePrefixLen (rle w) (k + 1)`)
equals `(rle w)[k].1`. -/
theorem getElem?_eq_of_mem_run (w : List Bool) {k p : ℕ} (hk : k < (rle w).length)
    (hlo : rlePrefixLen (rle w) k ≤ p) (hhi : p < rlePrefixLen (rle w) (k + 1)) :
    w[p]? = some ((rle w)[k]'hk).1 := by
  have hplen := rlePrefixLen_succ (rle w) hk
  have hextract := extract_rlePrefixLen w (u := k) (v := k + 1) (Nat.le_succ k)
  have hsing : (rle w).extract k (k + 1) = [(rle w)[k]'hk] :=
    List.extract_eq_singleton (List.getElem?_eq_getElem hk)
  have hrep : w.extract (rlePrefixLen (rle w) k) (rlePrefixLen (rle w) (k + 1)) =
      List.replicate ((rle w)[k]'hk).2 ((rle w)[k]'hk).1 := by
    rw [hextract, hsing, decodeRle_singleton]
  have hidx : p - rlePrefixLen (rle w) k <
      rlePrefixLen (rle w) (k + 1) - rlePrefixLen (rle w) k := by omega
  have hget := List.getElem?_extract w hidx
  have hadd : rlePrefixLen (rle w) k + (p - rlePrefixLen (rle w) k) = p := by omega
  rw [hadd, hrep, List.getElem?_replicate] at hget
  rw [← hget]
  have hlt : p - rlePrefixLen (rle w) k < ((rle w)[k]'hk).2 := by omega
  simp [hlt]

/-- Every boundary index `rlePrefixLen (rle w) k` (`k < (rle w).length`) starts run `k`. -/
theorem getElem?_rlePrefixLen (w : List Bool) {k : ℕ} (hk : k < (rle w).length) :
    w[rlePrefixLen (rle w) k]? = some ((rle w)[k]'hk).1 := by
  have hpos : 0 < ((rle w)[k]'hk).2 := pos_of_mem_rle (List.getElem_mem hk)
  have hplen := rlePrefixLen_succ (rle w) hk
  exact getElem?_eq_of_mem_run w hk (le_refl _) (by omega)

/-- Every index just before a positive boundary `rlePrefixLen (rle w) k` (`0 < k ≤ (rle w).length`)
lies in run `k - 1` and equals `(rle w)[k - 1].1`. -/
theorem getElem?_rlePrefixLen_sub_one (w : List Bool) {k : ℕ}
    (hk0 : 0 < k) (hk : k ≤ (rle w).length) :
    w[rlePrefixLen (rle w) k - 1]? = some ((rle w)[k - 1]'(by omega)).1 := by
  have hpos : 0 < ((rle w)[k - 1]'(by omega)).2 := pos_of_mem_rle (List.getElem_mem (by omega))
  have hplen : rlePrefixLen (rle w) k =
      rlePrefixLen (rle w) (k - 1) + ((rle w)[k - 1]'(by omega)).2 := by
    simpa [Nat.sub_add_cancel hk0] using rlePrefixLen_succ (rle w) (k := k - 1) (by omega)
  have hlt : rlePrefixLen (rle w) k - 1 < rlePrefixLen (rle w) (k - 1 + 1) := by
    rw [Nat.sub_add_cancel hk0]; omega
  exact getElem?_eq_of_mem_run w (k := k - 1) (by omega) (by omega) hlt

/-- Every index `p < w.length` belongs to a unique run `k < (rle w).length`. -/
theorem exists_run_of_lt_length (w : List Bool) {p : ℕ} (hp : p < w.length) :
    ∃ k < (rle w).length, rlePrefixLen (rle w) k ≤ p ∧ p < rlePrefixLen (rle w) (k + 1) := by
  have htotal := rlePrefixLen_length w
  let S := (Finset.range ((rle w).length + 1)).filter fun k ↦ p < rlePrefixLen (rle w) k
  have hSne : S.Nonempty :=
    ⟨(rle w).length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by omega⟩⟩
  let m := S.min' hSne
  have hm_mem : m ∈ S := Finset.min'_mem S hSne
  have hm_le : m ≤ (rle w).length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_gt : p < rlePrefixLen (rle w) m := (Finset.mem_filter.mp hm_mem).2
  have hm_pos : 0 < m := by
    by_contra h0
    have h0' : m = 0 := by omega
    rw [h0'] at hm_gt
    simp [rlePrefixLen] at hm_gt
  refine ⟨m - 1, by omega, ?_, by simpa [Nat.sub_add_cancel hm_pos] using hm_gt⟩
  by_contra hlt
  have hmem' : m - 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
  have := Finset.min'_le S (m - 1) hmem'
  omega

/-- Every maximal `b`-run-enclosing factor `(i, j)` of `w` corresponds to a slice
`(rle w).extract u v` of odd length starting with bit `b` (Section 3, `main.tex:646-654`;
Section 4, `main.tex:797`). -/
theorem isMaximalRunFactor_iff_exists_rle_slice (b : Bool) (w : List Bool) (i j : ℕ) :
    IsMaximalRunFactor b w i j ↔
      ∃ u v, u < v ∧ v ≤ (rle w).length ∧
        ((rle w)[u]?.map Prod.fst) = some b ∧ Odd (v - u) ∧
        i = rlePrefixLen (rle w) u ∧ j = rlePrefixLen (rle w) v := by
  constructor
  · rintro ⟨hij, hjlen, hwi, histart, hwj1, hwj⟩
    obtain ⟨u, hu, hu_lo, hu_hi⟩ := exists_run_of_lt_length w (by omega : i < w.length)
    have hiu : i = rlePrefixLen (rle w) u := by
      by_contra hne
      have hgt : rlePrefixLen (rle w) u < i := by omega
      have hsame := getElem?_eq_of_mem_run w hu (by omega : rlePrefixLen (rle w) u ≤ i - 1)
        (by omega)
      have hcur := getElem?_eq_of_mem_run w hu hu_lo hu_hi
      rw [hwi] at hcur
      rcases histart with rfl | hprev
      · omega
      · exact hprev (hsame.trans hcur.symm)
    have hub : ((rle w)[u]'hu).1 = b := by
      have hcur := getElem?_eq_of_mem_run w hu hu_lo hu_hi
      rw [hwi] at hcur
      exact Option.some.inj hcur.symm
    obtain ⟨v0, hv0, hv0_lo, hv0_hi⟩ := exists_run_of_lt_length w (by omega : j - 1 < w.length)
    have hjv : j = rlePrefixLen (rle w) (v0 + 1) := by
      by_contra hne
      have hlt : j < rlePrefixLen (rle w) (v0 + 1) := by omega
      have hsame := getElem?_eq_of_mem_run w hv0 (by omega : rlePrefixLen (rle w) v0 ≤ j) hlt
      have hcur := getElem?_eq_of_mem_run w hv0 hv0_lo hv0_hi
      rw [hwj1] at hcur
      exact hwj (hsame.trans hcur.symm)
    have hvb : ((rle w)[v0]'hv0).1 = b := by
      have hcur := getElem?_eq_of_mem_run w hv0 hv0_lo hv0_hi
      rw [hwj1] at hcur
      exact Option.some.inj hcur.symm
    have huv : u < v0 + 1 := by
      by_contra hge
      have h2 := rlePrefixLen_mono (rle w) (by omega : v0 + 1 ≤ u)
      omega
    have hodd : Odd (v0 + 1 - u) := by
      have hxor := rle_getElem_fst_xor w (u := u) (k := v0 - u) (by omega)
      have hidx : u + (v0 - u) = v0 := by omega
      simp only [hidx] at hxor
      rw [hvb, hub] at hxor
      have hpar : (v0 - u) % 2 = 0 := by
        cases hmod : ((v0 - u) % 2 == 1)
        · simp at hmod; omega
        · rw [hmod] at hxor
          cases b <;> simp at hxor
      exact ⟨(v0 - u) / 2, by omega⟩
    exact ⟨u, v0 + 1, huv, by omega, by simp [List.getElem?_eq_getElem hu, hub], hodd, hiu, hjv⟩
  · rintro ⟨u, v, huv, hvlen, hub?, ⟨m, hm⟩, rfl, rfl⟩
    have hu_lt : u < (rle w).length := by omega
    have hub : ((rle w)[u]'hu_lt).1 = b := by
      rw [List.getElem?_eq_getElem hu_lt] at hub?
      simpa using hub?
    have hpos_u : 0 < ((rle w)[u]'(by omega)).2 := pos_of_mem_rle (List.getElem_mem (by omega))
    have hlt_ij : rlePrefixLen (rle w) u < rlePrefixLen (rle w) v := by
      have h1 := rlePrefixLen_succ (rle w) (k := u) (by omega)
      have h2 := rlePrefixLen_mono (rle w) (by omega : u + 1 ≤ v)
      omega
    have hv_le_w : rlePrefixLen (rle w) v ≤ w.length := by
      rw [← rlePrefixLen_length w]
      exact rlePrefixLen_mono (rle w) hvlen
    have hwi : w[rlePrefixLen (rle w) u]? = some b := by
      rw [getElem?_rlePrefixLen w (by omega), hub]
    have histart : rlePrefixLen (rle w) u = 0 ∨ w[rlePrefixLen (rle w) u - 1]? ≠ some b := by
      by_cases hu0 : u = 0
      · left; subst hu0; rfl
      · right
        rw [getElem?_rlePrefixLen_sub_one w (by omega) (by omega)]
        have hchain := List.isChain_iff_getElem.mp (isChain_rle w) (u - 1) (by omega)
        have hidx : u - 1 + 1 = u := by omega
        simp only [hidx, hub] at hchain
        intro heq
        exact hchain (Option.some.inj heq)
    have hvb : ((rle w)[v - 1]'(by omega)).1 = b := by
      have hxor := rle_getElem_fst_xor w (u := u) (k := v - 1 - u) (by omega)
      have hidx : u + (v - 1 - u) = v - 1 := by omega
      simp only [hidx] at hxor
      have hmod : (v - 1 - u) % 2 = 0 := by omega
      rw [hxor, hub]
      simp [hmod]
    have hwj1 : w[rlePrefixLen (rle w) v - 1]? = some b := by
      rw [getElem?_rlePrefixLen_sub_one w (by omega) hvlen, hvb]
    have hwj : w[rlePrefixLen (rle w) v]? ≠ some b := by
      by_cases hv_end : v < (rle w).length
      · rw [getElem?_rlePrefixLen w hv_end]
        have hchain := List.isChain_iff_getElem.mp (isChain_rle w) (v - 1) (by omega)
        have hidx : v - 1 + 1 = v := by omega
        simp only [hidx, hvb] at hchain
        intro heq
        exact hchain (Option.some.inj heq).symm
      · have hveq : v = (rle w).length := by omega
        rw [hveq, rlePrefixLen_length, List.getElem?_eq_none (le_refl _)]
        simp
    exact ⟨hlt_ij, hv_le_w, hwi, histart, hwj1, hwj⟩

/-! ### Cunha et al.'s `JBM2017` Algorithm (Section 2.2) -/

/-- All index pairs `(u, v)` of runs in `rle w` corresponding to maximal `b`-run-enclosing
factors (`u < v ≤ (rle w).length`, `(rle w)[u].1 = b`, `Odd (v - u)`). -/
@[expose]
def jbm2017Pairs (b : Bool) (w : List Bool) : List (ℕ × ℕ) :=
  let rs := rle w
  (List.range rs.length).flatMap fun u ↦
    if h : u < rs.length then
      if (rs[u]'h).1 = b then
        ((List.range (rs.length + 1)).filter fun v ↦ u < v ∧ (v - u) % 2 = 1).map (u, ·)
      else []
    else []

/-- Exact partial table computed by Cunha et al.'s `JBM2017` loop before `windowize`
(Section 2.2, `main.tex:586-599`). -/
@[expose]
def jbm2017PartialTable (b : Bool) (w : List Bool) (l : ℕ) : ℕ :=
  let rs := rle w
  (jbm2017Pairs b w).foldl
    (fun acc p ↦
      if rlePrefixLen rs p.2 - rlePrefixLen rs p.1 = l then
        max acc (rlePrefixCount b rs p.2 - rlePrefixCount b rs p.1)
      else acc)
    0

/-- Complete index table produced by Cunha et al.'s `JBM2017` algorithm
(Section 2.2, `main.tex:583-612`). -/
@[expose]
def jbm2017Table (b : Bool) (w : List Bool) (l : ℕ) : ℕ :=
  windowize w.length (jbm2017PartialTable b w) l

/-- Fold-max characterization: folding `max` over a list `xs` yields a value `≥ f x` for every
`x ∈ xs`. -/
theorem foldl_max_ge {α : Type*} (f : α → ℕ) (xs : List α) (init : ℕ) :
    init ≤ xs.foldl (fun acc x ↦ max acc (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun acc x ↦ max acc (f x)) init := by
  induction xs generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have ⟨hinit, hall⟩ := ih (max init (f y))
    refine ⟨(Nat.le_max_left init (f y)).trans hinit, ?_⟩
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact (Nat.le_max_right init (f x)).trans hinit
    · exact hall x hys

/-- Upper bound for `foldl max`. -/
theorem foldl_max_le {α : Type*} (f : α → ℕ) (xs : List α) {init M : ℕ}
    (hinit : init ≤ M) (hall : ∀ x ∈ xs, f x ≤ M) :
    xs.foldl (fun acc x ↦ max acc (f x)) init ≤ M := by
  induction xs generalizing init with
  | nil => simpa using hinit
  | cons y ys ih =>
    simp only [List.foldl_cons]
    exact ih (max_le hinit (hall y List.mem_cons_self))
      (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))

/-- Membership characterization for `jbm2017Pairs`. -/
theorem mem_jbm2017Pairs_iff {b : Bool} {w : List Bool} {u v : ℕ} :
    (u, v) ∈ jbm2017Pairs b w ↔
      u < v ∧ v ≤ (rle w).length ∧
        ((rle w)[u]?.map Prod.fst) = some b ∧ Odd (v - u) := by
  unfold jbm2017Pairs
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨u', hu', hmem⟩
    rw [dite_eq_left_of_eq_true (eq_true hu')] at hmem
    split_ifs at hmem with hb
    · simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
        decide_eq_true_eq] at hmem
      rcases hmem with ⟨v', ⟨hv', huv', hmod⟩, rfl, rfl⟩
      exact ⟨huv', Nat.lt_succ_iff.mp hv', by simp [List.getElem?_eq_getElem hu', hb],
        ⟨(v' - u') / 2, by omega⟩⟩
    · simp at hmem
  · rintro ⟨huv, hvlen, hb?, ⟨m, hm⟩⟩
    have hu_lt : u < (rle w).length := by omega
    have hb : ((rle w)[u]'hu_lt).1 = b := by
      rw [List.getElem?_eq_getElem hu_lt] at hb?
      simpa using hb?
    refine ⟨u, hu_lt, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hu_lt)]
    simp only [hb, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_range, Prod.mk.injEq,
      decide_eq_true_eq]
    exact ⟨v, ⟨by omega, huv, by omega⟩, trivial, rfl⟩

/-- Rewriting `jbm2017PartialTable` into a pure `foldl max` form. -/
theorem jbm2017PartialTable_eq_foldl_max (b : Bool) (w : List Bool) (l : ℕ) :
    jbm2017PartialTable b w l =
      (jbm2017Pairs b w).foldl
        (fun acc p ↦ max acc
          (if rlePrefixLen (rle w) p.2 - rlePrefixLen (rle w) p.1 = l then
            rlePrefixCount b (rle w) p.2 - rlePrefixCount b (rle w) p.1
          else 0)) 0 := by
  unfold jbm2017PartialTable
  dsimp only
  congr 1
  funext acc p
  split_ifs <;> simp

/-- Correctness of Cunha et al.'s `JBM2017` algorithm: for every `l ≤ w.length`,
`jbm2017Table b w l = maxCount b w l` (Section 2.2, `main.tex:586-612`). -/
theorem jbm2017Table_eq_maxCount (b : Bool) (w : List Bool) {l : ℕ} (hl : l ≤ w.length) :
    jbm2017Table b w l = maxCount b w l := by
  refine windowize_eq_maxCount b w ?_ ?_ l hl
  · intro m hm
    rw [jbm2017PartialTable_eq_foldl_max]
    refine foldl_max_le _ _ (Nat.zero_le _) ?_
    rintro ⟨u, v⟩ hp
    rcases mem_jbm2017Pairs_iff.mp hp with ⟨huv, _, _, _⟩
    split_ifs with hlen
    · rw [← count_decodeRle_extract b (rle w) (Nat.le_of_lt huv),
        ← extract_rlePrefixLen w (Nat.le_of_lt huv)]
      have hfactor : w.extract (rlePrefixLen (rle w) u) (rlePrefixLen (rle w) v) <:+: w :=
        List.extract_isInfix w _ _
      have hflen : (w.extract (rlePrefixLen (rle w) u) (rlePrefixLen (rle w) v)).length = m := by
        rw [extract_rlePrefixLen w (Nat.le_of_lt huv),
          length_decodeRle_extract (rle w) (Nat.le_of_lt huv), hlen]
      simpa [hflen] using count_le_maxCount_of_isInfix b hfactor
    · exact Nat.zero_le _
  · intro i j hmf
    obtain ⟨u, v, huv, hvlen, hub, hodd, rfl, rfl⟩ :=
      (isMaximalRunFactor_iff_exists_rle_slice b w i j).mp hmf
    have hmem : (u, v) ∈ jbm2017Pairs b w :=
      mem_jbm2017Pairs_iff.mpr ⟨huv, hvlen, hub, hodd⟩
    rw [jbm2017PartialTable_eq_foldl_max]
    have hge := (foldl_max_ge
      (fun p : ℕ × ℕ ↦
        if rlePrefixLen (rle w) p.2 - rlePrefixLen (rle w) p.1 =
            rlePrefixLen (rle w) v - rlePrefixLen (rle w) u then
          rlePrefixCount b (rle w) p.2 - rlePrefixCount b (rle w) p.1
        else 0)
      (jbm2017Pairs b w) 0).2 (u, v) hmem
    simp only [ite_true] at hge
    rw [extract_rlePrefixLen w (Nat.le_of_lt huv),
      count_decodeRle_extract b (rle w) (Nat.le_of_lt huv)]
    exact hge

/-- Exact pair count of `JBM2017`: for any word `w`, the number of maximal `b`-run-enclosing
pairs `(u, v)` is `ρ (ρ + 1) / 2`, where `ρ = numRunsOf b w` (Section 2.2, `main.tex:634`;
Section 4, `main.tex:853`). -/
theorem length_jbm2017Pairs (b : Bool) (w : List Bool) :
    (jbm2017Pairs b w).length = numRunsOf b w * (numRunsOf b w + 1) / 2 := by
  let bIdx : Finset ℕ :=
    (Finset.range (rle w).length).filter fun u ↦ ((rle w)[u]?.map Prod.fst) = some b
  have hcard_bIdx : bIdx.card = numRunsOf b w := by
    have hgen : ∀ rs : List (Bool × ℕ),
        ((Finset.range rs.length).filter fun u ↦ (rs[u]?.map Prod.fst) = some b).card =
          rs.countP fun p ↦ p.1 == b := by
      intro rs
      induction rs with
      | nil => simp
      | cons p tail ih =>
        simp only [List.countP_cons]
        have h0 : Finset.range (p :: tail).length =
            insert 0 ((Finset.range tail.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
          ext x; cases x <;> simp
        have hmap :
            (Finset.filter (fun u ↦ ((p :: tail)[u]?.map Prod.fst) = some b)
              ((Finset.range tail.length).map ⟨Nat.succ, Nat.succ_injective⟩)).card =
            (Finset.filter (fun u ↦ (tail[u]?.map Prod.fst) = some b)
              (Finset.range tail.length)).card := by
          rw [Finset.filter_map, Finset.card_map]
          rfl
        have hnm : 0 ∉ Finset.filter (fun u ↦ ((p :: tail)[u]?.map Prod.fst) = some b)
            ((Finset.range tail.length).map ⟨Nat.succ, Nat.succ_injective⟩) := by
          intro h; have := Finset.mem_of_mem_filter _ h; simp at this
        rw [h0, Finset.filter_insert]
        by_cases hpb : p.1 = b
        · simp [hpb, Finset.card_insert_of_notMem hnm, hmap, ih, Nat.add_comm]
        · simp [hpb, hmap, ih]
    exact hgen (rle w)
  have hnodup : (jbm2017Pairs b w).Nodup := by
    unfold jbm2017Pairs
    dsimp only
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro u _
      by_cases hu : u < (rle w).length
      · rw [dite_eq_left_of_eq_true (eq_true hu)]
        split_ifs
        · exact (List.nodup_range.filter _).map (fun _ _ h ↦ (Prod.mk.inj h).2)
        · exact List.nodup_nil
      · rw [dite_eq_right_of_eq_false (eq_false hu)]; exact List.nodup_nil
    · refine List.nodup_range.imp fun {u₁ u₂} hne ↦ ?_
      intro p hp1 hp2
      dsimp only at hp1 hp2
      by_cases hu1 : u₁ < (rle w).length
      · rw [dite_eq_left_of_eq_true (eq_true hu1)] at hp1
        split_ifs at hp1
        · simp only [List.mem_map] at hp1
          rcases hp1 with ⟨_, _, rfl⟩
          by_cases hu2 : u₂ < (rle w).length
          · rw [dite_eq_left_of_eq_true (eq_true hu2)] at hp2
            split_ifs at hp2
            · simp only [List.mem_map, Prod.mk.injEq] at hp2
              rcases hp2 with ⟨_, _, hEq, _⟩
              exact hne hEq.symm
            · simp at hp2
          · rw [dite_eq_right_of_eq_false (eq_false hu2)] at hp2; simp at hp2
        · simp at hp1
      · rw [dite_eq_right_of_eq_false (eq_false hu1)] at hp1; simp at hp1
  have htoFinset : (jbm2017Pairs b w).length = (jbm2017Pairs b w).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  rw [htoFinset, ← hcard_bIdx]
  let P : Finset (ℕ × ℕ) := (bIdx ×ˢ bIdx).filter fun q ↦ q.1 ≤ q.2
  have hcard_bij : (jbm2017Pairs b w).toFinset.card = P.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2 - 1)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      rw [List.mem_toFinset, mem_jbm2017Pairs_iff] at hp
      rcases hp with ⟨huv, hvlen, hub?, ⟨m, hm⟩⟩
      have hub : ((rle w)[u]'(by omega)).1 = b := by
        rw [List.getElem?_eq_getElem (by omega)] at hub?
        simpa using hub?
      have hvb : ((rle w)[v - 1]'(by omega)).1 = b := by
        have hxor := rle_getElem_fst_xor w (u := u) (k := v - 1 - u) (by omega)
        have hidx : u + (v - 1 - u) = v - 1 := by omega
        simp only [hidx] at hxor
        have hmod : (v - 1 - u) % 2 = 0 := by omega
        rw [hxor, hub]; simp [hmod]
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by omega⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hub?⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        simp [List.getElem?_eq_getElem (by omega : v - 1 < (rle w).length), hvb]
    · rintro ⟨u₁, v₁⟩ hp1 ⟨u₂, v₂⟩ hp2 hEq
      rw [List.mem_toFinset, mem_jbm2017Pairs_iff] at hp1 hp2
      simp only [Prod.mk.injEq] at hEq
      ext
      · exact hEq.1
      · omega
    · rintro ⟨u, v0⟩ hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hu, hv0⟩, huv0⟩
      rw [Finset.mem_filter, Finset.mem_range] at hu hv0
      have hub : ((rle w)[u]'hu.1).1 = b := by
        have h := hu.2
        rw [List.getElem?_eq_getElem hu.1] at h
        simpa using h
      have hvb : ((rle w)[v0]'hv0.1).1 = b := by
        have h := hv0.2
        rw [List.getElem?_eq_getElem hv0.1] at h
        simpa using h
      have hodd : Odd (v0 + 1 - u) := by
        have hxor := rle_getElem_fst_xor w (u := u) (k := v0 - u) (by omega)
        have hidx : u + (v0 - u) = v0 := by omega
        simp only [hidx] at hxor
        rw [hvb, hub] at hxor
        have hpar : (v0 - u) % 2 = 0 := by
          cases hmod : ((v0 - u) % 2 == 1)
          · simp at hmod; omega
          · rw [hmod] at hxor
            cases b <;> simp at hxor
        exact ⟨(v0 - u) / 2, by omega⟩
      refine ⟨(u, v0 + 1), List.mem_toFinset.mpr
        (mem_jbm2017Pairs_iff.mpr ⟨by omega, by omega, hu.2, hodd⟩), by simp⟩
  rw [hcard_bij]
  have htri : ∀ S : Finset ℕ,
      ((S ×ˢ S).filter fun q ↦ q.1 ≤ q.2).card = S.card * (S.card + 1) / 2 := by
    intro S
    have hlt : ((S ×ˢ S).filter fun q ↦ q.1 < q.2).card =
        ((S ×ˢ S).filter fun q ↦ q.2 < q.1).card := by
      refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
        exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
      · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · rintro ⟨x, y⟩ h
        simp only [Finset.mem_filter, Finset.mem_product] at h
        exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
    have hdiag : ((S ×ˢ S).filter fun q ↦ q.1 = q.2).card = S.card := by
      refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        simp only [Finset.mem_filter, Finset.mem_product] at h
        exact h.1.1
      · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hEq
        simp only [Finset.mem_filter] at h1 h2
        dsimp only at hEq
        exact Prod.ext hEq (by omega)
      · intro x hx
        exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hpart1 : ((S ×ˢ S).filter fun q ↦ q.1 ≤ q.2).card +
        ((S ×ˢ S).filter fun q ↦ q.2 < q.1).card = (S ×ˢ S).card := by
      have hunion :
          (S ×ˢ S).filter (fun q ↦ q.1 ≤ q.2) ∪ (S ×ˢ S).filter (fun q ↦ q.2 < q.1) = S ×ˢ S := by
        ext ⟨x, y⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases le_or_gt x y with hle | hgt
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hgt⟩
      have hdisj : Disjoint ((S ×ˢ S).filter fun q ↦ q.1 ≤ q.2)
          ((S ×ˢ S).filter fun q ↦ q.2 < q.1) := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hpart2 : ((S ×ˢ S).filter fun q ↦ q.1 < q.2).card +
        ((S ×ˢ S).filter fun q ↦ q.1 = q.2).card =
        ((S ×ˢ S).filter fun q ↦ q.1 ≤ q.2).card := by
      have hunion :
          (S ×ˢ S).filter (fun q ↦ q.1 < q.2) ∪ (S ×ˢ S).filter (fun q ↦ q.1 = q.2) =
          (S ×ˢ S).filter fun q ↦ q.1 ≤ q.2 := by
        ext ⟨x, y⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro (⟨h, hlt'⟩ | ⟨h, heq'⟩) <;> exact ⟨h, by omega⟩
        · rintro ⟨h, hle⟩
          rcases lt_or_eq_of_le hle with hlt' | heq'
          · exact Or.inl ⟨h, hlt'⟩
          · exact Or.inr ⟨h, heq'⟩
      have hdisj : Disjoint ((S ×ˢ S).filter fun q ↦ q.1 < q.2)
          ((S ×ˢ S).filter fun q ↦ q.1 = q.2) := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hprod : (S ×ˢ S).card = S.card * S.card := Finset.card_product S S
    have hmul : S.card * (S.card + 1) = S.card * S.card + S.card := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  exact htri bIdx

/-- All index pairs emitted by `jbm2017Pairs b w` are pairwise distinct. -/
theorem nodup_jbm2017Pairs (b : Bool) (w : List Bool) :
    (jbm2017Pairs b w).Nodup := by
  unfold jbm2017Pairs
  dsimp only
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro u _
    by_cases hu : u < (rle w).length
    · rw [dite_eq_left_of_eq_true (eq_true hu)]
      split_ifs
      · exact (List.nodup_range.filter _).map (fun _ _ h ↦ (Prod.mk.inj h).2)
      · exact List.nodup_nil
    · rw [dite_eq_right_of_eq_false (eq_false hu)]; exact List.nodup_nil
  · refine List.nodup_range.imp fun {u₁ u₂} hne ↦ ?_
    intro p hp1 hp2
    dsimp only at hp1 hp2
    by_cases hu1 : u₁ < (rle w).length
    · rw [dite_eq_left_of_eq_true (eq_true hu1)] at hp1
      split_ifs at hp1
      · simp only [List.mem_map] at hp1
        rcases hp1 with ⟨_, _, rfl⟩
        by_cases hu2 : u₂ < (rle w).length
        · rw [dite_eq_left_of_eq_true (eq_true hu2)] at hp2
          split_ifs at hp2
          · simp only [List.mem_map, Prod.mk.injEq] at hp2
            rcases hp2 with ⟨_, _, hEq, _⟩
            exact hne hEq.symm
          · simp at hp2
        · rw [dite_eq_right_of_eq_false (eq_false hu2)] at hp2; simp at hp2
      · simp at hp1
    · rw [dite_eq_right_of_eq_false (eq_false hu1)] at hp1; simp at hp1

end Papers.arxiv_2501_00111

end
