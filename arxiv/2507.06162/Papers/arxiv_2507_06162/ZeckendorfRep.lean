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
# Zeckendorf Sequence Form, Minimal-Index Partition, and Zero-Prefix Sets

Sequence-form Zeckendorf representation theorem (`zeckendorf_existsUnique_seq`), minimal-index
classes `zeckendorfMinClass`, parity sets `zeckendorfFibEven` and `zeckendorfFibOdd`, and
zero-prefix sets `zeckendorfZeroPrefix` and `zeckendorfZeroPrefixPos` with their shift and
additive decompositions for Rob Burns,
*"Shifting Zeckendorf and Chung-Graham representations"* (`arXiv:2507.06162v1`).
-/

public section

namespace Papers.arxiv_2507_06162

open Nat
open PaperLib.Nat

/-! ### Private list helpers -/

private lemma isZeckendorfRep_of_pairwise {l : List ℕ}
    (hp : l.Pairwise (fun a b ↦ b + 2 ≤ a)) (h2 : ∀ a ∈ l, 2 ≤ a) : l.IsZeckendorfRep := by
  induction l with
  | nil => exact List.IsZeckendorfRep_nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hp
    rw [List.isZeckendorfRep_cons_iff]
    exact ⟨h2 a List.mem_cons_self, fun b hb ↦ hp.1 b (List.mem_of_mem_head? hb),
      ih hp.2 fun x hx ↦ h2 x (List.mem_cons_of_mem a hx)⟩

private lemma isZeckendorfRep_sublist {l₁ l₂ : List ℕ}
    (hs : l₁.Sublist l₂) (hl₂ : l₂.IsZeckendorfRep) : l₁.IsZeckendorfRep :=
  isZeckendorfRep_of_pairwise (hl₂.pairwise_add_two_le.sublist hs)
    fun _ ha ↦ hl₂.two_le_of_mem (hs.subset ha)

private lemma isZeckendorfRep_append {l₁ l₂ : List ℕ}
    (hl₁ : l₁.IsZeckendorfRep) (hl₂ : l₂.IsZeckendorfRep)
    (hgap : ∀ a ∈ l₁, ∀ b ∈ l₂, b + 2 ≤ a) : (l₁ ++ l₂).IsZeckendorfRep :=
  isZeckendorfRep_of_pairwise
    (List.pairwise_append.mpr ⟨hl₁.pairwise_add_two_le, hl₂.pairwise_add_two_le, hgap⟩)
    fun _ ha ↦ (List.mem_append.mp ha).elim hl₁.two_le_of_mem hl₂.two_le_of_mem

private lemma pairwise_rel_of_mem_ne {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
    · exact (hne rfl).elim
    · exact Or.inl (hp.1 b hbt)
    · exact Or.inr (hp.1 a hat)
    · exact ih hp.2 hat hbt

private lemma eq_filter_ge_append_filter_lt {l : List ℕ} (hp : l.Pairwise (· > ·)) (t : ℕ) :
    l = l.filter (fun x ↦ decide (t ≤ x)) ++ l.filter (fun x ↦ decide (x < t)) := by
  induction l with
  | nil => rfl
  | cons a s ih =>
    rw [List.pairwise_cons] at hp
    by_cases hta : t ≤ a
    · simp only [List.filter_cons, decide_eq_true hta, decide_eq_false (by omega : ¬ a < t)]
      exact congrArg (a :: ·) (ih hp.2)
    · have hs1 : s.filter (fun x ↦ decide (t ≤ x)) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb ↦ by
          have := hp.1 b hb
          simp only [decide_eq_true_eq]
          omega
      have hs2 : s.filter (fun x ↦ decide (x < t)) = s :=
        List.filter_eq_self.mpr fun b hb ↦ by
          have := hp.1 b hb
          simp only [decide_eq_true_eq]
          omega
      simp [decide_eq_false hta, decide_eq_true (by omega : a < t), hs1, hs2]

private lemma lt_of_mem_zeckendorf_of_lt_fib {j t b : ℕ}
    (hj : j < fib t) (hb : b ∈ j.zeckendorf) : b < t := by
  have hsum : (j.zeckendorf.map fib).sum = j := sum_zeckendorf_fib j
  have hle : fib b ≤ j := (List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)).trans hsum.le
  by_contra! hbt
  have hmono := fib_mono hbt
  omega

private lemma lt_fib_of_forall_lt {j t : ℕ} (ht : 0 < t) (h : ∀ b ∈ j.zeckendorf, b < t) :
    j < fib t := by
  rw [← sum_zeckendorf_fib j]
  refine (isZeckendorfRep_zeckendorf j).sum_fib_lt fun a ha ↦ ?_
  cases hj : j.zeckendorf with
  | nil => simp only [hj, List.nil_append, List.head?_cons, Option.mem_some_iff] at ha; omega
  | cons b _ =>
    simp only [hj, List.cons_append, List.head?_cons, Option.mem_some_iff] at ha
    exact ha ▸ h b (hj ▸ List.mem_cons_self)

private lemma zeckendorf_append_eq {x j : ℕ}
    (hgap : ∀ a ∈ x.zeckendorf, ∀ b ∈ j.zeckendorf, b + 2 ≤ a) :
    (j + x).zeckendorf = x.zeckendorf ++ j.zeckendorf := by
  have hrep := isZeckendorfRep_append (isZeckendorfRep_zeckendorf x) (isZeckendorfRep_zeckendorf j)
    hgap
  have hsum : ((x.zeckendorf ++ j.zeckendorf).map fib).sum = j + x := by
    rw [List.map_append, List.sum_append, sum_zeckendorf_fib, sum_zeckendorf_fib, add_comm]
  exact hsum ▸ zeckendorf_sum_fib hrep

private lemma zeckendorf_split_at (m t : ℕ) :
    ∃ x j : ℕ, m = j + x ∧
      x.zeckendorf = m.zeckendorf.filter (fun i ↦ decide (t ≤ i)) ∧
      j.zeckendorf = m.zeckendorf.filter (fun i ↦ decide (i < t)) := by
  let l_hi := m.zeckendorf.filter (fun i ↦ decide (t ≤ i))
  let l_lo := m.zeckendorf.filter (fun i ↦ decide (i < t))
  have hx := isZeckendorfRep_sublist (l₁ := l_hi) List.filter_sublist (isZeckendorfRep_zeckendorf m)
  have hj := isZeckendorfRep_sublist (l₁ := l_lo) List.filter_sublist (isZeckendorfRep_zeckendorf m)
  have hsum : (m.zeckendorf.map fib).sum = m := sum_zeckendorf_fib m
  rw [eq_filter_ge_append_filter_lt (isZeckendorfRep_zeckendorf m).pairwise_gt t,
    List.map_append, List.sum_append] at hsum
  change (l_hi.map fib).sum + (l_lo.map fib).sum = m at hsum
  exact ⟨(l_hi.map fib).sum, (l_lo.map fib).sum, by omega, zeckendorf_sum_fib hx,
    zeckendorf_sum_fib hj⟩

private lemma eq_of_add_eq_zeckendorf_split {t j₁ j₂ x₁ x₂ : ℕ}
    (hx₁ : ∀ a ∈ x₁.zeckendorf, t ≤ a) (hx₂ : ∀ a ∈ x₂.zeckendorf, t ≤ a)
    (hj₁ : ∀ b ∈ j₁.zeckendorf, b + 2 ≤ t) (hj₂ : ∀ b ∈ j₂.zeckendorf, b + 2 ≤ t)
    (h : j₁ + x₁ = j₂ + x₂) : j₁ = j₂ ∧ x₁ = x₂ := by
  have hf : ∀ {x j : ℕ}, (∀ a ∈ x.zeckendorf, t ≤ a) → (∀ b ∈ j.zeckendorf, b + 2 ≤ t) →
      (x.zeckendorf ++ j.zeckendorf).filter (fun i ↦ decide (t ≤ i)) = x.zeckendorf := by
    intro x j hx hj
    rw [List.filter_append, List.filter_eq_self.mpr (fun a ha ↦ decide_eq_true (hx a ha)),
      List.filter_eq_nil_iff.mpr (fun b hb ↦ by have := hj b hb; simp; omega), List.append_nil]
  have hz := congrArg zeckendorf h
  rw [zeckendorf_append_eq (fun a ha b hb ↦ le_trans (hj₁ b hb) (hx₁ a ha)),
    zeckendorf_append_eq (fun a ha b hb ↦ le_trans (hj₂ b hb) (hx₂ a ha))] at hz
  have hfilt := congrArg (List.filter (fun i ↦ decide (t ≤ i))) hz
  rw [hf hx₁ hj₁, hf hx₂ hj₂] at hfilt
  have hx_eq : x₁ = x₂ := zeckendorf_strictMono.injective hfilt
  exact ⟨by omega, hx_eq⟩

private lemma exists_min_mem_zeckendorf_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ k ∈ n.zeckendorf, ∀ j ∈ n.zeckendorf, k ≤ j := by
  have hfs : n.zeckendorf.toFinset.Nonempty := by
    cases h : n.zeckendorf with
    | nil =>
      have hsum := sum_zeckendorf_fib n
      rw [h, List.map_nil, List.sum_nil] at hsum
      omega
    | cons a _ => exact ⟨a, by simp⟩
  exact ⟨n.zeckendorf.toFinset.min' hfs, List.mem_toFinset.mp (Finset.min'_mem _ hfs),
    fun j hj ↦ Finset.min'_le _ j (List.mem_toFinset.mpr hj)⟩

/-! ### 1. Sequence-form Zeckendorf theorem -/

/-- Support membership of `zeckendorfSeq n`. -/
theorem mem_support_zeckendorfSeq_iff {n i : ℕ} :
    i ∈ (zeckendorfSeq n).support ↔ i + 2 ∈ n.zeckendorf := by
  rw [Finsupp.mem_support_iff, zeckendorfSeq_apply]
  split_ifs with h <;> simp [h]

/-- For every `n : ℕ`, `zeckendorfSeq n` is a valid Zeckendorf sequence. -/
theorem isZeckendorfSeq_zeckendorfSeq (n : ℕ) : IsZeckendorfSeq (zeckendorfSeq n) := by
  rw [isZeckendorfSeq_def]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [zeckendorfSeq_apply]
    split_ifs <;> decide
  · rw [zeckendorfSeq_apply, zeckendorfSeq_apply]
    by_cases h1 : i + 2 ∈ n.zeckendorf
    · by_cases h2 : i + 1 + 2 ∈ n.zeckendorf
      · have := pairwise_rel_of_mem_ne (isZeckendorfRep_zeckendorf n).pairwise_add_two_le
          h1 h2 (by omega)
        omega
      · simp [h1, h2]
    · simp [h1]

/-- Evaluating `zeckendorfSeq n` against `fib (i + 2)` recovers `n`. -/
theorem sum_zeckendorfSeq_mul_fib (n : ℕ) :
    (zeckendorfSeq n).sum (fun i c ↦ c * fib (i + 2)) = n := by
  have hsupp : (zeckendorfSeq n).support = n.zeckendorf.toFinset.image (· - 2) := by
    ext i
    rw [mem_support_zeckendorfSeq_iff, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨i + 2, List.mem_toFinset.mpr hi, Nat.add_sub_cancel i 2⟩
    · rintro ⟨k, hk, rfl⟩
      have hk_mem := List.mem_toFinset.mp hk
      have hk2 := (isZeckendorfRep_zeckendorf n).two_le_of_mem hk_mem
      rwa [Nat.sub_add_cancel hk2]
  rw [Finsupp.sum, hsupp, Finset.sum_image]
  · have hsum_eq : ∑ k ∈ n.zeckendorf.toFinset,
        zeckendorfSeq n (k - 2) * fib (k - 2 + 2) =
        ∑ k ∈ n.zeckendorf.toFinset, fib k :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_mem := List.mem_toFinset.mp hk
        have hk2 := (isZeckendorfRep_zeckendorf n).two_le_of_mem hk_mem
        rw [zeckendorfSeq_apply]
        simp [Nat.sub_add_cancel hk2, hk_mem]
    rw [hsum_eq, List.sum_toFinset _ (isZeckendorfRep_zeckendorf n).nodup, sum_zeckendorf_fib]
  · intro x hx y hy hxy
    have hx2 := (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.mem_toFinset.mp hx)
    have hy2 := (isZeckendorfRep_zeckendorf n).two_le_of_mem (List.mem_toFinset.mp hy)
    dsimp only at hxy
    omega

/-- **Zeckendorf's Theorem (sequence form)**: every `n : ℕ` admits a unique valid Zeckendorf
sequence `a : ℕ →₀ ℕ` with `∑ i, a i * fib (i + 2) = n`. -/
theorem zeckendorf_existsUnique_seq (n : ℕ) :
    ∃! a : ℕ →₀ ℕ, IsZeckendorfSeq a ∧ a.sum (fun i c ↦ c * fib (i + 2)) = n := by
  refine ⟨zeckendorfSeq n, ⟨isZeckendorfSeq_zeckendorfSeq n, sum_zeckendorfSeq_mul_fib n⟩, ?_⟩
  rintro a ⟨ha, hsum⟩
  let s : Finset ℕ := a.support.image (· + 2)
  let l : List ℕ := s.sort (· ≥ ·)
  have hl_pairwise : l.Pairwise (fun x y ↦ y + 2 ≤ x) := by
    refine (Finset.sortedGT_sort s).pairwise.imp_of_mem fun {x y} hx hy hgt ↦ ?_
    rw [Finset.mem_sort, Finset.mem_image] at hx hy
    rcases hx with ⟨i, hi, rfl⟩
    rcases hy with ⟨j, hj, rfl⟩
    have hij : j + 1 ≠ i := fun heq ↦ Nat.mul_ne_zero (Finsupp.mem_support_iff.mp hj)
      (Finsupp.mem_support_iff.mp hi) (heq ▸ ha.mul_succ_eq_zero j)
    omega
  have hl_two : ∀ x ∈ l, 2 ≤ x := fun x hx ↦ by
    rw [Finset.mem_sort, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    omega
  have hl_sum : (l.map fib).sum = n := by
    rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
      Finset.sum_image (by intro x _ y _ h; dsimp only at h; omega), ← hsum, Finsupp.sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne := Finsupp.mem_support_iff.mp hi
    have hle := ha.le_one i
    rw [show a i = 1 by omega, one_mul]
  have hz_eq : n.zeckendorf = l :=
    hl_sum ▸ zeckendorf_sum_fib (isZeckendorfRep_of_pairwise hl_pairwise hl_two)
  ext i
  rw [zeckendorfSeq_apply, hz_eq]
  have hmem_iff : i + 2 ∈ s ↔ a i ≠ 0 := by
    simp only [s, Finset.mem_image, Finsupp.mem_support_iff, ne_eq]
    exact ⟨fun ⟨j, hj, hji⟩ ↦ by rwa [show i = j by omega], fun hne ↦ ⟨i, hne, rfl⟩⟩
  have hsort_iff : i + 2 ∈ l ↔ i + 2 ∈ s := Finset.mem_sort _
  by_cases h : i + 2 ∈ l
  · have hne := hmem_iff.mp (hsort_iff.mp h)
    have hle := ha.le_one i
    simp [h, show a i = 1 by omega]
  · have ha0 : a i = 0 := by
      by_contra hne
      exact h (hsort_iff.mpr (hmem_iff.mpr hne))
    simp [h, ha0]

/-- Concrete non-degenerate Zeckendorf witness: `17 = F_2 + F_4 + F_7 = 1 + 3 + 13`. -/
theorem zeckendorf_witness_17 :
    IsZeckendorfSeq (zeckendorfSeq 17) ∧
      zeckendorfSeq 17 0 = 1 ∧
      zeckendorfSeq 17 2 = 1 ∧
      zeckendorfSeq 17 5 = 1 ∧
      (zeckendorfSeq 17).sum (fun i c ↦ c * fib (i + 2)) = 17 := by
  have hrep : ([7, 4, 2] : List ℕ).IsZeckendorfRep := by
    simp [List.isZeckendorfRep_cons_iff]
  have hsum : (([7, 4, 2] : List ℕ).map fib).sum = 17 := by decide
  have hz : (17 : ℕ).zeckendorf = [7, 4, 2] := hsum ▸ zeckendorf_sum_fib hrep
  refine ⟨isZeckendorfSeq_zeckendorfSeq 17, ?_, ?_, ?_, sum_zeckendorfSeq_mul_fib 17⟩
  · rw [zeckendorfSeq_apply, hz]; decide
  · rw [zeckendorfSeq_apply, hz]; decide
  · rw [zeckendorfSeq_apply, hz]; decide

/-! ### 2. Zeckendorf minimal-index partition `A_k`, `F_{even}`, and `F_{odd}` -/

/-- Every element of `zeckendorfMinClass k` is strictly positive. -/
theorem pos_of_mem_zeckendorfMinClass {k n : ℕ} (hn : n ∈ zeckendorfMinClass k) : 0 < n := by
  by_contra! h0
  obtain rfl : n = 0 := Nat.le_zero.mp h0
  rw [mem_zeckendorfMinClass_iff, zeckendorf_zero] at hn
  simp at hn

/-- If `zeckendorfMinClass k` contains `n`, then `2 ≤ k`. -/
theorem two_le_of_mem_zeckendorfMinClass {k n : ℕ} (hn : n ∈ zeckendorfMinClass k) : 2 ≤ k :=
  (isZeckendorfRep_zeckendorf n).two_le_of_mem (mem_zeckendorfMinClass_iff.mp hn).1

/-- For `2 ≤ k`, `fib k` belongs to `zeckendorfMinClass k`. -/
theorem fib_mem_zeckendorfMinClass {k : ℕ} (hk : 2 ≤ k) : fib k ∈ zeckendorfMinClass k := by
  rw [mem_zeckendorfMinClass_iff, zeckendorf_fib hk]
  simp

/-- Distinct Zeckendorf minimal-index classes are disjoint. -/
theorem zeckendorfMinClass_disjoint {k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    Disjoint (zeckendorfMinClass k₁) (zeckendorfMinClass k₂) := by
  rw [Set.disjoint_left]
  intro n h1 h2
  rw [mem_zeckendorfMinClass_iff] at h1 h2
  exact h (le_antisymm (h1.2 k₂ h2.1) (h2.2 k₁ h1.1))

/-- The classes `zeckendorfMinClass k` for `k ≥ 2` partition `Set.Ioi 0`. -/
theorem iUnion_zeckendorfMinClass_eq_Ioi : (⋃ k ≥ (2 : ℕ), zeckendorfMinClass k) = Set.Ioi 0 := by
  ext n
  simp only [Set.mem_iUnion, Set.mem_Ioi, exists_prop]
  refine ⟨fun ⟨_, _, hn⟩ ↦ pos_of_mem_zeckendorfMinClass hn, fun hn ↦ ?_⟩
  obtain ⟨k, hk_mem, hk_min⟩ := exists_min_mem_zeckendorf_of_pos hn
  exact ⟨k, (isZeckendorfRep_zeckendorf n).two_le_of_mem hk_mem,
    mem_zeckendorfMinClass_iff.mpr ⟨hk_mem, hk_min⟩⟩

/-- Shift action on minimal-index classes: for `2 ≤ k`, `fibSuccShift '' A_k = A_{k+1}`. -/
theorem image_fibSuccShift_zeckendorfMinClass {k : ℕ} (hk : 2 ≤ k) :
    fibSuccShift '' zeckendorfMinClass k = zeckendorfMinClass (k + 1) := by
  ext m
  simp only [Set.mem_image, mem_zeckendorfMinClass_iff]
  constructor
  · rintro ⟨n, ⟨hn_mem, hn_min⟩, rfl⟩
    rw [zeckendorf_fibSuccShift]
    refine ⟨List.mem_map.mpr ⟨k, hn_mem, rfl⟩, fun j hj ↦ ?_⟩
    rcases List.mem_map.mp hj with ⟨j₀, hj₀, rfl⟩
    have := hn_min j₀ hj₀
    omega
  · rintro ⟨hm_mem, hm_min⟩
    obtain ⟨n, rfl⟩ := mem_range_fibSuccShift_iff.mpr fun h2 ↦ by have := hm_min 2 h2; omega
    refine ⟨n, ⟨?_, fun j hj ↦ ?_⟩, rfl⟩
    · rw [zeckendorf_fibSuccShift, List.mem_map] at hm_mem
      rcases hm_mem with ⟨j, hj, hjk⟩
      rwa [show k = j by omega]
    · have := hm_min (j + 1)
        (by rw [zeckendorf_fibSuccShift]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)
      omega

/-- `zeckendorfFibEven` and `zeckendorfFibOdd` are disjoint. -/
theorem zeckendorfFibEven_disjoint_zeckendorfFibOdd :
    Disjoint zeckendorfFibEven zeckendorfFibOdd := by
  rw [Set.disjoint_left]
  intro n hev hod
  rw [mem_zeckendorfFibEven_iff] at hev
  rw [mem_zeckendorfFibOdd_iff] at hod
  rcases hev with ⟨k₁, h1m, h1e, h1min⟩
  rcases hod with ⟨k₂, h2m, h2o, h2min⟩
  have heq : k₁ = k₂ := le_antisymm (h1min k₂ h2m) (h2min k₁ h1m)
  subst heq
  exact (Nat.not_odd_iff_even.mpr h1e) h2o

/-- `zeckendorfFibEven` and `zeckendorfFibOdd` cover `Set.Ioi 0`. -/
theorem zeckendorfFibEven_union_zeckendorfFibOdd :
    zeckendorfFibEven ∪ zeckendorfFibOdd = Set.Ioi 0 := by
  ext n
  simp only [Set.mem_union, Set.mem_Ioi, mem_zeckendorfFibEven_iff, mem_zeckendorfFibOdd_iff]
  constructor
  · rintro (⟨k, hk_mem, _, _⟩ | ⟨k, hk_mem, _, _⟩) <;>
      · by_contra! h0
        obtain rfl : n = 0 := Nat.le_zero.mp h0
        simp at hk_mem
  · intro hn
    obtain ⟨k, hk_mem, hk_min⟩ := exists_min_mem_zeckendorf_of_pos hn
    rcases Nat.even_or_odd k with hev | hod
    · exact Or.inl ⟨k, hk_mem, hev, hk_min⟩
    · exact Or.inr ⟨k, hk_mem, hod, hk_min⟩

/-- `0` does not belong to `zeckendorfFibEven`. -/
theorem zero_notMem_zeckendorfFibEven : 0 ∉ zeckendorfFibEven := fun h ↦ by
  have hz : (0 : ℕ) ∈ Set.Ioi 0 := zeckendorfFibEven_union_zeckendorfFibOdd ▸ Or.inl h
  simp at hz

/-- `0` does not belong to `zeckendorfFibOdd`. -/
theorem zero_notMem_zeckendorfFibOdd : 0 ∉ zeckendorfFibOdd := fun h ↦ by
  have hz : (0 : ℕ) ∈ Set.Ioi 0 := zeckendorfFibEven_union_zeckendorfFibOdd ▸ Or.inr h
  simp at hz

/-- For `0 < n`, `n ∈ zeckendorfFibEven` iff `n = ⌊m * φ⌋₊` for some `m ≥ 1`. -/
theorem mem_zeckendorfFibEven_iff_mem_beatty_phi {n : ℕ} (hn : 0 < n) :
    n ∈ zeckendorfFibEven ↔ ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio⌋₊ :=
  mem_zeckendorfFibEven_iff.trans (zeckendorf_evenMin_iff_mem_beatty_phi hn)

/-- For `0 < n`, `n ∈ zeckendorfFibOdd` iff `n = ⌊m * φ^2⌋₊` for some `m ≥ 1`. -/
theorem mem_zeckendorfFibOdd_iff_mem_beatty_phiSq {n : ℕ} (hn : 0 < n) :
    n ∈ zeckendorfFibOdd ↔ ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊ :=
  mem_zeckendorfFibOdd_iff.trans (zeckendorf_oddMin_iff_mem_beatty_phiSq hn)

/-! ### 3. Zero-prefix sets `U_k` and `U_k^+` and Zeckendorf decompositions -/

/-- `0` never belongs to `zeckendorfZeroPrefixPos k`. -/
theorem zero_notMem_zeckendorfZeroPrefixPos (k : ℕ) : 0 ∉ zeckendorfZeroPrefixPos k := by
  rw [mem_zeckendorfZeroPrefixPos_iff]
  rintro ⟨i, _, hi⟩
  exact (pos_of_mem_zeckendorfMinClass hi).ne' rfl

/-- `zeckendorfZeroPrefix k` equals `insert 0 (zeckendorfZeroPrefixPos k)`. -/
theorem zeckendorfZeroPrefix_eq_insert_zeckendorfZeroPrefixPos (k : ℕ) :
    zeckendorfZeroPrefix k = insert 0 (zeckendorfZeroPrefixPos k) := by
  ext n
  rw [Set.mem_insert_iff, mem_zeckendorfZeroPrefix_iff, mem_zeckendorfZeroPrefixPos_iff]
  constructor
  · intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Or.inl rfl
    · obtain ⟨i, hi_mem, hi_min⟩ := exists_min_mem_zeckendorf_of_pos hpos
      exact Or.inr ⟨i, hn i hi_mem, mem_zeckendorfMinClass_iff.mpr ⟨hi_mem, hi_min⟩⟩
  · rintro (rfl | ⟨i, hik, hi⟩)
    · simp
    · intro j hj
      exact le_trans hik ((mem_zeckendorfMinClass_iff.mp hi).2 j hj)

/-- At `k = 0`, `zeckendorfZeroPrefix 0` is all of `ℕ`. -/
theorem zeckendorfZeroPrefix_zero : zeckendorfZeroPrefix 0 = Set.univ := by
  ext n
  simp only [mem_zeckendorfZeroPrefix_iff, zero_add, Set.mem_univ, iff_true]
  exact fun j hj ↦ (isZeckendorfRep_zeckendorf n).two_le_of_mem hj

/-- Shift law on zero-prefix sets: `fibSuccShift '' U_k = U_{k+1}`. -/
theorem image_fibSuccShift_zeckendorfZeroPrefix (k : ℕ) :
    fibSuccShift '' zeckendorfZeroPrefix k = zeckendorfZeroPrefix (k + 1) := by
  ext m
  simp only [Set.mem_image, mem_zeckendorfZeroPrefix_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩ j hj
    rw [zeckendorf_fibSuccShift, List.mem_map] at hj
    rcases hj with ⟨j₀, hj₀, rfl⟩
    have := hn j₀ hj₀
    omega
  · intro hm
    obtain ⟨n, rfl⟩ := mem_range_fibSuccShift_iff.mpr fun h2 ↦ by have := hm 2 h2; omega
    refine ⟨n, fun j hj ↦ ?_, rfl⟩
    have := hm (j + 1)
      (by rw [zeckendorf_fibSuccShift]; exact List.mem_map.mpr ⟨j, hj, rfl⟩)
    omega

/-- Positive shift law: `fibSuccShift '' U_k^+ = U_{k+1}^+`. -/
theorem image_fibSuccShift_zeckendorfZeroPrefixPos (k : ℕ) :
    fibSuccShift '' zeckendorfZeroPrefixPos k = zeckendorfZeroPrefixPos (k + 1) := by
  ext m
  simp only [Set.mem_image, mem_zeckendorfZeroPrefixPos_iff]
  constructor
  · rintro ⟨n, ⟨i, hi, hni⟩, rfl⟩
    exact ⟨i + 1, by omega, (image_fibSuccShift_zeckendorfMinClass (k := i) (by omega)) ▸
      ⟨n, hni, rfl⟩⟩
  · rintro ⟨i, hi, hmi⟩
    obtain ⟨i₀, rfl⟩ : ∃ i₀, i = i₀ + 1 := ⟨i - 1, by omega⟩
    rw [← image_fibSuccShift_zeckendorfMinClass (by omega)] at hmi
    rcases hmi with ⟨n, hni₀, rfl⟩
    exact ⟨n, ⟨i₀, by omega, hni₀⟩, rfl⟩

/-- Iterated shift characterization: `zeckendorfZeroPrefix k = (fibSuccShift^[k]) '' Set.univ`. -/
theorem zeckendorfZeroPrefix_eq_image_fibSuccShift_iter (k : ℕ) :
    zeckendorfZeroPrefix k = (fibSuccShift^[k]) '' Set.univ := by
  induction k with
  | zero => simp [zeckendorfZeroPrefix_zero]
  | succ k ih =>
    rw [← image_fibSuccShift_zeckendorfZeroPrefix, ih, ← Set.image_comp]
    ext m
    simp only [Set.mem_image, Set.mem_univ, true_and, Function.comp_apply,
      Function.iterate_succ_apply']

/-- Iterated shift range characterization: `zeckendorfZeroPrefix k = Set.range (fibSuccShift^[k])`.
-/
theorem zeckendorfZeroPrefix_eq_range_fibSuccShift_iter (k : ℕ) :
    zeckendorfZeroPrefix k = Set.range (fibSuccShift^[k]) := by
  rw [zeckendorfZeroPrefix_eq_image_fibSuccShift_iter, Set.image_univ]

/-- For `2 ≤ k`, `n ∈ zeckendorfMinClass k` iff `n = fib k + y` for some
`y ∈ zeckendorfZeroPrefix k`. -/
theorem mem_zeckendorfMinClass_iff_add {k n : ℕ} (hk : 2 ≤ k) :
    n ∈ zeckendorfMinClass k ↔ ∃ y ∈ zeckendorfZeroPrefix k, n = fib k + y := by
  constructor
  · intro hn
    rw [mem_zeckendorfMinClass_iff] at hn
    rcases hn with ⟨hk_mem, hk_min⟩
    obtain ⟨y, z, hsum, hy_z, hz_z⟩ := zeckendorf_split_at n (k + 1)
    have hz_all : ∀ x ∈ z.zeckendorf, x = k := fun x hx ↦ by
      rw [hz_z, List.mem_filter, decide_eq_true_eq] at hx
      have := hk_min x hx.1
      omega
    have hmem_k : k ∈ z.zeckendorf :=
      hz_z ▸ List.mem_filter.mpr ⟨hk_mem, decide_eq_true (by omega)⟩
    have hnd := (isZeckendorfRep_zeckendorf z).nodup
    have hlist : z.zeckendorf = [k] := by
      cases hz : z.zeckendorf with
      | nil => simp [hz] at hmem_k
      | cons a t =>
        have ha : a = k := hz_all a (by simp [hz])
        subst ha
        cases t with
        | nil => rfl
        | cons b _ =>
          have hb : b = a := hz_all b (by simp [hz])
          subst hb
          rw [hz, List.nodup_cons] at hnd
          exact False.elim (hnd.1 List.mem_cons_self)
    have hz_eq : z = fib k := by
      rw [← sum_zeckendorf_fib z, hlist]
      simp
    have hy_pref : y ∈ zeckendorfZeroPrefix k := by
      rw [mem_zeckendorfZeroPrefix_iff, hy_z]
      intro j hj
      rw [List.mem_filter, decide_eq_true_eq] at hj
      have := pairwise_rel_of_mem_ne (isZeckendorfRep_zeckendorf n).pairwise_add_two_le
        hj.1 hk_mem (by omega)
      omega
    exact ⟨y, hy_pref, by omega⟩
  · rintro ⟨y, hy_pref, rfl⟩
    rw [mem_zeckendorfZeroPrefix_iff] at hy_pref
    have hrep := isZeckendorfRep_append (isZeckendorfRep_zeckendorf y)
      (List.isZeckendorfRep_singleton_iff.mpr hk)
      fun a ha b hb ↦ by
        rw [List.mem_singleton] at hb
        subst hb
        exact hy_pref a ha
    have hsum : ((y.zeckendorf ++ [k]).map fib).sum = fib k + y := by
      rw [List.map_append, List.sum_append, sum_zeckendorf_fib]
      simp [add_comm]
    have hz_eq : (fib k + y).zeckendorf = y.zeckendorf ++ [k] := by
      rw [← hsum]
      exact zeckendorf_sum_fib hrep
    rw [mem_zeckendorfMinClass_iff, hz_eq]
    refine ⟨by simp, fun j hj ↦ ?_⟩
    rcases List.mem_append.mp hj with hjy | hjk
    · have := hy_pref j hjy; omega
    · rw [List.mem_singleton] at hjk; omega

/-- For `2 ≤ k`, `k ∈ m.zeckendorf` iff `m = j + x` for some `j < fib (k - 1)` and
`x ∈ zeckendorfMinClass k`. -/
theorem mem_zeckendorf_iff_exists_add {k m : ℕ} (hk : 2 ≤ k) :
    k ∈ m.zeckendorf ↔ ∃ j < fib (k - 1), ∃ x ∈ zeckendorfMinClass k, m = j + x := by
  constructor
  · intro hk_mem
    obtain ⟨x, j, hm_eq, hx_z, hj_z⟩ := zeckendorf_split_at m k
    have hx_min : x ∈ zeckendorfMinClass k := by
      rw [mem_zeckendorfMinClass_iff, hx_z]
      exact ⟨List.mem_filter.mpr ⟨hk_mem, decide_eq_true le_rfl⟩,
        fun i hi ↦ decide_eq_true_eq.mp (List.mem_filter.mp hi).2⟩
    have hj_lt : j < fib (k - 1) := lt_fib_of_forall_lt (by omega) fun b hb ↦ by
      rw [hj_z, List.mem_filter, decide_eq_true_eq] at hb
      have := pairwise_rel_of_mem_ne (isZeckendorfRep_zeckendorf m).pairwise_add_two_le
        hk_mem hb.1 (by omega)
      omega
    exact ⟨j, hj_lt, x, hx_min, hm_eq⟩
  · rintro ⟨j, hj_lt, x, hx_min, rfl⟩
    rw [mem_zeckendorfMinClass_iff] at hx_min
    rw [zeckendorf_append_eq fun a ha b hb ↦ by
      have := lt_of_mem_zeckendorf_of_lt_fib hj_lt hb
      have := hx_min.2 a ha
      omega]
    exact List.mem_append.mpr (Or.inl hx_min.1)

/-- Uniqueness of the decomposition `m = j + x` with `j < fib (k - 1)` and
`x ∈ zeckendorfMinClass k`. -/
theorem eq_of_add_eq_mem_zeckendorfMinClass {k j₁ j₂ x₁ x₂ : ℕ}
    (hj₁ : j₁ < fib (k - 1)) (hj₂ : j₂ < fib (k - 1))
    (hx₁ : x₁ ∈ zeckendorfMinClass k) (hx₂ : x₂ ∈ zeckendorfMinClass k)
    (h : j₁ + x₁ = j₂ + x₂) : j₁ = j₂ ∧ x₁ = x₂ :=
  eq_of_add_eq_zeckendorf_split (mem_zeckendorfMinClass_iff.mp hx₁).2
    (mem_zeckendorfMinClass_iff.mp hx₂).2
    (fun b hb ↦ by have := lt_of_mem_zeckendorf_of_lt_fib hj₁ hb; omega)
    (fun b hb ↦ by have := lt_of_mem_zeckendorf_of_lt_fib hj₂ hb; omega) h

/-- For `2 ≤ k`, `k ∉ m.zeckendorf` iff `m = j + x` for some `j < fib k` and
`x ∈ zeckendorfZeroPrefix (k - 1)`. -/
theorem notMem_zeckendorf_iff_exists_add {k m : ℕ} (hk : 2 ≤ k) :
    k ∉ m.zeckendorf ↔ ∃ j < fib k, ∃ x ∈ zeckendorfZeroPrefix (k - 1), m = j + x := by
  constructor
  · intro hk_not
    obtain ⟨x, j, hm_eq, hx_z, hj_z⟩ := zeckendorf_split_at m (k + 1)
    have hx_pref : x ∈ zeckendorfZeroPrefix (k - 1) := by
      rw [mem_zeckendorfZeroPrefix_iff, hx_z]
      intro i hi
      have := decide_eq_true_eq.mp (List.mem_filter.mp hi).2
      omega
    have hj_lt : j < fib k := lt_fib_of_forall_lt (by omega) fun b hb ↦ by
      rw [hj_z, List.mem_filter, decide_eq_true_eq] at hb
      have hne : b ≠ k := fun hbk ↦ hk_not (hbk ▸ hb.1)
      omega
    exact ⟨j, hj_lt, x, hx_pref, hm_eq⟩
  · rintro ⟨j, hj_lt, x, hx_pref, rfl⟩
    rw [mem_zeckendorfZeroPrefix_iff] at hx_pref
    rw [zeckendorf_append_eq fun a ha b hb ↦ by
      have := lt_of_mem_zeckendorf_of_lt_fib hj_lt hb
      have := hx_pref a ha
      omega,
      List.mem_append]
    rintro (hkx | hkj)
    · have := hx_pref k hkx; omega
    · have := lt_of_mem_zeckendorf_of_lt_fib hj_lt hkj; omega

/-- Uniqueness of the decomposition `m = j + x` with `j < fib k` and
`x ∈ zeckendorfZeroPrefix (k - 1)`. -/
theorem eq_of_add_eq_mem_zeckendorfZeroPrefix {k j₁ j₂ x₁ x₂ : ℕ}
    (hj₁ : j₁ < fib k) (hj₂ : j₂ < fib k)
    (hx₁ : x₁ ∈ zeckendorfZeroPrefix (k - 1)) (hx₂ : x₂ ∈ zeckendorfZeroPrefix (k - 1))
    (h : j₁ + x₁ = j₂ + x₂) : j₁ = j₂ ∧ x₁ = x₂ := by
  rw [mem_zeckendorfZeroPrefix_iff] at hx₁ hx₂
  exact eq_of_add_eq_zeckendorf_split
    (fun a ha ↦ by have := hx₁ a ha; omega) (fun a ha ↦ by have := hx₂ a ha; omega)
    (fun b hb ↦ by have := lt_of_mem_zeckendorf_of_lt_fib hj₁ hb; omega)
    (fun b hb ↦ by have := lt_of_mem_zeckendorf_of_lt_fib hj₂ hb; omega) h

end Papers.arxiv_2507_06162
