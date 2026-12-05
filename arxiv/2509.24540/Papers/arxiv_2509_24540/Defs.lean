module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Siebert, "Simple in-place yet
   comparison-optimal Mergesort", arXiv:2509.24540, https://arxiv.org/abs/2509.24540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for In-Place Comparison-Optimal Mergesort

Foundational definitions for the formalization of Christian Siebert's
*Simple in-place yet comparison-optimal Mergesort* (`arXiv:2509.24540`):

## Main definitions

* `IsTotalPreorder`: transitive, total boolean comparison operator (`main.tex` Section 1).
* `keyEquiv`, `PreservesEqualKeys`, `IsStableSort`: stability specification for comparison
  sorting (`main.tex`, lines 111–114).
* `IsInPlace`, `IsStrictlyInPlace`: Definition 1 (`def:inplace`, `main.tex`, lines 729–732),
  defining an algorithm to be in-place iff its auxiliary space is `O((log n)^c)` for some `c`.

## Main results

* `IsTotalPreorder.isStableSort_unique`: a stable sorting output is uniquely determined.
* `IsTotalPreorder.isStableSort_merge`: `List.merge` stably merges two sorted lists.
* `IsTotalPreorder.isStableSort_mergeSort`: `List.mergeSort` is a stable sort.
* `isInPlace_of_le_clog`: `O(log n)` space implies `IsInPlace` (with `c = 1`).
* `not_isInPlace_of_linear_even`: linear auxiliary space along even sizes is not `IsInPlace`.
-/

open Filter Asymptotics

public section

namespace Papers.arxiv_2509_24540

universe u v

/-! ### Total Preorder Comparators -/

/-- A boolean comparator `le` represents a total preorder (such as comparing keys in a linear
order; `main.tex`, Section 1): it is transitive and total. -/
structure IsTotalPreorder {α : Type u} (le : α → α → Bool) : Prop where
  /-- Transitivity of the comparison relation `a ⪯ b`. -/
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  /-- Totality of the comparison relation: for all `a, b`, either `a ⪯ b` or `b ⪯ a`. -/
  total : ∀ a b, (le a b || le b a) = true

/-- Comparing elements via a key function into a linear order yields a total preorder
(`main.tex`, lines 99–102). -/
theorem isTotalPreorder_of_key {α : Type u} {κ : Type v} [LinearOrder κ] (key : α → κ) :
    IsTotalPreorder (fun a b ↦ decide (key a ≤ key b)) where
  trans a b c hab hbc := by
    simp only [decide_eq_true_eq] at hab hbc ⊢
    exact le_trans hab hbc
  total a b := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total (key a) (key b)

/-- The canonical `≤` comparison on any linear order is a total preorder. -/
theorem isTotalPreorder_of_linearOrder {α : Type u} [LinearOrder α] :
    IsTotalPreorder (fun a b : α ↦ decide (a ≤ b)) :=
  isTotalPreorder_of_key id

/-- Any decidable total transitive relation induces a total preorder comparator. -/
theorem isTotalPreorder_of_rel {α : Type u} (r : α → α → Prop)
    [DecidableRel r] [Std.Total r] [IsTrans α r] :
    IsTotalPreorder (fun a b ↦ decide (r a b)) where
  trans a b c hab hbc := by
    simp only [decide_eq_true_eq] at hab hbc ⊢
    exact _root_.trans hab hbc
  total a b := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Std.Total.total a b

namespace IsTotalPreorder

variable {α : Type u} {le : α → α → Bool} (hle : IsTotalPreorder le)

include hle

/-- Every element precedes itself under a total preorder. -/
theorem refl (a : α) : le a a = true := by
  have h := hle.total a a
  simpa using h

/-- If `a ⪯ b` is false (i.e., `a ≻ b`), then `b ⪯ a` holds. -/
theorem of_eq_false {a b : α} (h : le a b = false) : le b a = true := by
  have htot := hle.total a b
  simpa [h] using htot

/-- Strict precedence `a ≺ b` (`le b a = false`) composes on the right with `b ⪯ c`. -/
theorem lt_trans_le {a b c : α} (hab : le b a = false) (hbc : le b c = true) :
    le c a = false := by
  cases hca : le c a with
  | false => rfl
  | true =>
    have hba := hle.trans b c a hbc hca
    rw [hab] at hba
    exact Bool.noConfusion hba

/-- Weak precedence `a ⪯ b` composes on the right with strict precedence `b ≺ c`. -/
theorem le_trans_lt {a b c : α} (hab : le a b = true) (hbc : le c b = false) :
    le c a = false := by
  cases hca : le c a with
  | false => rfl
  | true =>
    have hcb := hle.trans c a b hca hab
    rw [hbc] at hcb
    exact Bool.noConfusion hcb

end IsTotalPreorder

/-! ### Stability Specification (`main.tex`, Section 1) -/

/-- Two elements have equivalent keys under `le` when `le x y` and `le y x` both hold. -/
@[expose] def keyEquiv {α : Type u} (le : α → α → Bool) (x y : α) : Bool :=
  le x y && le y x

/-- Semantic characterization of `keyEquiv`: `keyEquiv le x y = true` iff `le x y` and `le y x`. -/
theorem keyEquiv_eq_true_iff {α : Type u} {le : α → α → Bool} {x y : α} :
    keyEquiv le x y = true ↔ le x y = true ∧ le y x = true := by
  simp [keyEquiv]

/-- `ys` preserves the relative order of all equal-key elements from `xs`
(`main.tex`, lines 111–113). -/
@[expose] def PreservesEqualKeys {α : Type u} (le : α → α → Bool) (xs ys : List α) : Prop :=
  ∀ x : α, ys.filter (keyEquiv le x) = xs.filter (keyEquiv le x)

/-- `ys` is a stable sort of `xs` with respect to `le`: it is a permutation of `xs`, sorted
pairwise under `le`, and preserves the relative order of equal-key elements. -/
@[expose] def IsStableSort {α : Type u} (le : α → α → Bool) (xs ys : List α) : Prop :=
  ys.Perm xs ∧ ys.Pairwise (fun a b ↦ le a b = true) ∧ PreservesEqualKeys le xs ys

theorem IsTotalPreorder.keyEquiv_refl {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (x : α) : keyEquiv le x x = true := by
  simp [keyEquiv, hle.refl]

/-- Two lists that are permutations of each other, sorted under a total preorder `le`, and
agree on every equal-key filter are equal. -/
theorem IsTotalPreorder.eq_of_perm_pairwise_filter {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {ys zs : List α}
    (hperm : ys.Perm zs)
    (hys : ys.Pairwise (fun a b ↦ le a b = true))
    (hzs : zs.Pairwise (fun a b ↦ le a b = true))
    (hfilt : ∀ x : α, ys.filter (keyEquiv le x) = zs.filter (keyEquiv le x)) :
    ys = zs := by
  induction ys generalizing zs with
  | nil => exact hperm.nil_eq
  | cons a ys' ih =>
    cases zs with
    | nil => exact absurd hperm.symm.nil_eq.symm (List.cons_ne_nil a ys')
    | cons b zs' =>
      have hab : le a b = true := by
        have hb_mem : b ∈ a :: ys' := hperm.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp hb_mem with rfl | hb_in
        · exact hle.refl b
        · exact (List.pairwise_cons.mp hys).1 b hb_in
      have hba : le b a = true := by
        have ha_mem : a ∈ b :: zs' := hperm.subset List.mem_cons_self
        rcases List.mem_cons.mp ha_mem with rfl | ha_in
        · exact hle.refl a
        · exact (List.pairwise_cons.mp hzs).1 a ha_in
      have ha_eq : a = b := by
        have hf := hfilt a
        simp only [List.filter_cons, keyEquiv, hle.refl a, hab, hba,
          Bool.and_self, ↓reduceIte] at hf
        exact (List.cons.inj hf).1
      subst ha_eq
      congr 1
      apply ih hperm.cons_inv (List.pairwise_cons.mp hys).2
        (List.pairwise_cons.mp hzs).2
      intro x
      have hf := hfilt x
      simp only [List.filter_cons] at hf
      split at hf
      · exact (List.cons.inj hf).2
      · exact hf

/-- Uniqueness of stable sorting (`main.tex`, lines 113–114): any two stable sorts of `xs`
under a total preorder `le` produce the exact same list. -/
theorem IsTotalPreorder.isStableSort_unique {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {xs ys zs : List α}
    (hy : IsStableSort le xs ys) (hz : IsStableSort le xs zs) :
    ys = zs :=
  hle.eq_of_perm_pairwise_filter (hy.1.trans hz.1.symm) hy.2.1 hz.2.1
    (fun x ↦ (hy.2.2 x).trans (hz.2.2 x).symm)

private theorem filter_keyEquiv_merge {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) :
    ∀ {xs ys : List α},
      xs.Pairwise (fun a b ↦ le a b = true) →
      ys.Pairwise (fun a b ↦ le a b = true) →
      ∀ x : α,
        (List.merge xs ys le).filter (keyEquiv le x) =
          xs.filter (keyEquiv le x) ++ ys.filter (keyEquiv le x)
  | [], ys, _, _, x => by simp
  | xs, [], _, _, x => by simp
  | a :: xs', b :: ys', hxs, hys, x => by
    have hxs_cons := List.pairwise_cons.mp hxs
    have hys_cons := List.pairwise_cons.mp hys
    rw [List.cons_merge_cons]
    cases hab : le a b with
    | true =>
      simp only [↓reduceIte, List.filter_cons]
      rw [filter_keyEquiv_merge hle hxs_cons.2 hys x]
      split <;> simp [List.filter_cons]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      rw [filter_keyEquiv_merge hle hxs hys_cons.2 x]
      cases hxb : keyEquiv le x b with
      | false => simp [List.filter_cons]
      | true =>
        have hxb_and : le x b = true ∧ le b x = true := by
          simpa [keyEquiv, Bool.and_eq_true] using hxb
        have hnone : ∀ u ∈ a :: xs', keyEquiv le x u = false := by
          intro u hu
          have hau : le a u = true := by
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact hle.refl u
            · exact hxs_cons.1 u hu'
          cases hxu : keyEquiv le x u with
          | false => rfl
          | true =>
            have hux : le u x = true := (Bool.and_eq_true _ _ |>.mp hxu).2
            have hab' : le a b = true :=
              hle.trans a x b (hle.trans a u x hau hux) hxb_and.1
            rw [hab] at hab'
            exact Bool.noConfusion hab'
        have hfilt_nil : (a :: xs').filter (keyEquiv le x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu
          simp [hnone u hu]
        have hxa_false : keyEquiv le x a = false := hnone a List.mem_cons_self
        have hfilt_xs' : xs'.filter (keyEquiv le x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro u hu
          simp [hnone u (List.mem_cons_of_mem a hu)]
        simp [hfilt_nil, hxa_false, hfilt_xs']

/-- `List.merge` stably merges two sorted lists under a total preorder `le`. -/
theorem IsTotalPreorder.isStableSort_merge {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {xs ys : List α}
    (hxs : xs.Pairwise (fun a b ↦ le a b = true))
    (hys : ys.Pairwise (fun a b ↦ le a b = true)) :
    IsStableSort le (xs ++ ys) (List.merge xs ys le) := by
  refine ⟨List.merge_perm_append le, ?_, ?_⟩
  · exact List.pairwise_merge hle.trans hle.total xs ys hxs hys
  · intro x
    rw [List.filter_append]
    exact filter_keyEquiv_merge hle hxs hys x

/-- `List.mergeSort` is a stable sort under any total preorder `le`. -/
theorem IsTotalPreorder.isStableSort_mergeSort {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (xs : List α) :
    IsStableSort le xs (xs.mergeSort le) := by
  refine ⟨List.mergeSort_perm xs le, List.pairwise_mergeSort hle.trans hle.total xs, ?_⟩
  intro x
  induction xs with
  | nil => simp
  | cons a l ih =>
    obtain ⟨l₁, l₂, hcons, hl, hnot⟩ := List.mergeSort_cons hle.trans hle.total a l
    rw [hcons, List.filter_append, List.filter_cons, List.filter_cons]
    cases hxa : keyEquiv le x a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ← List.filter_append, ← hl]
      exact ih
    | true =>
      have hxa_and : le x a = true ∧ le a x = true := by
        simpa [keyEquiv, Bool.and_eq_true] using hxa
      have hl₁_nil : l₁.filter (keyEquiv le x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        cases hxb : keyEquiv le x b with
        | false => simp
        | true =>
          have hxb_l : le x b = true := (Bool.and_eq_true _ _ |>.mp hxb).1
          have hab : le a b = true := hle.trans a x b hxa_and.2 hxb_l
          have hnb := hnot b hb
          simp [hab] at hnb
      have hfilt_l : l₁.filter (keyEquiv le x) ++ l₂.filter (keyEquiv le x) =
          l.filter (keyEquiv le x) := by
        rw [← List.filter_append, ← hl, ih]
      rw [hl₁_nil, List.nil_append] at hfilt_l ⊢
      simp [hfilt_l]

/-! ### Definition 1: In-Place Space Complexity (`main.tex`, `def:inplace`) -/

/-- Definition 1 (`def:inplace`, `main.tex`, lines 729–732):
an algorithm with auxiliary space usage `space : ℕ → ℕ` is *in-place* if it uses
`O((log n)^c)` additional space for some constant `c`. -/
@[expose] def IsInPlace (space : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, (fun n : ℕ ↦ (space n : ℝ)) =O[atTop] fun n : ℕ ↦ (Real.log (n : ℝ)) ^ c

/-- An algorithm is *strictly in-place* (`main.tex`, lines 721–723) if it uses `O(1)`
additional space. -/
@[expose] def IsStrictlyInPlace (space : ℕ → ℕ) : Prop :=
  (fun n : ℕ ↦ (space n : ℝ)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ)

/-- Every strictly in-place algorithm is in-place (with `c = 0`). -/
theorem IsStrictlyInPlace.isInPlace {space : ℕ → ℕ} (h : IsStrictlyInPlace space) :
    IsInPlace space := by
  refine ⟨0, ?_⟩
  simp only [pow_zero]
  exact h

/-! ### Logarithm & Asymptotic Utilities -/

/-- For `1 ≤ a ≤ b`, `Nat.log 2 (a + b) ≤ Nat.log 2 b + 1`. -/
theorem nat_log2_add_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.log 2 (a + b) ≤ Nat.log 2 b + 1 := by
  have hb : b ≠ 0 := by omega
  calc Nat.log 2 (a + b)
      ≤ Nat.log 2 (b * 2) := Nat.log_mono_right (by omega)
    _ = Nat.log 2 b + 1 := Nat.log_mul_base (by omega) hb

/-- For `2 ≤ n`, `Nat.clog 2 ((n + 1) / 2) + 1 ≤ Nat.clog 2 n`. -/
theorem nat_clog2_ceil_half_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 ((n + 1) / 2) + 1 ≤ Nat.clog 2 n :=
  le_of_eq (Nat.clog_of_one_lt (by omega : 1 < 2) hn).symm

/-- For `2 ≤ n`, `Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n`. -/
theorem nat_clog2_floor_half_add_one_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 (n / 2) + 1 ≤ Nat.clog 2 n :=
  (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1).trans
    (nat_clog2_ceil_half_add_one_le hn)

/-- Upper bound `Nat.clog 2 n ≤ Real.log n / Real.log 2 + 1` for `n ≥ 1`. -/
theorem nat_clog2_le_real_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have hlt : (2 : ℕ) ^ (Nat.clog 2 n - 1) < n := by
      have hcpos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) hn2
      have hsub : Nat.clog 2 n - 1 < Nat.clog 2 n := by omega
      exact (Nat.lt_clog_iff_pow_lt (by omega)).mp hsub
    have hltR : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hlt
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog_lt : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
      Real.log_lt_log (by positivity) hltR
    rw [Real.log_pow] at hlog_lt
    have hc1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) hn2
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    rw [hcast] at hlog_lt
    have hdiv : (Nat.clog 2 n : ℝ) - 1 < Real.log (n : ℝ) / Real.log 2 :=
      (lt_div_iff₀ hlog2).mpr hlog_lt
    linarith

/-- `Nat.clog 2 n = O(Real.log n)` as `n → ∞`. -/
theorem isBigO_nat_clog2_real_log :
    (fun n : ℕ ↦ (Nat.clog 2 n : ℝ)) =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / Real.log 2 + 2, ?_⟩
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with n hn
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have hceil : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil (Real.exp 1)
      have hn' : (Nat.ceil (Real.exp 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  have hbound := nat_clog2_le_real_log (by omega : 1 ≤ n)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg]
  calc (Nat.clog 2 n : ℝ)
      ≤ Real.log (n : ℝ) / Real.log 2 + 1 := hbound
    _ = (1 / Real.log 2) * Real.log (n : ℝ) + 1 := by ring
    _ ≤ (1 / Real.log 2) * Real.log (n : ℝ) + 2 * Real.log (n : ℝ) := by nlinarith
    _ = (1 / Real.log 2 + 2) * Real.log (n : ℝ) := by ring

/-- `Nat.log 2 n = O(Real.log n)` as `n → ∞`. -/
theorem isBigO_nat_log2_real_log :
    (fun n : ℕ ↦ (Nat.log 2 n : ℝ)) =O[atTop] fun n : ℕ ↦ Real.log (n : ℝ) := by
  refine Asymptotics.IsBigO.trans ?_ isBigO_nat_clog2_real_log
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards with n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact_mod_cast Nat.log_le_clog 2 n

/-- Any space function bounded by `C * (Nat.clog 2 n + 1)` is `O(log n)` and hence `IsInPlace`
(with `c = 1` in Definition 1). -/
theorem isInPlace_of_le_clog {space : ℕ → ℕ} {C : ℕ}
    (h : ∀ n : ℕ, space n ≤ C * (Nat.clog 2 n + 1)) :
    IsInPlace space := by
  refine ⟨1, ?_⟩
  have hclog := isBigO_nat_clog2_real_log
  rw [Asymptotics.isBigO_iff] at hclog ⊢
  obtain ⟨K, hK⟩ := hclog
  refine ⟨(C : ℝ) * (max K 0 + 1), ?_⟩
  filter_upwards [hK, eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with n hKn hn
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he : Real.exp 1 ≤ (n : ℝ) := by
      have hceil : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil (Real.exp 1)
      have hn' : (Nat.ceil (Real.exp 1) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  rw [pow_one, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg] at hKn
  have hsp : (space n : ℝ) ≤ (C : ℝ) * ((Nat.clog 2 n : ℝ) + 1) := by exact_mod_cast h n
  calc (space n : ℝ)
      ≤ (C : ℝ) * ((Nat.clog 2 n : ℝ) + 1) := hsp
    _ ≤ (C : ℝ) * (K * Real.log (n : ℝ) + Real.log (n : ℝ)) := by
        gcongr
    _ ≤ (C : ℝ) * (max K 0 * Real.log (n : ℝ) + Real.log (n : ℝ)) := by
        gcongr; exact le_max_left K 0
    _ = (C : ℝ) * (max K 0 + 1) * Real.log (n : ℝ) := by ring

/-- If a space function grows at least linearly along even input sizes `n = 2m`, then it is
not `O((log n)^c)` for any constant `c : ℕ`, so the algorithm is not `IsInPlace`. -/
theorem not_isInPlace_of_linear_even {space : ℕ → ℕ} {a : ℕ} (ha : 0 < a)
    (hlin : ∀ m : ℕ, 1 ≤ m → a * m ≤ space (2 * m)) :
    ¬ IsInPlace space := by
  rintro ⟨c, hO⟩
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨K, hK⟩ := hO
  have ho : (fun x : ℝ ↦ Real.log x ^ (c : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (c : ℝ) one_pos
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have heps : (0 : ℝ) < (a : ℝ) / (4 * (max K 1)) := by positivity
  have ho_bound := ho.bound heps
  have hnat_tendsto : Tendsto (fun m : ℕ ↦ ((2 * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun m ↦ by omega : ∀ m, m ≤ 2 * m) tendsto_id)
  have hK_even : ∀ᶠ m : ℕ in atTop,
      ‖(space (2 * m) : ℝ)‖ ≤ K * ‖Real.log ((2 * m : ℕ) : ℝ) ^ c‖ :=
    (tendsto_atTop_mono (fun m ↦ by omega : ∀ m, m ≤ 2 * m) tendsto_id).eventually hK
  have ho_even : ∀ᶠ m : ℕ in atTop,
      ‖Real.log ((2 * m : ℕ) : ℝ) ^ (c : ℝ)‖ ≤
        (a : ℝ) / (4 * max K 1) * ‖(((2 * m : ℕ) : ℝ)) ^ (1 : ℝ)‖ :=
    hnat_tendsto.eventually ho_bound
  obtain ⟨m, hm1, hKm, hom⟩ :=
    ((eventually_ge_atTop 2).and (hK_even.and ho_even)).exists
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log ((2 * m : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m))
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg hlog_nonneg c)] at hKm
  rw [Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (pow_nonneg hlog_nonneg c),
    Real.norm_of_nonneg (le_of_lt h2m_pos)] at hom
  have hsp : (a : ℝ) * (m : ℝ) ≤ (space (2 * m) : ℝ) := by
    exact_mod_cast hlin m (by omega)
  have hK_le : K ≤ max K 1 := le_max_left K 1
  have hmax_pos : (0 : ℝ) < max K 1 := lt_of_lt_of_le one_pos (le_max_right K 1)
  have h2m_eq : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have hupper : (space (2 * m) : ℝ) ≤ (a : ℝ) / 2 * (m : ℝ) := by
    calc (space (2 * m) : ℝ)
        ≤ K * Real.log ((2 * m : ℕ) : ℝ) ^ c := hKm
      _ ≤ max K 1 * Real.log ((2 * m : ℕ) : ℝ) ^ c := by
          gcongr
      _ ≤ max K 1 * ((a : ℝ) / (4 * max K 1) * ((2 * m : ℕ) : ℝ)) := by
          gcongr
      _ = (a : ℝ) / 2 * (m : ℝ) := by
          rw [h2m_eq]
          field_simp [ne_of_gt hmax_pos]
          ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  nlinarith

end Papers.arxiv_2509_24540
