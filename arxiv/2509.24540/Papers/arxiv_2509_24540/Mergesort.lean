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

public import Papers.arxiv_2509_24540.InPlaceMerge
public import Cslib.Algorithms.Lean.Query.Sort.IsSort
public import Cslib.Algorithms.Lean.Query.Bounds
public import Mathlib.Data.Nat.Factorial.Basic
import Cslib.Algorithms.Lean.Query.Sort.LowerBound
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# In-Place Comparison-Optimal Mergesort (Algorithm 3 & Query-Model Optimality)

Formalization of Algorithm 3 (`alg:Mergesort`, `main.tex`, lines 687–699), its complexity
analysis (Section 3.1, `main.tex`, lines 853–885), the recursion-depth disproof when paired
with verbatim Algorithm 4 (`main.tex`, lines 779–801), and comparison optimality in the
`Cslib.Query` decision-tree model (`main.tex`, lines 122–126, 856–863).

## Main definitions

* `mergesortWithRange`: generic top-down Algorithm 3 (`alg:Mergesort`, `main.tex`, lines 682–699)
  parameterized by an in-place merge routine `mergeFn`.
* `mergesortInplaceRange`, `mergesortInplace`: Algorithm 3 instantiated with Repair A
  (`mergeInplaceMidRange`).
* `mergesortVerbatimRange`, `mergesortVerbatim`: Algorithm 3 instantiated with verbatim
  Algorithm 4 (`mergeInplaceVerbatimRange`).
* `mergesortTailRecRange`, `mergesortTailRec`: Algorithm 3 instantiated with Repair B
  (`mergeInplaceTailRecRange`).
* `mergesortInplaceRangeQ`, `mergesortInplaceQ`: `Cslib.Query.FreeM (LEQuery α)` query-model
  version of `mergesortInplace`.

## Main results

* `mergesortWithRange_spec`: unified correctness, stability, `O(n log n)` comparison,
  `O(n log² n)` move, and `O(log n)` stack-depth theorem for Algorithm 3 given any compliant
  in-place merge routine (`main.tex`, lines 684–685).
* `mergesortInplace_spec`: exact stability (`= A.toList.mergeSort le`), `≤ 9 * n * Nat.clog 2 n`
  comparisons (`O(n log n)`), `≤ n * (Nat.clog 2 n) ^ 2` moves (`O(n log² n)`), and
  `≤ Nat.clog 2 n + 1` stack depth (`O(log n)`).
* `mergesortInplace_comps_isBigO`, `mergesortInplace_work_isBigO`, `mergesortInplace_isInPlace`:
  asymptotic comparison, running-time, and Definition 1 in-place guarantees.
* `mergesortVerbatim_spec`, `mergesortVerbatim_depth_deepMergeArray`,
  `not_isInPlace_verbatim_mergesort_depth`: full analysis and `O(log n)` stack-space disproof
  for verbatim Algorithm 3 + Algorithm 4.
* `mergesortTailRec_spec`, `mergesortTailRec_isInPlace`: full analysis for Algorithm 3 + Repair B.
* `mergesortInplaceQ_isSort`, `mergesortInplaceQ_upperBound`, `mergesortInplaceQ_lowerBound`,
  `mergesortInplace_comparison_optimal`: exact `Θ(n log n)` comparison optimality in `Cslib.Query`.
-/

open Filter Asymptotics Cslib Cslib.Query

public section

namespace Papers.arxiv_2509_24540

universe u

/-! ### Private Arithmetic & Stability Helpers -/

private theorem mergeSort_clog_step {n : ℕ} (hn : 2 ≤ n) :
    (n / 2) * Nat.clog 2 (n / 2) + ((n + 1) / 2) * Nat.clog 2 ((n + 1) / 2) + n ≤
      n * Nat.clog 2 n := by
  have h1 := Nat.mul_le_mul_left (n / 2) (nat_clog2_floor_half_add_one_le hn)
  have h2 := Nat.mul_le_mul_left ((n + 1) / 2) (nat_clog2_ceil_half_add_one_le hn)
  have h1' : n / 2 * Nat.clog 2 (n / 2) + n / 2 ≤ n / 2 * Nat.clog 2 n := by
    simpa [Nat.mul_add] using h1
  have h2' : (n + 1) / 2 * Nat.clog 2 ((n + 1) / 2) + (n + 1) / 2 ≤
      (n + 1) / 2 * Nat.clog 2 n := by
    simpa [Nat.mul_add] using h2
  have hsum : n / 2 + (n + 1) / 2 = n := by omega
  have h3 : n / 2 * Nat.clog 2 n + (n + 1) / 2 * Nat.clog 2 n = n * Nat.clog 2 n := by
    rw [← Nat.add_mul, hsum]
  omega

private theorem mergeSort_clog_sq_step {n : ℕ} (hn : 2 ≤ n) :
    (n / 2) * (Nat.clog 2 (n / 2)) ^ 2 +
      ((n + 1) / 2) * (Nat.clog 2 ((n + 1) / 2)) ^ 2 + n * Nat.clog 2 n ≤
      n * (Nat.clog 2 n) ^ 2 := by
  set c := Nat.clog 2 n
  have hc1 : 1 ≤ c := by
    have h := nat_clog2_ceil_half_add_one_le hn
    omega
  have hf : Nat.clog 2 (n / 2) ≤ c - 1 := by
    have h := nat_clog2_floor_half_add_one_le hn
    omega
  have hc : Nat.clog 2 ((n + 1) / 2) ≤ c - 1 := by
    have h := nat_clog2_ceil_half_add_one_le hn
    omega
  have hsq1 : (Nat.clog 2 (n / 2)) ^ 2 ≤ (c - 1) ^ 2 := Nat.pow_le_pow_left hf 2
  have hsq2 : (Nat.clog 2 ((n + 1) / 2)) ^ 2 ≤ (c - 1) ^ 2 := Nat.pow_le_pow_left hc 2
  have hm1 : (n / 2) * (Nat.clog 2 (n / 2)) ^ 2 ≤ (n / 2) * (c - 1) ^ 2 :=
    Nat.mul_le_mul_left _ hsq1
  have hm2 : ((n + 1) / 2) * (Nat.clog 2 ((n + 1) / 2)) ^ 2 ≤ ((n + 1) / 2) * (c - 1) ^ 2 :=
    Nat.mul_le_mul_left _ hsq2
  have hsum : n / 2 + (n + 1) / 2 = n := by omega
  have hcomb : (n / 2) * (c - 1) ^ 2 + ((n + 1) / 2) * (c - 1) ^ 2 = n * (c - 1) ^ 2 := by
    rw [← Nat.add_mul, hsum]
  have hquad : (c - 1) ^ 2 + c ≤ c ^ 2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hc1
    rw [hk]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    have hsq : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
    omega
  have hmul := Nat.mul_le_mul_left n hquad
  rw [Nat.mul_add] at hmul
  omega

private theorem merge_mergeSort_take_drop {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (xs : List α) (mid : ℕ) :
    List.merge ((xs.take mid).mergeSort le) ((xs.drop mid).mergeSort le) le =
      xs.mergeSort le := by
  have hstL := hle.isStableSort_mergeSort (xs.take mid)
  have hstR := hle.isStableSort_mergeSort (xs.drop mid)
  have hstM := hle.isStableSort_merge hstL.2.1 hstR.2.1
  have hsplit : xs.take mid ++ xs.drop mid = xs := List.take_append_drop mid xs
  have hstComb : IsStableSort le xs
      (List.merge ((xs.take mid).mergeSort le) ((xs.drop mid).mergeSort le) le) := by
    refine ⟨hstM.1.trans ((hstL.1.append hstR.1).trans (by rw [hsplit])), hstM.2.1, ?_⟩
    intro x
    rw [hstM.2.2 x, List.filter_append, hstL.2.2 x, hstR.2.2 x,
      ← List.filter_append, hsplit]
  exact hle.isStableSort_unique hstComb (hle.isStableSort_mergeSort xs)

private theorem mergeSort_eq_self_of_pairwise {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {xs : List α}
    (hxs : xs.Pairwise (fun a b ↦ le a b = true)) :
    xs.mergeSort le = xs :=
  hle.isStableSort_unique (hle.isStableSort_mergeSort xs)
    ⟨List.Perm.refl xs, hxs, fun _ ↦ rfl⟩

/-! ### Generic Algorithm 3 (`alg:Mergesort`, `main.tex`, lines 682–699) -/

/-- Generic top-down Algorithm 3 (`alg:Mergesort`, `main.tex`, lines 682–699) parameterized by
an in-place merge routine `mergeFn` operating on contiguous subarrays
`A[lo .. lo + n₁ - 1]` and `A[lo + n₁ .. lo + n₁ + n₂ - 1]`. -/
def mergesortWithRange {α : Type u}
    (mergeFn : Array α → ℕ → ℕ → ℕ → MergeOutput α)
    (A : Array α) (lo n : ℕ) : MergeOutput α :=
  if _h : 1 < n ∧ lo + n ≤ A.size then
    let mid := n / 2
    let left := mergesortWithRange mergeFn A lo mid
    let right := mergesortWithRange mergeFn left.arr (lo + mid) (n - mid)
    let merged := mergeFn right.arr lo mid (n - mid)
    ⟨merged.arr,
      left.comps + right.comps + merged.comps,
      left.moves + right.moves + merged.moves,
      max (1 + max left.depth right.depth) (1 + merged.depth)⟩
  else
    ⟨A, 0, 0, 0⟩
termination_by n
decreasing_by
  · omega
  · omega

/-- Unified specification of Algorithm 3 (`mergesortWithRange`, `main.tex`, lines 684–685,
853–885): any in-place merge routine `mergeFn` producing `List.merge` with `≤ 9 * n` comparisons,
`≤ cMoves * n * Nat.clog 2 n` moves, and depth predicate `dMerge` yields a stable mergesort with
`≤ 9 * n * Nat.clog 2 n` comparisons, `≤ cMoves * n * (Nat.clog 2 n) ^ 2` moves, and depth
predicate `dSort`. -/
theorem mergesortWithRange_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le)
    (mergeFn : Array α → ℕ → ℕ → ℕ → MergeOutput α)
    (cMoves : ℕ) (dMerge dSort : ℕ → ℕ → Prop)
    (hd0 : ∀ n, n ≤ 1 → dSort n 0)
    (hdStep : ∀ n ld rd md, 2 ≤ n → dSort (n / 2) ld → dSort ((n + 1) / 2) rd → dMerge n md →
      dSort n (max (1 + max ld rd) (1 + md)))
    (hmerge : ∀ (A : Array α) (pre xs ys suf : List α),
      1 ≤ xs.length + ys.length →
      A.toList = pre ++ xs ++ ys ++ suf →
      xs.Pairwise (fun a b ↦ le a b = true) →
      ys.Pairwise (fun a b ↦ le a b = true) →
      let m := xs.length + ys.length
      let res := mergeFn A pre.length xs.length ys.length
      res.arr.toList = pre ++ List.merge xs ys le ++ suf ∧
      res.comps ≤ 9 * m ∧
      res.moves ≤ cMoves * m * Nat.clog 2 m ∧
      dMerge m res.depth) :
    ∀ (n : ℕ) (A : Array α) (pre xs suf : List α),
      xs.length = n →
      A.toList = pre ++ xs ++ suf →
      let res := mergesortWithRange mergeFn A pre.length xs.length
      res.arr.toList = pre ++ xs.mergeSort le ++ suf ∧
      res.comps ≤ 9 * n * Nat.clog 2 n ∧
      res.moves ≤ cMoves * n * (Nat.clog 2 n) ^ 2 ∧
      dSort n res.depth := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A pre xs suf hn hA
    have hA_sz : A.size = pre.length + xs.length + suf.length := by
      have := congrArg List.length hA
      simpa [List.length_append, Nat.add_assoc] using this
    dsimp only
    unfold mergesortWithRange
    by_cases hcond : 1 < xs.length ∧ pre.length + xs.length ≤ A.size
    · rw [dite_eq_left hcond]
      dsimp only
      have hn2 : 2 ≤ n := by omega
      set mid := xs.length / 2
      set xs₁ := xs.take mid
      set xs₂ := xs.drop mid
      have hxs₁_len : xs₁.length = mid := by simp [xs₁, mid]; omega
      have hxs₂_len : xs₂.length = xs.length - mid := by simp [xs₂]
      have hA_left : A.toList = pre ++ xs₁ ++ (xs₂ ++ suf) := by
        rw [hA, ← List.take_append_drop mid xs]
        simp only [List.append_assoc, xs₁, xs₂]
      have hleft_ih := ih mid (by omega) A pre xs₁ (xs₂ ++ suf) hxs₁_len hA_left
      set left := mergesortWithRange mergeFn A pre.length mid
      have hleft_eq : left = mergesortWithRange mergeFn A pre.length xs₁.length := by
        simp [left, hxs₁_len]
      have hleft_list : left.arr.toList = (pre ++ xs₁.mergeSort le) ++ xs₂ ++ suf := by
        have h := hleft_ih.1; rw [← hleft_eq] at h; simpa [List.append_assoc] using h
      have hpreR_len : (pre ++ xs₁.mergeSort le).length = pre.length + mid := by
        simp [List.length_append, List.length_mergeSort, hxs₁_len]
      have hright_ih := ih (n - mid) (by omega) left.arr (pre ++ xs₁.mergeSort le) xs₂ suf
        (by omega) hleft_list
      set right := mergesortWithRange mergeFn left.arr (pre.length + mid) (xs.length - mid)
      have hright_eq :
          right = mergesortWithRange mergeFn left.arr
            (pre ++ xs₁.mergeSort le).length xs₂.length := by
        dsimp only [right]; rw [hpreR_len, hxs₂_len]
      have hright_list :
          right.arr.toList = pre ++ xs₁.mergeSort le ++ xs₂.mergeSort le ++ suf := by
        have h := hright_ih.1; rw [← hright_eq] at h; simpa [List.append_assoc] using h
      have hm1_len : (xs₁.mergeSort le).length = mid := by
        rw [List.length_mergeSort, hxs₁_len]
      have hm2_len : (xs₂.mergeSort le).length = xs.length - mid := by
        rw [List.length_mergeSort, hxs₂_len]
      have hsum_m : (xs₁.mergeSort le).length + (xs₂.mergeSort le).length = n := by omega
      have hmerge_spec := hmerge right.arr pre (xs₁.mergeSort le) (xs₂.mergeSort le) suf
        (by omega) hright_list (List.pairwise_mergeSort hle.trans hle.total xs₁)
        (List.pairwise_mergeSort hle.trans hle.total xs₂)
      dsimp only at hmerge_spec
      rw [hsum_m] at hmerge_spec
      set merged := mergeFn right.arr pre.length mid (xs.length - mid)
      have hmerged_eq :
          merged = mergeFn right.arr pre.length
            (xs₁.mergeSort le).length (xs₂.mergeSort le).length := by
        dsimp only [merged]; rw [hm1_len, hm2_len]
      have hmid_eq : mid = n / 2 := by omega
      have hrem_eq : n - mid = (n + 1) / 2 := by omega
      have hlc : left.comps ≤ 9 * (n / 2) * Nat.clog 2 (n / 2) := by
        rw [hleft_eq, ← hmid_eq]; exact hleft_ih.2.1
      have hrc : right.comps ≤ 9 * ((n + 1) / 2) * Nat.clog 2 ((n + 1) / 2) := by
        rw [hright_eq, ← hrem_eq]; exact hright_ih.2.1
      have hmc : merged.comps ≤ 9 * n := by rw [hmerged_eq]; exact hmerge_spec.2.1
      have hlm : left.moves ≤ cMoves * (n / 2) * (Nat.clog 2 (n / 2)) ^ 2 := by
        rw [hleft_eq, ← hmid_eq]; exact hleft_ih.2.2.1
      have hrm : right.moves ≤ cMoves * ((n + 1) / 2) * (Nat.clog 2 ((n + 1) / 2)) ^ 2 := by
        rw [hright_eq, ← hrem_eq]; exact hright_ih.2.2.1
      have hmm : merged.moves ≤ cMoves * n * Nat.clog 2 n := by
        rw [hmerged_eq]; exact hmerge_spec.2.2.1
      have hld : dSort (n / 2) left.depth := by
        rw [hleft_eq, ← hmid_eq]; exact hleft_ih.2.2.2
      have hrd : dSort ((n + 1) / 2) right.depth := by
        rw [hright_eq, ← hrem_eq]; exact hright_ih.2.2.2
      have hmd : dMerge n merged.depth := by
        rw [hmerged_eq]; exact hmerge_spec.2.2.2
      refine ⟨?_, ?_, ?_, hdStep n left.depth right.depth merged.depth hn2 hld hrd hmd⟩
      · have h := hmerge_spec.1; rw [← hmerged_eq] at h
        rw [h, merge_mergeSort_take_drop hle xs mid]
      · have hstep9 := Nat.mul_le_mul_left 9 (mergeSort_clog_step hn2)
        linarith only [hlc, hrc, hmc, hstep9]
      · have hsq := Nat.mul_le_mul_left cMoves (mergeSort_clog_sq_step hn2)
        linarith only [hlm, hrm, hmm, hsq]
    · rw [dite_eq_right hcond]
      have hn1 : xs.length ≤ 1 := by omega
      refine ⟨?_, by dsimp; omega, by dsimp; omega, hd0 n (by omega)⟩
      cases xs with
      | nil => simpa using hA
      | cons a tl =>
        cases tl with
        | nil => simpa using hA
        | cons b tl' => simp at hn1

private theorem depth_step_add_const {d n ld rd md : ℕ} (hn2 : 2 ≤ n)
    (hld : ld ≤ Nat.clog 2 (n / 2) + d)
    (hrd : rd ≤ Nat.clog 2 ((n + 1) / 2) + d)
    (hmd : md + 1 ≤ Nat.clog 2 n + d) :
    max (1 + max ld rd) (1 + md) ≤ Nat.clog 2 n + d := by
  have hf := nat_clog2_floor_half_add_one_le hn2
  have hc := nat_clog2_ceil_half_add_one_le hn2
  refine max_le ?_ (by omega)
  rcases le_total ld rd with hlr | hrl
  · rw [max_eq_right hlr]; omega
  · rw [max_eq_left hrl]; omega

/-! ### Part 1: Algorithm 3 with Repair A (`mergesortInplace`) -/

/-- Algorithm 3 (`alg:Mergesort`, `main.tex`, lines 687–699) instantiated with the repaired
midpoint in-place merge (`mergeInplaceMidRange`), sorting `A[lo .. lo + n - 1]` in place. -/
@[expose] def mergesortInplaceRange {α : Type u} (le : α → α → Bool)
    (A : Array α) (lo n : ℕ) : MergeOutput α :=
  mergesortWithRange (mergeInplaceMidRange le) A lo n

/-- Top-level in-place comparison-optimal Mergesort (Algorithm 3 + Repair A). -/
def mergesortInplace {α : Type u} (le : α → α → Bool) (A : Array α) : MergeOutput α :=
  mergesortInplaceRange le A 0 A.size

/-- `mergesortWithRange` preserves array size whenever `mergeFn` preserves array size. -/
theorem mergesortWithRange_size {α : Type u}
    {mergeFn : Array α → ℕ → ℕ → ℕ → MergeOutput α}
    (hsz : ∀ A lo n₁ n₂, (mergeFn A lo n₁ n₂).arr.size = A.size)
    (A : Array α) (lo n : ℕ) :
    (mergesortWithRange mergeFn A lo n).arr.size = A.size := by
  unfold mergesortWithRange
  by_cases h : 1 < n ∧ lo + n ≤ A.size
  · rw [dite_eq_left h]
    dsimp only
    rw [hsz, mergesortWithRange_size hsz, mergesortWithRange_size hsz]
  · rw [dite_eq_right h]
termination_by n

/-- `mergesortInplaceRange` always preserves the array size. -/
theorem mergesortInplaceRange_size {α : Type u} (le : α → α → Bool)
    (A : Array α) (lo n : ℕ) :
    (mergesortInplaceRange le A lo n).arr.size = A.size :=
  mergesortWithRange_size (mergeInplaceMidRange_size le) A lo n

/-- Full subarray specification of Algorithm 3 + Repair A (`mergesortInplaceRange`). -/
theorem mergesortInplaceRange_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (n : ℕ) (A : Array α) (pre xs suf : List α)
    (hn : xs.length = n) (hA : A.toList = pre ++ xs ++ suf) :
    let res := mergesortInplaceRange le A pre.length xs.length
    res.arr.toList = pre ++ xs.mergeSort le ++ suf ∧
    res.comps ≤ 9 * n * Nat.clog 2 n ∧
    res.moves ≤ n * (Nat.clog 2 n) ^ 2 ∧
    res.depth ≤ Nat.clog 2 n + 1 := by
  have h := mergesortWithRange_spec hle (mergeInplaceMidRange le) 1
    (fun m d ↦ d ≤ Nat.clog 2 m) (fun m d ↦ d ≤ Nat.clog 2 m + 1)
    (fun _ _ ↦ by omega)
    (fun m ld rd md hm hld hrd hmd ↦ depth_step_add_const hm hld hrd (by omega))
    (fun B p x y s hpos hB hx hy ↦ by
      have hm := mergeInplaceMidRange_spec hle (x.length + y.length) B p x y s rfl hB hx hy
      dsimp only at hm ⊢
      have hc := hm.2.1 hpos
      exact ⟨hm.1, by omega, by simpa using hm.2.2.2.1, hm.2.2.2.2⟩)
    n A pre xs suf hn hA
  simpa [mergesortInplaceRange] using h

/-- Headline Theorem for Algorithm 3 + Repair A (`mergesortInplace`, `main.tex`, Section 3.1):
for any total preorder `le` and any input array `A` of length `n`:
1. Exact output equality to `A.toList.mergeSort le`;
2. Stable sorting (`IsStableSort le A.toList res.arr.toList`);
3. At most `9 * n * Nat.clog 2 n` element comparisons (`O(n log n)`);
4. At most `n * (Nat.clog 2 n) ^ 2` element moves (`O(n log² n)`);
5. Recursion stack depth at most `Nat.clog 2 n + 1` (`O(log n)`, in-place per Definition 1). -/
theorem mergesortInplace_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (A : Array α) :
    let res := mergesortInplace le A
    res.arr.toList = A.toList.mergeSort le ∧
    IsStableSort le A.toList res.arr.toList ∧
    res.comps ≤ 9 * A.size * Nat.clog 2 A.size ∧
    res.moves ≤ A.size * (Nat.clog 2 A.size) ^ 2 ∧
    res.depth ≤ Nat.clog 2 A.size + 1 := by
  have hspec := mergesortInplaceRange_spec hle A.size A [] A.toList []
    (by simp) (by simp)
  dsimp only [mergesortInplace] at hspec ⊢
  have hlist : (mergesortInplaceRange le A 0 A.size).arr.toList = A.toList.mergeSort le := by
    simpa using hspec.1
  refine ⟨hlist, ?_, by simpa using hspec.2.1, by simpa using hspec.2.2.1,
    by simpa using hspec.2.2.2⟩
  rw [hlist]
  exact hle.isStableSort_mergeSort A.toList

/-- Asymptotic comparison bound of `mergesortInplace`: `O(n log n)` comparisons
(`main.tex`, lines 67, 856–863). -/
theorem mergesortInplace_comps_isBigO :
    (fun n : ℕ ↦ ((9 * n * Nat.clog 2 n : ℕ) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  have hclog := isBigO_nat_clog2_real_log
  have hmul := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul hclog
  have hconst := hmul.const_mul_left 9
  refine hconst.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  push_cast
  ring

/-- Asymptotic total work (comparisons + element moves) of `mergesortInplace`: `O(n log² n)`
running time (`main.tex`, lines 65, 865–870). -/
theorem mergesortInplace_work_isBigO :
    (fun n : ℕ ↦ ((9 * n * Nat.clog 2 n + n * (Nat.clog 2 n) ^ 2 : ℕ) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  have hclog := isBigO_nat_clog2_real_log
  have hclog_sq : (fun n : ℕ ↦ ((Nat.clog 2 n : ℝ) ^ 2)) =O[atTop]
      fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 := by
    simpa [sq] using hclog.mul hclog
  have h1 : (fun n : ℕ ↦ (9 : ℝ) * ((n : ℝ) * (Nat.clog 2 n : ℝ))) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    refine ((isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul
      (hclog.trans ?_)).const_mul_left 9
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨Nat.ceil (Real.exp 1) + 1, fun n hn ↦ ?_⟩⟩
    have hexp : Real.exp 1 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ n))
    have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos 1) hexp
      simpa using h
    rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity), one_mul, sq]
    nlinarith
  have h2 : (fun n : ℕ ↦ (n : ℝ) * (Nat.clog 2 n : ℝ) ^ 2) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
    (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul hclog_sq
  refine (h1.add h2).congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  push_cast
  ring

/-- `mergesortInplace` is in-place according to Definition 1 (`def:inplace`, `main.tex`,
lines 729–732, 881–885), using at most `Nat.clog 2 n + 1 = O(log n)` stack frames (`c = 1`). -/
theorem mergesortInplace_isInPlace :
    IsInPlace (fun n ↦ Nat.clog 2 n + 1) :=
  isInPlace_of_le_clog (C := 1) (fun _ ↦ by omega)

/-! ### Part 2: Algorithm 3 with Verbatim Algorithm 4 & Stack-Depth Disproof -/

/-- Algorithm 3 (`alg:Mergesort`) paired with verbatim Algorithm 4 (`mergeInplaceVerbatimRange`,
`main.tex`, lines 687–699, 779–801). -/
@[expose] def mergesortVerbatimRange {α : Type u} (le : α → α → Bool)
    (A : Array α) (lo n : ℕ) : MergeOutput α :=
  mergesortWithRange (mergeInplaceVerbatimRange le) A lo n

/-- Top-level verbatim Algorithm 3 + Algorithm 4 (`mergesortVerbatim`). -/
def mergesortVerbatim {α : Type u} (le : α → α → Bool) (A : Array α) : MergeOutput α :=
  mergesortVerbatimRange le A 0 A.size

/-- Subarray specification of verbatim Algorithm 3 + 4: stability, `O(n log n)` comparisons,
and `O(n log² n)` element moves all hold unconditionally on arbitrary total preorders. -/
theorem mergesortVerbatimRange_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (n : ℕ) (A : Array α) (pre xs suf : List α)
    (hn : xs.length = n) (hA : A.toList = pre ++ xs ++ suf) :
    let res := mergesortVerbatimRange le A pre.length xs.length
    res.arr.toList = pre ++ xs.mergeSort le ++ suf ∧
    res.comps ≤ 9 * n * Nat.clog 2 n ∧
    res.moves ≤ 2 * n * (Nat.clog 2 n) ^ 2 := by
  have h := mergesortWithRange_spec hle (mergeInplaceVerbatimRange le) 2
    (fun _ _ ↦ True) (fun _ _ ↦ True)
    (fun _ _ ↦ trivial) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    (fun B p x y s hpos hB hx hy ↦ by
      have hm := mergeInplaceVerbatimRange_spec hle (x.length + y.length) B p x y s rfl hB hx hy
      dsimp only at hm ⊢
      have hc := hm.2.1 hpos
      exact ⟨hm.1, by omega,
        le_trans hm.2.2.2 (Nat.mul_le_mul_left (2 * (x.length + y.length)) (Nat.log_le_clog 2 _)),
        trivial⟩)
    n A pre xs suf hn hA
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Top-level correctness, stability, `O(n log n)` comparison bound, and `O(n log² n)` move bound
of verbatim Algorithm 3 + Algorithm 4 (`mergesortVerbatim`). -/
theorem mergesortVerbatim_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (A : Array α) :
    let res := mergesortVerbatim le A
    res.arr.toList = A.toList.mergeSort le ∧
    IsStableSort le A.toList res.arr.toList ∧
    res.comps ≤ 9 * A.size * Nat.clog 2 A.size ∧
    res.moves ≤ 2 * A.size * (Nat.clog 2 A.size) ^ 2 := by
  have hspec := mergesortVerbatimRange_spec hle A.size A [] A.toList []
    (by simp) (by simp)
  dsimp only [mergesortVerbatim] at hspec ⊢
  have hlist : (mergesortVerbatimRange le A 0 A.size).arr.toList = A.toList.mergeSort le := by
    simpa using hspec.1
  refine ⟨hlist, ?_, by simpa using hspec.2.1, by simpa using hspec.2.2⟩
  rw [hlist]
  exact hle.isStableSort_mergeSort A.toList

/-- Full end-to-end recursion-depth disproof for verbatim Algorithm 3 + Algorithm 4
(`main.tex`, lines 687–699, 779–801, 881–885): on the distinct-key array `deepMergeArray m`
of length `2 * m` (`m ≥ 1`), both recursive halves are already sorted, so the top-level merge
receives `deepMergeArray m` unchanged and reaches recursion depth `≥ m + 1`. -/
theorem mergesortVerbatim_depth_deepMergeArray {m : ℕ} (hm : 1 ≤ m) :
    m + 1 ≤ (mergesortVerbatim (fun a b : ℕ ↦ decide (a ≤ b)) (deepMergeArray m)).depth := by
  have hle : IsTotalPreorder (fun a b : ℕ ↦ decide (a ≤ b)) := isTotalPreorder_of_linearOrder
  have hsz : (deepMergeArray m).size = 2 * m := deepMergeArray_size hm
  have hcond : 1 < (deepMergeArray m).size ∧
      0 + (deepMergeArray m).size ≤ (deepMergeArray m).size := by
    omega
  unfold mergesortVerbatim mergesortVerbatimRange
  conv_rhs => unfold mergesortWithRange
  rw [dite_eq_left hcond]
  dsimp only
  have hmid : (deepMergeArray m).size / 2 = m := by omega
  have hrem : (deepMergeArray m).size - m = m := by omega
  set xs₁ := List.range' 1 m
  set xs₂ := 0 :: List.range' (m + 1) (m - 1)
  have hxs₁_len : xs₁.length = m := by simp [xs₁]
  have hxs₂_len : xs₂.length = m := by simp [xs₂]; omega
  have hA_split : (deepMergeArray m).toList = [] ++ xs₁ ++ xs₂ := by
    rw [deepMergeArray_toList]; simp [xs₁, xs₂]
  have hleft_spec := mergesortVerbatimRange_spec hle m (deepMergeArray m) [] xs₁ xs₂
    hxs₁_len hA_split
  set left := mergesortWithRange (mergeInplaceVerbatimRange (fun a b : ℕ ↦ decide (a ≤ b)))
    (deepMergeArray m) 0 ((deepMergeArray m).size / 2)
  have hleft_eq : left = mergesortVerbatimRange (fun a b : ℕ ↦ decide (a ≤ b)) (deepMergeArray m)
      ([] : List ℕ).length xs₁.length := by
    dsimp only [left, mergesortVerbatimRange]
    rw [List.length_nil, hmid, hxs₁_len]
  have hxs₁_sort : xs₁.mergeSort (fun a b : ℕ ↦ decide (a ≤ b)) = xs₁ :=
    mergeSort_eq_self_of_pairwise hle (deepMergeArray_halves_sorted m).1
  have hleft_list : left.arr.toList = xs₁ ++ xs₂ ++ [] := by
    have h := hleft_spec.1
    rw [← hleft_eq, hxs₁_sort] at h
    simpa using h
  have hright_spec := mergesortVerbatimRange_spec hle m left.arr xs₁ xs₂ []
    hxs₂_len hleft_list
  set right := mergesortWithRange (mergeInplaceVerbatimRange (fun a b : ℕ ↦ decide (a ≤ b)))
    left.arr (0 + (deepMergeArray m).size / 2)
    ((deepMergeArray m).size - (deepMergeArray m).size / 2)
  have hright_eq : right = mergesortVerbatimRange (fun a b : ℕ ↦ decide (a ≤ b)) left.arr
      xs₁.length xs₂.length := by
    dsimp only [right, mergesortVerbatimRange]
    rw [Nat.zero_add, hmid, hrem, hxs₁_len, hxs₂_len]
  have hxs₂_sort : xs₂.mergeSort (fun a b : ℕ ↦ decide (a ≤ b)) = xs₂ :=
    mergeSort_eq_self_of_pairwise hle (deepMergeArray_halves_sorted m).2
  have hright_arr : right.arr = deepMergeArray m := by
    apply Array.ext'
    have h := hright_spec.1
    rw [← hright_eq, hxs₂_sort] at h
    rw [deepMergeArray_toList]
    simpa [xs₁, xs₂] using h
  have hmerge_depth :
      (mergeInplaceVerbatimRange (fun a b : ℕ ↦ decide (a ≤ b)) right.arr 0
        ((deepMergeArray m).size / 2)
        ((deepMergeArray m).size - (deepMergeArray m).size / 2)).depth = m := by
    rw [hright_arr, hmid, hrem, ← mergeInplaceVerbatim_eq_range]
    exact mergeInplaceVerbatim_depth_deepMergeArray hm
  have hle_max : 1 + (mergeInplaceVerbatimRange (fun a b : ℕ ↦ decide (a ≤ b)) right.arr 0
      ((deepMergeArray m).size / 2)
      ((deepMergeArray m).size - (deepMergeArray m).size / 2)).depth ≤
      max (1 + max left.depth right.depth)
        (1 + (mergeInplaceVerbatimRange (fun a b : ℕ ↦ decide (a ≤ b)) right.arr 0
          ((deepMergeArray m).size / 2)
          ((deepMergeArray m).size - (deepMergeArray m).size / 2)).depth) :=
    le_max_right _ _
  omega

/-- Disproof of the Definition 1 (`def:inplace`) in-place space claim for verbatim
Algorithm 3 + Algorithm 4 (`main.tex`, lines 687–699, 779–801, 881–885): any auxiliary space
function `space : ℕ → ℕ` bounding `mergesortVerbatim`'s recursion stack depth fails
`IsInPlace space`. -/
theorem not_isInPlace_verbatim_mergesort_depth {space : ℕ → ℕ}
    (hbound : ∀ A : Array ℕ,
      (mergesortVerbatim (fun a b : ℕ ↦ decide (a ≤ b)) A).depth ≤ space A.size) :
    ¬ IsInPlace space := by
  refine not_isInPlace_of_linear_even (a := 1) one_pos ?_
  intro m hm
  have h1 := mergesortVerbatim_depth_deepMergeArray hm
  have h2 := hbound (deepMergeArray m)
  rw [deepMergeArray_size hm] at h2
  omega

/-! ### Part 3: Algorithm 3 with Repair B (`mergesortTailRec`) -/

/-- Algorithm 3 (`alg:Mergesort`) paired with Repair B (`mergeInplaceTailRecRange`), keeping
verbatim Algorithm 4's split `i = n₁` and rotation `optimal_rotate(M, k)` while bounding stack
depth via smaller-half-first recursion. -/
@[expose] def mergesortTailRecRange {α : Type u} (le : α → α → Bool)
    (A : Array α) (lo n : ℕ) : MergeOutput α :=
  mergesortWithRange (mergeInplaceTailRecRange le) A lo n

/-- Top-level Algorithm 3 + Repair B (`mergesortTailRec`). -/
def mergesortTailRec {α : Type u} (le : α → α → Bool) (A : Array α) : MergeOutput α :=
  mergesortTailRecRange le A 0 A.size

/-- Full subarray specification of Algorithm 3 + Repair B (`mergesortTailRecRange`):
stability, `O(n log n)` comparisons, `O(n log² n)` moves, and `≤ Nat.clog 2 n + 2` stack depth. -/
theorem mergesortTailRecRange_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (n : ℕ) (A : Array α) (pre xs suf : List α)
    (hn : xs.length = n) (hA : A.toList = pre ++ xs ++ suf) :
    let res := mergesortTailRecRange le A pre.length xs.length
    res.arr.toList = pre ++ xs.mergeSort le ++ suf ∧
    res.comps ≤ 9 * n * Nat.clog 2 n ∧
    res.moves ≤ 2 * n * (Nat.clog 2 n) ^ 2 ∧
    res.depth ≤ Nat.clog 2 n + 2 := by
  have h := mergesortWithRange_spec hle (mergeInplaceTailRecRange le) 2
    (fun m d ↦ d ≤ Nat.clog 2 m + 1) (fun m d ↦ d ≤ Nat.clog 2 m + 2)
    (fun _ _ ↦ by omega)
    (fun m ld rd md hm hld hrd hmd ↦ depth_step_add_const hm hld hrd (by omega))
    (fun B p x y s hpos hB hx hy ↦ by
      have hm := mergeInplaceTailRecRange_spec hle (x.length + y.length) B p x y s rfl hB hx hy
      dsimp only at hm ⊢
      have hc := hm.2.1 hpos
      exact ⟨hm.1, by omega,
        le_trans hm.2.2.1 (Nat.mul_le_mul_left (2 * (x.length + y.length)) (Nat.log_le_clog 2 _)),
        by have := hm.2.2.2; have := Nat.log_le_clog 2 (x.length + y.length); omega⟩)
    n A pre xs suf hn hA
  exact h

/-- Top-level specification of Algorithm 3 + Repair B (`mergesortTailRec`). -/
theorem mergesortTailRec_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (A : Array α) :
    let res := mergesortTailRec le A
    res.arr.toList = A.toList.mergeSort le ∧
    IsStableSort le A.toList res.arr.toList ∧
    res.comps ≤ 9 * A.size * Nat.clog 2 A.size ∧
    res.moves ≤ 2 * A.size * (Nat.clog 2 A.size) ^ 2 ∧
    res.depth ≤ Nat.clog 2 A.size + 2 := by
  have hspec := mergesortTailRecRange_spec hle A.size A [] A.toList []
    (by simp) (by simp)
  dsimp only [mergesortTailRec] at hspec ⊢
  have hlist : (mergesortTailRecRange le A 0 A.size).arr.toList = A.toList.mergeSort le := by
    simpa using hspec.1
  refine ⟨hlist, ?_, by simpa using hspec.2.1, by simpa using hspec.2.2.1,
    by simpa using hspec.2.2.2⟩
  rw [hlist]
  exact hle.isStableSort_mergeSort A.toList

/-- `mergesortTailRec` is in-place according to Definition 1 (`c = 1`). -/
theorem mergesortTailRec_isInPlace :
    IsInPlace (fun n ↦ Nat.clog 2 n + 2) :=
  isInPlace_of_le_clog (C := 2) (fun _ ↦ by omega)

/-! ### Part 4: Query-Model (`Cslib.Query`) Comparison Optimality (`Θ(n log n)`) -/

/-- Unconditional permutation and `O(n log n)` comparison-count guarantees for
`mergesortInplaceRange` under **any** boolean comparator `le`. -/
theorem mergesortInplaceRange_unconditional {α : Type u} (le : α → α → Bool) :
    ∀ (n : ℕ) (A : Array α) (lo : ℕ),
      let res := mergesortInplaceRange le A lo n
      res.arr.toList.Perm A.toList ∧
      res.comps ≤ 9 * n * Nat.clog 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A lo
    dsimp only [mergesortInplaceRange]
    unfold mergesortWithRange
    by_cases hcond : 1 < n ∧ lo + n ≤ A.size
    · rw [dite_eq_left hcond]
      dsimp only
      have hn2 : 2 ≤ n := by omega
      set mid := n / 2
      have hleft_ih := ih mid (by omega) A lo
      set left := mergesortWithRange (mergeInplaceMidRange le) A lo mid
      have hright_ih := ih (n - mid) (by omega) left.arr (lo + mid)
      set right := mergesortWithRange (mergeInplaceMidRange le) left.arr (lo + mid) (n - mid)
      have hmerge_u := mergeInplaceMidRange_unconditional le n right.arr lo mid (n - mid)
        (by omega)
      set merged := mergeInplaceMidRange le right.arr lo mid (n - mid)
      refine ⟨hmerge_u.1.trans (hright_ih.1.trans hleft_ih.1), ?_⟩
      have hlc : left.comps ≤ 9 * (n / 2) * Nat.clog 2 (n / 2) := hleft_ih.2
      have hrc : right.comps ≤ 9 * (n - mid) * Nat.clog 2 (n - mid) := hright_ih.2
      have hmc : merged.comps ≤ 9 * n := by
        have h := hmerge_u.2 (by omega)
        omega
      have hrem_eq : n - mid = (n + 1) / 2 := by omega
      have hstep9 := Nat.mul_le_mul_left 9 (mergeSort_clog_step hn2)
      rw [hrem_eq] at hrc
      linarith only [hlc, hrc, hmc, hstep9]
    · rw [dite_eq_right hcond]
      exact ⟨List.Perm.refl _, by dsimp; omega⟩

/-- Query-model Algorithm 3 (`mergesortInplaceRangeQ`) over `Cslib.Query.FreeM (LEQuery α)`. -/
def mergesortInplaceRangeQ {α : Type} (A : Array α) (lo n : ℕ) :
    FreeM (LEQuery α) (Array α) :=
  if _h : 1 < n ∧ lo + n ≤ A.size then do
    let mid := n / 2
    let arrL ← mergesortInplaceRangeQ A lo mid
    let arrR ← mergesortInplaceRangeQ arrL (lo + mid) (n - mid)
    mergeInplaceMidRangeQ arrR lo mid (n - mid)
  else
    pure A
termination_by n
decreasing_by
  · omega
  · omega

/-- Query-model in-place comparison-optimal Mergesort (`List α → FreeM (LEQuery α) (List α)`). -/
def mergesortInplaceQ {α : Type} (xs : List α) : FreeM (LEQuery α) (List α) :=
  Array.toList <$> mergesortInplaceRangeQ xs.toArray 0 xs.length

/-- Query-model `mergesortInplaceRangeQ` agrees identically with `mergesortInplaceRange` in both
evaluated array and exact number of comparison queries. -/
theorem mergesortInplaceRangeQ_eval_and_count {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (A : Array α) (lo n : ℕ) :
    let le : α → α → Bool := fun a b ↦ oracle (.le a b)
    let res := mergesortInplaceRange le A lo n
    (mergesortInplaceRangeQ A lo n).eval oracle = res.arr ∧
    (mergesortInplaceRangeQ A lo n).countQueries oracle = res.comps := by
  dsimp only [mergesortInplaceRange]
  unfold mergesortInplaceRangeQ mergesortWithRange
  by_cases h : 1 < n ∧ lo + n ≤ A.size
  · rw [dite_eq_left h, dite_eq_left h]
    dsimp only
    simp only [FreeM.eval_bind, FreeM.countQueries_bind]
    have hL := mergesortInplaceRangeQ_eval_and_count oracle A lo (n / 2)
    dsimp only [mergesortInplaceRange] at hL
    rw [hL.1, hL.2]
    set left := mergesortWithRange (mergeInplaceMidRange (fun a b ↦ oracle (.le a b))) A lo (n / 2)
    have hR := mergesortInplaceRangeQ_eval_and_count oracle left.arr (lo + n / 2) (n - n / 2)
    dsimp only [mergesortInplaceRange] at hR
    rw [hR.1, hR.2]
    set right := mergesortWithRange (mergeInplaceMidRange (fun a b ↦ oracle (.le a b))) left.arr
      (lo + n / 2) (n - n / 2)
    have hM := mergeInplaceMidRangeQ_eval_and_count oracle right.arr lo (n / 2) (n - n / 2)
    dsimp only at hM
    rw [hM.1, hM.2]
    exact ⟨rfl, by omega⟩
  · rw [dite_eq_right h, dite_eq_right h]
    simp [FreeM.eval_pure, FreeM.countQueries_pure]
termination_by n
decreasing_by
  · omega
  · omega

/-- Query-model `mergesortInplaceQ` agrees identically with `mergesortInplace` on `xs.toArray`. -/
theorem mergesortInplaceQ_eval_and_count {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (xs : List α) :
    let le : α → α → Bool := fun a b ↦ oracle (.le a b)
    let res := mergesortInplace le xs.toArray
    (mergesortInplaceQ xs).eval oracle = res.arr.toList ∧
    (mergesortInplaceQ xs).countQueries oracle = res.comps := by
  dsimp only [mergesortInplaceQ, mergesortInplace]
  have h := mergesortInplaceRangeQ_eval_and_count oracle xs.toArray 0 xs.length
  simp only [FreeM.eval_map, FreeM.countQueries_map, List.size_toArray]
  exact ⟨congrArg Array.toList h.1, h.2⟩

/-- `mergesortInplaceQ` is a valid comparison sort (`Cslib.Query.IsSort`). -/
theorem mergesortInplaceQ_isSort {α : Type} :
    IsSort (mergesortInplaceQ (α := α)) where
  perm xs oracle := by
    have hev := (mergesortInplaceQ_eval_and_count oracle xs).1
    rw [hev]
    have hu := (mergesortInplaceRange_unconditional (fun a b ↦ oracle (.le a b))
      xs.toArray.size xs.toArray 0).1
    simpa [mergesortInplace] using hu
  sorted xs oracle r _ _ _ horacle := by
    have hev := (mergesortInplaceQ_eval_and_count oracle xs).1
    rw [hev]
    have hle : IsTotalPreorder (fun a b ↦ oracle (.le a b)) := by
      have h := isTotalPreorder_of_rel r
      have heq : (fun a b ↦ oracle (.le a b)) = (fun a b ↦ decide (r a b)) := by
        funext a b; exact horacle a b
      rw [heq]; exact h
    have hspec := mergesortInplace_spec hle xs.toArray
    have hpw := hspec.2.1.2.1
    exact hpw.imp (by simp [horacle])

/-- `mergesortInplaceQ` satisfies the `Cslib.Query.UpperBound` of `9 * n * Nat.clog 2 n`
comparisons over all oracles. -/
theorem mergesortInplaceQ_upperBound {α : Type} :
    UpperBound (mergesortInplaceQ (α := α)) List.length (fun n ↦ 9 * n * Nat.clog 2 n) := by
  refine UpperBound.of_pointwise ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 9 hab) (Nat.clog_mono_right 2 hab)
  · intro oracle xs
    have hcnt := (mergesortInplaceQ_eval_and_count oracle xs).2
    rw [hcnt]
    have hu := (mergesortInplaceRange_unconditional (fun a b ↦ oracle (.le a b))
      xs.toArray.size xs.toArray 0).2
    simpa [mergesortInplace] using hu

/-- Information-theoretic lower bound (`Cslib.Query.IsSort.lowerBound_infinite`): on any infinite
type `α`, `mergesortInplaceQ` requires at least `Nat.clog 2 (n!)` comparisons in the worst case
(`main.tex`, lines 122–126). -/
theorem mergesortInplaceQ_lowerBound {α : Type} [Infinite α] :
    LowerBound (mergesortInplaceQ (α := α)) List.length (fun n ↦ Nat.clog 2 (Nat.factorial n)) :=
  mergesortInplaceQ_isSort.lowerBound_infinite

private theorem pow_le_factorial_add (k m : ℕ) : k ^ m ≤ (k + m).factorial := by
  induction m with
  | zero => exact Nat.factorial_pos k
  | succ m ih =>
    rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ]
    calc k ^ m * k ≤ (k + m).factorial * (k + m + 1) :=
          Nat.mul_le_mul ih (by omega)
      _ = (k + m + 1) * (k + m).factorial := Nat.mul_comm _ _

/-- Elementary `Ω(n log n)` lower bound on `Nat.clog 2 (n!)`: `n * log n = O(Nat.clog 2 (n!))`. -/
theorem mul_log_isBigO_clog_factorial :
    (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (Nat.clog 2 (Nat.factorial n) : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6 * Real.log 2, Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ ?_⟩⟩
  set q := n / 2
  have hq3 : 3 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hpow_le_fac : q ^ q ≤ n.factorial :=
    (pow_le_factorial_add q q).trans (Nat.factorial_le (by omega))
  have hfac_le_pow2 : n.factorial ≤ 2 ^ Nat.clog 2 n.factorial :=
    Nat.le_pow_clog (by omega : 1 < 2) n.factorial
  have hpow_le_pow2 : ((q : ℝ) ^ q) ≤ (2 : ℝ) ^ Nat.clog 2 n.factorial := by
    exact_mod_cast hpow_le_fac.trans hfac_le_pow2
  have hlog_ineq : (q : ℝ) * Real.log (q : ℝ) ≤
      (Nat.clog 2 n.factorial : ℝ) * Real.log 2 := by
    have h := Real.log_le_log (pow_pos hq_pos q) hpow_le_pow2
    simpa [Real.log_pow] using h
  have hn_le_qsq : (n : ℝ) ≤ (q : ℝ) ^ 2 := by
    have hnat : n ≤ q * q := by
      have h1 : n ≤ 2 * q + 1 := by omega
      have h2 : 2 * q + 1 ≤ 3 * q := by omega
      have h3 : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
      omega
    exact_mod_cast (by simpa [sq] using hnat : n ≤ q ^ 2)
  have hlog_n_le : Real.log (n : ℝ) ≤ 2 * Real.log (q : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le_qsq
    simpa [Real.log_pow] using h
  have hn_le_3q : (n : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * q)
  have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_q_nonneg : 0 ≤ Real.log (q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hclog_nonneg : (0 : ℝ) ≤ (Nat.clog 2 n.factorial : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog_n_nonneg),
      Real.norm_of_nonneg hclog_nonneg]
  calc (n : ℝ) * Real.log (n : ℝ)
      ≤ (3 * (q : ℝ)) * (2 * Real.log (q : ℝ)) :=
        mul_le_mul hn_le_3q hlog_n_le hlog_n_nonneg (by positivity)
    _ = 6 * ((q : ℝ) * Real.log (q : ℝ)) := by ring
    _ ≤ 6 * ((Nat.clog 2 n.factorial : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_ineq (by norm_num)
    _ = 6 * Real.log 2 * (Nat.clog 2 n.factorial : ℝ) := by ring

/-- Exact `Θ(n log n)` comparison optimality of `mergesortInplaceQ` (`main.tex`, lines 122–126,
856–863): for any infinite type `α`, `mergesortInplaceQ` is a valid comparison sort whose
worst-case comparison upper bound `U(n) = 9 * n * Nat.clog 2 n` is `O(n log n)` and whose
information-theoretic lower bound `L(n) = Nat.clog 2 (n!)` satisfies `n log n = O(L(n))`. -/
theorem mergesortInplace_comparison_optimal {α : Type} [Infinite α] :
    IsSort (mergesortInplaceQ (α := α)) ∧
    UpperBound (mergesortInplaceQ (α := α)) List.length (fun n ↦ 9 * n * Nat.clog 2 n) ∧
    LowerBound (mergesortInplaceQ (α := α)) List.length (fun n ↦ Nat.clog 2 (Nat.factorial n)) ∧
    ((fun n : ℕ ↦ ((9 * n * Nat.clog 2 n : ℕ) : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) =O[atTop]
      fun n : ℕ ↦ (Nat.clog 2 (Nat.factorial n) : ℝ)) :=
  ⟨mergesortInplaceQ_isSort, mergesortInplaceQ_upperBound, mergesortInplaceQ_lowerBound,
   mergesortInplace_comps_isBigO, mul_log_isBigO_clog_factorial⟩

/-! ### Part 5: Non-Degenerate Intended-Domain Witnesses -/

/-- Non-degenerate stability witness for `mergesortInplace` on key-value pairs with duplicate keys:
verifies that equal keys preserve their exact input order while sorting by the first component. -/
theorem mergesortInplace_stability_witness :
    let le : (ℕ × String) → (ℕ × String) → Bool := fun a b ↦ decide (a.1 ≤ b.1)
    let inp : Array (ℕ × String) :=
      #[(3, "a"), (1, "x"), (2, "p"), (1, "y"), (3, "b"), (2, "q")]
    let res := mergesortInplace le inp
    res.arr.toList =
      [(1, "x"), (1, "y"), (2, "p"), (2, "q"), (3, "a"), (3, "b")] ∧
    IsStableSort le inp.toList res.arr.toList ∧
    res.comps ≤ 9 * inp.size * Nat.clog 2 inp.size ∧
    res.moves ≤ inp.size * (Nat.clog 2 inp.size) ^ 2 ∧
    res.depth ≤ Nat.clog 2 inp.size + 1 := by
  dsimp only
  set le : (ℕ × String) → (ℕ × String) → Bool := fun a b ↦ decide (a.1 ≤ b.1)
  set inp : Array (ℕ × String) :=
    #[(3, "a"), (1, "x"), (2, "p"), (1, "y"), (3, "b"), (2, "q")]
  set target : List (ℕ × String) :=
    [(1, "x"), (1, "y"), (2, "p"), (2, "q"), (3, "a"), (3, "b")]
  have hle : IsTotalPreorder le := isTotalPreorder_of_key Prod.fst
  have hspec := mergesortInplace_spec hle inp
  have htarget_stable : IsStableSort le inp.toList target := by
    refine ⟨?_, by decide, ?_⟩
    · rw [List.perm_iff_count]
      intro a
      rcases eq_or_ne a (1, "x") with rfl | h1
      · decide
      rcases eq_or_ne a (1, "y") with rfl | h2
      · decide
      rcases eq_or_ne a (2, "p") with rfl | h3
      · decide
      rcases eq_or_ne a (2, "q") with rfl | h4
      · decide
      rcases eq_or_ne a (3, "a") with rfl | h5
      · decide
      rcases eq_or_ne a (3, "b") with rfl | h6
      · decide
      have hcount0 : ∀ l : List (ℕ × String), a ∉ l → l.count a = 0 := fun l h ↦
        List.count_eq_zero.mpr h
      rw [hcount0 target (by simp [target, h1, h2, h3, h4, h5, h6]),
        hcount0 inp.toList (by simp [inp, h1, h2, h3, h4, h5, h6])]
    · intro x
      rcases x with ⟨k, s⟩
      have hkeq : ∀ p : ℕ × String, keyEquiv le (k, s) p = decide (k = p.1) := by
        intro p
        cases h : decide (k = p.1) with
        | true =>
          have hk : k = p.1 := of_decide_eq_true h
          exact keyEquiv_eq_true_iff.mpr ⟨by simp [le, hk], by simp [le, hk]⟩
        | false =>
          have hk : k ≠ p.1 := of_decide_eq_false h
          cases hke : keyEquiv le (k, s) p with
          | false => rfl
          | true =>
            have hand := keyEquiv_eq_true_iff.mp hke
            simp only [le, decide_eq_true_eq] at hand
            omega
      simp only [hkeq, inp, target, List.filter_cons, List.filter_nil]
      rcases eq_or_ne k 1 with rfl | hk1
      · decide
      rcases eq_or_ne k 2 with rfl | hk2
      · decide
      rcases eq_or_ne k 3 with rfl | hk3
      · decide
      simp [hk1, hk2, hk3]
  have hlist : (mergesortInplace le inp).arr.toList = target :=
    hle.isStableSort_unique hspec.2.1 htarget_stable
  exact ⟨hlist, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩

/-- Concrete non-degenerate witness contrasting verbatim Algorithm 4 (`depth = 4` on `n = 8`,
`mergesortVerbatim` `depth ≥ 5`) against repaired `mergesortInplace` (`depth ≤ 4`). -/
theorem verbatim_vs_repaired_depth_witness :
    let le : ℕ → ℕ → Bool := fun a b ↦ decide (a ≤ b)
    (mergeInplaceVerbatim le (deepMergeArray 4) 4 4).depth = 4 ∧
    5 ≤ (mergesortVerbatim le (deepMergeArray 4)).depth ∧
    (mergesortInplace le (deepMergeArray 4)).depth ≤ 4 := by
  dsimp only
  have hle : IsTotalPreorder (fun a b : ℕ ↦ decide (a ≤ b)) := isTotalPreorder_of_linearOrder
  refine ⟨mergeInplaceVerbatim_depth_deepMergeArray (m := 4) (by omega),
    mergesortVerbatim_depth_deepMergeArray (m := 4) (by omega), ?_⟩
  have h := (mergesortInplace_spec hle (deepMergeArray 4)).2.2.2.2
  have hsz : (deepMergeArray 4).size = 8 := deepMergeArray_size (m := 4) (by omega)
  have hclog : Nat.clog 2 8 = 3 := by decide
  rw [hsz, hclog] at h
  omega

end Papers.arxiv_2509_24540
