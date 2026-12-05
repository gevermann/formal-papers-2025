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

public import Papers.arxiv_2509_24540.Rotation
public import Papers.arxiv_2509_24540.CoRanking
public import Papers.arxiv_2509_24540.AkraBazzi
import Mathlib.Tactic.Linarith

/-!
# In-Place Merge: Verbatim Algorithm 4, Space Counterexample, and Repairs (Section 3)

Formalization of Algorithm 4 (`alg:Merge_inplace`, `main.tex`, lines 734–886) of
Christian Siebert, *Simple in-place yet comparison-optimal Mergesort* (`arXiv:2509.24540`).

## Main definitions

* `MergeOutput`: output array together with exact comparison count, move count, and call-stack
  depth.
* `mergeInplaceVerbatimRange`, `mergeInplaceVerbatim`: verbatim Algorithm 4 (`i ← n₁`,
  `optimal_rotate(M, k)`, recursive calls on `(A, j, n₁ - j)` and `(B, k, n₂ - k)`).
* `deepMergeArray`: explicit family of sorted equal-half arrays `[1, ..., m, 0, m+1, ..., 2m-1]`
  witnessing linear `Ω(n)` recursion depth of verbatim Algorithm 4.
* `mergeInplaceMidRange`, `mergeInplaceMid`: **Repair A** (midpoint co-rank split
  `i ← (n₁ + n₂) / 2`, left rotation by `n₁ - j`, balanced recursion on `(j, k)` and
  `(n₁ - j, n₂ - k)`), matching Section 3 prose (`main.tex:742–744`) and Equation (2).
* `mergeInplaceTailRecRange`, `mergeInplaceTailRec`: **Repair B** (keeping verbatim `i ← n₁`
  with smaller-half recursion and tail-call elimination on the larger half).
* `mergeInplaceMidRangeQ`: `Cslib.Query.FreeM (LEQuery α)` query-model version of Repair A.

## Main results

* `mergeInplaceVerbatim_spec`: verbatim Algorithm 4 is functionally correct, stable
  (`= List.merge`), uses `≤ 9 * (n₁ + n₂)` (`O(n)`) comparisons, and uses
  `≤ 2 * (n₁ + n₂) * Nat.log 2 (n₁ + n₂)` (`O(n log n)`) element moves.
* `mergeInplaceVerbatim_depth_deepMergeArray`, `not_isInPlace_verbatim_merge_depth`:
  verbatim Algorithm 4 reaches recursion depth `m = n / 2` on `deepMergeArray m`, so no
  upper bound on its recursion depth is `O((log n)^c)` (`¬ IsInPlace` under Definition 1).
* `mergeInplaceMid_spec`, `mergeMidCompRec_isBigO`, `mergeInplaceMid_depth_isInPlace`:
  Repair A is functionally correct, stable, uses `O(n)` comparisons (both explicitly `≤ 9 * n`
  and via Mathlib's `AkraBazziRecurrence`), uses `≤ n * Nat.clog 2 n` (`O(n log n)`) moves,
  and has recursion depth `≤ Nat.clog 2 n` (`IsInPlace` with `c = 1`).
* `mergeInplaceTailRecRange_spec`, `mergeInplaceTailRec_depth_isInPlace`: Repair B achieves
  the exact same output, `O(n)` comparisons, `O(n log n)` moves, and `≤ Nat.log 2 n + 1` stack
  depth (`IsInPlace` with `c = 1`).
-/

open Filter Asymptotics Cslib Cslib.Query

public section

namespace Papers.arxiv_2509_24540

universe u

/-- Output of an in-place merge call: resulting array, exact comparison count, exact element
move count, and maximum recursion stack depth. -/
@[ext] structure MergeOutput (α : Type u) where
  /-- The array after merging the target contiguous subarray in place. -/
  arr : Array α
  /-- Exact number of element comparisons performed (inside `coRank`). -/
  comps : ℕ
  /-- Exact number of element moves performed (inside `optimalRotateRange`). -/
  moves : ℕ
  /-- Exact maximum call-stack depth reached. -/
  depth : ℕ

/-! ### Helper Lemmas for Array Slices and Potentials -/

private theorem ofFn_slice_eq {α : Type u} (A : Array α) (pre xs suf : List α)
    (hA : A.toList = pre ++ xs ++ suf) :
    List.ofFn (fun t : Fin xs.length ↦ A[pre.length + t.1]'(by
      have hlen := congrArg List.length hA
      simp only [Array.length_toList, List.length_append] at hlen
      omega)) = xs := by
  apply List.ext_getElem
  · simp
  · intro p hp₁ hp₂
    simp only [List.getElem_ofFn]
    have hidx : pre.length + p < A.size := by
      have hlen := congrArg List.length hA
      simp only [Array.length_toList, List.length_append] at hlen
      omega
    have h1 : A[pre.length + p]'hidx = A.toList[pre.length + p]'(by simpa using hidx) := rfl
    rw [h1]
    simp only [hA, List.append_assoc]
    rw [List.getElem_append_right (by omega : pre.length ≤ pre.length + p),
      List.getElem_append_left (by omega : pre.length + p - pre.length < xs.length)]
    congr 1
    omega

private theorem getElem_of_ofFn_eq {α : Type u} {n : ℕ} {f : Fin n → α} {l : List α}
    (h : List.ofFn f = l) (idx : Fin n) :
    f idx = l[idx.1]'(by rw [← h, List.length_ofFn]; exact idx.isLt) := by
  have h1 : (List.ofFn f)[idx.1]'(by simp) = f idx := by simp
  rw [← h1]
  simp only [h]

/-- Potential inequality in `ℕ` proving `O(n)` comparisons for arbitrary binary recursion:
for `1 ≤ a, b`, `2 * log₂(min a b) + 5 + (2 * log₂(a + b) + 7) ≤ 2 * log₂ a + 2 * log₂ b + 14`. -/
private theorem linear_comp_potential_step {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 * Nat.log 2 (min a b) + 5) + (2 * Nat.log 2 (a + b) + 7) ≤
      (2 * Nat.log 2 a + 7) + (2 * Nat.log 2 b + 7) := by
  rcases le_total a b with hab | hba
  · have hmin : min a b = a := Nat.min_eq_left hab
    have hlog := nat_log2_add_le ha hab
    rw [hmin]; omega
  · have hmin : min a b = b := Nat.min_eq_right hba
    have hlog : Nat.log 2 (a + b) ≤ Nat.log 2 a + 1 := by
      rw [Nat.add_comm]; exact nat_log2_add_le hb hba
    rw [hmin]; omega

/-- Entropy / smaller-half inequality in `ℕ` proving `O(n log n)` element moves for unbalanced
binary recursion: `2 * min a b + 2 * a * log₂ a + 2 * b * log₂ b ≤ 2 * (a + b) * log₂(a + b)`. -/
private theorem move_potential_step {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 * min a b + 2 * a * Nat.log 2 a + 2 * b * Nat.log 2 b ≤
      2 * (a + b) * Nat.log 2 (a + b) := by
  have hcase : ∀ x y : ℕ, 1 ≤ x → x ≤ y →
      2 * x + 2 * x * Nat.log 2 x + 2 * y * Nat.log 2 y ≤
        2 * (x + y) * Nat.log 2 (x + y) := by
    intro x y hx hxy
    have h1 : Nat.log 2 x + 1 ≤ Nat.log 2 (x + y) := by
      calc Nat.log 2 x + 1
          = Nat.log 2 (x * 2) := (Nat.log_mul_base (by omega) (by omega)).symm
        _ ≤ Nat.log 2 (x + y) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 y ≤ Nat.log 2 (x + y) := Nat.log_mono_right (by omega)
    have hm1 : 2 * x * (Nat.log 2 x + 1) ≤ 2 * x * Nat.log 2 (x + y) :=
      Nat.mul_le_mul_left (2 * x) h1
    have hm2 : 2 * y * Nat.log 2 y ≤ 2 * y * Nat.log 2 (x + y) :=
      Nat.mul_le_mul_left (2 * y) h2
    linarith
  rcases le_total a b with hab | hba
  · rw [Nat.min_eq_left hab]
    exact hcase a b ha hab
  · rw [Nat.min_eq_right hba, Nat.add_comm a b]
    have h := hcase b a hb hba
    linarith

private theorem array_size_of_split4 {α : Type u} {A : Array α} {pre xs ys suf : List α}
    (hA : A.toList = pre ++ xs ++ ys ++ suf) :
    A.size = pre.length + xs.length + ys.length + suf.length := by
  have hlen := congrArg List.length hA
  simpa [List.length_append, Nat.add_assoc] using hlen

private theorem coRankSlice_merge_setup {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) (A : Array α) (pre xs ys suf : List α)
    (hA : A.toList = pre ++ xs ++ ys ++ suf)
    (hxs : xs.Pairwise (fun a b ↦ le a b = true))
    (hys : ys.Pairwise (fun a b ↦ le a b = true))
    (i : ℕ) (hi : i ≤ xs.length + ys.length)
    (h₁ : pre.length + xs.length ≤ A.size)
    (h₂ : pre.length + xs.length + ys.length ≤ A.size) :
    let cr := coRankSlice le A pre.length xs.length (pre.length + xs.length) ys.length i h₁ h₂
    cr.j ≤ xs.length ∧ cr.k ≤ ys.length ∧ cr.j + cr.k = i ∧
    cr.comps ≤ 2 * Nat.log 2 (min xs.length ys.length) + 5 ∧
    (xs.take cr.j).length = cr.j ∧
    (xs.drop cr.j).length = xs.length - cr.j ∧
    (ys.take cr.k).length = cr.k ∧
    (ys.drop cr.k).length = ys.length - cr.k ∧
    (xs.take cr.j).Pairwise (fun a b ↦ le a b = true) ∧
    (xs.drop cr.j).Pairwise (fun a b ↦ le a b = true) ∧
    (ys.take cr.k).Pairwise (fun a b ↦ le a b = true) ∧
    (ys.drop cr.k).Pairwise (fun a b ↦ le a b = true) ∧
    A.toList = (pre ++ xs.take cr.j) ++ xs.drop cr.j ++ ys.take cr.k ++ (ys.drop cr.k ++ suf) ∧
    List.merge xs ys le =
      List.merge (xs.take cr.j) (ys.take cr.k) le ++
        List.merge (xs.drop cr.j) (ys.drop cr.k) le := by
  set getA : Fin xs.length → α := fun t ↦ A[pre.length + t.1]'(by omega)
  set getB : Fin ys.length → α := fun t ↦ A[pre.length + xs.length + t.1]'(by omega)
  have hofA : List.ofFn getA = xs := by
    have hA' : A.toList = pre ++ xs ++ (ys ++ suf) := by simp [hA, List.append_assoc]
    exact ofFn_slice_eq A pre xs (ys ++ suf) hA'
  have hofB : List.ofFn getB = ys := by
    have hA' : A.toList = (pre ++ xs) ++ ys ++ suf := by simp [hA, List.append_assoc]
    have h := ofFn_slice_eq A (pre ++ xs) ys suf hA'
    simpa [List.length_append, getB] using h
  have hAsort : IsSortedFn le getA :=
    (isSortedFn_iff_pairwise_ofFn hle getA).mpr (hofA.symm ▸ hxs)
  have hBsort : IsSortedFn le getB :=
    (isSortedFn_iff_pairwise_ofFn hle getB).mpr (hofB.symm ▸ hys)
  have hcr_eq : coRankSlice le A pre.length xs.length (pre.length + xs.length) ys.length i h₁ h₂ =
      coRankFn le getA getB i := coRankSlice_eq_coRankFn ..
  set cr := coRankSlice le A pre.length xs.length (pre.length + xs.length) ys.length i h₁ h₂
  have hcr_spec := coRankFn_spec hle hAsort hBsort hi
  have hcr_comps : cr.comps ≤ 2 * Nat.log 2 (min xs.length ys.length) + 5 := by
    rw [show cr = coRankFn le getA getB i from hcr_eq]
    exact coRankFn_comps_le_log_min hle hAsort hBsort hi
  have hcr : IsCoRankFn le getA getB i cr.j cr.k := by
    simpa [cr, hcr_eq] using hcr_spec.1
  have hxs_split : xs.take cr.j ++ xs.drop cr.j = xs := List.take_append_drop cr.j xs
  have hys_split : ys.take cr.k ++ ys.drop cr.k = ys := List.take_append_drop cr.k ys
  have hxs_pw' : (xs.take cr.j ++ xs.drop cr.j).Pairwise (fun a b ↦ le a b = true) := by
    rwa [hxs_split]
  have hys_pw' : (ys.take cr.k ++ ys.drop cr.k).Pairwise (fun a b ↦ le a b = true) := by
    rwa [hys_split]
  have hA_blocks : A.toList =
      (pre ++ xs.take cr.j) ++ xs.drop cr.j ++ ys.take cr.k ++ (ys.drop cr.k ++ suf) := by
    conv_lhs => rw [hA, ← hxs_split, ← hys_split]
    simp only [List.append_assoc]
  have hmerge_split := list_merge_eq_append_of_isCoRankFn hle hAsort hBsort hcr
  rw [hofA, hofB] at hmerge_split
  exact ⟨hcr.hj_le, hcr.hk_le, hcr.hsum, hcr_comps,
    by simp [hcr.hj_le], by simp, by simp [hcr.hk_le], by simp,
    (List.pairwise_append.mp hxs_pw').1, (List.pairwise_append.mp hxs_pw').2.1,
    (List.pairwise_append.mp hys_pw').1, (List.pairwise_append.mp hys_pw').2.1,
    hA_blocks, hmerge_split⟩

/-! ### Part 1: Verbatim Algorithm 4 (`alg:Merge_inplace`, `main.tex:779–801`) -/

/-- Verbatim Algorithm 4 (`alg:Merge_inplace`, `main.tex`, lines 779–801) operating in place on
contiguous sorted subarrays `A[lo .. lo + n₁ - 1]` and `A[lo + n₁ .. lo + n₁ + n₂ - 1]`. -/
def mergeInplaceVerbatimRange {α : Type u} (le : α → α → Bool)
    (A : Array α) (lo n₁ n₂ : ℕ) : MergeOutput α :=
  if h : 0 < n₁ ∧ 0 < n₂ ∧ lo + n₁ + n₂ ≤ A.size then
    let cr := coRankSlice le A lo n₁ (lo + n₁) n₂ n₁ (by omega) (by omega)
    let j := min cr.j n₁
    let k := min cr.k n₂
    let rot := optimalRotateRange A (lo + j) ((n₁ - j) + k) k
    let left := mergeInplaceVerbatimRange le rot.arr lo j (n₁ - j)
    let right := mergeInplaceVerbatimRange le left.arr (lo + n₁) k (n₂ - k)
    ⟨right.arr, cr.comps + left.comps + right.comps,
      rot.moves + left.moves + right.moves, 1 + max left.depth right.depth⟩
  else
    ⟨A, 0, 0, 0⟩
termination_by n₁ + n₂
decreasing_by
  · omega
  · omega

/-- Top-level verbatim Algorithm 4 (`alg:Merge_inplace`) on array `A` split at `n₁`. -/
def mergeInplaceVerbatim {α : Type u} (le : α → α → Bool)
    (A : Array α) (n₁ n₂ : ℕ) : MergeOutput α :=
  mergeInplaceVerbatimRange le A 0 n₁ n₂

/-- Equates `mergeInplaceVerbatim` with `mergeInplaceVerbatimRange` at `lo = 0`. -/
theorem mergeInplaceVerbatim_eq_range {α : Type u} (le : α → α → Bool)
    (A : Array α) (n₁ n₂ : ℕ) :
    mergeInplaceVerbatim le A n₁ n₂ = mergeInplaceVerbatimRange le A 0 n₁ n₂ := by
  rfl

/-- Full specification of verbatim Algorithm 4 (`mergeInplaceVerbatimRange`) on any sorted
subarrays `xs, ys`: exact equality to `List.merge xs ys le`, linear comparisons
(`≤ 9 * (n₁ + n₂)`), and `O(n log n)` moves (`≤ 2 * (n₁ + n₂) * Nat.log 2 (n₁ + n₂)`). -/
theorem mergeInplaceVerbatimRange_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) :
    ∀ (N : ℕ) (A : Array α) (pre xs ys suf : List α),
      xs.length + ys.length = N →
      A.toList = pre ++ xs ++ ys ++ suf →
      xs.Pairwise (fun a b ↦ le a b = true) →
      ys.Pairwise (fun a b ↦ le a b = true) →
      let res := mergeInplaceVerbatimRange le A pre.length xs.length ys.length
      res.arr.toList = pre ++ List.merge xs ys le ++ suf ∧
      (1 ≤ N → res.comps + 2 * Nat.log 2 N + 7 ≤ 9 * N) ∧
      (xs.length = 0 ∨ ys.length = 0 → res.comps = 0) ∧
      res.moves ≤ 2 * N * Nat.log 2 N := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A pre xs ys suf hN hA hxs hys
    have hA_sz := array_size_of_split4 hA
    dsimp only
    unfold mergeInplaceVerbatimRange
    by_cases hcond : 0 < xs.length ∧ 0 < ys.length ∧ pre.length + xs.length + ys.length ≤ A.size
    · rw [dite_eq_left hcond]
      dsimp only
      have hsetup := coRankSlice_merge_setup hle A pre xs ys suf hA hxs hys xs.length (by omega)
        (by omega) (by omega)
      dsimp only at hsetup
      set cr := coRankSlice le A pre.length xs.length (pre.length + xs.length) ys.length xs.length
        (by omega) (by omega)
      set a₁ := xs.take cr.j; set a₂ := xs.drop cr.j
      set b₁ := ys.take cr.k; set b₂ := ys.drop cr.k
      obtain ⟨hj_le, hk_le, hsum, hcr_comps, ha₁_len, ha₂_len, hb₁_len, hb₂_len,
          ha₁_pw, ha₂_pw, hb₁_pw, hb₂_pw, hA_blocks, hmerge_split⟩ := hsetup
      have hj_eq : min cr.j xs.length = cr.j := Nat.min_eq_left hj_le
      have hk_eq : min cr.k ys.length = cr.k := Nat.min_eq_left hk_le
      have hr_eq : cr.k = if b₁.length = 0 then 0 else a₂.length := by
        rw [hb₁_len, ha₂_len]; split_ifs <;> omega
      have hrot_swap := optimalRotateRange_swap_blocks A (pre ++ a₁) a₂ b₁ (b₂ ++ suf)
        hA_blocks cr.k hr_eq
      set rot := optimalRotateRange A (pre.length + min cr.j xs.length)
        ((xs.length - min cr.j xs.length) + min cr.k ys.length) (min cr.k ys.length)
      have hrot_list : rot.arr.toList = pre ++ a₁ ++ b₁ ++ (a₂ ++ b₂ ++ suf) := by
        have h := hrot_swap.1
        simp only [List.length_append, ha₁_len, ha₂_len, hb₁_len, List.append_assoc] at h ⊢
        simpa [rot, hj_eq, hk_eq] using h
      have hrot_moves : rot.moves ≤ 2 * min xs.length ys.length := by
        have h := hrot_swap.2
        simp only [ha₂_len, hb₁_len] at h
        have hm : rot.moves ≤ (xs.length - cr.j) + cr.k := by
          simpa [rot, hj_eq, hk_eq, List.length_append, ha₁_len, ha₂_len, hb₁_len] using h
        omega
      have hleft_ih := ih xs.length (by omega) rot.arr pre a₁ b₁ (a₂ ++ b₂ ++ suf)
        (by omega) hrot_list ha₁_pw hb₁_pw
      have hleft_eq :
          mergeInplaceVerbatimRange le rot.arr pre.length (min cr.j xs.length)
            (xs.length - min cr.j xs.length) =
          mergeInplaceVerbatimRange le rot.arr pre.length a₁.length b₁.length := by
        rw [hj_eq, ha₁_len, hb₁_len, Nat.sub_eq_of_eq_add' hsum.symm]
      set left := mergeInplaceVerbatimRange le rot.arr pre.length (min cr.j xs.length)
        (xs.length - min cr.j xs.length)
      have hleft_list : left.arr.toList = (pre ++ List.merge a₁ b₁ le) ++ a₂ ++ b₂ ++ suf := by
        have h := hleft_ih.1; rw [← hleft_eq] at h; simpa [List.append_assoc] using h
      have hmL_len : (List.merge a₁ b₁ le).length = xs.length := by
        rw [(List.merge_perm_append le).length_eq, List.length_append, ha₁_len, hb₁_len, hsum]
      have hright_ih := ih ys.length (by omega) left.arr (pre ++ List.merge a₁ b₁ le) a₂ b₂ suf
        (by omega) hleft_list ha₂_pw hb₂_pw
      have hright_eq :
          mergeInplaceVerbatimRange le left.arr (pre.length + xs.length) (min cr.k ys.length)
            (ys.length - min cr.k ys.length) =
          mergeInplaceVerbatimRange le left.arr (pre ++ List.merge a₁ b₁ le).length
            a₂.length b₂.length := by
        rw [List.length_append, hmL_len, hk_eq, ha₂_len, hb₂_len,
          Nat.sub_eq_of_eq_add' hsum.symm]
      set right := mergeInplaceVerbatimRange le left.arr (pre.length + xs.length)
        (min cr.k ys.length) (ys.length - min cr.k ys.length)
      have hright_list :
          right.arr.toList = pre ++ (List.merge a₁ b₁ le ++ List.merge a₂ b₂ le) ++ suf := by
        have h := hright_ih.1; rw [← hright_eq] at h; simpa [List.append_assoc] using h
      have hpot := linear_comp_potential_step (a := xs.length) (b := ys.length)
        (by omega) (by omega)
      have hmpot := move_potential_step (a := xs.length) (b := ys.length)
        (by omega) (by omega)
      have hlc : left.comps + 2 * Nat.log 2 xs.length + 7 ≤ 9 * xs.length := by
        rw [hleft_eq]; exact hleft_ih.2.1 (by omega)
      have hrc : right.comps + 2 * Nat.log 2 ys.length + 7 ≤ 9 * ys.length := by
        rw [hright_eq]; exact hright_ih.2.1 (by omega)
      have hlm : left.moves ≤ 2 * xs.length * Nat.log 2 xs.length := by
        rw [hleft_eq]; exact hleft_ih.2.2.2
      have hrm : right.moves ≤ 2 * ys.length * Nat.log 2 ys.length := by
        rw [hright_eq]; exact hright_ih.2.2.2
      refine ⟨by rw [hright_list, ← hmerge_split], ?_, fun h0 ↦ by omega, ?_⟩
      · intro _
        rw [← hN]
        linarith only [hcr_comps, hpot, hlc, hrc]
      · rw [← hN]
        linarith only [hrot_moves, hmpot, hlm, hrm]
    · rw [dite_eq_right hcond]
      have hzero : xs.length = 0 ∨ ys.length = 0 := by omega
      refine ⟨?_, ?_, fun _ ↦ rfl, by dsimp; omega⟩
      · rcases hzero with hx | hy
        · have hx' : xs = [] := List.eq_nil_of_length_eq_zero hx
          subst hx'; simpa using hA
        · have hy' : ys = [] := List.eq_nil_of_length_eq_zero hy
          subst hy'; simpa using hA
      · intro hN1
        have hlt : Nat.log 2 N < N := Nat.log_lt_self 2 (by omega)
        change 0 + 2 * Nat.log 2 N + 7 ≤ 9 * N
        omega

/-- Top-level correctness, stability, `O(n)` comparison bound, and `O(n log n)` move bound
for verbatim Algorithm 4 (`mergeInplaceVerbatim`, `main.tex:779–801`). -/
theorem mergeInplaceVerbatim_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {A : Array α} {xs ys : List α}
    (hA : A.toList = xs ++ ys)
    (hxs : xs.Pairwise (fun a b ↦ le a b = true))
    (hys : ys.Pairwise (fun a b ↦ le a b = true)) :
    let res := mergeInplaceVerbatim le A xs.length ys.length
    res.arr.toList = List.merge xs ys le ∧
    IsStableSort le (xs ++ ys) res.arr.toList ∧
    res.comps ≤ 9 * (xs.length + ys.length) ∧
    res.moves ≤ 2 * (xs.length + ys.length) * Nat.log 2 (xs.length + ys.length) := by
  have hspec := mergeInplaceVerbatimRange_spec hle (xs.length + ys.length) A [] xs ys []
    rfl (by simpa using hA) hxs hys
  dsimp only [mergeInplaceVerbatim] at hspec ⊢
  refine ⟨by simpa using hspec.1, ?_, ?_, hspec.2.2.2⟩
  · rw [show (mergeInplaceVerbatimRange le A 0 xs.length ys.length).arr.toList =
        List.merge xs ys le by simpa using hspec.1]
    exact hle.isStableSort_merge hxs hys
  · rcases Nat.eq_zero_or_pos (xs.length + ys.length) with h0 | hpos
    · have hc0 := hspec.2.2.1 (by omega)
      change (mergeInplaceVerbatimRange le A 0 xs.length ys.length).comps ≤ _
      have h0' : (mergeInplaceVerbatimRange le A 0 xs.length ys.length).comps = 0 := hc0
      omega
    · have h1 := hspec.2.1 hpos
      change (mergeInplaceVerbatimRange le A 0 xs.length ys.length).comps ≤ _
      have h1' : (mergeInplaceVerbatimRange le A 0 xs.length ys.length).comps +
          2 * Nat.log 2 (xs.length + ys.length) + 7 ≤ 9 * (xs.length + ys.length) := h1
      omega

/-! ### Counterexample to Verbatim Algorithm 4's `O(log n)` Stack-Space Claim -/

/-- Counterexample family of length `2 * m` (`m ≥ 1`):
left sorted half `[1, 2, ..., m]` and right sorted half `[0, m + 1, ..., 2m - 1]`. -/
@[expose] def deepMergeArray (m : ℕ) : Array ℕ :=
  (List.range' 1 m ++ (0 :: List.range' (m + 1) (m - 1))).toArray

/-- List representation of `deepMergeArray m`. -/
theorem deepMergeArray_toList (m : ℕ) :
    (deepMergeArray m).toList = List.range' 1 m ++ (0 :: List.range' (m + 1) (m - 1)) :=
  List.toList_toArray

/-- The counterexample array `deepMergeArray m` has length `2 * m` for `m ≥ 1`. -/
theorem deepMergeArray_size {m : ℕ} (hm : 1 ≤ m) : (deepMergeArray m).size = 2 * m := by
  simp only [deepMergeArray, List.size_toArray, List.length_append, List.length_cons,
    List.length_range']
  omega

/-- Both equal-length halves of `deepMergeArray m` are strictly sorted (distinct keys). -/
theorem deepMergeArray_halves_sorted (m : ℕ) :
    (List.range' 1 m).Pairwise (fun a b : ℕ ↦ decide (a ≤ b) = true) ∧
    (0 :: List.range' (m + 1) (m - 1)).Pairwise (fun a b : ℕ ↦ decide (a ≤ b) = true) := by
  have hrange : ∀ s k : ℕ, (List.range' s k).Pairwise (fun a b : ℕ ↦ decide (a ≤ b) = true) := by
    intro s k
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    simp only [List.getElem_range', decide_eq_true_eq]
    omega
  refine ⟨hrange 1 m, List.pairwise_cons.mpr ⟨?_, hrange (m + 1) (m - 1)⟩⟩
  intro b _
  simp

/-- Exact linear recursion depth `= t` of verbatim Algorithm 4 on
`pre ++ [1, ..., t] ++ [0] ++ suf`. -/
private theorem mergeInplaceVerbatimRange_depth_range_zero :
    ∀ (t : ℕ) (A : Array ℕ) (pre suf : List ℕ),
      A.toList = pre ++ List.range' 1 t ++ [0] ++ suf →
      (mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b)) A pre.length t 1).depth = t := by
  intro t
  induction t with
  | zero =>
    intro A pre suf _
    unfold mergeInplaceVerbatimRange
    simp
  | succ t ih =>
    intro A pre suf hA
    have hle : IsTotalPreorder (fun a b : ℕ ↦ decide (a ≤ b)) := isTotalPreorder_of_linearOrder
    have hA_sz : A.size = pre.length + (t + 1) + 1 + suf.length := by
      have hlen := congrArg List.length hA
      simp only [Array.length_toList, List.length_append, List.length_range',
        List.length_singleton] at hlen
      omega
    have hcond : 0 < t + 1 ∧ 0 < 1 ∧ pre.length + (t + 1) + 1 ≤ A.size := by omega
    conv_lhs => unfold mergeInplaceVerbatimRange
    rw [dite_eq_left hcond]
    dsimp only
    set getA : Fin (t + 1) → ℕ := fun idx ↦ A[pre.length + idx.1]'(by omega)
    set getB : Fin 1 → ℕ := fun idx ↦ A[pre.length + (t + 1) + idx.1]'(by omega)
    have hofA : List.ofFn getA = List.range' 1 (t + 1) := by
      have hA' : A.toList = pre ++ List.range' 1 (t + 1) ++ ([0] ++ suf) := by
        simp [hA, List.append_assoc]
      have h := ofFn_slice_eq A pre (List.range' 1 (t + 1)) ([0] ++ suf) hA'
      simpa [List.length_range', getA] using h
    have hofB : List.ofFn getB = [0] := by
      have hA' : A.toList = (pre ++ List.range' 1 (t + 1)) ++ [0] ++ suf := by
        simp [hA, List.append_assoc]
      have h := ofFn_slice_eq A (pre ++ List.range' 1 (t + 1)) [0] suf hA'
      simpa [List.length_append, List.length_range', getB] using h
    have hgetA_val : ∀ (idx : Fin (t + 1)), getA idx = 1 + idx.1 := by
      intro idx
      rw [getElem_of_ofFn_eq hofA idx]
      simp
    have hgetB_val : getB ⟨0, by omega⟩ = 0 := by
      rw [getElem_of_ofFn_eq hofB ⟨0, by omega⟩]
      rfl
    have hAsort : IsSortedFn (fun a b ↦ decide (a ≤ b)) getA := by
      intro p q hpq
      simp only [hgetA_val, decide_eq_true_eq]
      omega
    have hBsort : IsSortedFn (fun a b ↦ decide (a ≤ b)) getB := by
      intro p q _
      have hp0 : p = ⟨0, by omega⟩ := Fin.ext (by omega)
      have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by omega)
      simp [hp0, hq0]
    have hcr1 := (coRankFn_spec hle hAsort hBsort (by omega : t + 1 ≤ (t + 1) + 1)).1
    have hcr2 : IsCoRankFn (fun a b ↦ decide (a ≤ b)) getA getB (t + 1) t 1 :=
      ⟨by omega, le_rfl, rfl, fun _ hk ↦ by omega,
        fun _ hj ↦ by
          rw [hgetA_val]
          change decide (1 + t ≤ getB ⟨0, by omega⟩) = false
          rw [hgetB_val]
          simp⟩
    have huniq := isCoRankFn_unique hle hAsort hBsort hcr1 hcr2
    set cr := coRankSlice (fun a b ↦ decide (a ≤ b)) A pre.length (t + 1)
      (pre.length + (t + 1)) 1 (t + 1) (by omega) (by omega)
    have hcr_j : cr.j = t := huniq.1
    have hcr_k : cr.k = 1 := huniq.2
    have hmin_j : min cr.j (t + 1) = t := by omega
    have hmin_k : min cr.k 1 = 1 := by omega
    have hrange_split : List.range' 1 (t + 1) = List.range' 1 t ++ [t + 1] := by
      rw [List.range'_concat]
      congr 2; omega
    have hA_blocks : A.toList = (pre ++ List.range' 1 t) ++ [t + 1] ++ [0] ++ suf := by
      rw [hA, hrange_split]
      simp only [List.append_assoc]
    have hrot := optimalRotateRange_swap_blocks A (pre ++ List.range' 1 t) [t + 1] [0] suf
      hA_blocks 1 (by simp)
    have hrot_list :
        (optimalRotateRange A (pre.length + min cr.j (t + 1))
          ((t + 1 - min cr.j (t + 1)) + min cr.k 1) (min cr.k 1)).arr.toList =
        pre ++ List.range' 1 t ++ [0] ++ ((t + 1) :: suf) := by
      have h := hrot.1
      simp only [List.length_append, List.length_range', List.length_singleton,
        List.append_assoc] at h ⊢
      simpa [hmin_j, hmin_k] using h
    have hleft_depth :
        (mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b))
          (optimalRotateRange A (pre.length + min cr.j (t + 1))
            ((t + 1 - min cr.j (t + 1)) + min cr.k 1) (min cr.k 1)).arr
          pre.length (min cr.j (t + 1)) (t + 1 - min cr.j (t + 1))).depth = t := by
      have h := ih _ pre ((t + 1) :: suf) hrot_list
      simpa [hmin_j] using h
    have hright_depth :
        (mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b))
          (mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b))
            (optimalRotateRange A (pre.length + min cr.j (t + 1))
              ((t + 1 - min cr.j (t + 1)) + min cr.k 1) (min cr.k 1)).arr
            pre.length (min cr.j (t + 1)) (t + 1 - min cr.j (t + 1))).arr
          (pre.length + (t + 1)) (min cr.k 1) (1 - min cr.k 1)).depth = 0 := by
      rw [hmin_k, Nat.sub_self]
      unfold mergeInplaceVerbatimRange
      simp
    rw [hleft_depth, hright_depth]
    omega

/-- Disproof witness for verbatim Algorithm 4 (`alg:Merge_inplace`, `main.tex`, lines 783,
810–811, 881–885): on the equal-half sorted array `deepMergeArray m` of length `2 * m`
(`m ≥ 1`), verbatim Algorithm 4 reaches recursion depth `= m`. -/
theorem mergeInplaceVerbatim_depth_deepMergeArray {m : ℕ} (hm : 1 ≤ m) :
    (mergeInplaceVerbatim (fun a b ↦ decide (a ≤ b)) (deepMergeArray m) m m).depth = m := by
  have hle : IsTotalPreorder (fun a b : ℕ ↦ decide (a ≤ b)) := isTotalPreorder_of_linearOrder
  have hsz : (deepMergeArray m).size = 2 * m := deepMergeArray_size hm
  have hcond : 0 < m ∧ 0 < m ∧ 0 + m + m ≤ (deepMergeArray m).size := by omega
  unfold mergeInplaceVerbatim
  conv_lhs => unfold mergeInplaceVerbatimRange
  rw [dite_eq_left hcond]
  dsimp only
  set A := deepMergeArray m
  set getA : Fin m → ℕ := fun idx ↦ A[0 + idx.1]'(by omega)
  set getB : Fin m → ℕ := fun idx ↦ A[0 + m + idx.1]'(by omega)
  have hofA : List.ofFn getA = List.range' 1 m := by
    have h := ofFn_slice_eq A [] (List.range' 1 m) (0 :: List.range' (m + 1) (m - 1))
      (by simp [A, deepMergeArray])
    simpa [List.length_range', getA] using h
  have hofB : List.ofFn getB = 0 :: List.range' (m + 1) (m - 1) := by
    have hA' : A.toList = List.range' 1 m ++ (0 :: List.range' (m + 1) (m - 1)) ++ [] := by
      simp [A, deepMergeArray]
    have h := ofFn_slice_eq A (List.range' 1 m) (0 :: List.range' (m + 1) (m - 1)) [] hA'
    have hlenB : (0 :: List.range' (m + 1) (m - 1)).length = m := by simp; omega
    apply List.ext_getElem
    · simp [hlenB]
    · intro p hp₁ hp₂
      have hp_m : p < m := by simpa using hp₁
      have h1 : (List.ofFn getB)[p]'hp₁ = getB ⟨p, hp_m⟩ := by simp
      have h2 := getElem_of_ofFn_eq h ⟨p, by omega⟩
      rw [h1]
      simpa [getB] using h2
  have hgetA_val : ∀ (idx : Fin m), getA idx = 1 + idx.1 := by
    intro idx
    rw [getElem_of_ofFn_eq hofA idx]
    simp
  have hgetB_0 : getB ⟨0, by omega⟩ = 0 := by
    rw [getElem_of_ofFn_eq hofB ⟨0, by omega⟩]
    rfl
  have hgetB_pos : ∀ (idx : Fin m), 0 < idx.1 → getB idx = m + idx.1 := by
    intro idx hpos
    rw [getElem_of_ofFn_eq hofB idx]
    obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : idx.1 ≠ 0)
    simp only [hp, List.getElem_cons_succ, List.getElem_range']
    omega
  have hAsort : IsSortedFn (fun a b ↦ decide (a ≤ b)) getA :=
    (isSortedFn_iff_pairwise_ofFn hle getA).mpr (hofA.symm ▸ (deepMergeArray_halves_sorted m).1)
  have hBsort : IsSortedFn (fun a b ↦ decide (a ≤ b)) getB :=
    (isSortedFn_iff_pairwise_ofFn hle getB).mpr (hofB.symm ▸ (deepMergeArray_halves_sorted m).2)
  have hcr1 := (coRankFn_spec hle hAsort hBsort (by omega : m ≤ m + m)).1
  have hcr2 : IsCoRankFn (fun a b ↦ decide (a ≤ b)) getA getB m (m - 1) 1 := by
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · intro hj hk
      rw [hgetA_val, hgetB_pos ⟨1, hk⟩ Nat.zero_lt_one]
      simp only [decide_eq_true_eq]
      omega
    · intro _ hj
      rw [hgetA_val]
      change decide (1 + (m - 1) ≤ getB ⟨0, by omega⟩) = false
      rw [hgetB_0]
      simp
  have huniq := isCoRankFn_unique hle hAsort hBsort hcr1 hcr2
  set cr := coRankSlice (fun a b ↦ decide (a ≤ b)) A 0 m (0 + m) m m (by omega) (by omega)
  have hcr_j : cr.j = m - 1 := huniq.1
  have hcr_k : cr.k = 1 := huniq.2
  have hmin_j : min cr.j m = m - 1 := by omega
  have hmin_k : min cr.k m = 1 := by omega
  have hrange_split : List.range' 1 m = List.range' 1 (m - 1) ++ [m] := by
    have h1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [h1, List.range'_concat]
    congr 2; omega
  have hA_blocks : A.toList =
      ([] ++ List.range' 1 (m - 1)) ++ [m] ++ [0] ++ List.range' (m + 1) (m - 1) := by
    simp only [A, deepMergeArray, List.toList_toArray, hrange_split, List.nil_append,
      List.append_assoc, List.cons_append]
  have hrot := optimalRotateRange_swap_blocks A ([] ++ List.range' 1 (m - 1)) [m] [0]
    (List.range' (m + 1) (m - 1)) hA_blocks 1 (by simp)
  set rot := optimalRotateRange A (0 + min cr.j m)
    ((m - min cr.j m) + min cr.k m) (min cr.k m)
  have hrot_list :
      rot.arr.toList = [] ++ List.range' 1 (m - 1) ++ [0] ++
        (m :: List.range' (m + 1) (m - 1)) := by
    have h := hrot.1
    have hsub1 : m - (m - 1) = 1 := by omega
    simp only [List.nil_append, List.length_range', List.length_singleton,
      List.append_assoc, List.cons_append] at h ⊢
    simpa [rot, hmin_j, hmin_k, hsub1] using h
  have hleft_depth :
      (mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b)) rot.arr 0
        (min cr.j m) (m - min cr.j m)).depth = m - 1 := by
    have h := mergeInplaceVerbatimRange_depth_range_zero (m - 1) rot.arr []
      (m :: List.range' (m + 1) (m - 1)) hrot_list
    have hsub : m - (m - 1) = 1 := by omega
    simpa [hmin_j, hsub] using h
  have hleft_spec := mergeInplaceVerbatimRange_spec hle m rot.arr []
    (List.range' 1 (m - 1)) [0] (m :: List.range' (m + 1) (m - 1))
    (by simp; omega) hrot_list (deepMergeArray_halves_sorted (m - 1)).1 (by simp)
  set left := mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b)) rot.arr 0
    (min cr.j m) (m - min cr.j m)
  have hleft_eq :
      left = mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b)) rot.arr ([] : List ℕ).length
        (List.range' 1 (m - 1)).length ([0] : List ℕ).length := by
    simp [left, hmin_j]; congr 1; omega
  have hleft_list : left.arr.toList =
      List.merge (List.range' 1 (m - 1)) [0] (fun a b ↦ decide (a ≤ b)) ++
        (m :: List.range' (m + 1) (m - 1)) := by
    have h := hleft_spec.1
    rw [← hleft_eq] at h
    simpa using h
  have hmL_len :
      (List.merge (List.range' 1 (m - 1)) [0] (fun a b ↦ decide (a ≤ b))).length = m := by
    rw [(List.merge_perm_append _).length_eq, List.length_append, List.length_range',
      List.length_singleton]
    omega
  have hright_depth_le :
      (mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b)) left.arr (0 + m)
        (min cr.k m) (m - min cr.k m)).depth ≤ m - 1 := by
    rw [hmin_k]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · unfold mergeInplaceVerbatimRange; simp
    · have hcondR : 0 < 1 ∧ 0 < m - 1 ∧ (0 + m) + 1 + (m - 1) ≤ left.arr.size := by
        have hszL : left.arr.size = 2 * m := by
          rw [← Array.length_toList, hleft_list, List.length_append, hmL_len, List.length_cons,
            List.length_range']
          omega
        omega
      conv_lhs => unfold mergeInplaceVerbatimRange
      rw [dite_eq_left hcondR]
      dsimp only
      set preR := List.merge (List.range' 1 (m - 1)) [0] (fun a b ↦ decide (a ≤ b))
      set getAR : Fin 1 → ℕ := fun idx ↦ left.arr[0 + m + idx.1]'(by omega)
      set getBR : Fin (m - 1) → ℕ := fun idx ↦ left.arr[0 + m + 1 + idx.1]'(by omega)
      have hofAR : List.ofFn getAR = [m] := by
        have hL' : left.arr.toList = preR ++ [m] ++ List.range' (m + 1) (m - 1) := by
          simpa [preR] using hleft_list
        have h := ofFn_slice_eq left.arr preR [m] (List.range' (m + 1) (m - 1)) hL'
        simpa [hmL_len, getAR] using h
      have hofBR : List.ofFn getBR = List.range' (m + 1) (m - 1) := by
        have hL' : left.arr.toList = (preR ++ [m]) ++ List.range' (m + 1) (m - 1) ++ [] := by
          simpa [preR, List.append_assoc] using hleft_list
        have h := ofFn_slice_eq left.arr (preR ++ [m]) (List.range' (m + 1) (m - 1)) [] hL'
        simpa [List.length_append, hmL_len, List.length_range', getBR] using h
      have hgetAR0 : getAR ⟨0, by omega⟩ = m := by
        rw [getElem_of_ofFn_eq hofAR ⟨0, by omega⟩]; rfl
      have hgetBR_val : ∀ (idx : Fin (m - 1)), getBR idx = m + 1 + idx.1 := by
        intro idx
        rw [getElem_of_ofFn_eq hofBR idx]; simp
      have hAsortR : IsSortedFn (fun a b ↦ decide (a ≤ b)) getAR := by
        intro p q _; have : p = ⟨0, by omega⟩ := Fin.ext (by omega)
        have : q = ⟨0, by omega⟩ := Fin.ext (by omega); simp [*]
      have hBsortR : IsSortedFn (fun a b ↦ decide (a ≤ b)) getBR := by
        intro p q hpq; simp only [hgetBR_val, decide_eq_true_eq]; omega
      have hcrR1 := (coRankFn_spec hle hAsortR hBsortR (by omega : 1 ≤ 1 + (m - 1))).1
      have hcrR2 : IsCoRankFn (fun a b ↦ decide (a ≤ b)) getAR getBR 1 1 0 :=
        ⟨le_rfl, Nat.zero_le _, rfl,
          fun _ hk ↦ by
            have : (⟨1 - 1, by omega⟩ : Fin 1) = ⟨0, by omega⟩ := rfl
            rw [this, hgetAR0, hgetBR_val]; simp,
          fun hk _ ↦ by omega⟩
      have huniqR := isCoRankFn_unique hle hAsortR hBsortR hcrR1 hcrR2
      set crR := coRankSlice (fun a b ↦ decide (a ≤ b)) left.arr (0 + m) 1
        (0 + m + 1) (m - 1) 1 (by omega) (by omega)
      have hcrR_j : crR.j = 1 := huniqR.1
      have hcrR_k : crR.k = 0 := huniqR.2
      have hmin_jR : min crR.j 1 = 1 := by omega
      have hmin_kR : min crR.k (m - 1) = 0 := by omega
      change 1 + max (mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b)) _ (0 + m)
          (min crR.j 1) (1 - min crR.j 1)).depth
        (mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b)) _ (0 + m + 1)
          (min crR.k (m - 1)) (m - 1 - min crR.k (m - 1))).depth ≤ m - 1
      rw [hmin_jR, hmin_kR, Nat.sub_self]
      have hd1 : ∀ B : Array ℕ,
          (mergeInplaceVerbatimRange (fun a b : ℕ ↦ decide (a ≤ b)) B (0 + m) 1 0).depth = 0 := by
        intro B; unfold mergeInplaceVerbatimRange; simp
      have hd2 : ∀ B : Array ℕ,
          (mergeInplaceVerbatimRange (fun a b : ℕ ↦ decide (a ≤ b)) B (0 + m + 1)
            0 (m - 1 - 0)).depth = 0 := by
        intro B; unfold mergeInplaceVerbatimRange; simp
      rw [hd1, hd2]
      omega
  change 1 + max left.depth (mergeInplaceVerbatimRange (fun a b ↦ decide (a ≤ b)) left.arr
    (0 + m) (min cr.k m) (m - min cr.k m)).depth = m
  rw [hleft_depth]
  omega

/-- Disproof of the `O(log n)` / in-place space claim for verbatim Algorithm 4
(`main.tex`, lines 783, 810–811, 881–885): any auxiliary space bound `space : ℕ → ℕ`
that dominates the recursion depth of verbatim Algorithm 4 on equal-half sorted inputs
fails `IsInPlace space` (Definition 1, `def:inplace`). -/
theorem not_isInPlace_verbatim_merge_depth {space : ℕ → ℕ}
    (hbound : ∀ (A : Array ℕ) (m : ℕ), A.size = 2 * m →
      (A.toList.take m).Pairwise (fun a b ↦ decide (a ≤ b) = true) →
      (A.toList.drop m).Pairwise (fun a b ↦ decide (a ≤ b) = true) →
      (mergeInplaceVerbatim (fun a b ↦ decide (a ≤ b)) A m m).depth ≤ space A.size) :
    ¬ IsInPlace space := by
  refine not_isInPlace_of_linear_even (a := 1) one_pos ?_
  intro m hm
  have hsz := deepMergeArray_size hm
  have htake : (deepMergeArray m).toList.take m = List.range' 1 m := by
    simp only [deepMergeArray, List.toList_toArray]
    rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hdrop : (deepMergeArray m).toList.drop m = 0 :: List.range' (m + 1) (m - 1) := by
    simp only [deepMergeArray, List.toList_toArray]
    rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
  have hsort := deepMergeArray_halves_sorted m
  have hle_sp := hbound (deepMergeArray m) m hsz (htake ▸ hsort.1) (hdrop ▸ hsort.2)
  rw [hsz, mergeInplaceVerbatim_depth_deepMergeArray hm] at hle_sp
  omega

/-! ### Part 2: Repair A — Midpoint Co-Rank Split (`main.tex:742–744` & Eq. (2)) -/

/-- Repair A (`mergeInplaceMidRange`): chooses the true midpoint `i := (n₁ + n₂) / 2`
(as stated in Section 3 prose, `main.tex`, lines 742–744), computes co-ranks `(j, k)`,
rotates the middle block `A[lo + j .. lo + n₁ + k - 1]` left by `n₁ - j` (or `0` if `k = 0`),
and recurses on balanced halves of sizes `⌊(n₁ + n₂) / 2⌋` and `⌈(n₁ + n₂) / 2⌉`. -/
def mergeInplaceMidRange {α : Type u} (le : α → α → Bool)
    (A : Array α) (lo n₁ n₂ : ℕ) : MergeOutput α :=
  if h : 0 < n₁ ∧ 0 < n₂ ∧ lo + n₁ + n₂ ≤ A.size then
    let i := (n₁ + n₂) / 2
    let cr := coRankSlice le A lo n₁ (lo + n₁) n₂ i (by omega) (by omega)
    let j := min cr.j n₁
    let k := min cr.k n₂
    let r := if k = 0 then 0 else n₁ - j
    let rot := optimalRotateRange A (lo + j) ((n₁ - j) + k) r
    if hsum : j + k = i then
      let left := mergeInplaceMidRange le rot.arr lo j k
      let right := mergeInplaceMidRange le left.arr (lo + i) (n₁ - j) (n₂ - k)
      ⟨right.arr, cr.comps + left.comps + right.comps,
        rot.moves + left.moves + right.moves, 1 + max left.depth right.depth⟩
    else
      ⟨rot.arr, cr.comps, rot.moves, 1⟩
  else
    ⟨A, 0, 0, 0⟩
termination_by n₁ + n₂
decreasing_by
  · have hcr := coRankSlice_unconditional le A lo n₁ (lo + n₁) n₂ ((n₁ + n₂) / 2)
      (by omega) (by omega) (by omega)
    dsimp only at hcr; omega
  · have hcr := coRankSlice_unconditional le A lo n₁ (lo + n₁) n₂ ((n₁ + n₂) / 2)
      (by omega) (by omega) (by omega)
    dsimp only at hcr; omega

/-- Top-level Repair A in-place merge (`mergeInplaceMid`). -/
def mergeInplaceMid {α : Type u} (le : α → α → Bool)
    (A : Array α) (n₁ n₂ : ℕ) : MergeOutput α :=
  mergeInplaceMidRange le A 0 n₁ n₂

/-- `mergeInplaceMidRange` always preserves the array size. -/
theorem mergeInplaceMidRange_size {α : Type u} (le : α → α → Bool)
    (A : Array α) (lo n₁ n₂ : ℕ) :
    (mergeInplaceMidRange le A lo n₁ n₂).arr.size = A.size := by
  unfold mergeInplaceMidRange
  by_cases h : 0 < n₁ ∧ 0 < n₂ ∧ lo + n₁ + n₂ ≤ A.size
  · rw [dite_eq_left h]
    dsimp only
    set cr := coRankSlice le A lo n₁ (lo + n₁) n₂ ((n₁ + n₂) / 2) (by omega) (by omega)
    set j := min cr.j n₁
    set k := min cr.k n₂
    by_cases hsum : j + k = (n₁ + n₂) / 2
    · rw [dite_eq_left hsum]
      dsimp only
      have hj_lt : j + k < n₁ + n₂ := by omega
      have hrem_lt : (n₁ - j) + (n₂ - k) < n₁ + n₂ := by omega
      rw [mergeInplaceMidRange_size, mergeInplaceMidRange_size, optimalRotateRange_size]
    · rw [dite_eq_right hsum]
      exact optimalRotateRange_size ..
  · rw [dite_eq_right h]
termination_by n₁ + n₂

/-- Exact recurrence `T(n) = T(⌊n/2⌋) + T(⌈n/2⌉) + (2 / log 2 * log(max n 1) + 5)` matching
Equation (2) (`main.tex`, lines 821–838) and upper-bounding `mergeInplaceMidRange.comps`. -/
noncomputable def mergeMidCompRec : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    mergeMidCompRec ((n + 2) / 2) + mergeMidCompRec ((n + 3) / 2) +
      mergeAkraG (2 / Real.log 2) 5 (n + 2)
termination_by n => n

/-- By Mathlib's Akra–Bazzi theorem (`akraBazzi_merge_balanced_isBigO`), `mergeMidCompRec` is
`O(n)` (`main.tex`, lines 830–841). -/
theorem mergeMidCompRec_isBigO :
    mergeMidCompRec =O[atTop] fun n : ℕ ↦ (n : ℝ) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine akraBazzi_merge_balanced_isBigO (c₁ := 2 / Real.log 2) (c₂ := 5)
    (by positivity) (by norm_num) (by simp [mergeMidCompRec]) (by simp [mergeMidCompRec]) ?_
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h3 : m + 2 + 1 = m + 3 := rfl
  rw [h3, mergeMidCompRec]
  push_cast
  rfl

private theorem mergeMidCompRec_nonneg (n : ℕ) : 0 ≤ mergeMidCompRec n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [mergeMidCompRec]
    | 1 => simp [mergeMidCompRec]
    | m + 2 =>
      rw [mergeMidCompRec]
      have h1 := ih ((m + 2) / 2) (by omega)
      have h2 := ih ((m + 3) / 2) (by omega)
      have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hg : 0 ≤ mergeAkraG (2 / Real.log 2) 5 (m + 2) :=
        mergeAkraG_nonneg (by positivity) (by norm_num) (m + 2)
      linarith

private theorem nat_log2_le_real_log_div {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hle : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hle
  exact (le_div_iff₀ hlog2).mpr hle

/-- Full specification of Repair A (`mergeInplaceMidRange`): exact equality to `List.merge`,
linear comparisons (`≤ 9 * N` AND `≤ mergeMidCompRec N` via Akra–Bazzi), `O(n log n)` moves
(`≤ N * Nat.clog 2 N`), and logarithmic recursion depth (`≤ Nat.clog 2 N`). -/
theorem mergeInplaceMidRange_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) :
    ∀ (N : ℕ) (A : Array α) (pre xs ys suf : List α),
      xs.length + ys.length = N →
      A.toList = pre ++ xs ++ ys ++ suf →
      xs.Pairwise (fun a b ↦ le a b = true) →
      ys.Pairwise (fun a b ↦ le a b = true) →
      let res := mergeInplaceMidRange le A pre.length xs.length ys.length
      res.arr.toList = pre ++ List.merge xs ys le ++ suf ∧
      (1 ≤ N → res.comps + 2 * Nat.log 2 N + 7 ≤ 9 * N) ∧
      (res.comps : ℝ) ≤ mergeMidCompRec N ∧
      res.moves ≤ N * Nat.clog 2 N ∧
      res.depth ≤ Nat.clog 2 N := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A pre xs ys suf hN hA hxs hys
    have hA_sz := array_size_of_split4 hA
    dsimp only
    unfold mergeInplaceMidRange
    by_cases hcond : 0 < xs.length ∧ 0 < ys.length ∧ pre.length + xs.length + ys.length ≤ A.size
    · rw [dite_eq_left hcond]
      dsimp only
      set i := (xs.length + ys.length) / 2
      have hsetup := coRankSlice_merge_setup hle A pre xs ys suf hA hxs hys i
        (by omega) (by omega) (by omega)
      dsimp only at hsetup
      set cr := coRankSlice le A pre.length xs.length (pre.length + xs.length) ys.length i
        (by omega) (by omega)
      set a₁ := xs.take cr.j; set a₂ := xs.drop cr.j
      set b₁ := ys.take cr.k; set b₂ := ys.drop cr.k
      obtain ⟨hj_le, hk_le, hsum_cr, hcr_comps, ha₁_len, ha₂_len, hb₁_len, hb₂_len,
          ha₁_pw, ha₂_pw, hb₁_pw, hb₂_pw, hA_blocks, hmerge_split⟩ := hsetup
      have hj_eq : min cr.j xs.length = cr.j := Nat.min_eq_left hj_le
      have hk_eq : min cr.k ys.length = cr.k := Nat.min_eq_left hk_le
      have hsum_guard : min cr.j xs.length + min cr.k ys.length = i := by omega
      rw [dite_eq_left hsum_guard]
      dsimp only
      set r := if min cr.k ys.length = 0 then 0 else xs.length - min cr.j xs.length
      have hr_eq : r = if b₁.length = 0 then 0 else a₂.length := by
        simp [r, hb₁_len, ha₂_len, hj_eq, hk_eq]
      have hrot_swap := optimalRotateRange_swap_blocks A (pre ++ a₁) a₂ b₁ (b₂ ++ suf)
        hA_blocks r hr_eq
      set rot := optimalRotateRange A (pre.length + min cr.j xs.length)
        ((xs.length - min cr.j xs.length) + min cr.k ys.length) r
      have hrot_list : rot.arr.toList = pre ++ a₁ ++ b₁ ++ (a₂ ++ b₂ ++ suf) := by
        have h := hrot_swap.1
        simp only [List.length_append, ha₁_len, ha₂_len, hb₁_len, List.append_assoc] at h ⊢
        simpa [rot, hj_eq, hk_eq] using h
      have hrot_moves : rot.moves ≤ N := by
        have h := hrot_swap.2
        simp only [ha₂_len, hb₁_len] at h
        have hm : rot.moves ≤ (xs.length - cr.j) + cr.k := by
          simpa [rot, hj_eq, hk_eq, List.length_append, ha₁_len, ha₂_len, hb₁_len] using h
        omega
      have hN2 : 2 ≤ N := by omega
      have hleft_ih := ih (N / 2) (by omega) rot.arr pre a₁ b₁ (a₂ ++ b₂ ++ suf)
        (by omega) hrot_list ha₁_pw hb₁_pw
      have hleft_eq :
          mergeInplaceMidRange le rot.arr pre.length (min cr.j xs.length) (min cr.k ys.length) =
          mergeInplaceMidRange le rot.arr pre.length a₁.length b₁.length := by
        rw [hj_eq, hk_eq, ha₁_len, hb₁_len]
      set left := mergeInplaceMidRange le rot.arr pre.length
        (min cr.j xs.length) (min cr.k ys.length)
      have hleft_list : left.arr.toList = (pre ++ List.merge a₁ b₁ le) ++ a₂ ++ b₂ ++ suf := by
        have h := hleft_ih.1; rw [← hleft_eq] at h; simpa [List.append_assoc] using h
      have hmL_len : (List.merge a₁ b₁ le).length = i := by
        rw [(List.merge_perm_append le).length_eq, List.length_append, ha₁_len, hb₁_len, hsum_cr]
      have hright_ih := ih ((N + 1) / 2) (by omega) left.arr (pre ++ List.merge a₁ b₁ le) a₂ b₂ suf
        (by omega) hleft_list ha₂_pw hb₂_pw
      have hright_eq :
          mergeInplaceMidRange le left.arr (pre.length + i)
            (xs.length - min cr.j xs.length) (ys.length - min cr.k ys.length) =
          mergeInplaceMidRange le left.arr (pre ++ List.merge a₁ b₁ le).length
            a₂.length b₂.length := by
        rw [List.length_append, hmL_len, hj_eq, hk_eq, ha₂_len, hb₂_len]
      set right := mergeInplaceMidRange le left.arr (pre.length + i)
        (xs.length - min cr.j xs.length) (ys.length - min cr.k ys.length)
      have hright_list :
          right.arr.toList = pre ++ (List.merge a₁ b₁ le ++ List.merge a₂ b₂ le) ++ suf := by
        have h := hright_ih.1; rw [← hright_eq] at h; simpa [List.append_assoc] using h
      have hmin_le : min xs.length ys.length ≤ N / 2 := by omega
      have hlog_min_le : Nat.log 2 (min xs.length ys.length) ≤ Nat.log 2 (N / 2) :=
        Nat.log_mono_right hmin_le
      have hpot := linear_comp_potential_step (a := N / 2) (b := (N + 1) / 2)
        (by omega) (by omega)
      have hsum_halves : N / 2 + (N + 1) / 2 = N := by omega
      have hmin_halves : min (N / 2) ((N + 1) / 2) = N / 2 := Nat.min_eq_left (by omega)
      rw [hsum_halves, hmin_halves] at hpot
      have hlc : left.comps + 2 * Nat.log 2 (N / 2) + 7 ≤ 9 * (N / 2) := by
        rw [hleft_eq]; exact hleft_ih.2.1 (by omega)
      have hrc : right.comps + 2 * Nat.log 2 ((N + 1) / 2) + 7 ≤ 9 * ((N + 1) / 2) := by
        rw [hright_eq]; exact hright_ih.2.1 (by omega)
      have hlcR : (left.comps : ℝ) ≤ mergeMidCompRec (N / 2) := by
        rw [hleft_eq]; exact hleft_ih.2.2.1
      have hrcR : (right.comps : ℝ) ≤ mergeMidCompRec ((N + 1) / 2) := by
        rw [hright_eq]; exact hright_ih.2.2.1
      have hcrR : (cr.comps : ℝ) ≤ mergeAkraG (2 / Real.log 2) 5 N := by
        have hcr_cast : (cr.comps : ℝ) ≤ 2 * (Nat.log 2 (min xs.length ys.length) : ℝ) + 5 := by
          exact_mod_cast hcr_comps
        have hlog_N : Nat.log 2 (min xs.length ys.length) ≤ Nat.log 2 N :=
          Nat.log_mono_right (by omega)
        have hlog_NR : (Nat.log 2 (min xs.length ys.length) : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
          le_trans (by exact_mod_cast hlog_N) (nat_log2_le_real_log_div (by omega))
        rw [mergeAkraG_eq_of_one_le (by exact_mod_cast (by omega : 1 ≤ N))]
        have hdiv : 2 / Real.log 2 * Real.log (N : ℝ) = 2 * (Real.log (N : ℝ) / Real.log 2) := by
          ring
        linarith
      have hrecN : mergeMidCompRec N =
          mergeMidCompRec (N / 2) + mergeMidCompRec ((N + 1) / 2) +
            mergeAkraG (2 / Real.log 2) 5 N := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN2
        have h3 : m + 2 + 1 = m + 3 := rfl
        rw [h3, mergeMidCompRec]
        push_cast
        rfl
      have hclog_floor := nat_clog2_floor_half_add_one_le hN2
      have hclog_ceil := nat_clog2_ceil_half_add_one_le hN2
      have hlm : left.moves ≤ N / 2 * Nat.clog 2 (N / 2) := by
        rw [hleft_eq]; exact hleft_ih.2.2.2.1
      have hrm : right.moves ≤ (N + 1) / 2 * Nat.clog 2 ((N + 1) / 2) := by
        rw [hright_eq]; exact hright_ih.2.2.2.1
      have hmoves_bound : rot.moves + left.moves + right.moves ≤ N * Nat.clog 2 N := by
        have h1 : N / 2 * Nat.clog 2 (N / 2) + N / 2 ≤ N / 2 * Nat.clog 2 N := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left (N / 2) hclog_floor
        have h2 : (N + 1) / 2 * Nat.clog 2 ((N + 1) / 2) + (N + 1) / 2 ≤
            (N + 1) / 2 * Nat.clog 2 N := by
          simpa [Nat.mul_add] using Nat.mul_le_mul_left ((N + 1) / 2) hclog_ceil
        have h3 : N / 2 * Nat.clog 2 N + (N + 1) / 2 * Nat.clog 2 N = N * Nat.clog 2 N := by
          rw [← Nat.add_mul, hsum_halves]
        omega
      have hld : left.depth ≤ Nat.clog 2 (N / 2) := by
        rw [hleft_eq]; exact hleft_ih.2.2.2.2
      have hrd : right.depth ≤ Nat.clog 2 ((N + 1) / 2) := by
        rw [hright_eq]; exact hright_ih.2.2.2.2
      refine ⟨?_, ?_, ?_, hmoves_bound, ?_⟩
      · rw [hright_list, ← hmerge_split]
      · intro _
        linarith only [hcr_comps, hlog_min_le, hpot, hlc, hrc, hsum_halves]
      · rw [hrecN]
        push_cast
        linarith only [hlcR, hrcR, hcrR]
      · rcases le_total left.depth right.depth with hlr | hrl
        · rw [max_eq_right hlr]; omega
        · rw [max_eq_left hrl]; omega
    · rw [dite_eq_right hcond]
      have hzero : xs.length = 0 ∨ ys.length = 0 := by omega
      refine ⟨?_, ?_, ?_, by dsimp; omega, by dsimp; omega⟩
      · rcases hzero with hx | hy
        · have hx' : xs = [] := List.eq_nil_of_length_eq_zero hx
          subst hx'; simpa using hA
        · have hy' : ys = [] := List.eq_nil_of_length_eq_zero hy
          subst hy'; simpa using hA
      · intro hN1
        have hlt : Nat.log 2 N < N := Nat.log_lt_self 2 (by omega)
        change 0 + 2 * Nat.log 2 N + 7 ≤ 9 * N
        omega
      · dsimp only
        rw [Nat.cast_zero]
        exact mergeMidCompRec_nonneg N

/-- Top-level specification of Repair A (`mergeInplaceMid`): exact stability, linear `O(n)`
comparisons (explicit `≤ 9 * n` and Akra–Bazzi `≤ mergeMidCompRec n`), `O(n log n)` moves,
and `≤ Nat.clog 2 n` (`O(log n)`) recursion depth. -/
theorem mergeInplaceMid_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) {A : Array α} {xs ys : List α}
    (hA : A.toList = xs ++ ys)
    (hxs : xs.Pairwise (fun a b ↦ le a b = true))
    (hys : ys.Pairwise (fun a b ↦ le a b = true)) :
    let res := mergeInplaceMid le A xs.length ys.length
    res.arr.toList = List.merge xs ys le ∧
    IsStableSort le (xs ++ ys) res.arr.toList ∧
    res.comps ≤ 9 * (xs.length + ys.length) ∧
    (res.comps : ℝ) ≤ mergeMidCompRec (xs.length + ys.length) ∧
    res.moves ≤ (xs.length + ys.length) * Nat.clog 2 (xs.length + ys.length) ∧
    res.depth ≤ Nat.clog 2 (xs.length + ys.length) := by
  have hspec := mergeInplaceMidRange_spec hle (xs.length + ys.length) A [] xs ys []
    rfl (by simpa using hA) hxs hys
  dsimp only [mergeInplaceMid] at hspec ⊢
  refine ⟨by simpa using hspec.1, ?_, ?_, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2⟩
  · rw [show (mergeInplaceMidRange le A 0 xs.length ys.length).arr.toList =
        List.merge xs ys le by simpa using hspec.1]
    exact hle.isStableSort_merge hxs hys
  · rcases Nat.eq_zero_or_pos (xs.length + ys.length) with h0 | hpos
    · have hxs0 : xs.length = 0 := by omega
      have hys0 : ys.length = 0 := by omega
      rw [hxs0, hys0]
      unfold mergeInplaceMidRange
      simp
    · have h1 := hspec.2.1 hpos
      change (mergeInplaceMidRange le A 0 xs.length ys.length).comps ≤ _
      have h1' : (mergeInplaceMidRange le A 0 xs.length ys.length).comps +
          2 * Nat.log 2 (xs.length + ys.length) + 7 ≤ 9 * (xs.length + ys.length) := h1
      omega

/-- Repair A (`mergeInplaceMid`) satisfies Definition 1 (`def:inplace`, `IsInPlace`) with
`c = 1` (`O(log n)` stack space). -/
theorem mergeInplaceMid_depth_isInPlace :
    IsInPlace (fun n ↦ Nat.clog 2 n) :=
  isInPlace_of_le_clog (C := 1) (fun n ↦ by omega)

/-! ### Part 3: Repair B — Smaller-Half-First Tail-Call Elimination on Verbatim `i = n₁` -/

/-- Repair B (`mergeInplaceTailRecRange`): keeps verbatim Algorithm 4's split `i = n₁` and
rotation `optimalRotateRange A (lo + j) ((n₁ - j) + k) k`, but recurses on the smaller
subproblem (`n₁ ≤ n₂` vs. `n₂ < n₁`) and tail-calls (loops) on the larger subproblem,
yielding `O(log n)` stack depth while performing identical co-ranking and rotation work. -/
def mergeInplaceTailRecRange {α : Type u} (le : α → α → Bool)
    (A : Array α) (lo n₁ n₂ : ℕ) : MergeOutput α :=
  if h : 0 < n₁ ∧ 0 < n₂ ∧ lo + n₁ + n₂ ≤ A.size then
    let cr := coRankSlice le A lo n₁ (lo + n₁) n₂ n₁ (by omega) (by omega)
    let j := min cr.j n₁
    let k := min cr.k n₂
    let rot := optimalRotateRange A (lo + j) ((n₁ - j) + k) k
    if n₁ ≤ n₂ then
      let left := mergeInplaceTailRecRange le rot.arr lo j (n₁ - j)
      let right := mergeInplaceTailRecRange le left.arr (lo + n₁) k (n₂ - k)
      ⟨right.arr, cr.comps + left.comps + right.comps,
        rot.moves + left.moves + right.moves, max (1 + left.depth) right.depth⟩
    else
      let right := mergeInplaceTailRecRange le rot.arr (lo + n₁) k (n₂ - k)
      let left := mergeInplaceTailRecRange le right.arr lo j (n₁ - j)
      ⟨left.arr, cr.comps + left.comps + right.comps,
        rot.moves + left.moves + right.moves, max (1 + right.depth) left.depth⟩
  else
    ⟨A, 0, 0, 0⟩
termination_by n₁ + n₂
decreasing_by
  · omega
  · omega
  · omega
  · omega

/-- Top-level Repair B in-place merge (`mergeInplaceTailRec`). -/
def mergeInplaceTailRec {α : Type u} (le : α → α → Bool)
    (A : Array α) (n₁ n₂ : ℕ) : MergeOutput α :=
  mergeInplaceTailRecRange le A 0 n₁ n₂

/-- Full specification of Repair B (`mergeInplaceTailRecRange`): exact equality to `List.merge`,
`O(n)` comparisons (`≤ 9 * N`), `O(n log n)` moves (`≤ 2 * N * Nat.log 2 N`), and logarithmic
stack depth (`≤ Nat.log 2 N + 1`). -/
theorem mergeInplaceTailRecRange_spec {α : Type u} {le : α → α → Bool}
    (hle : IsTotalPreorder le) :
    ∀ (N : ℕ) (A : Array α) (pre xs ys suf : List α),
      xs.length + ys.length = N →
      A.toList = pre ++ xs ++ ys ++ suf →
      xs.Pairwise (fun a b ↦ le a b = true) →
      ys.Pairwise (fun a b ↦ le a b = true) →
      let res := mergeInplaceTailRecRange le A pre.length xs.length ys.length
      res.arr.toList = pre ++ List.merge xs ys le ++ suf ∧
      (1 ≤ N → res.comps + 2 * Nat.log 2 N + 7 ≤ 9 * N) ∧
      res.moves ≤ 2 * N * Nat.log 2 N ∧
      res.depth ≤ Nat.log 2 N + 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A pre xs ys suf hN hA hxs hys
    have hA_sz := array_size_of_split4 hA
    dsimp only
    unfold mergeInplaceTailRecRange
    by_cases hcond : 0 < xs.length ∧ 0 < ys.length ∧ pre.length + xs.length + ys.length ≤ A.size
    · rw [dite_eq_left hcond]
      dsimp only
      have hsetup := coRankSlice_merge_setup hle A pre xs ys suf hA hxs hys xs.length (by omega)
        (by omega) (by omega)
      dsimp only at hsetup
      set cr := coRankSlice le A pre.length xs.length (pre.length + xs.length) ys.length xs.length
        (by omega) (by omega)
      set a₁ := xs.take cr.j; set a₂ := xs.drop cr.j
      set b₁ := ys.take cr.k; set b₂ := ys.drop cr.k
      obtain ⟨hj_le, hk_le, hsum, hcr_comps, ha₁_len, ha₂_len, hb₁_len, hb₂_len,
          ha₁_pw, ha₂_pw, hb₁_pw, hb₂_pw, hA_blocks, hmerge_split⟩ := hsetup
      have hj_eq : min cr.j xs.length = cr.j := Nat.min_eq_left hj_le
      have hk_eq : min cr.k ys.length = cr.k := Nat.min_eq_left hk_le
      have hr_eq : cr.k = if b₁.length = 0 then 0 else a₂.length := by
        rw [hb₁_len, ha₂_len]; split_ifs <;> omega
      have hrot_swap := optimalRotateRange_swap_blocks A (pre ++ a₁) a₂ b₁ (b₂ ++ suf)
        hA_blocks cr.k hr_eq
      set rot := optimalRotateRange A (pre.length + min cr.j xs.length)
        ((xs.length - min cr.j xs.length) + min cr.k ys.length) (min cr.k ys.length)
      have hrot_list : rot.arr.toList = pre ++ a₁ ++ b₁ ++ (a₂ ++ b₂ ++ suf) := by
        have h := hrot_swap.1
        simp only [List.length_append, ha₁_len, ha₂_len, hb₁_len, List.append_assoc] at h ⊢
        simpa [rot, hj_eq, hk_eq] using h
      have hrot_moves : rot.moves ≤ 2 * min xs.length ys.length := by
        have h := hrot_swap.2
        simp only [ha₂_len, hb₁_len] at h
        have hm : rot.moves ≤ (xs.length - cr.j) + cr.k := by
          simpa [rot, hj_eq, hk_eq, List.length_append, ha₁_len, ha₂_len, hb₁_len] using h
        omega
      have hpot := linear_comp_potential_step (a := xs.length) (b := ys.length)
        (by omega) (by omega)
      have hmpot := move_potential_step (a := xs.length) (b := ys.length)
        (by omega) (by omega)
      by_cases hle_sz : xs.length ≤ ys.length
      · simp only [hle_sz, ↓reduceIte]
        have hleft_ih := ih xs.length (by omega) rot.arr pre a₁ b₁ (a₂ ++ b₂ ++ suf)
          (by omega) hrot_list ha₁_pw hb₁_pw
        have hleft_eq :
            mergeInplaceTailRecRange le rot.arr pre.length (min cr.j xs.length)
              (xs.length - min cr.j xs.length) =
            mergeInplaceTailRecRange le rot.arr pre.length a₁.length b₁.length := by
          rw [hj_eq, ha₁_len, hb₁_len, Nat.sub_eq_of_eq_add' hsum.symm]
        set left := mergeInplaceTailRecRange le rot.arr pre.length (min cr.j xs.length)
          (xs.length - min cr.j xs.length)
        have hleft_list : left.arr.toList = (pre ++ List.merge a₁ b₁ le) ++ a₂ ++ b₂ ++ suf := by
          have h := hleft_ih.1; rw [← hleft_eq] at h; simpa [List.append_assoc] using h
        have hmL_len : (List.merge a₁ b₁ le).length = xs.length := by
          rw [(List.merge_perm_append le).length_eq, List.length_append, ha₁_len, hb₁_len, hsum]
        have hright_ih := ih ys.length (by omega) left.arr (pre ++ List.merge a₁ b₁ le) a₂ b₂ suf
          (by omega) hleft_list ha₂_pw hb₂_pw
        have hright_eq :
            mergeInplaceTailRecRange le left.arr (pre.length + xs.length) (min cr.k ys.length)
              (ys.length - min cr.k ys.length) =
            mergeInplaceTailRecRange le left.arr (pre ++ List.merge a₁ b₁ le).length
              a₂.length b₂.length := by
          rw [List.length_append, hmL_len, hk_eq, ha₂_len, hb₂_len,
            Nat.sub_eq_of_eq_add' hsum.symm]
        set right := mergeInplaceTailRecRange le left.arr (pre.length + xs.length)
          (min cr.k ys.length) (ys.length - min cr.k ys.length)
        have hright_list :
            right.arr.toList = pre ++ (List.merge a₁ b₁ le ++ List.merge a₂ b₂ le) ++ suf := by
          have h := hright_ih.1; rw [← hright_eq] at h; simpa [List.append_assoc] using h
        have hlc : left.comps + 2 * Nat.log 2 xs.length + 7 ≤ 9 * xs.length := by
          rw [hleft_eq]; exact hleft_ih.2.1 (by omega)
        have hrc : right.comps + 2 * Nat.log 2 ys.length + 7 ≤ 9 * ys.length := by
          rw [hright_eq]; exact hright_ih.2.1 (by omega)
        have hlm : left.moves ≤ 2 * xs.length * Nat.log 2 xs.length := by
          rw [hleft_eq]; exact hleft_ih.2.2.1
        have hrm : right.moves ≤ 2 * ys.length * Nat.log 2 ys.length := by
          rw [hright_eq]; exact hright_ih.2.2.1
        have hld : left.depth ≤ Nat.log 2 xs.length + 1 := by
          rw [hleft_eq]; exact hleft_ih.2.2.2
        have hrd : right.depth ≤ Nat.log 2 ys.length + 1 := by
          rw [hright_eq]; exact hright_ih.2.2.2
        have hlog_small : Nat.log 2 xs.length + 1 ≤ Nat.log 2 N := by
          calc Nat.log 2 xs.length + 1
              = Nat.log 2 (xs.length * 2) := (Nat.log_mul_base (by omega) (by omega)).symm
            _ ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
        have hlog_big : Nat.log 2 ys.length ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
        refine ⟨by rw [hright_list, ← hmerge_split], ?_, ?_, ?_⟩
        · intro _
          rw [← hN]; linarith only [hcr_comps, hpot, hlc, hrc]
        · rw [← hN]; linarith only [hrot_moves, hmpot, hlm, hrm]
        · exact max_le (by omega) (by omega)
      · simp only [hle_sz, ↓reduceIte]
        have hrot_listR : rot.arr.toList = (pre ++ a₁ ++ b₁) ++ a₂ ++ b₂ ++ suf := by
          simpa [List.append_assoc] using hrot_list
        have hpreR_len : (pre ++ a₁ ++ b₁).length = pre.length + xs.length := by
          simp [List.length_append, ha₁_len, hb₁_len]; omega
        have hright_ih := ih ys.length (by omega) rot.arr (pre ++ a₁ ++ b₁) a₂ b₂ suf
          (by omega) hrot_listR ha₂_pw hb₂_pw
        have hright_eq :
            mergeInplaceTailRecRange le rot.arr (pre.length + xs.length) (min cr.k ys.length)
              (ys.length - min cr.k ys.length) =
            mergeInplaceTailRecRange le rot.arr (pre ++ a₁ ++ b₁).length a₂.length b₂.length := by
          rw [hpreR_len, hk_eq, ha₂_len, hb₂_len, Nat.sub_eq_of_eq_add' hsum.symm]
        set right := mergeInplaceTailRecRange le rot.arr (pre.length + xs.length)
          (min cr.k ys.length) (ys.length - min cr.k ys.length)
        have hright_list :
            right.arr.toList = pre ++ a₁ ++ b₁ ++ (List.merge a₂ b₂ le ++ suf) := by
          have h := hright_ih.1; rw [← hright_eq] at h; simpa [List.append_assoc] using h
        have hleft_ih := ih xs.length (by omega) right.arr pre a₁ b₁ (List.merge a₂ b₂ le ++ suf)
          (by omega) hright_list ha₁_pw hb₁_pw
        have hleft_eq :
            mergeInplaceTailRecRange le right.arr pre.length (min cr.j xs.length)
              (xs.length - min cr.j xs.length) =
            mergeInplaceTailRecRange le right.arr pre.length a₁.length b₁.length := by
          rw [hj_eq, ha₁_len, hb₁_len, Nat.sub_eq_of_eq_add' hsum.symm]
        set left := mergeInplaceTailRecRange le right.arr pre.length (min cr.j xs.length)
          (xs.length - min cr.j xs.length)
        have hleft_list :
            left.arr.toList = pre ++ (List.merge a₁ b₁ le ++ List.merge a₂ b₂ le) ++ suf := by
          have h := hleft_ih.1; rw [← hleft_eq] at h; simpa [List.append_assoc] using h
        have hlc : left.comps + 2 * Nat.log 2 xs.length + 7 ≤ 9 * xs.length := by
          rw [hleft_eq]; exact hleft_ih.2.1 (by omega)
        have hrc : right.comps + 2 * Nat.log 2 ys.length + 7 ≤ 9 * ys.length := by
          rw [hright_eq]; exact hright_ih.2.1 (by omega)
        have hlm : left.moves ≤ 2 * xs.length * Nat.log 2 xs.length := by
          rw [hleft_eq]; exact hleft_ih.2.2.1
        have hrm : right.moves ≤ 2 * ys.length * Nat.log 2 ys.length := by
          rw [hright_eq]; exact hright_ih.2.2.1
        have hld : left.depth ≤ Nat.log 2 xs.length + 1 := by
          rw [hleft_eq]; exact hleft_ih.2.2.2
        have hrd : right.depth ≤ Nat.log 2 ys.length + 1 := by
          rw [hright_eq]; exact hright_ih.2.2.2
        have hlog_small : Nat.log 2 ys.length + 1 ≤ Nat.log 2 N := by
          calc Nat.log 2 ys.length + 1
              = Nat.log 2 (ys.length * 2) := (Nat.log_mul_base (by omega) (by omega)).symm
            _ ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
        have hlog_big : Nat.log 2 xs.length ≤ Nat.log 2 N := Nat.log_mono_right (by omega)
        refine ⟨by rw [hleft_list, ← hmerge_split], ?_, ?_, ?_⟩
        · intro _
          rw [← hN]; linarith only [hcr_comps, hpot, hlc, hrc]
        · rw [← hN]; linarith only [hrot_moves, hmpot, hlm, hrm]
        · exact max_le (by omega) (by omega)
    · rw [dite_eq_right hcond]
      have hzero : xs.length = 0 ∨ ys.length = 0 := by omega
      refine ⟨?_, ?_, by dsimp; omega, by dsimp; omega⟩
      · rcases hzero with hx | hy
        · have hx' : xs = [] := List.eq_nil_of_length_eq_zero hx
          subst hx'; simpa using hA
        · have hy' : ys = [] := List.eq_nil_of_length_eq_zero hy
          subst hy'; simpa using hA
      · intro hN1
        have hlt : Nat.log 2 N < N := Nat.log_lt_self 2 (by omega)
        change 0 + 2 * Nat.log 2 N + 7 ≤ 9 * N
        omega

/-- Repair B (`mergeInplaceTailRec`) is in-place per Definition 1 (`c = 1`), using at most
`Nat.log 2 n + 1` stack frames. -/
theorem mergeInplaceTailRec_depth_isInPlace :
    IsInPlace (fun n ↦ Nat.log 2 n + 1) :=
  isInPlace_of_le_clog (C := 1) (fun n ↦ by have := Nat.log_le_clog 2 n; omega)

/-! ### Part 4: Query-Model In-Place Merge (`Cslib.Query.FreeM (LEQuery α)`) -/

/-- Query-model Repair A in-place merge over `Cslib.Query.FreeM (LEQuery α)`. -/
def mergeInplaceMidRangeQ {α : Type} (A : Array α) (lo n₁ n₂ : ℕ) :
    FreeM (LEQuery α) (Array α) :=
  if h : 0 < n₁ ∧ 0 < n₂ ∧ lo + n₁ + n₂ ≤ A.size then do
    let i := (n₁ + n₂) / 2
    let jk ← coRankFnQ
      (fun t : Fin n₁ ↦ A[lo + t.1]'(by omega))
      (fun t : Fin n₂ ↦ A[lo + n₁ + t.1]'(by omega)) i
    let j := min jk.1 n₁
    let k := min jk.2 n₂
    let r := if k = 0 then 0 else n₁ - j
    let rot := optimalRotateRange A (lo + j) ((n₁ - j) + k) r
    if _hsum : j + k = i then do
      let arrL ← mergeInplaceMidRangeQ rot.arr lo j k
      mergeInplaceMidRangeQ arrL (lo + i) (n₁ - j) (n₂ - k)
    else
      pure rot.arr
  else
    pure A
termination_by n₁ + n₂
decreasing_by
  · omega
  · omega

/-- Query-model `mergeInplaceMidRangeQ` agrees identically with `mergeInplaceMidRange` in
both evaluated array and exact number of comparison queries. -/
theorem mergeInplaceMidRangeQ_eval_and_count {α : Type}
    (oracle : {ι : Type} → LEQuery α ι → ι) (A : Array α) (lo n₁ n₂ : ℕ) :
    let le : α → α → Bool := fun a b ↦ oracle (.le a b)
    let res := mergeInplaceMidRange le A lo n₁ n₂
    (mergeInplaceMidRangeQ A lo n₁ n₂).eval oracle = res.arr ∧
    (mergeInplaceMidRangeQ A lo n₁ n₂).countQueries oracle = res.comps := by
  dsimp only
  unfold mergeInplaceMidRangeQ mergeInplaceMidRange
  by_cases h : 0 < n₁ ∧ 0 < n₂ ∧ lo + n₁ + n₂ ≤ A.size
  · rw [dite_eq_left h, dite_eq_left h]
    dsimp only
    rw [coRankSlice_eq_coRankFn]
    simp only [FreeM.eval_bind, FreeM.countQueries_bind]
    have hcr := coRankFnQ_eval_and_count oracle
      (fun t : Fin n₁ ↦ A[lo + t.1]'(by omega))
      (fun t : Fin n₂ ↦ A[lo + n₁ + t.1]'(by omega)) ((n₁ + n₂) / 2)
    dsimp only at hcr
    rw [hcr.1, hcr.2]
    set cr := coRankFn (fun a b ↦ oracle (.le a b))
      (fun t : Fin n₁ ↦ A[lo + t.1]'(by omega))
      (fun t : Fin n₂ ↦ A[lo + n₁ + t.1]'(by omega)) ((n₁ + n₂) / 2)
    by_cases hsum : min cr.j n₁ + min cr.k n₂ = (n₁ + n₂) / 2
    · rw [dite_eq_left hsum, dite_eq_left hsum]
      dsimp only
      simp only [FreeM.eval_bind, FreeM.countQueries_bind]
      set rot := optimalRotateRange A (lo + min cr.j n₁)
        ((n₁ - min cr.j n₁) + min cr.k n₂) (if min cr.k n₂ = 0 then 0 else n₁ - min cr.j n₁)
      have hL := mergeInplaceMidRangeQ_eval_and_count oracle rot.arr lo (min cr.j n₁) (min cr.k n₂)
      dsimp only at hL
      rw [hL.1, hL.2]
      have hR := mergeInplaceMidRangeQ_eval_and_count oracle
        (mergeInplaceMidRange (fun a b ↦ oracle (.le a b)) rot.arr lo
          (min cr.j n₁) (min cr.k n₂)).arr
        (lo + (n₁ + n₂) / 2) (n₁ - min cr.j n₁) (n₂ - min cr.k n₂)
      dsimp only at hR
      rw [hR.1, hR.2]
      exact ⟨rfl, by omega⟩
    · rw [dite_eq_right hsum, dite_eq_right hsum]
      simp [FreeM.eval_pure, FreeM.countQueries_pure]
  · rw [dite_eq_right h, dite_eq_right h]
    simp [FreeM.eval_pure, FreeM.countQueries_pure]
termination_by n₁ + n₂
decreasing_by
  · dsimp only [cr] at *; omega
  · dsimp only [cr] at *; omega

/-- Unconditional permutation and `O(n)` comparison-count guarantees for `mergeInplaceMidRange`
under **any** boolean comparator `le` (no total-preorder or sortedness assumptions). -/
theorem mergeInplaceMidRange_unconditional {α : Type u} (le : α → α → Bool) :
    ∀ (N : ℕ) (A : Array α) (lo n₁ n₂ : ℕ),
      n₁ + n₂ = N →
      let res := mergeInplaceMidRange le A lo n₁ n₂
      res.arr.toList.Perm A.toList ∧
      (1 ≤ N → res.comps + 2 * Nat.log 2 N + 7 ≤ 9 * N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A lo n₁ n₂ hN
    dsimp only
    unfold mergeInplaceMidRange
    by_cases hcond : 0 < n₁ ∧ 0 < n₂ ∧ lo + n₁ + n₂ ≤ A.size
    · rw [dite_eq_left hcond]
      dsimp only
      set i := (n₁ + n₂) / 2
      set cr := coRankSlice le A lo n₁ (lo + n₁) n₂ i (by omega) (by omega)
      have hcr_u := coRankSlice_unconditional le A lo n₁ (lo + n₁) n₂ i
        (by omega) (by omega) (by omega)
      dsimp only at hcr_u
      have hj_le : cr.j ≤ n₁ := hcr_u.1
      have hk_le : cr.k ≤ n₂ := hcr_u.2.1
      have hjk_sum : cr.j + cr.k = i := hcr_u.2.2.1
      have hcr_comps : cr.comps ≤ 2 * Nat.log 2 (min n₁ n₂) + 5 := hcr_u.2.2.2
      have hsum_guard : min cr.j n₁ + min cr.k n₂ = i := by omega
      rw [dite_eq_left hsum_guard]
      dsimp only
      set j := min cr.j n₁
      set k := min cr.k n₂
      set r := if k = 0 then 0 else n₁ - j
      set rot := optimalRotateRange A (lo + j) ((n₁ - j) + k) r
      have hrot_perm : rot.arr.toList.Perm A.toList :=
        optimalRotateRange_swap_perm A (lo + j) (n₁ - j) k (by omega) r rfl
      have hleft_ih := ih (N / 2) (by omega) rot.arr lo j k (by omega)
      set left := mergeInplaceMidRange le rot.arr lo j k
      have hright_ih := ih ((N + 1) / 2) (by omega) left.arr (lo + i) (n₁ - j) (n₂ - k)
        (by omega)
      set right := mergeInplaceMidRange le left.arr (lo + i) (n₁ - j) (n₂ - k)
      refine ⟨hright_ih.1.trans (hleft_ih.1.trans hrot_perm), ?_⟩
      intro _
      have hlc : left.comps + 2 * Nat.log 2 (N / 2) + 7 ≤ 9 * (N / 2) :=
        hleft_ih.2 (by omega)
      have hrc : right.comps + 2 * Nat.log 2 ((N + 1) / 2) + 7 ≤ 9 * ((N + 1) / 2) :=
        hright_ih.2 (by omega)
      have hmin_le : min n₁ n₂ ≤ N / 2 := by omega
      have hlog_min : Nat.log 2 (min n₁ n₂) ≤ Nat.log 2 (N / 2) :=
        Nat.log_mono_right hmin_le
      have hpot := linear_comp_potential_step (a := N / 2) (b := (N + 1) / 2)
        (by omega) (by omega)
      have hsum_halves : N / 2 + (N + 1) / 2 = N := by omega
      have hmin_halves : min (N / 2) ((N + 1) / 2) = N / 2 := Nat.min_eq_left (by omega)
      rw [hsum_halves, hmin_halves] at hpot
      linarith only [hcr_comps, hlog_min, hpot, hlc, hrc, hsum_halves]
    · rw [dite_eq_right hcond]
      refine ⟨List.Perm.refl _, fun hN1 ↦ ?_⟩
      have hlt : Nat.log 2 N < N := Nat.log_lt_self 2 (by omega)
      change 0 + 2 * Nat.log 2 N + 7 ≤ 9 * N
      omega

end Papers.arxiv_2509_24540
