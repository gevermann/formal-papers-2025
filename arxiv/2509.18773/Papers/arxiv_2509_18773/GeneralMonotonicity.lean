/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enide Andrade, Geir Dahl, "Doubly
   Stochastic Matrices and Modified Laplacian Matrices of Graphs", arXiv:2509.18773 (v1),
   https://arxiv.org/abs/2509.18773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2509_18773.Basic

/-!
# Monotonicity of Modified-Laplacian Doubly Stochastic Matrices on Trees and Connected Graphs

General monotonicity properties and diagonal bounds for $B_G = (L_G + I)^{-1}$
(`doublyStochMatrix`) and $(\tilde{L}_G^h)^{-1} = (I + h L_G)^{-1}$
(`shiftedDoublyStochMatrix` for $h > 0$), formalizing Section 3 (Lemma 3.1, Theorem 3.2,
Corollary 3.3, Theorem 3.4) and Section 5 (bullets 1–4) of Enide Andrade and Geir Dahl,
*Doubly Stochastic Matrices and Modified Laplacian Matrices of Graphs* (`arXiv:2509.18773v1`).

## Main declarations

- **Lemma 3.1 / Sec. 5.1**: `isPendant_shiftedDoublyStochMatrix_adj_eq`,
  `isPendant_doublyStochMatrix_adj_eq`.
- **Theorem 3.2 / Sec. 5.2**: `isTree_isChild_shiftedDoublyStochMatrix_ge_of_children`,
  `isTree_isChild_two_mul_doublyStochMatrix_le_of_children`,
  `isTree_isChild_shiftedDoublyStochMatrix_ge`, `isTree_isChild_two_mul_doublyStochMatrix_le`,
  `isTree_shiftedDoublyStochMatrix_ge_along_path`, `isTree_two_mul_doublyStochMatrix_le_along_path`,
  `isTree_shiftedDoublyStochMatrix_along_pendant_path`,
  `isTree_doublyStochMatrix_along_pendant_path`,
  `isTree_pow_dist_mul_shiftedDoublyStochMatrix_le_diag`,
  `isTree_two_pow_dist_mul_doublyStochMatrix_le_diag`.
- **Corollary 3.3 / Sec. 5.3**: `isTree_shiftedDoublyStochMatrix_diag_ge_inv_sum`,
  `isTree_doublyStochMatrix_diag_ge_inv_sum`.
- **Theorem 3.4 / Sec. 5.4**: `connected_exists_strictMono_path_shiftedDoublyStochMatrix`,
  `connected_exists_strictMono_path_doublyStochMatrix`,
  `connected_shiftedDoublyStochMatrix_lt_diag_of_ne`,
  `connected_doublyStochMatrix_lt_diag_of_ne`.

## Source correspondence

- `DoublyStoch_ModLaplacianGraphs_V1.tex`:
  Lemma 3.1, Theorem 3.2, Corollary 3.3, Theorem 3.4, and Section 5 bullets 1–4 (lines 1527–1530).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_18773

open Finset SimpleGraph

/-! ### Pendant-vertex ratio identity -/

section Pendant

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `j` is a pendant vertex of `G` adjacent to `k`, then for `0 < h` and `i ≠ j`,
`G.shiftedDoublyStochMatrix h i k = ((1 + h) / h) * G.shiftedDoublyStochMatrix h i j`. -/
theorem isPendant_shiftedDoublyStochMatrix_adj_eq {h : ℝ} (hh : 0 < h) {i j k : V}
    (hj : G.IsPendant j) (hjk : G.Adj j k) (hij : i ≠ j) :
    G.shiftedDoublyStochMatrix h i k = ((1 + h) / h) * G.shiftedDoublyStochMatrix h i j := by
  have hlap := G.shiftedDoublyStochMatrix_laplace_eq hh i j
  have hdeg : (G.degree j : ℝ) = 1 := by exact_mod_cast G.isPendant_iff.mp hj
  rw [hdeg, hj.neighborFinset_eq_singleton hjk, sum_singleton] at hlap
  simp only [hij, ↓reduceIte] at hlap
  have hmul : h * G.shiftedDoublyStochMatrix h i k =
      (1 + h) * G.shiftedDoublyStochMatrix h i j := by linarith
  calc
    G.shiftedDoublyStochMatrix h i k
        = (h * G.shiftedDoublyStochMatrix h i k) / h := (mul_div_cancel_left₀ _ hh.ne').symm
    _ = ((1 + h) * G.shiftedDoublyStochMatrix h i j) / h := by rw [hmul]
    _ = ((1 + h) / h) * G.shiftedDoublyStochMatrix h i j := by ring

/-- If `j` is a pendant vertex of `G` adjacent to `k`, then for `i ≠ j`,
`G.doublyStochMatrix i k = 2 * G.doublyStochMatrix i j`. -/
theorem isPendant_doublyStochMatrix_adj_eq {i j k : V}
    (hj : G.IsPendant j) (hjk : G.Adj j k) (hij : i ≠ j) :
    G.doublyStochMatrix i k = 2 * G.doublyStochMatrix i j := by
  have h1 := isPendant_shiftedDoublyStochMatrix_adj_eq zero_lt_one hj hjk hij
  rw [shiftedDoublyStochMatrix_one] at h1
  linarith

end Pendant

/-! ### Tree monotonicity, path monotonicity, and diagonal lower bounds -/

section TreeCombinatorics

variable {V : Type*} {T : SimpleGraph V}

/-- Along any simple path `P : T.Walk i v` starting at `i` in a tree `T`, the `n`-th vertex has
root distance `n` for all `n ≤ P.length`. -/
private lemma dist_getVert_of_isPath (hT : T.IsTree) {i v : V} {P : T.Walk i v}
    (hP : P.IsPath) {n : ℕ} (hn : n ≤ P.length) :
    T.dist i (P.getVert n) = n := by
  have htake_path : (P.take n).IsPath := by
    rw [Walk.isPath_def, Walk.support_take]
    exact hP.support_nodup.take
  rw [← hT.uniquePath_length_eq_dist i (P.getVert n), ← hT.uniquePath_eq_of_isPath htake_path,
    Walk.take_length, Nat.min_eq_left hn]

/-- Consecutive vertices `P.getVert t` and `P.getVert (t + 1)` (`t < P.length`) along any simple
path `P : T.Walk i v` in a tree `T` form a parent-child pair relative to root `i`. -/
private lemma isChild_getVert_of_isPath (hT : T.IsTree) {i v : V} {P : T.Walk i v}
    (hP : P.IsPath) {t : ℕ} (ht : t < P.length) :
    hT.IsChild i (P.getVert t) (P.getVert (t + 1)) := by
  rw [hT.isChild_iff_adj_and_dist_eq, dist_getVert_of_isPath hT hP ht.le,
    dist_getVert_of_isPath hT hP (Nat.add_one_le_iff.mpr ht)]
  exact ⟨P.adj_getVert_succ ht, rfl⟩

/-- In a rooted tree `(T, i)`, the parent `p` of `k` does not belong to `hT.childrenFinset i k`. -/
private lemma parent_notMem_childrenFinset [Fintype V] [DecidableRel T.Adj]
    {hT : T.IsTree} {i p k : V} (hp : hT.IsChild i p k) :
    p ∉ hT.childrenFinset i k := by
  rw [IsTree.mem_childrenFinset_iff]
  exact fun hkp ↦ hp.ne (hT.isAncestor_antisymm hp.isAncestor hkp.isAncestor)

end TreeCombinatorics

section TreeMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

/-- In a rooted tree `(T, i)`, the neighbor finset of a child `k` of `p` decomposes as the parent
`p` together with the rooted children `hT.childrenFinset i k`. -/
private lemma neighborFinset_eq_insert_childrenFinset {hT : T.IsTree} {i p k : V}
    (hp : hT.IsChild i p k) :
    T.neighborFinset k = insert p (hT.childrenFinset i k) := by
  ext u
  simp only [mem_neighborFinset, mem_insert, IsTree.mem_childrenFinset_iff]
  rw [hT.adj_iff_isChild_or_isChild (o := i)]
  exact ⟨fun h ↦ h.elim Or.inr fun huk ↦ Or.inl (huk.unique_parent hp),
    fun h ↦ h.elim (fun hup ↦ Or.inr (hup ▸ hp)) Or.inl⟩

/-- Inductive step for rooted-tree edge monotonicity (`0 < h`): if every child `c` of `k` away from
root `i` satisfies `((1 + h) / h) * B^h i c ≤ B^h i k`, then the parent `p` of `k` satisfies
`((1 + h) / h) * B^h i k ≤ B^h i p`. -/
theorem isTree_isChild_shiftedDoublyStochMatrix_ge_of_children {hT : T.IsTree} {h : ℝ}
    (hh : 0 < h) {i p k : V} (hp : hT.IsChild i p k)
    (hch : ∀ c ∈ hT.childrenFinset i k,
      ((1 + h) / h) * T.shiftedDoublyStochMatrix h i c ≤ T.shiftedDoublyStochMatrix h i k) :
    ((1 + h) / h) * T.shiftedDoublyStochMatrix h i k ≤ T.shiftedDoublyStochMatrix h i p := by
  have hik : i ≠ k := hp.ne_root.symm
  have hnbhd := neighborFinset_eq_insert_childrenFinset hp
  have hp_notMem := parent_notMem_childrenFinset hp
  have hdeg : (T.degree k : ℝ) = ((hT.childrenFinset i k).card : ℝ) + 1 := by
    rw [← card_neighborFinset_eq_degree, hnbhd, card_insert_of_notMem hp_notMem]
    push_cast; ring
  have hlap := T.shiftedDoublyStochMatrix_laplace_eq hh i k
  rw [hdeg, hnbhd, sum_insert hp_notMem] at hlap
  simp only [hik, ↓reduceIte] at hlap
  have h1h_pos : 0 < 1 + h := by linarith
  have hsum_le :
      ∑ c ∈ hT.childrenFinset i k, T.shiftedDoublyStochMatrix h i c ≤
        ((hT.childrenFinset i k).card : ℝ) *
          ((h / (1 + h)) * T.shiftedDoublyStochMatrix h i k) := by
    calc
      ∑ c ∈ hT.childrenFinset i k, T.shiftedDoublyStochMatrix h i c
          ≤ ∑ _c ∈ hT.childrenFinset i k, (h / (1 + h)) * T.shiftedDoublyStochMatrix h i k := by
            refine sum_le_sum fun c hc ↦ ?_
            have hmul := mul_le_mul_of_nonneg_left (hch c hc) (div_pos hh h1h_pos).le
            have hcancel : (h / (1 + h)) * (((1 + h) / h) * T.shiftedDoublyStochMatrix h i c) =
                T.shiftedDoublyStochMatrix h i c := by field_simp [hh.ne', h1h_pos.ne']
            linarith
      _ = ((hT.childrenFinset i k).card : ℝ) *
            ((h / (1 + h)) * T.shiftedDoublyStochMatrix h i k) := by simp [nsmul_eq_mul]
  have hbik_nonneg : 0 ≤ T.shiftedDoublyStochMatrix h i k :=
    T.shiftedDoublyStochMatrix_nonneg hh i k
  have hextra_nonneg :
      0 ≤ (h / (1 + h)) * ((hT.childrenFinset i k).card : ℝ) *
        T.shiftedDoublyStochMatrix h i k := by positivity
  have hident :
      (1 + h * (((hT.childrenFinset i k).card : ℝ) + 1)) * T.shiftedDoublyStochMatrix h i k -
          h * (((hT.childrenFinset i k).card : ℝ) *
            ((h / (1 + h)) * T.shiftedDoublyStochMatrix h i k)) =
        (1 + h) * T.shiftedDoublyStochMatrix h i k +
          (h / (1 + h)) * ((hT.childrenFinset i k).card : ℝ) *
            T.shiftedDoublyStochMatrix h i k := by field_simp [h1h_pos.ne']; ring
  have hmul_sum :
      h * ∑ c ∈ hT.childrenFinset i k, T.shiftedDoublyStochMatrix h i c ≤
        h * (((hT.childrenFinset i k).card : ℝ) *
          ((h / (1 + h)) * T.shiftedDoublyStochMatrix h i k)) :=
    mul_le_mul_of_nonneg_left hsum_le hh.le
  have hhp : (1 + h) * T.shiftedDoublyStochMatrix h i k ≤
      T.shiftedDoublyStochMatrix h i p * h := by linarith
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hh).mpr hhp

/-- Inductive step for rooted-tree edge monotonicity of `T.doublyStochMatrix`: if every child `c`
of `k` away from root `i` satisfies `2 * b_{ic} ≤ b_{ik}`, then `2 * b_{ik} ≤ b_{ip}`. -/
theorem isTree_isChild_two_mul_doublyStochMatrix_le_of_children {hT : T.IsTree} {i p k : V}
    (hp : hT.IsChild i p k)
    (hch : ∀ c ∈ hT.childrenFinset i k,
      2 * T.doublyStochMatrix i c ≤ T.doublyStochMatrix i k) :
    2 * T.doublyStochMatrix i k ≤ T.doublyStochMatrix i p := by
  have h1 := isTree_isChild_shiftedDoublyStochMatrix_ge_of_children zero_lt_one hp fun c hc ↦ by
    rw [shiftedDoublyStochMatrix_one]; linarith [hch c hc]
  rw [shiftedDoublyStochMatrix_one] at h1; linarith

/-- Every edge `(p, k)` directed away from root `i` in a finite tree `T` satisfies
`((1 + h) / h) * T.shiftedDoublyStochMatrix h i k ≤ T.shiftedDoublyStochMatrix h i p` (`0 < h`). -/
theorem isTree_isChild_shiftedDoublyStochMatrix_ge {hT : T.IsTree} {h : ℝ} (hh : 0 < h)
    {i p k : V} (hp : hT.IsChild i p k) :
    ((1 + h) / h) * T.shiftedDoublyStochMatrix h i k ≤ T.shiftedDoublyStochMatrix h i p := by
  suffices ∀ (n : ℕ) {p k : V}, hT.IsChild i p k → Fintype.card V - T.dist i k = n →
      ((1 + h) / h) * T.shiftedDoublyStochMatrix h i k ≤ T.shiftedDoublyStochMatrix h i p from
    this (Fintype.card V - T.dist i k) hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p k hp hn
    refine isTree_isChild_shiftedDoublyStochMatrix_ge_of_children hh hp fun c hc ↦ ?_
    have hkc : hT.IsChild i k c := (hT.mem_childrenFinset_iff).mp hc
    have hdist_eq : T.dist i c = T.dist i k + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hkc).2
    have hdist_lt : T.dist i c < Fintype.card V := by
      rw [← hT.uniquePath_length_eq_dist i c]
      exact (hT.uniquePath_isPath i c).length_lt
    exact ih (Fintype.card V - T.dist i c) (by omega) hkc rfl

/-- Every edge `(p, k)` directed away from root `i` in a finite tree `T` satisfies
`2 * T.doublyStochMatrix i k ≤ T.doublyStochMatrix i p`. -/
theorem isTree_isChild_two_mul_doublyStochMatrix_le {hT : T.IsTree} {i p k : V}
    (hp : hT.IsChild i p k) :
    2 * T.doublyStochMatrix i k ≤ T.doublyStochMatrix i p := by
  have h1 := isTree_isChild_shiftedDoublyStochMatrix_ge zero_lt_one hp
  rw [shiftedDoublyStochMatrix_one] at h1; linarith

/-- Monotonicity of row `i` of `T.shiftedDoublyStochMatrix h` (`0 < h`) along any simple path
`P : T.Walk i v` in a finite tree `T`. -/
theorem isTree_shiftedDoublyStochMatrix_ge_along_path (hT : T.IsTree) {h : ℝ} (hh : 0 < h)
    {i v : V} {P : T.Walk i v} (hP : P.IsPath) {t : ℕ} (ht : t < P.length) :
    ((1 + h) / h) * T.shiftedDoublyStochMatrix h i (P.getVert (t + 1)) ≤
      T.shiftedDoublyStochMatrix h i (P.getVert t) :=
  isTree_isChild_shiftedDoublyStochMatrix_ge hh (isChild_getVert_of_isPath hT hP ht)

/-- Monotonicity of row `i` of `T.doublyStochMatrix` along any simple path `P : T.Walk i v` in a
finite tree `T`. -/
theorem isTree_two_mul_doublyStochMatrix_le_along_path (hT : T.IsTree) {i v : V} {P : T.Walk i v}
    (hP : P.IsPath) {t : ℕ} (ht : t < P.length) :
    2 * T.doublyStochMatrix i (P.getVert (t + 1)) ≤ T.doublyStochMatrix i (P.getVert t) :=
  isTree_isChild_two_mul_doublyStochMatrix_le (isChild_getVert_of_isPath hT hP ht)

/-- Along any nontrivial simple path `P : T.Walk i v` in a finite tree `T` ending at a pendant
vertex `v`, row `i` of `T.shiftedDoublyStochMatrix h` (`0 < h`) decays by at least `(1 + h) / h` at
every step and achieves exact equality at the final edge. -/
theorem isTree_shiftedDoublyStochMatrix_along_pendant_path (hT : T.IsTree) {h : ℝ} (hh : 0 < h)
    {i v : V} {P : T.Walk i v} (hP : P.IsPath) (hv : T.IsPendant v) (hpos : 0 < P.length) :
    (∀ t < P.length, ((1 + h) / h) * T.shiftedDoublyStochMatrix h i (P.getVert (t + 1)) ≤
      T.shiftedDoublyStochMatrix h i (P.getVert t)) ∧
      T.shiftedDoublyStochMatrix h i (P.getVert (P.length - 1)) =
        ((1 + h) / h) * T.shiftedDoublyStochMatrix h i v := by
  refine ⟨fun t ht ↦ isTree_shiftedDoublyStochMatrix_ge_along_path hT hh hP ht, ?_⟩
  have hlt : P.length - 1 < P.length := Nat.sub_one_lt_of_lt hpos
  have hadj : T.Adj (P.getVert (P.length - 1)) v := by
    have hstep := P.adj_getVert_succ hlt
    rwa [Nat.sub_add_cancel hpos, P.getVert_length] at hstep
  have hiv : i ≠ v := by
    rintro rfl
    have heq := hT.uniquePath_eq_of_isPath hP
    rw [hT.uniquePath_self] at heq
    have hlen := congrArg Walk.length heq
    simp only [Walk.length_nil] at hlen
    exact hpos.ne' hlen
  exact isPendant_shiftedDoublyStochMatrix_adj_eq hh hv hadj.symm hiv

/-- Along any nontrivial simple path `P : T.Walk i v` in a finite tree `T` ending at a pendant
vertex `v`, row `i` of `T.doublyStochMatrix` decays by at least a factor of `2` at every step and
achieves exact equality `b_{i, P_{k-1}} = 2 b_{iv}` at the final edge. -/
theorem isTree_doublyStochMatrix_along_pendant_path (hT : T.IsTree) {i v : V} {P : T.Walk i v}
    (hP : P.IsPath) (hv : T.IsPendant v) (hpos : 0 < P.length) :
    (∀ t < P.length, 2 * T.doublyStochMatrix i (P.getVert (t + 1)) ≤
      T.doublyStochMatrix i (P.getVert t)) ∧
      T.doublyStochMatrix i (P.getVert (P.length - 1)) = 2 * T.doublyStochMatrix i v := by
  obtain ⟨hle, heq⟩ := isTree_shiftedDoublyStochMatrix_along_pendant_path hT zero_lt_one hP hv hpos
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have ht1 := hle t ht; rw [shiftedDoublyStochMatrix_one] at ht1; linarith
  · rw [shiftedDoublyStochMatrix_one] at heq; linarith

/-- Exponential distance decay for `T.shiftedDoublyStochMatrix h` (`0 < h`) on a finite tree `T`:
`((1 + h) / h) ^ T.dist i j * B^h i j ≤ B^h i i`. -/
theorem isTree_pow_dist_mul_shiftedDoublyStochMatrix_le_diag (hT : T.IsTree) {h : ℝ} (hh : 0 < h)
    (i j : V) :
    ((1 + h) / h) ^ T.dist i j * T.shiftedDoublyStochMatrix h i j ≤
      T.shiftedDoublyStochMatrix h i i := by
  let P := hT.uniquePath i j
  have hP : P.IsPath := hT.uniquePath_isPath i j
  have hr_nonneg : 0 ≤ (1 + h) / h := by positivity
  have hstep : ∀ m ≤ P.length,
      ((1 + h) / h) ^ m * T.shiftedDoublyStochMatrix h i (P.getVert m) ≤
        T.shiftedDoublyStochMatrix h i i := by
    intro m hm
    induction m with
    | zero => rw [pow_zero, one_mul, P.getVert_zero]
    | succ m ih =>
      have hm_lt : m < P.length := Nat.lt_of_succ_le hm
      have hmon := isTree_shiftedDoublyStochMatrix_ge_along_path hT hh hP hm_lt
      calc
        ((1 + h) / h) ^ (m + 1) * T.shiftedDoublyStochMatrix h i (P.getVert (m + 1))
            = ((1 + h) / h) ^ m *
                (((1 + h) / h) * T.shiftedDoublyStochMatrix h i (P.getVert (m + 1))) := by
              rw [pow_succ, mul_assoc]
        _ ≤ ((1 + h) / h) ^ m * T.shiftedDoublyStochMatrix h i (P.getVert m) :=
              mul_le_mul_of_nonneg_left hmon (pow_nonneg hr_nonneg m)
        _ ≤ T.shiftedDoublyStochMatrix h i i := ih hm_lt.le
  have hend := hstep P.length le_rfl
  rwa [P.getVert_length, hT.uniquePath_length_eq_dist i j] at hend

/-- Exponential distance decay for `T.doublyStochMatrix` on a finite tree `T`:
`2 ^ T.dist i j * b_{ij} ≤ b_{ii}`. -/
theorem isTree_two_pow_dist_mul_doublyStochMatrix_le_diag (hT : T.IsTree) (i j : V) :
    (2 : ℝ) ^ T.dist i j * T.doublyStochMatrix i j ≤ T.doublyStochMatrix i i := by
  have h1 := isTree_pow_dist_mul_shiftedDoublyStochMatrix_le_diag hT zero_lt_one i j
  rw [shiftedDoublyStochMatrix_one] at h1
  norm_num at h1
  exact h1

/-- Lower bound on the diagonal entries of `T.shiftedDoublyStochMatrix h` (`0 < h`) for a finite
tree `T` in terms of root distances from `i`. -/
theorem isTree_shiftedDoublyStochMatrix_diag_ge_inv_sum (hT : T.IsTree) {h : ℝ} (hh : 0 < h)
    (i : V) :
    1 / (∑ j : V, ((1 + h) / h) ^ (-(T.dist i j : ℤ))) ≤ T.shiftedDoublyStochMatrix h i i := by
  let r : ℝ := (1 + h) / h
  have hr_pos : 0 < r := by positivity
  have hsum_pos : 0 < ∑ j : V, r ^ (-(T.dist i j : ℤ)) := by
    have hi : r ^ (-(T.dist i i : ℤ)) ≤ ∑ j : V, r ^ (-(T.dist i j : ℤ)) :=
      single_le_sum (f := fun j : V ↦ r ^ (-(T.dist i j : ℤ)))
        (fun j _ ↦ (zpow_pos hr_pos _).le) (mem_univ i)
    simp only [dist_self, Nat.cast_zero, neg_zero, zpow_zero] at hi
    linarith
  have hrow : 1 ≤ (∑ j : V, r ^ (-(T.dist i j : ℤ))) * T.shiftedDoublyStochMatrix h i i := by
    calc (1 : ℝ) = ∑ j : V, T.shiftedDoublyStochMatrix h i j :=
        (T.sum_row_shiftedDoublyStochMatrix hh i).symm
      _ ≤ ∑ j : V, r ^ (-(T.dist i j : ℤ)) * T.shiftedDoublyStochMatrix h i i := by
        refine sum_le_sum fun j _ ↦ ?_
        have hdecay := isTree_pow_dist_mul_shiftedDoublyStochMatrix_le_diag hT hh i j
        have hmul := mul_le_mul_of_nonneg_left hdecay (zpow_pos hr_pos (-(T.dist i j : ℤ))).le
        have hcancel :
            r ^ (-(T.dist i j : ℤ)) * (r ^ T.dist i j * T.shiftedDoublyStochMatrix h i j) =
              T.shiftedDoublyStochMatrix h i j := by
          rw [zpow_neg, zpow_natCast, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr_pos.ne'),
            one_mul]
        linarith
      _ = (∑ j : V, r ^ (-(T.dist i j : ℤ))) * T.shiftedDoublyStochMatrix h i i := by rw [← sum_mul]
  exact (div_le_iff₀' hsum_pos).mpr hrow

/-- Lower bound on the diagonal entries of `T.doublyStochMatrix` for a finite tree `T`:
`1 / (∑ j, 2 ^ (-d(i, j))) ≤ b_{ii}`. -/
theorem isTree_doublyStochMatrix_diag_ge_inv_sum (hT : T.IsTree) (i : V) :
    1 / (∑ j : V, (2 : ℝ) ^ (-(T.dist i j : ℤ))) ≤ T.doublyStochMatrix i i := by
  have h1 := isTree_shiftedDoublyStochMatrix_diag_ge_inv_sum hT zero_lt_one i
  have htwo : ((1 + (1 : ℝ)) / 1) = (2 : ℝ) := by norm_num
  simpa only [shiftedDoublyStochMatrix_one, htwo] using h1

end TreeMonotonicity

/-! ### Global strictly increasing paths on connected graphs -/

/-- If `f` strictly increases at every edge along `P`, then `f (P.getVert 0) ≤ f (P.getVert m)`
for all `m ≤ P.length`. -/
private lemma walk_getVert_zero_le_of_strictMono {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) {f : V → ℝ} (hmono : ∀ t < P.length, f (P.getVert t) < f (P.getVert (t + 1)))
    {m : ℕ} (hm : m ≤ P.length) : f (P.getVert 0) ≤ f (P.getVert m) := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    have hlt : m < P.length := Nat.lt_of_succ_le hm
    exact (ih hlt.le).trans (hmono m hlt).le

/-- If `f` strictly increases at every edge along `P` of positive length, then
`f (P.getVert 0) < f (P.getVert P.length)`. -/
private lemma walk_getVert_zero_lt_length_of_strictMono {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) {f : V → ℝ} (hmono : ∀ t < P.length, f (P.getVert t) < f (P.getVert (t + 1)))
    (hpos : 0 < P.length) : f (P.getVert 0) < f (P.getVert P.length) := by
  have hlt : ∀ m, 1 ≤ m → m ≤ P.length → f (P.getVert 0) < f (P.getVert m) := by
    intro m hm1 hmlen
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · exact hmono 0 hpos
      · have hmlt : m < P.length := Nat.lt_of_succ_le hmlen
        exact (ih (by omega) hmlt.le).trans (hmono m hmlt)
  exact hlt P.length hpos le_rfl

section ConnectedMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At any vertex `u ≠ i` of a finite connected graph `G`, some neighbor `w` of `u` has a strictly
larger `(i, ·)`-entry in `G.shiftedDoublyStochMatrix h` (`0 < h`). -/
private lemma exists_adj_shiftedDoublyStochMatrix_lt (hG : G.Connected) {h : ℝ}
    (hh : 0 < h) {i u : V} (hui : u ≠ i) :
    ∃ w : V, G.Adj u w ∧
      G.shiftedDoublyStochMatrix h i u < G.shiftedDoublyStochMatrix h i w := by
  have hlap := G.shiftedDoublyStochMatrix_laplace_eq hh i u
  simp only [hui.symm, ↓reduceIte] at hlap
  have hpos : 0 < G.shiftedDoublyStochMatrix h i u := hG.shiftedDoublyStochMatrix_pos hh i u
  have hsum_lt : (G.degree u : ℝ) * G.shiftedDoublyStochMatrix h i u <
      ∑ w ∈ G.neighborFinset u, G.shiftedDoublyStochMatrix h i w :=
    lt_of_mul_lt_mul_left (by linarith :
      h * ((G.degree u : ℝ) * G.shiftedDoublyStochMatrix h i u) <
        h * ∑ w ∈ G.neighborFinset u, G.shiftedDoublyStochMatrix h i w) hh.le
  by_contra! hle
  have hsum_le : ∑ w ∈ G.neighborFinset u, G.shiftedDoublyStochMatrix h i w ≤
      ∑ _w ∈ G.neighborFinset u, G.shiftedDoublyStochMatrix h i u :=
    sum_le_sum fun w hw ↦ hle w ((G.mem_neighborFinset u w).mp hw)
  rw [sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul] at hsum_le
  linarith

/-- In a finite connected graph `G`, for `0 < h` and `j ≠ i`, there exists a simple path from `j`
to `i` along which row `i` of `G.shiftedDoublyStochMatrix h` strictly increases. -/
theorem connected_exists_strictMono_path_shiftedDoublyStochMatrix (hG : G.Connected) {h : ℝ}
    (hh : 0 < h) {i j : V} (hij : j ≠ i) :
    ∃ P : G.Walk j i, P.IsPath ∧
      ∀ t < P.length,
        G.shiftedDoublyStochMatrix h i (P.getVert t) <
          G.shiftedDoublyStochMatrix h i (P.getVert (t + 1)) := by
  let f : V → ℝ := G.shiftedDoublyStochMatrix h i
  suffices ∀ (n : ℕ) {u : V}, u ≠ i → (univ.filter fun z : V ↦ f u < f z).card = n →
      ∃ P : G.Walk u i, P.IsPath ∧ ∀ t < P.length, f (P.getVert t) < f (P.getVert (t + 1)) from
    this (univ.filter fun z : V ↦ f j < f z).card hij rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hui hn
    obtain ⟨w, hadj, hlt⟩ := exists_adj_shiftedDoublyStochMatrix_lt hG hh hui
    rcases eq_or_ne w i with rfl | hwi
    · refine ⟨hadj.toWalk, hadj.isPath_toWalk, fun t ht ↦ ?_⟩
      cases t with
      | zero => simpa [f] using hlt
      | succ => simp at ht
    · have hcard_lt : (univ.filter fun z : V ↦ f w < f z).card < n := by
        rw [← hn]
        refine card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
        · rw [mem_filter] at hz ⊢; exact ⟨hz.1, hlt.trans hz.2⟩
        · exact lt_irrefl (f w) (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ w, hlt⟩))).2
      obtain ⟨P', hP', hmono'⟩ := ih _ hcard_lt hwi rfl
      have hu_notMem : u ∉ P'.support := by
        intro hu_mem
        obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hu_mem
        have hle := walk_getVert_zero_le_of_strictMono P' hmono' hm
        rw [P'.getVert_zero] at hle; linarith
      refine ⟨Walk.cons hadj P', (Walk.cons_isPath_iff hadj P').mpr ⟨hP', hu_notMem⟩,
        fun t ht ↦ ?_⟩
      rw [Walk.length_cons] at ht
      cases t with
      | zero => simpa [f] using hlt
      | succ s => simp only [Walk.getVert_cons_succ]; exact hmono' s (by omega)

/-- In a finite connected graph `G`, for `j ≠ i`, there exists a simple path from `j` to `i`
along which row `i` of `G.doublyStochMatrix` strictly increases. -/
theorem connected_exists_strictMono_path_doublyStochMatrix (hG : G.Connected) {i j : V}
    (hij : j ≠ i) :
    ∃ P : G.Walk j i, P.IsPath ∧
      ∀ t < P.length,
        G.doublyStochMatrix i (P.getVert t) < G.doublyStochMatrix i (P.getVert (t + 1)) := by
  obtain ⟨P, hP, hmono⟩ :=
    connected_exists_strictMono_path_shiftedDoublyStochMatrix hG zero_lt_one hij
  exact ⟨P, hP, fun t ht ↦ by simpa only [shiftedDoublyStochMatrix_one] using hmono t ht⟩

/-- In a finite connected graph `G`, every diagonal entry of `G.shiftedDoublyStochMatrix h`
(`0 < h`) strictly dominates all other entries in its row and column. -/
theorem connected_shiftedDoublyStochMatrix_lt_diag_of_ne (hG : G.Connected) {h : ℝ} (hh : 0 < h)
    {i j : V} (hij : j ≠ i) :
    G.shiftedDoublyStochMatrix h i j < G.shiftedDoublyStochMatrix h i i ∧
      G.shiftedDoublyStochMatrix h j i < G.shiftedDoublyStochMatrix h i i := by
  obtain ⟨P, -, hmono⟩ := connected_exists_strictMono_path_shiftedDoublyStochMatrix hG hh hij
  have hpos : 0 < P.length := by cases P with | nil => exact absurd rfl hij | cons => simp
  have hlt1 := walk_getVert_zero_lt_length_of_strictMono P hmono hpos
  rw [P.getVert_zero, P.getVert_length] at hlt1
  exact ⟨hlt1, (G.shiftedDoublyStochMatrix_comm hh j i).trans_lt hlt1⟩

/-- In a finite connected graph `G`, every diagonal entry of `G.doublyStochMatrix` strictly
dominates all other entries in its row and column. -/
theorem connected_doublyStochMatrix_lt_diag_of_ne (hG : G.Connected) {i j : V} (hij : j ≠ i) :
    G.doublyStochMatrix i j < G.doublyStochMatrix i i ∧
      G.doublyStochMatrix j i < G.doublyStochMatrix i i := by
  simpa only [shiftedDoublyStochMatrix_one] using
    connected_shiftedDoublyStochMatrix_lt_diag_of_ne hG zero_lt_one hij

end ConnectedMonotonicity

end Papers.arxiv_2509_18773
