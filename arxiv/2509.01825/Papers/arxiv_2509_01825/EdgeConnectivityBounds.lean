module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonwabile Mafunda, "Size of bipartite
   graphs with given diameter and connectivity constraints", arXiv:2509.01825,
   https://arxiv.org/abs/2509.01825. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01825.EdgeConnectivityLemma
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper Bounds on Size of `λ`-Edge-Connected Bipartite Graphs (`Theorems 4.5,
  4.7` & `Corollary 4.8`)

This module proves the main size upper bounds of Mafunda (`arXiv:2509.01825`, Section 5) for
`λ`-edge-connected bipartite graphs of order `n` and diameter `d ≥ 3` (`\lambda \in \{2, 3, 4\}`):

- `Papers.arxiv_2509_01825.edgeExtremalAdmissible_of_edgeConnLayerSeq`: any sequence satisfying
  `(B1)`–`(B6)` for `d ≥ 6` and `\lambda \in \{2, 3, 4\}` automatically satisfies
  `EdgeExtremalAdmissible n d lam`.
- `Papers.arxiv_2509_01825.theorem4_7_card_edgeFinset_le`: **Theorem 4.7** (`d ≥ 6`),
  `m(G) \le m(G(X_{n,d}^{\lambda}))`.
- `Papers.arxiv_2509_01825.theorem4_5_small_diam_le`: **Theorem 4.5** (`d \in \{3, 4, 5\}`),
  with the repaired fourth part `(n - 2\lambda - 1)/2` for `d = 4` and odd `n \ge 4\lambda + 2`.

Sharpness witnesses and the closed-form **Corollary 4.8** (`d \ge 3`) are formalized in
`Papers.arxiv_2509_01825.EdgeConnectivitySharpness`.

## Source correspondence

- Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2509_01825

open SimpleGraph Finset

/-! ### Parameter Admissibility from `(B1)`–`(B6)` (`d \ge 6`) -/

private lemma lam2_even_prefix_sum_ge {n d : ℕ} (hd : 6 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 2 X) :
    ∀ (m : ℕ), 2 * m + 1 ≤ d →
      3 * m ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ 1 ≤ i.val ∧ i.val ≤ 2 * m), X i
  | 0, _ => by simp
  | m + 1, hm => by
    let j1 : Fin (d + 1) := ⟨2 * m + 1, by omega⟩
    let j2 : Fin (d + 1) := ⟨2 * m + 2, by omega⟩
    let F0 := Finset.univ.filter (fun i : Fin (d + 1) ↦ 1 ≤ i.val ∧ i.val ≤ 2 * m)
    let F1 := Finset.univ.filter (fun i : Fin (d + 1) ↦ 1 ≤ i.val ∧ i.val ≤ 2 * (m + 1))
    have hF1 : F1 = insert j2 (insert j1 F0) := by
      ext x
      simp only [F1, F0, j1, j2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]
      omega
    have hj2_not : j2 ∉ insert j1 F0 := by simp [F0, j1, j2, Fin.ext_iff]
    have hj1_not : j1 ∉ F0 := by simp [F0, j1]
    have hrec : 3 * m ≤ ∑ i ∈ F0, X i := lam2_even_prefix_sum_ge hd hB m (by omega)
    have hp1 : 1 ≤ X j1 := edgeConnLayerSeq_pos (by omega) hB j1
    have hp2 : 1 ≤ X j2 := edgeConnLayerSeq_pos (by omega) hB j2
    have hprod : 2 ≤ X j1 * X j2 := hB.b4 ⟨2 * m + 1, by omega⟩
    have hpair : 3 ≤ X j1 + X j2 := by nlinarith
    change 3 * (m + 1) ≤ ∑ i ∈ F1, X i
    rw [hF1, Finset.sum_insert hj2_not, Finset.sum_insert hj1_not]
    omega

private lemma lam2_odd_endpoints_sum_ge {n d : ℕ} (hd : 6 ≤ d)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d 2 X) :
    ∀ (m : ℕ) (hm : 2 * m + 1 ≤ d), X 0 = 1 → X ⟨2 * m + 1, by omega⟩ = 1 →
      3 * (m + 1) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ i.val ≤ 2 * m + 1), X i
  | 0, hm, h0, h1 => by
    exfalso
    have hb4 := hB.b4 ⟨0, by omega⟩
    have hc : (⟨0, by omega⟩ : Fin d).castSucc = 0 := rfl
    have hs : (⟨0, by omega⟩ : Fin d).succ = ⟨1, by omega⟩ := rfl
    rw [hc, hs, h0, h1] at hb4
    omega
  | m + 1, hm, h0, hlast => by
    let j1 : Fin (d + 1) := ⟨2 * m + 1, by omega⟩
    let j2 : Fin (d + 1) := ⟨2 * m + 2, by omega⟩
    let j3 : Fin (d + 1) := ⟨2 * m + 3, by omega⟩
    have hj3 : X j3 = 1 := hlast
    have hj2_ge2 : 2 ≤ X j2 := by
      have hb4 := hB.b4 ⟨2 * m + 2, by omega⟩
      have hc : (⟨2 * m + 2, by omega⟩ : Fin d).castSucc = j2 := rfl
      have hs : (⟨2 * m + 2, by omega⟩ : Fin d).succ = j3 := rfl
      rw [hc, hs, hj3, mul_one] at hb4; exact hb4
    by_cases hj1_ge2 : 2 ≤ X j1
    · let S : Finset (Fin (d + 1)) := {0, j1, j2, j3}
      let F0 := Finset.univ.filter (fun i : Fin (d + 1) ↦ 1 ≤ i.val ∧ i.val ≤ 2 * m)
      let F1 := Finset.univ.filter (fun i : Fin (d + 1) ↦ i.val ≤ 2 * (m + 1) + 1)
      have hsub : S ⊆ F1 := by
        intro x hx
        simp only [S, F1, j1, j2, j3, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero] at hx ⊢
        omega
      have hsdiff : F1 \ S = F0 := by
        ext x
        simp only [F1, S, F0, j1, j2, j3, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, Fin.val_zero]
        omega
      have hS_sum : ∑ i ∈ S, X i = 1 + X j1 + X j2 + 1 := by
        dsimp only [S]
        rw [Finset.sum_insert (by simp [j1, j2, j3, Fin.ext_iff]),
          Finset.sum_insert (by simp [j1, j2, j3, Fin.ext_iff]),
          Finset.sum_pair (Fin.ne_of_val_ne (by simp [j2, j3])), h0, hj3]
        ring
      have hrec : 3 * m ≤ ∑ i ∈ F0, X i := lam2_even_prefix_sum_ge hd hB m (by omega)
      change 3 * (m + 1 + 1) ≤ ∑ i ∈ F1, X i
      rw [← Finset.sum_sdiff hsub, hS_sum, hsdiff]
      omega
    · have hj1_eq1 : X j1 = 1 := by have := edgeConnLayerSeq_pos (by omega) hB j1; omega
      let F0 := Finset.univ.filter (fun i : Fin (d + 1) ↦ i.val ≤ 2 * m + 1)
      let F1 := Finset.univ.filter (fun i : Fin (d + 1) ↦ i.val ≤ 2 * (m + 1) + 1)
      have hF1 : F1 = insert j3 (insert j2 F0) := by
        ext x
        simp only [F1, F0, j2, j3, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff]
        omega
      have hj3_not : j3 ∉ insert j2 F0 := by simp [F0, j2, j3, Fin.ext_iff]
      have hj2_not : j2 ∉ F0 := by simp [F0, j2]
      have hrec : 3 * (m + 1) ≤ ∑ i ∈ F0, X i :=
        lam2_odd_endpoints_sum_ge hd hB m (by omega) h0 hj1_eq1
      change 3 * (m + 1 + 1) ≤ ∑ i ∈ F1, X i
      rw [hF1, Finset.sum_insert hj3_not, Finset.sum_insert hj2_not, hj3]
      omega

private lemma lam34_pairs_sum_ge {n d lam : ℕ} (hd : 6 ≤ d) (hlam : 3 ≤ lam)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X) (s : ℕ) :
    ∀ (m : ℕ), s + 2 * m ≤ d →
      4 * m ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ s ≤ i.val ∧ i.val < s + 2 * m), X i
  | 0, _ => by simp
  | m + 1, hm => by
    let j1 : Fin (d + 1) := ⟨s + 2 * m, by omega⟩
    let j2 : Fin (d + 1) := ⟨s + 2 * m + 1, by omega⟩
    let F0 := Finset.univ.filter (fun i : Fin (d + 1) ↦ s ≤ i.val ∧ i.val < s + 2 * m)
    let F1 := Finset.univ.filter (fun i : Fin (d + 1) ↦ s ≤ i.val ∧ i.val < s + 2 * (m + 1))
    have hF1 : F1 = insert j2 (insert j1 F0) := by
      ext x
      simp only [F1, F0, j1, j2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]
      omega
    have hj2_not : j2 ∉ insert j1 F0 := by simp [F0, j1, j2, Fin.ext_iff]
    have hj1_not : j1 ∉ F0 := by simp [F0, j1]
    have hrec : 4 * m ≤ ∑ i ∈ F0, X i := lam34_pairs_sum_ge hd hlam hB s m (by omega)
    have hp1 : 1 ≤ X j1 := edgeConnLayerSeq_pos (by omega) hB j1
    have hp2 : 1 ≤ X j2 := edgeConnLayerSeq_pos (by omega) hB j2
    have hprod : 3 ≤ X j1 * X j2 := le_trans hlam (hB.b4 ⟨s + 2 * m, by omega⟩)
    have hpair : 4 ≤ X j1 + X j2 := by nlinarith
    change 4 * (m + 1) ≤ ∑ i ∈ F1, X i
    rw [hF1, Finset.sum_insert hj2_not, Finset.sum_insert hj1_not]
    omega

/-- Any sequence `X` satisfying `(B1)`–`(B6)` for `d ≥ 6` and `\lambda \in \{2, 3, 4\}`
automatically satisfies `EdgeExtremalAdmissible n d lam`. -/
theorem edgeExtremalAdmissible_of_edgeConnLayerSeq {n d lam : ℕ} (hd : 6 ≤ d)
    (hlam_range : lam = 2 ∨ lam = 3 ∨ lam = 4)
    {X : Fin (d + 1) → ℕ} (hB : EdgeConnLayerSeq n d lam X) :
    EdgeExtremalAdmissible n d lam := by
  refine ⟨hd, ?_⟩
  rcases hlam_range with rfl | rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    rcases Nat.even_or_odd d with hev | hodd
    · right
      refine ⟨hev, ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 6 := by
        obtain ⟨t, ht⟩ := hev; refine ⟨t - 3, by omega⟩
      let S : Finset (Fin (2 * k + 7)) := {0, ⟨2 * k + 5, by omega⟩, Fin.last (2 * k + 6)}
      have hpen : 2 ≤ X ⟨2 * k + 5, by omega⟩ := by
        have hb4 := hB.b4 ⟨2 * k + 5, by omega⟩
        have hc : (⟨2 * k + 5, by omega⟩ : Fin (2 * k + 6)).castSucc = ⟨2 * k + 5, by omega⟩ := rfl
        have hs : (⟨2 * k + 5, by omega⟩ : Fin (2 * k + 6)).succ = Fin.last (2 * k + 6) := rfl
        rw [hc, hs, hB.b6, mul_one] at hb4; exact hb4
      have hS_sum : ∑ i ∈ S, X i = 1 + X ⟨2 * k + 5, by omega⟩ + 1 := by
        dsimp only [S]
        rw [Finset.sum_insert (by simp [Fin.ext_iff]),
          Finset.sum_pair (Fin.ne_of_val_ne (by simp)), hB.b1, hB.b6]
        ring
      have hcomp : Finset.univ \ S =
          Finset.univ.filter (fun i : Fin (2 * k + 7) ↦ 1 ≤ i.val ∧ i.val ≤ 2 * (k + 2)) := by
        ext x
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or, Finset.mem_filter, Fin.ext_iff, Fin.val_zero, Fin.val_last]
        have hx := x.isLt; omega
      have hrec : 3 * (k + 2) ≤
          ∑ i ∈ Finset.univ.filter
            (fun i : Fin (2 * k + 7) ↦ 1 ≤ i.val ∧ i.val ≤ 2 * (k + 2)), X i :=
        lam2_even_prefix_sum_ge hd hB (k + 2) (by omega)
      have htot := hB.b2
      rw [← Finset.sum_sdiff (Finset.subset_univ S), hS_sum, hcomp] at htot
      omega
    · left
      refine ⟨hodd, ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 7 := by
        obtain ⟨t, ht⟩ := hodd; refine ⟨t - 3, by omega⟩
      have hrec := lam2_odd_endpoints_sum_ge hd hB (k + 3) (by omega) hB.b1 hB.b6
      have hall : Finset.univ.filter (fun i : Fin (2 * k + 8) ↦ i.val ≤ 2 * (k + 3) + 1) =
          Finset.univ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have :=
          x.isLt; omega
      rw [hall, hB.b2] at hrec
      omega
  · right; left
    refine ⟨rfl, ?_⟩
    have h1 : 3 ≤ X ⟨1, by omega⟩ := by
      have hb4 := hB.b4 ⟨0, by omega⟩
      have hc : (⟨0, by omega⟩ : Fin d).castSucc = 0 := rfl
      have hs : (⟨0, by omega⟩ : Fin d).succ = ⟨1, by omega⟩ := rfl
      rw [hc, hs, hB.b1, one_mul] at hb4; exact hb4
    have hdm1 : 3 ≤ X ⟨d - 1, by omega⟩ := by
      have hb4 := hB.b4 ⟨d - 1, by omega⟩
      have hc : (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨d - 1, by omega⟩ := rfl
      have hs : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
      rw [hc, hs, hB.b6, mul_one] at hb4; exact hb4
    have hdm2 : 2 ≤ X ⟨d - 2, by omega⟩ := by
      have hb5 := hB.b5 ⟨d - 1, by omega⟩
      have hp : seqPrev X ⟨d - 1, by omega⟩ = X ⟨d - 2, by omega⟩ := by
        rw [seqPrev_of_pos X (by simp; omega)]
        exact congrArg X (Fin.ext (by simp; omega))
      have hn' : seqNext X ⟨d - 1, by omega⟩ = 1 := by
        rw [seqNext_of_lt X (by simp; omega)]
        exact (Fin.ext (by simp; omega) : (⟨d - 1 + 1, _⟩ : Fin (d + 1)) = Fin.last d) ▸ hB.b6
      rw [hp, hn'] at hb5; omega
    let S : Finset (Fin (d + 1)) := {0, ⟨1, by omega⟩, ⟨d - 1, by omega⟩, Fin.last d}
    have hS_ge : 8 ≤ ∑ i ∈ S, X i := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_pair (Fin.ne_of_val_ne (by simp; omega)), hB.b1, hB.b6]
      omega
    have hcomp : Finset.univ \ S =
        Finset.univ.filter (fun i : Fin (d + 1) ↦ 2 ≤ i.val ∧ i.val ≤ d - 2) := by
      ext x
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, Finset.mem_filter, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      have hx := x.isLt; omega
    have hmid_ge : 2 * (d - 3) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ 2 ≤ i.val ∧ i.val ≤ d - 2), X i := by
      rcases Nat.even_or_odd d with hev | hodd
      · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 6 := by
          obtain ⟨t, ht⟩ := hev; refine ⟨t - 3, by omega⟩
        let jdm2 : Fin (2 * k + 7) := ⟨2 * k + 4, by omega⟩
        let F0 := Finset.univ.filter (fun i : Fin (2 * k + 7) ↦ 2 ≤ i.val ∧ i.val < 2 + 2 * (k + 1))
        let F1 := Finset.univ.filter (fun i : Fin (2 * k + 7) ↦ 2 ≤ i.val ∧ i.val ≤ 2 * k + 4)
        have hF1 : F1 = insert jdm2 F0 := by
          ext x
          simp only [F1, F0, jdm2, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Fin.ext_iff]
          omega
        have hj_not : jdm2 ∉ F0 := by simp [F0, jdm2]; omega
        have hrec : 4 * (k + 1) ≤ ∑ i ∈ F0, X i :=
          lam34_pairs_sum_ge hd le_rfl hB 2 (k + 1) (by omega)
        change 2 * (2 * k + 6 - 3) ≤ ∑ i ∈ F1, X i
        rw [hF1, Finset.sum_insert hj_not]
        have hdm2' : 2 ≤ X jdm2 := hdm2
        omega
      · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 7 := by
          obtain ⟨t, ht⟩ := hodd; refine ⟨t - 3, by omega⟩
        have hrec : 4 * (k + 2) ≤
            ∑ i ∈ Finset.univ.filter
              (fun i : Fin (2 * k + 8) ↦ 2 ≤ i.val ∧ i.val < 2 + 2 * (k + 2)), X i :=
          lam34_pairs_sum_ge hd le_rfl hB 2 (k + 2) (by omega)
        have heq : Finset.univ.filter (fun i : Fin (2 * k + 8) ↦ 2 ≤ i.val ∧ i.val ≤
          2 * k + 7 - 2) =
            Finset.univ.filter (fun i : Fin (2 * k + 8) ↦ 2 ≤ i.val ∧ i.val < 2 + 2 * (k + 2)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hrec' : 4 * (k + 2) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 8) ↦ 2 ≤ i.val ∧ i.val ≤
              2 * k + 7 - 2), X i := by
          rw [heq]; exact hrec
        have hgoal : 2 * (2 * k + 7 - 3) ≤ 4 * (k + 2) := by omega
        exact hgoal.trans hrec'
    have htot := hB.b2
    rw [← Finset.sum_sdiff (Finset.subset_univ S), hcomp] at htot
    omega
  · right; right
    refine ⟨rfl, ?_⟩
    have h1 : 4 ≤ X ⟨1, by omega⟩ := by
      have hb4 := hB.b4 ⟨0, by omega⟩
      have hc : (⟨0, by omega⟩ : Fin d).castSucc = 0 := rfl
      have hs : (⟨0, by omega⟩ : Fin d).succ = ⟨1, by omega⟩ := rfl
      rw [hc, hs, hB.b1, one_mul] at hb4; exact hb4
    have h2 : 3 ≤ X ⟨2, by omega⟩ := by
      have hb5 := hB.b5 ⟨1, by omega⟩
      have hp : seqPrev X ⟨1, by omega⟩ = 1 := by
        rw [seqPrev_of_pos X (by simp)]
        exact (Fin.ext (by simp) : (⟨1 - 1, _⟩ : Fin (d + 1)) = 0) ▸ hB.b1
      have hn' : seqNext X ⟨1, by omega⟩ = X ⟨2, by omega⟩ :=
        seqNext_of_lt X (by simp; omega)
      rw [hp, hn'] at hb5; omega
    have hdm1 : 4 ≤ X ⟨d - 1, by omega⟩ := by
      have hb4 := hB.b4 ⟨d - 1, by omega⟩
      have hc : (⟨d - 1, by omega⟩ : Fin d).castSucc = ⟨d - 1, by omega⟩ := rfl
      have hs : (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d := Fin.ext (by simp; omega)
      rw [hc, hs, hB.b6, mul_one] at hb4; exact hb4
    have hdm2 : 3 ≤ X ⟨d - 2, by omega⟩ := by
      have hb5 := hB.b5 ⟨d - 1, by omega⟩
      have hp : seqPrev X ⟨d - 1, by omega⟩ = X ⟨d - 2, by omega⟩ := by
        rw [seqPrev_of_pos X (by simp; omega)]
        exact congrArg X (Fin.ext (by simp; omega))
      have hn' : seqNext X ⟨d - 1, by omega⟩ = 1 := by
        rw [seqNext_of_lt X (by simp; omega)]
        exact (Fin.ext (by simp; omega) : (⟨d - 1 + 1, _⟩ : Fin (d + 1)) = Fin.last d) ▸ hB.b6
      rw [hp, hn'] at hb5; omega
    let S : Finset (Fin (d + 1)) :=
      {0, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨d - 2, by omega⟩, ⟨d - 1, by omega⟩, Fin.last d}
    have hS_ge : 16 ≤ ∑ i ∈ S, X i := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [Fin.ext_iff]; omega),
        Finset.sum_pair (Fin.ne_of_val_ne (by simp; omega)), hB.b1, hB.b6]
      omega
    have hcomp : Finset.univ \ S =
        Finset.univ.filter (fun i : Fin (d + 1) ↦ 3 ≤ i.val ∧ i.val ≤ d - 3) := by
      ext x
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or, Finset.mem_filter, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      have hx := x.isLt; omega
    by_cases hd6 : d = 6
    · subst hd6
      have htot := hB.b2
      rw [Fin.sum_univ_seven] at htot
      have h0 : X 0 = 1 := hB.b1
      have h6 : X 6 = 1 := hB.b6
      have h1' : 4 ≤ X 1 := h1
      have h2' : 3 ≤ X 2 := h2
      have h4' : 3 ≤ X 4 := hdm2
      have h5' : 4 ≤ X 5 := hdm1
      by_cases hx3_2 : 2 ≤ X 3
      · omega
      · have hx3_1 : X 3 = 1 := by
          have := edgeConnLayerSeq_pos (by omega) hB 3; omega
        have hx2_4 : 4 ≤ X 2 := by
          have hb4 := hB.b4 ⟨2, by omega⟩
          have hc : (⟨2, by omega⟩ : Fin 6).castSucc = 2 := rfl
          have hs : (⟨2, by omega⟩ : Fin 6).succ = 3 := rfl
          rw [hc, hs, hx3_1, mul_one] at hb4; exact hb4
        have hx4_4 : 4 ≤ X 4 := by
          have hb4 := hB.b4 ⟨3, by omega⟩
          have hc : (⟨3, by omega⟩ : Fin 6).castSucc = 3 := rfl
          have hs : (⟨3, by omega⟩ : Fin 6).succ = 4 := rfl
          rw [hc, hs, hx3_1, one_mul] at hb4; exact hb4
        omega
    · have hmid_or :
          2 * (d - 5) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ 3 ≤ i.val ∧ i.val ≤ d - 3), X i ∨
          (17 ≤ ∑ i ∈ S, X i ∧
            2 * (d - 5) - 1 ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ 3 ≤ i.val ∧ i.val ≤ d - 3), X i) := by
        rcases Nat.even_or_odd d with hev | hodd
        · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 6 := by
            obtain ⟨t, ht⟩ := hev; refine ⟨t - 3, by omega⟩
          have hk1 : 1 ≤ k := by omega
          by_cases hdm3_ge2 : 2 ≤ X ⟨2 * k + 3, by omega⟩
          · left
            let jdm3 : Fin (2 * k + 7) := ⟨2 * k + 3, by omega⟩
            let F0 := Finset.univ.filter (fun i : Fin (2 * k + 7) ↦ 3 ≤ i.val ∧ i.val < 3 + 2 * k)
            let F1 := Finset.univ.filter (fun i : Fin (2 * k + 7) ↦ 3 ≤ i.val ∧ i.val ≤ 2 * k + 3)
            have hF1 : F1 = insert jdm3 F0 := by
              ext x
              simp only [F1, F0, jdm3, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Fin.ext_iff]
              omega
            have hj_not : jdm3 ∉ F0 := by simp [F0, jdm3]; omega
            have hrec : 4 * k ≤ ∑ i ∈ F0, X i := lam34_pairs_sum_ge hd (by omega) hB 3 k (by omega)
            have h3 : 2 ≤ X jdm3 := hdm3_ge2
            change 2 * (2 * k + 6 - 5) ≤ ∑ i ∈ F1, X i
            rw [hF1, Finset.sum_insert hj_not]
            omega
          · have hdm3_eq1 : X ⟨2 * k + 3, by omega⟩ = 1 := by
              have := edgeConnLayerSeq_pos (by omega) hB ⟨2 * k + 3, by omega⟩; omega
            have hdm2_ge4 : 4 ≤ X ⟨(2 * k + 6) - 2, by omega⟩ := by
              have hb4 := hB.b4 ⟨2 * k + 3, by omega⟩
              have hc : (⟨2 * k + 3, by omega⟩ : Fin (2 * k + 6)).castSucc = ⟨2 * k + 3,
                by omega⟩ := rfl
              have hs : (⟨2 * k + 3, by omega⟩ : Fin (2 * k + 6)).succ =
                ⟨(2 * k + 6) - 2, by omega⟩ := Fin.ext (by simp)
              rw [hc, hs, hdm3_eq1, one_mul] at hb4; exact hb4
            let jdm3 : Fin (2 * k + 7) := ⟨2 * k + 3, by omega⟩
            let F0 := Finset.univ.filter (fun i : Fin (2 * k + 7) ↦ 3 ≤ i.val ∧ i.val < 3 + 2 * k)
            let F1 := Finset.univ.filter (fun i : Fin (2 * k + 7) ↦ 3 ≤ i.val ∧ i.val ≤ 2 * k + 3)
            have hF1 : F1 = insert jdm3 F0 := by
              ext x
              simp only [F1, F0, jdm3, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Fin.ext_iff]
              omega
            have hj_not : jdm3 ∉ F0 := by simp [F0, jdm3]; omega
            have hrec : 4 * k ≤ ∑ i ∈ F0, X i := lam34_pairs_sum_ge hd (by omega) hB 3 k (by omega)
            have h3 : 1 ≤ X jdm3 := by dsimp only [jdm3]; omega
            have hsum_ge : 4 * k + 1 ≤ ∑ i ∈ F1, X i := by
              rw [hF1, Finset.sum_insert hj_not]
              omega
            have hS17 : 17 ≤ ∑ i ∈ S, X i := by
              dsimp only [S]
              rw [Finset.sum_insert (by simp [Fin.ext_iff]),
                Finset.sum_insert (by simp [Fin.ext_iff]),
                Finset.sum_insert (by simp [Fin.ext_iff]),
                Finset.sum_insert (by simp [Fin.ext_iff]),
                Finset.sum_pair (Fin.ne_of_val_ne (by simp)), hB.b1, hB.b6]
              omega
            right
            refine ⟨hS17, ?_⟩
            have hgoal : 2 * (2 * k + 6 - 5) - 1 ≤ 4 * k + 1 := by omega
            exact hgoal.trans hsum_ge
        · left
          obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 7 := by
            obtain ⟨t, ht⟩ := hodd; refine ⟨t - 3, by omega⟩
          have hrec : 4 * (k + 1) ≤
              ∑ i ∈ Finset.univ.filter
                (fun i : Fin (2 * k + 8) ↦ 3 ≤ i.val ∧ i.val < 3 + 2 * (k + 1)), X i :=
            lam34_pairs_sum_ge hd (by omega) hB 3 (k + 1) (by omega)
          have heq : Finset.univ.filter (fun i : Fin (2 * k + 8) ↦ 3 ≤ i.val ∧ i.val ≤
            2 * k + 7 - 3) =
              Finset.univ.filter
                (fun i : Fin (2 * k + 8) ↦ 3 ≤ i.val ∧ i.val < 3 + 2 * (k + 1)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hrec' : 4 * (k + 1) ≤
              ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 8) ↦ 3 ≤ i.val ∧ i.val ≤
                2 * k + 7 - 3), X i := by
            rw [heq]; exact hrec
          have hgoal : 2 * (2 * k + 7 - 5) ≤ 4 * (k + 1) := by omega
          exact hgoal.trans hrec'
      have htot := hB.b2
      rw [← Finset.sum_sdiff (Finset.subset_univ S), hcomp] at htot
      rcases hmid_or with hmid_ge | ⟨hS17, hmid1⟩ <;> omega

/-! ### `Theorem 4.7` (`d \ge 6`) -/

private lemma exists_seq_edgeConnLayerSeq_and_noInteriorOne {V : Type*} [Fintype V]
    {lam n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hlam : G.IsEdgeConnected lam)
    (hno1 : 3 ≤ lam → G.IsVertexConnected 2)
    (hd : 3 ≤ G.diam) (hn : Fintype.card V = n) :
    ∃ X : Fin (G.diam + 1) → ℕ, EdgeConnLayerSeq n G.diam lam X ∧
      (3 ≤ lam → ∀ j : Fin (G.diam + 1), 0 < j.val → j.val < G.diam → 2 ≤ X j) ∧
      #G.edgeFinset ≤ seqF X := by
  by_cases hlam3 : 3 ≤ lam
  · classical
    let S : Finset (SimpleGraph V) :=
      Finset.univ.filter fun H ↦ G ≤ H ∧ H.IsBipartite ∧ H.diam = G.diam
    have hS : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hBip, rfl⟩⟩
    obtain ⟨H, hHS, hmax⟩ := Finset.exists_max_image S (fun H ↦ #H.edgeFinset) hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hHS
    obtain ⟨hGH, hHBip, hHdiam⟩ := hHS
    have hHconn : H.Connected := hconn.mono hGH
    have hHcrit : IsBipartiteDiameterCritical H := by
      intro u v huv hnadj hBip'
      let H' := H ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hlt_edge : #H.edgeFinset < #H'.edgeFinset := by
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro e he
          rw [mem_edgeFinset] at he ⊢
          exact edgeSet_mono le_sup_left he
        · intro hsub
          have he : s(u, v) ∈ H'.edgeFinset := by
            rw [mem_edgeFinset]
            exact Or.inr ⟨rfl, huv⟩
          have heH := hsub he
          rw [mem_edgeFinset] at heH
          exact hnadj heH
      by_contra hnot
      change ¬ H'.diam < H.diam at hnot
      have : Nonempty V := ⟨u⟩
      have hdiam_le : H'.diam ≤ H.diam :=
        SimpleGraph.diam_anti_of_ediam_ne_top le_sup_left ((H.connected_iff_ediam_ne_top).mp hHconn)
      have hdiam_eq : H'.diam = G.diam := by omega
      have hH'S : H' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_trans hGH le_sup_left, hBip', hdiam_eq⟩
      have hle_max : #H'.edgeFinset ≤ #H.edgeFinset := by
        convert hmax H' hH'S
      omega
    have hHlam : H.IsEdgeConnected lam := fun hF v ↦ (hlam hF v).mono hGH
    have hHκ : H.IsVertexConnected 2 := (hno1 hlam3).mono hGH
    rw [← hHdiam] at hd ⊢
    obtain ⟨X, hX0, hXd, hXpos, hXsum, ⟨iso⟩⟩ :=
      (isBipartiteDiameterCritical_iff_exists_seqGraph hHconn hHBip (by omega)).mp hHcrit
    have hXlam : (SeqGraph X).IsEdgeConnected lam := by
      intro u v F hF
      obtain ⟨p⟩ := hHlam (iso.symm u) (iso.symm v) (s := Sym2.map iso.symm '' F) (by
        calc
          (Sym2.map iso.symm '' F).encard ≤ F.encard := Set.encard_image_le _ _
          _ < lam := hF)
      have hmap : ∀ (a b : V) (q : (H.deleteEdges (Sym2.map iso.symm '' F)).Walk a b),
          ((SeqGraph X).deleteEdges F).Walk (iso a) (iso b) := by
        intro a b q
        induction q with
        | nil => exact Walk.nil
        | @cons a b c hab q ih =>
          rw [deleteEdges_adj] at hab
          have hab' : ((SeqGraph X).deleteEdges F).Adj (iso a) (iso b) := by
            rw [deleteEdges_adj]
            refine ⟨iso.map_rel_iff.mpr hab.1, fun hmem ↦ hab.2 ?_⟩
            refine ⟨s(iso a, iso b), hmem, ?_⟩
            simp
          exact Walk.cons hab' ih
      refine ⟨?_⟩
      simpa using hmap (iso.symm u) (iso.symm v) p
    have hXκ : (SeqGraph X).IsVertexConnected 2 := by
      rw [isVertexConnected_iff] at hHκ ⊢
      refine ⟨by
        rw [← ENat.card_congr iso.toEquiv]
        exact hHκ.1, fun S hS ↦ ?_⟩
      have hpre := hHκ.2 (s := iso.symm '' S) (by
        calc
          (iso.symm '' S).encard ≤ S.encard := Set.encard_image_le _ _
          _ < 2 := hS)
      intro ⟨u, hu⟩ ⟨v, hv⟩
      have hu' : iso.symm u ∈ (iso.symm '' S)ᶜ := by
        rintro ⟨w, hw, hwu⟩
        exact hu (iso.symm.injective hwu ▸ hw)
      have hv' : iso.symm v ∈ (iso.symm '' S)ᶜ := by
        rintro ⟨w, hw, hwv⟩
        exact hv (iso.symm.injective hwv ▸ hw)
      obtain ⟨p⟩ := hpre ⟨iso.symm u, hu'⟩ ⟨iso.symm v, hv'⟩
      have hmap : ∀ (a b : ↥(iso.symm '' S)ᶜ)
          (q : (H.induce (iso.symm '' S)ᶜ).Walk a b),
          ((SeqGraph X).induce Sᶜ).Walk
            ⟨iso a.1, fun hmem ↦ a.2 ⟨iso a.1, hmem, by simp⟩⟩
            ⟨iso b.1, fun hmem ↦ b.2 ⟨iso b.1, hmem, by simp⟩⟩ := by
        intro a b q
        induction q with
        | nil => exact Walk.nil
        | @cons a b c hab q ih =>
          rw [SimpleGraph.comap_adj] at hab
          exact Walk.cons (by rw [SimpleGraph.comap_adj]; exact iso.map_rel_iff.mpr hab) ih
      refine ⟨?_⟩
      simpa using hmap ⟨iso.symm u, hu'⟩ ⟨iso.symm v, hv'⟩ p
    have hX2 : ∀ j : Fin (H.diam + 1), 0 < j.val → j.val < H.diam → 2 ≤ X j := by
      intro i hi0 hid
      let S : Set (SeqVert X) := {w : SeqVert X | w.1 = i}
      have hnot_pre : ¬ ((SeqGraph X).induce Sᶜ).Preconnected := by
        intro hpre
        let u0 : SeqVert X := ⟨0, ⟨0, hXpos 0⟩⟩
        let ud : SeqVert X := ⟨Fin.last H.diam, ⟨0, hXpos _⟩⟩
        have hu0 : u0 ∈ Sᶜ := by
          simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, u0]
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hud : ud ∈ Sᶜ := by
          simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, ud]
          intro h; have := congrArg Fin.val h; simp at this; omega
        obtain ⟨p⟩ := hpre ⟨u0, hu0⟩ ⟨ud, hud⟩
        have hstep : ∀ (w0 z : ↥Sᶜ) (r : ((SeqGraph X).induce Sᶜ).Walk w0 z),
            w0.1.1.val < i.val → z.1.1.val < i.val := by
          intro w0 z r
          induction r with
          | nil => exact id
          | @cons a b c hab _ ih =>
            intro ha; apply ih
            rw [SimpleGraph.comap_adj, seqGraph_adj] at hab
            simp only [Function.Embedding.coe_subtype] at hab
            have hb_ne : b.1.1.val ≠ i.val := Fin.val_ne_of_ne b.2
            rcases hab with h1 | h2 <;> omega
        have := hstep ⟨u0, hu0⟩ ⟨ud, hud⟩ p (by simp [u0, hi0])
        simp [ud] at this; omega
      have hle_encard : (2 : ℕ∞) ≤ S.encard := by
        by_contra hlt; push Not at hlt
        exact hnot_pre ((isVertexConnected_iff.mp hXκ).2 hlt)
      have hS_fin : S.Finite := Set.toFinite S
      have hS_ncard : S.ncard = X i := by
        let layerFin : Finset (SeqVert X) := Finset.univ.filter fun w : SeqVert X ↦ w.1 = i
        have hbij : #(Finset.univ : Finset (Fin (X i))) = #layerFin := by
          refine Finset.card_bij (fun (a : Fin (X i)) _ ↦ (⟨i, a⟩ : SeqVert X)) ?_ ?_ ?_
          · intro a _; simp [layerFin]
          · intro a _ b _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
          · intro w hw
            simp only [layerFin, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            rcases w with ⟨wi, wb⟩; subst hw; exact ⟨wb, Finset.mem_univ _, rfl⟩
        have hset : S = (layerFin : Set (SeqVert X)) := by ext w; simp [S, layerFin]
        rw [hset, Set.ncard_coe_finset, ← hbij, Finset.card_univ, Fintype.card_fin]
      rw [← hS_fin.cast_ncard_eq, hS_ncard] at hle_encard
      exact Nat.cast_le.mp hle_encard
    refine ⟨X, ⟨hX0, hXsum.trans hn, fun _ _ _ _ _ ↦ hXpos _, ?_, ?_, hXd⟩, fun _ ↦ hX2, ?_⟩
    · intro i
      let F : Finset (Sym2 (SeqVert X)) :=
        Finset.univ.image fun p : Fin (X i.castSucc) × Fin (X i.succ) ↦
          s((⟨i.castSucc, p.1⟩ : SeqVert X), (⟨i.succ, p.2⟩ : SeqVert X))
      have hnot_reach : ¬ ((SeqGraph X).deleteEdges (F : Set (Sym2 (SeqVert X)))).Reachable
          ⟨i.castSucc, ⟨0, hXpos _⟩⟩ ⟨i.succ, ⟨0, hXpos _⟩⟩ := by
        rintro ⟨p⟩
        have hstep : ∀ (u v : SeqVert X)
            (q : ((SeqGraph X).deleteEdges (F : Set (Sym2 (SeqVert X)))).Walk u v),
            u.1.val ≤ i.val → v.1.val ≤ i.val := by
          intro u v q
          induction q with
          | nil => exact id
          | @cons a b c hab _ ih =>
            intro ha; apply ih
            rw [deleteEdges_adj, seqGraph_adj] at hab
            rcases hab.1 with h1 | h2
            · by_contra hgt
              have ha_eq : a.1 = i.castSucc := Fin.ext (by simp; omega)
              have hb_eq : b.1 = i.succ := Fin.ext (by simp; omega)
              apply hab.2
              rw [Finset.mem_coe, Finset.mem_image]
              rcases a with ⟨al, ai⟩; rcases b with ⟨bl, bi⟩
              dsimp at ha_eq hb_eq; subst ha_eq hb_eq
              exact ⟨(ai, bi), Finset.mem_univ _, rfl⟩
            · omega
        have := hstep _ _ p (by simp)
        simp at this
      have hle_encard : (lam : ℕ∞) ≤ (F : Set (Sym2 (SeqVert X))).encard := by
        by_contra hlt; push Not at hlt
        exact hnot_reach (hXlam _ _ hlt)
      rw [← (Finset.finite_toSet F).cast_ncard_eq, Set.ncard_coe_finset] at hle_encard
      have hF_le : #F ≤ X i.castSucc * X i.succ :=
        (Finset.card_image_le).trans (by simp)
      exact (Nat.cast_le.mp hle_encard).trans hF_le
    · intro i
      let u0 : SeqVert X := ⟨i, ⟨0, hXpos i⟩⟩
      have hN : Nontrivial (SeqVert X) :=
        ⟨⟨⟨0, ⟨0, hXpos 0⟩⟩, ⟨Fin.last H.diam, ⟨0, hXpos _⟩⟩, fun h ↦ by
          have := congrArg (fun z : SeqVert X ↦ z.1.val) h
          simp at this
          omega⟩⟩
      have hdeg_le : (lam : ℕ∞) ≤ (SeqGraph X).degree u0 :=
        (isEdgeConnected_iff_le_edgeConnectivity.mp hXlam).trans
          (SimpleGraph.edgeConnectivity_le_degree u0)
      have hdeg_eq : (SeqGraph X).degree u0 = seqPrev X i + seqNext X i := by
        rw [← card_neighborFinset_eq_degree]
        let P : Finset (SeqVert X) := Finset.univ.filter fun z : SeqVert X ↦ z.1.val + 1 = i.val
        let Q : Finset (SeqVert X) := Finset.univ.filter fun z : SeqVert X ↦ i.val + 1 = z.1.val
        have hdisj : Disjoint P Q := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
          omega
        have hunion : (SeqGraph X).neighborFinset u0 = P ∪ Q := by
          ext z
          simp [P, Q, u0, or_comm]
        have hP : #P = seqPrev X i := by
          by_cases hi0 : 0 < i.val
          · rw [seqPrev_of_pos X hi0]
            have hbij : #(Finset.univ : Finset (Fin (X ⟨i.val - 1, by omega⟩))) = #P := by
              refine Finset.card_bij
                (fun (a : Fin (X ⟨i.val - 1, by omega⟩)) _ ↦
                  (⟨⟨i.val - 1, by omega⟩, a⟩ : SeqVert X))
                ?_ ?_ ?_
              · intro a _; simp [P]; omega
              · intro a _ b _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
              · intro z hz
                rcases z with ⟨zi, zb⟩
                simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hz
                obtain ⟨rfl⟩ : Nonempty (zi = ⟨i.val - 1,
                    Nat.lt_trans (Nat.sub_lt hi0 Nat.one_pos) i.isLt⟩) :=
                  ⟨Fin.ext (by dsimp only [Fin.val]; omega)⟩
                exact ⟨zb, Finset.mem_univ _, rfl⟩
            rw [← hbij, Finset.card_univ, Fintype.card_fin]
          · have hi_eq0 : i = 0 := Fin.ext (by simp at hi0; omega)
            subst hi_eq0
            rw [seqPrev_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro z _; simp
        have hQ : #Q = seqNext X i := by
          by_cases hid : i.val + 1 < H.diam + 1
          · rw [seqNext_of_lt X hid]
            have hbij : #(Finset.univ : Finset (Fin (X ⟨i.val + 1, hid⟩))) = #Q := by
              refine Finset.card_bij
                (fun (a : Fin (X ⟨i.val + 1, hid⟩)) _ ↦ (⟨⟨i.val + 1, hid⟩, a⟩ : SeqVert X))
                ?_ ?_ ?_
              · intro a _; simp [Q]
              · intro a _ b _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
              · intro z hz
                rcases z with ⟨zi, zb⟩
                simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hz
                obtain ⟨rfl⟩ : Nonempty (zi = ⟨i.val + 1, hid⟩) :=
                  ⟨Fin.ext (by dsimp only [Fin.val]; omega)⟩
                exact ⟨zb, Finset.mem_univ _, rfl⟩
            rw [← hbij, Finset.card_univ, Fintype.card_fin]
          · have hi_last : i = Fin.last H.diam := Fin.ext (by have := i.isLt; simp; omega)
            subst hi_last
            rw [seqNext_last, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro z _; simp; omega
        rw [hunion, Finset.card_union_of_disjoint hdisj, hP, hQ]
      rw [hdeg_eq] at hdeg_le
      exact Nat.cast_le.mp hdeg_le
    · calc
        #G.edgeFinset ≤ #H.edgeFinset := Finset.card_le_card fun e he ↦ by
          rw [mem_edgeFinset] at he ⊢
          exact edgeSet_mono hGH he
        _ = #(SeqGraph X).edgeFinset := iso.card_edgeFinset_eq
        _ = seqF X := card_edgeFinset_seqGraph X
  · obtain ⟨X, hB, hle⟩ := exists_seq_edgeConnLayerSeq_of_isEdgeConnected G hBip hconn hlam hd hn
    exact ⟨X, hB, fun h ↦ by omega, hle⟩

/-- **Theorem 4.7** (`d \ge 6`, `\lambda \in \{2, 3, 4\}`): For any `λ`-edge-connected bipartite
graph `G` of order `n` and diameter `d \ge 6` (with `G.IsVertexConnected 2` when `\lambda \in
  \{3, 4\}`
to rule out interior cut-vertex distance layers `n_i = 1`, and `(d, \lambda) ≠ (6, 4)` when
`n \ge 2d + 8`), `#G.edgeFinset \le #(SeqGraph (lambdaExtremalSeq n d lam)).edgeFinset`. -/
theorem theorem4_7_card_edgeFinset_le {V : Type*} [Fintype V]
    {n d lam : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hlam : G.IsEdgeConnected lam)
    (hno1 : 3 ≤ lam → G.IsVertexConnected 2)
    (h64 : lam = 4 → 7 ≤ d ∨ n ≤ 2 * d + 7)
    (hd : 6 ≤ d) (hlam_range : lam = 2 ∨ lam = 3 ∨ lam = 4)
    (hn : Fintype.card V = n) (hdiam : G.diam = d) :
    #G.edgeFinset ≤ #(SeqGraph (lambdaExtremalSeq n d lam)).edgeFinset := by
  subst hdiam
  obtain ⟨X, hB, hno1X, hle⟩ :=
    exists_seq_edgeConnLayerSeq_and_noInteriorOne G hBip hconn hlam hno1 (by omega) hn
  rw [card_edgeFinset_seqGraph]
  exact hle.trans (seqF_le_lambdaExtremalSeq_of_edgeConnLayerSeq
    (edgeExtremalAdmissible_of_edgeConnLayerSeq hd hlam_range hB) h64 hB hno1X)

/-- Unconditional **Theorem 4.7** for `2`-edge-connected bipartite graphs (`\lambda = 2`,
  `d \ge 6`):
no vertex-connectivity hypothesis is needed when `\lambda = 2`. -/
theorem theorem4_7_card_edgeFinset_le_lam2 {V : Type*} [Fintype V]
    {n d : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hlam : G.IsEdgeConnected 2)
    (hd : 6 ≤ d) (hn : Fintype.card V = n) (hdiam : G.diam = d) :
    #G.edgeFinset ≤ #(SeqGraph (lambdaExtremalSeq n d 2)).edgeFinset :=
  theorem4_7_card_edgeFinset_le G hBip hconn hlam (fun h ↦ by omega) (fun h ↦ by omega)
    hd (Or.inl rfl) hn hdiam

/-! ### `Theorem 4.5` (`d \in \{3, 4, 5\}`) -/

private lemma prod_le_halves {a b : ℕ} :
    a * b ≤ ((a + b) / 2) * ((a + b + 1) / 2) := by
  rcases Nat.even_or_odd (a + b) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 : (a + b) / 2 = k := by omega
    have h2 : (a + b + 1) / 2 = k := by omega
    rw [h1, h2]
    zify at hk ⊢
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  · have h1 : (a + b) / 2 = k := by omega
    have h2 : (a + b + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    rcases (by omega : a + 1 ≤ b ∨ b + 1 ≤ a) with hlt | hlt
    · zify at hk hlt ⊢
      nlinarith [sq_nonneg ((b : ℤ) - (a : ℤ) - 1)]
    · zify at hk hlt ⊢
      nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ) - 1)]

private lemma edgeConnLayerSeq_cast_last_eq_one {n d lam m : ℕ}
    (hd : d = m) {X0 : Fin (d + 1) → ℕ} (hB0 : EdgeConnLayerSeq n d lam X0) :
    X0 ((Fin.last m).cast (by omega)) = 1 := by
  have : ((Fin.last m).cast (by omega) : Fin (d + 1)) = Fin.last d := Fin.ext (by simp [hd])
  rw [this]; exact hB0.b6

private theorem theorem4_5_diam3 {V : Type*} [Fintype V]
    {n lam : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hlam : G.IsEdgeConnected lam)
    (hn : Fintype.card V = n) (hdiam : G.diam = 3) :
    2 * lam + 2 ≤ n ∧
      #G.edgeFinset ≤ #(SeqGraph ![1, (n - 2) / 2, (n - 1) / 2, 1]).edgeFinset := by
  obtain ⟨X0, hB0, hle0⟩ :=
    exists_seq_edgeConnLayerSeq_of_isEdgeConnected G hBip hconn hlam (by omega) hn
  let X : Fin 4 → ℕ := fun i ↦ X0 (i.cast (by omega))
  have hsum : ∑ i : Fin 4, X i = n := (sum_fin_cast_eq (by omega) X0).trans hB0.b2
  have hf_eq : seqF X = seqF X0 := seqF_fin_cast_eq (by omega) X0
  rw [Fin.sum_univ_four] at hsum
  have h0 : X 0 = 1 := hB0.b1
  have h3 : X 3 = 1 := edgeConnLayerSeq_cast_last_eq_one hdiam hB0
  have hx1 : lam ≤ X 1 := by
    have hb4 := hB0.b4 ⟨0, by omega⟩
    have hc : (⟨0, by omega⟩ : Fin G.diam).castSucc = 0 := rfl
    have hs : (⟨0, by omega⟩ : Fin G.diam).succ = (1 : Fin 4).cast (by omega) := rfl
    rw [hc, hs, hB0.b1, one_mul] at hb4; exact hb4
  have hx2 : lam ≤ X 2 := by
    have hb4 := hB0.b4 ⟨2, by omega⟩
    have hc : (⟨2, by omega⟩ : Fin G.diam).castSucc = (2 : Fin 4).cast (by omega) := rfl
    have hs : (⟨2, by omega⟩ : Fin G.diam).succ = Fin.last G.diam := Fin.ext (by simp [hdiam])
    rw [hc, hs, hB0.b6, mul_one] at hb4; exact hb4
  have hn_ge : 2 * lam + 2 ≤ n := by omega
  refine ⟨hn_ge, ?_⟩
  rw [card_edgeFinset_seqGraph]
  have hfX : seqF X = (n - 2) + X 1 * X 2 := by
    rw [seqF_def, Fin.sum_univ_three]
    change X 0 * X 1 + X 1 * X 2 + X 2 * X 3 = _
    rw [h0, h3]; omega
  have hf_ext : seqF ![1, (n - 2) / 2, (n - 1) / 2, 1] =
      (n - 2) + ((n - 2) / 2) * ((n - 1) / 2) := by
    rw [seqF_def, Fin.sum_univ_three]
    change 1 * ((n - 2) / 2) + ((n - 2) / 2) * ((n - 1) / 2) + ((n - 1) / 2) * 1 = _
    omega
  have hprod := prod_le_halves (a := X 1) (b := X 2)
  have h12 : X 1 + X 2 = n - 2 := by omega
  rw [h12, show n - 2 + 1 = n - 1 by omega] at hprod
  omega

private lemma diam4_bound_arith {x1 x2 x3 lam n : ℕ}
    (hx1 : lam ≤ x1) (hx3 : lam ≤ x3) (hsum : 1 + x1 + x2 + x3 + 1 = n) :
    if n ≤ 4 * lam + 1 then
      (x1 + x3) * (x2 + 1) ≤ (2 * lam) * (n - 2 * lam - 1)
    else if Even n then
      (x1 + x3) * (x2 + 1) ≤ (n / 2) * (n / 2 - 1)
    else
      (x1 + x3) * (x2 + 1) ≤ ((n - 1) / 2) * ((n - 1) / 2) := by
  by_cases hn_small : n ≤ 4 * lam + 1
  · simp only [hn_small, ↓reduceIte]
    have hAB : (x1 + x3) + (x2 + 1) = (2 * lam) + (n - 2 * lam - 1) := by omega
    zify [show 2 * lam + 1 ≤ n by omega] at hAB hx1 hx3 hn_small ⊢
    nlinarith
  · simp only [hn_small, ↓reduceIte]
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte]
      obtain ⟨k, rfl⟩ := hev
      have hk2 : (k + k) / 2 = k := by omega
      rw [hk2]
      have hAB : (x1 + x3) + (x2 + 1) = k + (k - 1) := by omega
      rcases (by omega : (x1 + x3) + 1 ≤ x2 + 1 ∨ (x2 + 1) + 1 ≤ x1 + x3) with hlt | hlt
      · zify [show 1 ≤ k by omega] at hAB hlt ⊢
        nlinarith [sq_nonneg (((x2 : ℤ) + 1) - ((x1 : ℤ) + (x3 : ℤ)) - 1)]
      · zify [show 1 ≤ k by omega] at hAB hlt ⊢
        nlinarith [sq_nonneg (((x1 : ℤ) + (x3 : ℤ)) - ((x2 : ℤ) + 1) - 1)]
    · simp only [hev, ↓reduceIte]
      rw [Nat.not_even_iff_odd] at hev
      obtain ⟨k, rfl⟩ := hev
      have hk2 : (2 * k + 1 - 1) / 2 = k := by omega
      rw [hk2]
      have hAB : (x1 + x3) + (x2 + 1) = k + k := by omega
      zify at hAB ⊢
      nlinarith [sq_nonneg ((x1 : ℤ) + (x3 : ℤ) - ((x2 : ℤ) + 1))]

private theorem theorem4_5_diam4 {V : Type*} [Fintype V]
    {n lam : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hlam : G.IsEdgeConnected lam)
    (hn : Fintype.card V = n) (hdiam : G.diam = 4) :
    3 * lam + 1 ≤ n ∧
      if n ≤ 4 * lam + 1 then
        #G.edgeFinset ≤ #(SeqGraph ![1, lam, n - 2 * lam - 2, lam, 1]).edgeFinset
      else if Even n then
        #G.edgeFinset ≤ #(SeqGraph ![1, lam, (n - 4) / 2, (n - 2 * lam) / 2, 1]).edgeFinset
      else
        #G.edgeFinset ≤
          #(SeqGraph ![1, lam, (n - 3) / 2, (n - 2 * lam - 1) / 2, 1]).edgeFinset := by
  obtain ⟨X0, hB0, hle0⟩ :=
    exists_seq_edgeConnLayerSeq_of_isEdgeConnected G hBip hconn hlam (by omega) hn
  let X : Fin 5 → ℕ := fun i ↦ X0 (i.cast (by omega))
  have hsum : ∑ i : Fin 5, X i = n := (sum_fin_cast_eq (by omega) X0).trans hB0.b2
  have hf_eq : seqF X = seqF X0 := seqF_fin_cast_eq (by omega) X0
  rw [Fin.sum_univ_five] at hsum
  have h0 : X 0 = 1 := hB0.b1
  have h4 : X 4 = 1 := edgeConnLayerSeq_cast_last_eq_one hdiam hB0
  have hx1 : lam ≤ X 1 := by
    have hb4 := hB0.b4 ⟨0, by omega⟩
    have hc : (⟨0, by omega⟩ : Fin G.diam).castSucc = 0 := rfl
    have hs : (⟨0, by omega⟩ : Fin G.diam).succ = (1 : Fin 5).cast (by omega) := rfl
    rw [hc, hs, hB0.b1, one_mul] at hb4; exact hb4
  have hx3 : lam ≤ X 3 := by
    have hb4 := hB0.b4 ⟨3, by omega⟩
    have hc : (⟨3, by omega⟩ : Fin G.diam).castSucc = (3 : Fin 5).cast (by omega) := rfl
    have hs : (⟨3, by omega⟩ : Fin G.diam).succ = Fin.last G.diam := Fin.ext (by simp [hdiam])
    rw [hc, hs, hB0.b6, mul_one] at hb4; exact hb4
  have hx2 : lam - 1 ≤ X 2 := by
    have hb5 := hB0.b5 ⟨1, by omega⟩
    have hp : seqPrev X0 ⟨1, by omega⟩ = 1 := by
      rw [seqPrev_of_pos X0 (by simp)]
      exact (Fin.ext (by simp) : (⟨1 - 1, _⟩ : Fin (G.diam + 1)) = 0) ▸ hB0.b1
    have hn' : seqNext X0 ⟨1, by omega⟩ = X 2 := seqNext_of_lt X0 (by simp; omega)
    rw [hp, hn'] at hb5; omega
  have hsum' : 1 + X 1 + X 2 + X 3 + 1 = n := by omega
  have hn_ge : 3 * lam + 1 ≤ n := by omega
  refine ⟨hn_ge, ?_⟩
  have hfX : seqF X = (X 1 + X 3) * (X 2 + 1) := by
    rw [seqF_def, Fin.sum_univ_four]
    change X 0 * X 1 + X 1 * X 2 + X 2 * X 3 + X 3 * X 4 = _
    rw [h0, h4]; ring
  have hleX : #G.edgeFinset ≤ (X 1 + X 3) * (X 2 + 1) := (hle0.trans_eq hf_eq.symm).trans_eq hfX
  have harith := diam4_bound_arith hx1 hx3 hsum'
  by_cases hn_small : n ≤ 4 * lam + 1
  · simp only [hn_small, ↓reduceIte, card_edgeFinset_seqGraph] at harith ⊢
    have hf_ext : seqF ![1, lam, n - 2 * lam - 2, lam, 1] =
        (2 * lam) * (n - 2 * lam - 1) := by
      rw [seqF_def, Fin.sum_univ_four]
      change 1 * lam + lam * (n - 2 * lam - 2) + (n - 2 * lam - 2) * lam + lam * 1 = _
      have hsub : n - 2 * lam - 1 = (n - 2 * lam - 2) + 1 := by omega
      rw [hsub]; ring
    exact hleX.trans (harith.trans_eq hf_ext.symm)
  · simp only [hn_small, ↓reduceIte] at harith ⊢
    by_cases hev : Even n
    · simp only [hev, ↓reduceIte, card_edgeFinset_seqGraph] at harith ⊢
      obtain ⟨k, rfl⟩ := hev
      have hf_ext : seqF ![1, lam, (k + k - 4) / 2, (k + k - 2 * lam) / 2, 1] =
          ((k + k) / 2) * ((k + k) / 2 - 1) := by
        rw [seqF_def, Fin.sum_univ_four]
        change 1 * lam + lam * ((k + k - 4) / 2) + ((k + k - 4) / 2) * ((k + k - 2 * lam) / 2) +
          ((k + k - 2 * lam) / 2) * 1 = _
        have e1 : (k + k - 4) / 2 = k - 2 := by omega
        have e2 : (k + k - 2 * lam) / 2 = k - lam := by omega
        have e3 : (k + k) / 2 = k := by omega
        rw [e1, e2, e3]
        have hpos2 : 1 ≤ X 2 := edgeConnLayerSeq_pos (by omega) hB0 ⟨2, by omega⟩
        zify [show lam ≤ k by omega, show 1 ≤ k by omega]
        rw [Nat.cast_sub (show 2 ≤ k by omega)]; push_cast; ring
      exact hleX.trans (harith.trans_eq hf_ext.symm)
    · simp only [hev, ↓reduceIte, card_edgeFinset_seqGraph] at harith ⊢
      rw [Nat.not_even_iff_odd] at hev
      obtain ⟨k, rfl⟩ := hev
      have hf_ext : seqF ![1, lam, (2 * k + 1 - 3) / 2, (2 * k + 1 - 2 * lam - 1) / 2, 1] =
          ((2 * k + 1 - 1) / 2) * ((2 * k + 1 - 1) / 2) := by
        rw [seqF_def, Fin.sum_univ_four]
        change 1 * lam + lam * ((2 * k + 1 - 3) / 2) +
          ((2 * k + 1 - 3) / 2) * ((2 * k + 1 - 2 * lam - 1) / 2) +
          ((2 * k + 1 - 2 * lam - 1) / 2) * 1 = _
        have e1 : (2 * k + 1 - 3) / 2 = k - 1 := by omega
        have e2 : (2 * k + 1 - 2 * lam - 1) / 2 = k - lam := by omega
        have e3 : (2 * k + 1 - 1) / 2 = k := by omega
        rw [e1, e2, e3]
        zify [show 1 ≤ k by omega, show lam ≤ k by omega]; ring
      exact hleX.trans (harith.trans_eq hf_ext.symm)

private lemma diam5_shift_arith {x1 x2 x3 x4 lam : ℕ}
    (hx1 : lam ≤ x1) (hx4 : lam ≤ x4) (hlam : 1 ≤ lam) :
    x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4 ≤
      2 * lam + lam * ((x2 + (x4 - lam)) + (x3 + (x1 - lam))) +
        (x2 + (x4 - lam)) * (x3 + (x1 - lam)) := by
  zify [hx1, hx4, hlam]
  zify at hx1 hx4 hlam
  have h1 : 0 ≤ (x1 : ℤ) - lam := sub_nonneg.mpr hx1
  have h4 : 0 ≤ (x4 : ℤ) - lam := sub_nonneg.mpr hx4
  have hl : (0 : ℤ) ≤ (lam : ℤ) - 1 := by omega
  have hprod1 : 0 ≤ ((x1 : ℤ) - lam) * ((x4 : ℤ) - lam) := mul_nonneg h1 h4
  have hprod2 : 0 ≤ ((lam : ℤ) - 1) * (((x1 : ℤ) - lam) + ((x4 : ℤ) - lam)) :=
    mul_nonneg hl (add_nonneg h1 h4)
  have hdiff :
      (2 * (lam : ℤ) + lam * (x2 + (x4 - lam) + (x3 + (x1 - lam))) +
        (x2 + (x4 - lam)) * (x3 + (x1 - lam))) -
      (x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4) =
      ((x1 : ℤ) - lam) * ((x4 : ℤ) - lam) +
        ((lam : ℤ) - 1) * (((x1 : ℤ) - lam) + ((x4 : ℤ) - lam)) := by ring
  linarith

private theorem theorem4_5_diam5 {V : Type*} [Fintype V]
    {n lam : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hlam : G.IsEdgeConnected lam)
    (hlam1 : 1 ≤ lam) (hn : Fintype.card V = n) (hdiam : G.diam = 5) :
    4 * lam ≤ n ∧
      #G.edgeFinset ≤
        #(SeqGraph ![1, lam, (n - 2 * lam - 2) / 2, (n - 2 * lam - 1) / 2, lam,
          1]).edgeFinset := by
  obtain ⟨X0, hB0, hle0⟩ :=
    exists_seq_edgeConnLayerSeq_of_isEdgeConnected G hBip hconn hlam (by omega) hn
  let X : Fin 6 → ℕ := fun i ↦ X0 (i.cast (by omega))
  have hsum : ∑ i : Fin 6, X i = n := (sum_fin_cast_eq (by omega) X0).trans hB0.b2
  have hf_eq : seqF X = seqF X0 := seqF_fin_cast_eq (by omega) X0
  rw [Fin.sum_univ_six] at hsum
  have h0 : X 0 = 1 := hB0.b1
  have h5 : X 5 = 1 := edgeConnLayerSeq_cast_last_eq_one hdiam hB0
  have hx1 : lam ≤ X 1 := by
    have hb4 := hB0.b4 ⟨0, by omega⟩
    have hc : (⟨0, by omega⟩ : Fin G.diam).castSucc = 0 := rfl
    have hs : (⟨0, by omega⟩ : Fin G.diam).succ = (1 : Fin 6).cast (by omega) := rfl
    rw [hc, hs, hB0.b1, one_mul] at hb4; exact hb4
  have hx4 : lam ≤ X 4 := by
    have hb4 := hB0.b4 ⟨4, by omega⟩
    have hc : (⟨4, by omega⟩ : Fin G.diam).castSucc = (4 : Fin 6).cast (by omega) := rfl
    have hs : (⟨4, by omega⟩ : Fin G.diam).succ = Fin.last G.diam := Fin.ext (by simp [hdiam])
    rw [hc, hs, hB0.b6, mul_one] at hb4; exact hb4
  have hx2 : lam - 1 ≤ X 2 := by
    have hb5 := hB0.b5 ⟨1, by omega⟩
    have hp : seqPrev X0 ⟨1, by omega⟩ = 1 := by
      rw [seqPrev_of_pos X0 (by simp)]
      exact (Fin.ext (by simp) : (⟨1 - 1, _⟩ : Fin (G.diam + 1)) = 0) ▸ hB0.b1
    have hn' : seqNext X0 ⟨1, by omega⟩ = X 2 := seqNext_of_lt X0 (by simp; omega)
    rw [hp, hn'] at hb5; omega
  have hx3 : lam - 1 ≤ X 3 := by
    have hb5 := hB0.b5 ⟨4, by omega⟩
    have hp : seqPrev X0 ⟨4, by omega⟩ = X 3 := by
      rw [seqPrev_of_pos X0 (by simp)]
      exact congrArg X0 (Fin.ext (by simp))
    have hn' : seqNext X0 ⟨4, by omega⟩ = 1 := by
      rw [seqNext_of_lt X0 (by simp; omega)]
      exact (Fin.ext (by simp [hdiam]) : (⟨4 + 1, _⟩ : Fin (G.diam + 1)) =
        Fin.last G.diam) ▸ hB0.b6
    rw [hp, hn'] at hb5; omega
  have hn_ge : 4 * lam ≤ n := by omega
  refine ⟨hn_ge, ?_⟩
  rw [card_edgeFinset_seqGraph]
  have hfX : seqF X = X 1 + X 1 * X 2 + X 2 * X 3 + X 3 * X 4 + X 4 := by
    rw [seqF_def, Fin.sum_univ_five]
    change X 0 * X 1 + X 1 * X 2 + X 2 * X 3 + X 3 * X 4 + X 4 * X 5 = _
    rw [h0, h5]; ring
  have hleX : #G.edgeFinset ≤ X 1 + X 1 * X 2 + X 2 * X 3 + X 3 * X 4 + X 4 :=
    (hle0.trans_eq hf_eq.symm).trans_eq hfX
  set a := (n - 2 * lam - 2) / 2
  set b := (n - 2 * lam - 1) / 2
  have hf_ext : seqF ![1, lam, a, b, lam, 1] = 2 * lam + lam * (a + b) + a * b := by
    rw [seqF_def, Fin.sum_univ_five]
    change 1 * lam + lam * a + a * b + b * lam + lam * 1 = _
    ring
  rw [hf_ext]
  have hshift : X 1 + X 1 * X 2 + X 2 * X 3 + X 3 * X 4 + X 4 ≤
      2 * lam + lam * ((X 2 + (X 4 - lam)) + (X 3 + (X 1 - lam))) +
        (X 2 + (X 4 - lam)) * (X 3 + (X 1 - lam)) :=
    diam5_shift_arith hx1 hx4 hlam1
  have hprod := prod_le_halves (a := X 2 + (X 4 - lam)) (b := X 3 + (X 1 - lam))
  have hsum_y : (X 2 + (X 4 - lam)) + (X 3 + (X 1 - lam)) = n - 2 * lam - 2 := by omega
  have hab_sum : a + b = n - 2 * lam - 2 := by
    have hm : n - 2 * lam - 1 = (n - 2 * lam - 2) + 1 := by omega
    dsimp only [a, b]; rw [hm]; omega
  have hab_prod :
      ((X 2 + (X 4 - lam)) + (X 3 + (X 1 - lam))) / 2 *
        (((X 2 + (X 4 - lam)) + (X 3 + (X 1 - lam)) + 1) / 2) = a * b := by
    rw [hsum_y]; dsimp only [a, b]; congr 2; omega
  rw [hsum_y, ← hab_sum] at hshift
  rw [hab_prod] at hprod
  exact hleX.trans (hshift.trans (Nat.add_le_add_left hprod _))

/-- **Theorem 4.5** (`d \in \{3, 4, 5\}`, stated in the paper for `\lambda \in \{2, 3, 4\}` and
holding for every `\lambda \ge 1`): Sharp upper bounds on the size of a `λ`-edge-connected
bipartite graph `G` of order `n` and diameter `d \in \{3, 4, 5\}` (with the corrected fourth part
`(n - 2\lambda - 1)/2` in `(b)` for `d = 4` and odd `n \ge 4\lambda + 2`). -/
theorem theorem4_5_small_diam_le {V : Type*} [Fintype V]
    {n d lam : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hconn : G.Connected) (hlam : G.IsEdgeConnected lam)
    (hlam1 : 1 ≤ lam) (hn : Fintype.card V = n) (hdiam : G.diam = d)
    (hd : d = 3 ∨ d = 4 ∨ d = 5) :
    if d = 3 then
      2 * lam + 2 ≤ n ∧
        #G.edgeFinset ≤ #(SeqGraph ![1, (n - 2) / 2, (n - 1) / 2, 1]).edgeFinset
    else if d = 4 then
      3 * lam + 1 ≤ n ∧
        if n ≤ 4 * lam + 1 then
          #G.edgeFinset ≤ #(SeqGraph ![1, lam, n - 2 * lam - 2, lam, 1]).edgeFinset
        else if Even n then
          #G.edgeFinset ≤ #(SeqGraph ![1, lam, (n - 4) / 2, (n - 2 * lam) / 2, 1]).edgeFinset
        else
          #G.edgeFinset ≤ #(SeqGraph ![1, lam, (n - 3) / 2, (n - 2 * lam - 1) / 2, 1]).edgeFinset
    else
      4 * lam ≤ n ∧
        #G.edgeFinset ≤
          #(SeqGraph ![1, lam, (n - 2 * lam - 2) / 2, (n - 2 * lam - 1) / 2, lam,
            1]).edgeFinset := by
  rcases hd with rfl | rfl | rfl
  · simp only [↓reduceIte]; exact theorem4_5_diam3 G hBip hconn hlam hn hdiam
  · simp only [show (4 : ℕ) ≠ 3 by omega, ↓reduceIte]
    exact theorem4_5_diam4 G hBip hconn hlam hn hdiam
  · simp only [show (5 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte]
    exact theorem4_5_diam5 G hBip hconn hlam hlam1 hn hdiam

end Papers.arxiv_2509_01825
