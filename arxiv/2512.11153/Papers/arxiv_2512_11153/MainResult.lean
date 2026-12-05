module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
"Concerning FAT Colorings of Graphs", arXiv:2512.11153 (v1),
https://arxiv.org/abs/2512.11153. Original paper copyright (c) 2025 Saeed Shaebani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_11153.Constructions
public import Papers.arxiv_2512_11153.FatColoring

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Existence of Regular Graphs Admitting FAT Colorings

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
Question 2 (`\label{Q8}`, lines 282–291) and Theorem 2.1 (`\label{positive}`, lines 307–412)
from Section 2 of Saeed Shaebani, *Concerning FAT Colorings of Graphs*
(`Fat_Alpha_Less_Than.tex`, `arXiv:2512.11153v1`), built on the
canonical `Mathlib` / `PaperLib` `SimpleGraph` carriers (`SimpleGraph.IsRegularOfDegree`,
`SimpleGraph.minDegree`, `SimpleGraph.cliqueNum`, `SimpleGraph.IsFairTolerantColoringWith`,
`SimpleGraph.HomEquiv`, and `SimpleGraph.uniformDisjointCliques`):

1. **Disjoint-cliques FAT colorings ($\alpha = 0, \beta = 1$, lines 318–329)**:
   for every `k` and `0 < m`, `Prod.fst` is a FAT `k`-coloring of `uniformDisjointCliques k m`
   with parameters `0` and `1` (`isFairTolerantColoringWith_uniformDisjointCliques`,
   `isFairTolerantColorableWith_uniformDisjointCliques`), for `0 < k` the shifted family
   `uniformDisjointCliques k (i + 2)` (`i : ℕ`) is pairwise non-homomorphically equivalent
   (`pairwise_not_homEquiv_uniformDisjointCliques`), and `(k, n) = (2, 1)` gives a concrete
   zero-degree witness (`counterexample_alpha_zero_n_one`).
2. **Shaebani's Cartesian product FAT colorings ($\alpha > 0$, lines 330–411)**:
   for `1 < k`, `0 < a`, and `(k - 1) * a ≤ b`, `shaebaniGraph k a (b - (k - 1) * a + 1)` is
   `b`-regular (`isRegularOfDegree_shaebaniGraph_of_le`) and `fun u ↦ u.1.1` is a FAT `k`-coloring
   with parameters `a / b` and `(b - (k - 1) * a) / b`
   (`isFairTolerantColoringWith_shaebaniGraph`, `isFairTolerantColorableWith_shaebaniGraph`).
3. **Main existence theorem and Question 2**:
   `exists_seq_regular_isFairTolerantColorableWith` and
   `exists_minDegree_pos_isFairTolerantColorableWith`.
4. **Concrete non-degenerate joint-hypothesis witnesses ($k = 3, \alpha = \beta = 1 / 3$)**:
   `isFairTolerantColoringWith_shaebaniGraph_three_five_six`,
   `exists_seq_regular_isFairTolerantColorableWith_three_one_third`, and
   `exists_minDegree_pos_isFairTolerantColorableWith_three_one_third`.

## Main declarations

* `Papers.arxiv_2512_11153.isFairTolerantColoringWith_uniformDisjointCliques`,
  `Papers.arxiv_2512_11153.isFairTolerantColorableWith_uniformDisjointCliques`,
  `Papers.arxiv_2512_11153.pairwise_not_homEquiv_uniformDisjointCliques`,
  `Papers.arxiv_2512_11153.counterexample_alpha_zero_n_one`
* `Papers.arxiv_2512_11153.isRegularOfDegree_shaebaniGraph_of_le`,
  `Papers.arxiv_2512_11153.isFairTolerantColoringWith_shaebaniGraph`,
  `Papers.arxiv_2512_11153.isFairTolerantColorableWith_shaebaniGraph`
* `Papers.arxiv_2512_11153.exists_seq_regular_isFairTolerantColorableWith`,
  `Papers.arxiv_2512_11153.exists_minDegree_pos_isFairTolerantColorableWith`
* `Papers.arxiv_2512_11153.isFairTolerantColoringWith_shaebaniGraph_three_five_six`,
  `Papers.arxiv_2512_11153.exists_seq_regular_isFairTolerantColorableWith_three_one_third`,
  `Papers.arxiv_2512_11153.exists_minDegree_pos_isFairTolerantColorableWith_three_one_third`

## Source correspondence

Corresponds to Question 2 and Theorem 2.1 in Section 2 of
`Fat_Alpha_Less_Than.tex` (`arXiv:2512.11153v1`):

* Section 2, $\alpha = 0$ case (lines 318–329):
  `isFairTolerantColoringWith_uniformDisjointCliques`,
  `isFairTolerantColorableWith_uniformDisjointCliques`,
  `pairwise_not_homEquiv_uniformDisjointCliques`, `counterexample_alpha_zero_n_one`.
* Section 2, $\alpha > 0$ case (lines 330–411):
  `isRegularOfDegree_shaebaniGraph_of_le`, `isFairTolerantColoringWith_shaebaniGraph`,
  `isFairTolerantColorableWith_shaebaniGraph`.
* Section 2, `\label{positive}` (lines 307–412):
  `exists_seq_regular_isFairTolerantColorableWith` (and benchmark
  `exists_seq_regular_isFairTolerantColorableWith_three_one_third`,
  `isFairTolerantColoringWith_shaebaniGraph_three_five_six`).
* Section 2, Question 2 (`\label{Q8}`, lines 282–291):
  `exists_minDegree_pos_isFairTolerantColorableWith` (and benchmark
  `exists_minDegree_pos_isFairTolerantColorableWith_three_one_third`).

## Formalization notes

In the $\alpha = 0$ branch of the proof of `\label{positive}` (`arXiv:2512.11153v1`, lines
318–328), $G_n$ is defined for $n \ge 1$ as the disjoint union of $k$ complete graphs of order $n$;
at $n = 1$, $G_1 \cong \overline{K}_k$ is $0$-regular rather than of positive degree
(`not_exists_pos_isRegularOfDegree_uniformDisjointCliques_one`, instantiated concretely at `k = 2`
by `counterexample_alpha_zero_n_one`). Indexing the $\mathbb{N}$-sequence by
`uniformDisjointCliques k (n + 2)` (clique order $n + 2 \ge 2$) ensures every term is
$(n + 1)$-regular of positive degree while preserving distinct clique numbers
(`pairwise_not_homEquiv_uniformDisjointCliques`). See `## Formalization Notes` in
`Papers/arxiv_2512_11153/README.md`.
-/

public section

namespace Papers.arxiv_2512_11153

open SimpleGraph

/-! ### 1. FAT Colorings of Disjoint Unions of Complete Graphs ($\alpha = 0$) -/

section UniformDisjointCliquesFatColoring

/-- For every `k` and positive clique order `0 < m`, the first-coordinate projection `Prod.fst` on
`uniformDisjointCliques k m` is a FAT `k`-coloring with parameters `0` and `1`. -/
theorem isFairTolerantColoringWith_uniformDisjointCliques (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (uniformDisjointCliques k m).IsFairTolerantColoringWith Prod.fst 0 1 := by
  refine (isRegularOfDegree_isFairTolerantColoringWith_iff
    (isRegularOfDegree_uniformDisjointCliques k m) Prod.fst 0 1).mpr
    ⟨fun r ↦ ⟨(r, ⟨0, hm⟩), rfl⟩, ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
      fun v r hne ↦ ?_, fun v ↦ ?_⟩
  · rw [neighborInterCard_fst_uniformDisjointCliques_of_ne hne, Nat.cast_zero, zero_mul]
  · rw [neighborInterCard_fst_uniformDisjointCliques_eq v, one_mul]

/-- For every `k` and positive clique order `0 < m`, `uniformDisjointCliques k m` admits a FAT
`k`-coloring with parameters `0` and `1`. -/
theorem isFairTolerantColorableWith_uniformDisjointCliques (k : ℕ) {m : ℕ} (hm : 0 < m) :
    IsFairTolerantColorableWith (uniformDisjointCliques k m) k 0 1 :=
  isFairTolerantColorableWith_iff.mpr
    ⟨Prod.fst, isFairTolerantColoringWith_uniformDisjointCliques k hm⟩

/-- For `0 < k`, the graphs `uniformDisjointCliques k (i + 2)` (`i : ℕ`) are pairwise not
homomorphically equivalent because their clique numbers `i + 2` are pairwise distinct. -/
theorem pairwise_not_homEquiv_uniformDisjointCliques {k : ℕ} (hk : 0 < k) :
    Pairwise (fun i j : ℕ ↦
      ¬ HomEquiv (uniformDisjointCliques k (i + 2)) (uniformDisjointCliques k (j + 2))) := by
  intro i j hij
  apply not_homEquiv_of_cliqueNum_ne
  rw [cliqueNum_uniformDisjointCliques hk (i + 2), cliqueNum_uniformDisjointCliques hk (j + 2)]
  omega

/-- Concrete `α = 0, n = 1` witness showing that `uniformDisjointCliques 2 1` on `Fin 2 × Fin 1`
admits a FAT `2`-coloring with parameters `0` and `1`, yet is not regular of any positive
degree. -/
theorem counterexample_alpha_zero_n_one :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      IsFairTolerantColorableWith G 2 0 1 ∧ ¬ ∃ d > 0, G.IsRegularOfDegree d := by
  classical
  refine ⟨Fin 2 × Fin 1, inferInstance, ⟨(0, 0)⟩, uniformDisjointCliques 2 1,
    Classical.decRel _, isFairTolerantColorableWith_uniformDisjointCliques 2 Nat.zero_lt_one, ?_⟩
  rintro ⟨d, hd, hreg⟩
  refine not_exists_pos_isRegularOfDegree_uniformDisjointCliques_one (k := 2) (by decide)
    ⟨d, hd, fun v ↦ ?_⟩
  have hv := hreg v
  rw [← ncard_neighborSet] at hv ⊢
  exact hv

end UniformDisjointCliquesFatColoring

/-! ### 2. FAT Colorings of Shaebani's Cartesian Product Graphs ($\alpha > 0$) -/

section ShaebaniGraphFatColoring

/-- Whenever `(k - 1) * a ≤ b`, `shaebaniGraph k a (b - (k - 1) * a + 1)` is regular of degree
`b`. -/
theorem isRegularOfDegree_shaebaniGraph_of_le {k a b : ℕ} (hab : (k - 1) * a ≤ b) :
    (shaebaniGraph k a (b - (k - 1) * a + 1)).IsRegularOfDegree b := by
  intro u
  rw [degree_shaebaniGraph]
  omega

/-- For `1 < k`, `0 < a`, and `(k - 1) * a ≤ b`, the first-coordinate projection `fun u ↦ u.1.1`
on `shaebaniGraph k a (b - (k - 1) * a + 1)` is a FAT `k`-coloring with parameters `a / b` and
`(b - (k - 1) * a) / b`. -/
theorem isFairTolerantColoringWith_shaebaniGraph {k a b : ℕ} (hk : 1 < k) (ha : 0 < a)
    (hab : (k - 1) * a ≤ b) :
    (shaebaniGraph k a (b - (k - 1) * a + 1)).IsFairTolerantColoringWith (fun u ↦ u.1.1)
      ((a : ℝ) / (b : ℝ)) (((b : ℝ) - ((k : ℝ) - 1) * (a : ℝ)) / (b : ℝ)) := by
  have hreg := isRegularOfDegree_shaebaniGraph_of_le hab
  have hb_pos : 0 < b := lt_of_lt_of_le (Nat.mul_pos (Nat.sub_pos_of_lt hk) ha) hab
  have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hab_le : a ≤ b := (Nat.le_mul_of_pos_left a (Nat.sub_pos_of_lt hk)).trans hab
  have hkaR : (((k - 1) * a : ℕ) : ℝ) = ((k : ℝ) - 1) * (a : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub hk.le, Nat.cast_one]
  have hka_nonneg : 0 ≤ ((k : ℝ) - 1) * (a : ℝ) := by
    rw [← hkaR]
    exact Nat.cast_nonneg _
  have hka_leR : ((k : ℝ) - 1) * (a : ℝ) ≤ (b : ℝ) := by
    rw [← hkaR]
    exact Nat.cast_le.mpr hab
  have hα_mem : ((a : ℝ) / (b : ℝ)) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg a) hb_posR.le,
      div_le_one_of_le₀ (Nat.cast_le.mpr hab_le) hb_posR.le⟩
  have hβ_mem : (((b : ℝ) - ((k : ℝ) - 1) * (a : ℝ)) / (b : ℝ)) ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hka_leR) hb_posR.le,
      div_le_one_of_le₀ (sub_le_self (b : ℝ) hka_nonneg) hb_posR.le⟩
  refine (isRegularOfDegree_isFairTolerantColoringWith_iff hreg (fun u ↦ u.1.1)
    ((a : ℝ) / (b : ℝ)) (((b : ℝ) - ((k : ℝ) - 1) * (a : ℝ)) / (b : ℝ))).mpr
    ⟨fun r ↦ ⟨((r, ⟨0, ha⟩), ⟨0, Nat.succ_pos _⟩), rfl⟩, hα_mem, hβ_mem,
      fun v r hne ↦ ?_, fun v ↦ ?_⟩
  · rw [neighborInterCard_fst_shaebaniGraph_of_ne hne, div_mul_cancel₀ _ hb_posR.ne']
  · rw [neighborInterCard_fst_shaebaniGraph_eq v, Nat.add_sub_cancel, Nat.cast_sub hab, hkaR,
      div_mul_cancel₀ _ hb_posR.ne']

/-- For `1 < k`, `0 < a`, and `(k - 1) * a ≤ b`, `shaebaniGraph k a (b - (k - 1) * a + 1)`
admits a FAT `k`-coloring with parameters `a / b` and `(b - (k - 1) * a) / b`. -/
theorem isFairTolerantColorableWith_shaebaniGraph {k a b : ℕ} (hk : 1 < k) (ha : 0 < a)
    (hab : (k - 1) * a ≤ b) :
    IsFairTolerantColorableWith (shaebaniGraph k a (b - (k - 1) * a + 1)) k
      ((a : ℝ) / (b : ℝ)) (((b : ℝ) - ((k : ℝ) - 1) * (a : ℝ)) / (b : ℝ)) :=
  isFairTolerantColorableWith_iff.mpr
    ⟨fun u ↦ u.1.1, isFairTolerantColoringWith_shaebaniGraph hk ha hab⟩

end ShaebaniGraphFatColoring

/-! ### 3. Main Theorem and Question 2 -/

section MainTheorem

/-- Theorem 2.1: for every integer `k > 1` and rational numbers
`α ∈ [0, 1 / (k - 1))` and `β ∈ [0, 1]` satisfying `β + (k - 1) * α = 1`, there exists an
infinite sequence of finite nonempty regular graphs of positive degree that are pairwise not
homomorphically equivalent and each admit a FAT `k`-coloring with parameters `α` and `β`. -/
theorem exists_seq_regular_isFairTolerantColorableWith {k : ℕ} (hk : 1 < k) {α β : ℚ}
    (hα : α ∈ Set.Ico 0 (1 / ((k : ℚ) - 1))) (hβ : β ∈ Set.Icc 0 1)
    (hsum : β + ((k : ℚ) - 1) * α = 1) :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (G : ∀ n, SimpleGraph (V n)) (_ : ∀ n, DecidableRel (G n).Adj),
      Pairwise (fun i j ↦ ¬ HomEquiv (G i) (G j)) ∧
      ∀ n, (∃ d > 0, (G n).IsRegularOfDegree d) ∧
        IsFairTolerantColorableWith (G n) k (α : ℝ) (β : ℝ) := by
  classical
  have hk0 : 0 < k := Nat.zero_lt_of_lt hk
  have hk1_rat : (1 : ℚ) ≤ (k : ℚ) - 1 := by
    have hsub : 1 ≤ k - 1 := by omega
    calc
      (1 : ℚ) = ((1 : ℕ) : ℚ) := Nat.cast_one.symm
      _ ≤ ((k - 1 : ℕ) : ℚ) := Nat.cast_le.mpr hsub
      _ = (k : ℚ) - 1 := by rw [Nat.cast_sub hk.le, Nat.cast_one]
  have hk_posQ : (0 : ℚ) < (k : ℚ) - 1 := lt_of_lt_of_le zero_lt_one hk1_rat
  have hα_le1 : α ≤ 1 := hα.2.le.trans (div_le_one_of_le₀ hk1_rat hk_posQ.le)
  have hαR : (α : ℝ) ∈ Set.Icc 0 1 :=
    ⟨Rat.cast_nonneg.mpr hα.1, by simpa only [Rat.cast_one] using Rat.cast_le.mpr hα_le1⟩
  have hβR : (β : ℝ) ∈ Set.Icc 0 1 :=
    ⟨Rat.cast_nonneg.mpr hβ.1, by simpa only [Rat.cast_one] using Rat.cast_le.mpr hβ.2⟩
  rcases eq_or_lt_of_le hα.1 with hα0 | hα_pos
  · refine ⟨fun n ↦ Fin k × Fin (n + 2), fun _ ↦ inferInstance,
      fun n ↦ ⟨(⟨0, hk0⟩, ⟨0, Nat.succ_pos _⟩)⟩,
      fun n ↦ uniformDisjointCliques k (n + 2), fun n ↦ Classical.decRel _,
      pairwise_not_homEquiv_uniformDisjointCliques hk0, fun n ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨d, hd_pos, hreg⟩ :=
        exists_pos_isRegularOfDegree_uniformDisjointCliques k (m := n + 2) (by omega)
      refine ⟨d, hd_pos, fun v ↦ ?_⟩
      have hv := hreg v
      rw [← ncard_neighborSet] at hv ⊢
      exact hv
    · have hα_zeroR : (α : ℝ) = 0 := by rw [← hα0, Rat.cast_zero]
      have hβ_one : β = 1 := by simpa [← hα0] using hsum
      have hβ_oneR : (β : ℝ) = 1 := by rw [hβ_one, Rat.cast_one]
      rw [hα_zeroR, hβ_oneR]
      exact isFairTolerantColorableWith_uniformDisjointCliques k (Nat.succ_pos _)
  · let a₀ : ℕ := α.num.natAbs
    let b₀ : ℕ := α.den
    have hnum_pos : 0 < α.num := Rat.num_pos.mpr hα_pos
    have ha₀_pos : 0 < a₀ := Int.natAbs_pos.mpr hnum_pos.ne'
    have hb₀_pos : 0 < b₀ := α.den_pos
    have ha₀_int : (a₀ : ℤ) = α.num := Int.natAbs_of_nonneg hnum_pos.le
    have hα_eq_div : α = (a₀ : ℚ) / (b₀ : ℚ) := by
      rw [← α.num_div_den, ← ha₀_int, Int.cast_natCast]
    have hb₀_posQ : (0 : ℚ) < (b₀ : ℚ) := Nat.cast_pos.mpr hb₀_pos
    have hab₀_lt : (k - 1) * a₀ < b₀ := by
      have hltQ : ((a₀ : ℚ) / (b₀ : ℚ)) < 1 / ((k : ℚ) - 1) := hα_eq_div ▸ hα.2
      rw [div_lt_div_iff₀ hb₀_posQ hk_posQ, one_mul] at hltQ
      have hcast : (((k - 1) * a₀ : ℕ) : ℚ) < (b₀ : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_sub hk.le, Nat.cast_one, mul_comm]
        exact hltQ
      exact Nat.cast_lt.mp hcast
    have hd₀_pos : 0 < b₀ - (k - 1) * a₀ := Nat.sub_pos_of_lt hab₀_lt
    let m : ℕ → ℕ := fun n ↦ k + n + 2
    let a : ℕ → ℕ := fun n ↦ m n * a₀
    let b : ℕ → ℕ := fun n ↦ m n * b₀
    let ℓ : ℕ → ℕ := fun n ↦ b n - (k - 1) * a n + 1
    have hm_pos : ∀ n, 0 < m n := fun n ↦ Nat.succ_pos _
    have ha_pos : ∀ n, 0 < a n := fun n ↦ Nat.mul_pos (hm_pos n) ha₀_pos
    have hb_pos : ∀ n, 0 < b n := fun n ↦ Nat.mul_pos (hm_pos n) hb₀_pos
    have hka_eq : ∀ n, (k - 1) * a n = m n * ((k - 1) * a₀) := fun n ↦ by
      dsimp only [a]
      ring
    have hab : ∀ n, (k - 1) * a n ≤ b n := fun n ↦ by
      rw [hka_eq n]
      exact Nat.mul_le_mul_left (m n) hab₀_lt.le
    have hℓ_eq : ∀ n, ℓ n = m n * (b₀ - (k - 1) * a₀) + 1 := by
      intro n
      dsimp only [ℓ, b]
      rw [hka_eq n, ← Nat.mul_sub_left_distrib]
    have hk_lt_ℓ : ∀ n, k < ℓ n := by
      intro n
      rw [hℓ_eq n]
      have hle : m n ≤ m n * (b₀ - (k - 1) * a₀) := Nat.le_mul_of_pos_right (m n) hd₀_pos
      dsimp only [m] at hle ⊢
      omega
    refine ⟨fun n ↦ (Fin k × Fin (a n)) × Fin (ℓ n), fun _ ↦ inferInstance,
      fun n ↦ ⟨((⟨0, hk0⟩, ⟨0, ha_pos n⟩), ⟨0, Nat.succ_pos _⟩)⟩,
      fun n ↦ shaebaniGraph k (a n) (ℓ n), fun n ↦ Classical.decRel _, ?_,
      fun n ↦ ⟨⟨b n, hb_pos n, fun v ↦ ?_⟩, ?_⟩⟩
    · intro i j hij
      apply not_homEquiv_of_cliqueNum_ne
      rw [cliqueNum_shaebaniGraph_of_lt hk0 (ha_pos i) (hk_lt_ℓ i),
        cliqueNum_shaebaniGraph_of_lt hk0 (ha_pos j) (hk_lt_ℓ j), hℓ_eq i, hℓ_eq j]
      intro hEq
      have hmul : m i * (b₀ - (k - 1) * a₀) = m j * (b₀ - (k - 1) * a₀) := by omega
      have hmi : m i = m j := Nat.mul_right_cancel hd₀_pos hmul
      dsimp only [m] at hmi
      omega
    · have hv := isRegularOfDegree_shaebaniGraph_of_le (hab n) v
      rw [← ncard_neighborSet] at hv ⊢
      exact hv
    · have hreg := isRegularOfDegree_shaebaniGraph_of_le (hab n)
      have hαR_div : (α : ℝ) = (a₀ : ℝ) / (b₀ : ℝ) := by
        rw [hα_eq_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      have hb₀_neR : (b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb₀_pos.ne'
      have hanR : (a n : ℝ) = (m n : ℝ) * (a₀ : ℝ) := by
        dsimp only [a]
        exact Nat.cast_mul (m n) a₀
      have hbnR : (b n : ℝ) = (m n : ℝ) * (b₀ : ℝ) := by
        dsimp only [b]
        exact Nat.cast_mul (m n) b₀
      have hαb : (a n : ℝ) = (α : ℝ) * (b n : ℝ) := by
        rw [hαR_div, hanR, hbnR]
        calc
          (m n : ℝ) * (a₀ : ℝ) = (m n : ℝ) * (((a₀ : ℝ) / (b₀ : ℝ)) * (b₀ : ℝ)) := by
            rw [div_mul_cancel₀ _ hb₀_neR]
          _ = ((a₀ : ℝ) / (b₀ : ℝ)) * ((m n : ℝ) * (b₀ : ℝ)) := by ring
      have hsumR : (β : ℝ) + ((k : ℝ) - 1) * (α : ℝ) = 1 := by
        simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one] using
          congrArg ((↑) : ℚ → ℝ) hsum
      have hβb : ((ℓ n - 1 : ℕ) : ℝ) = (β : ℝ) * (b n : ℝ) := by
        have hsub : ℓ n - 1 = b n - (k - 1) * a n := Nat.add_sub_cancel _ 1
        rw [hsub, Nat.cast_sub (hab n), Nat.cast_mul (k - 1) (a n), Nat.cast_sub hk.le,
          Nat.cast_one, hαb]
        calc
          (b n : ℝ) - ((k : ℝ) - 1) * ((α : ℝ) * (b n : ℝ))
              = (1 - ((k : ℝ) - 1) * (α : ℝ)) * (b n : ℝ) := by ring
          _ = ((β : ℝ) + ((k : ℝ) - 1) * (α : ℝ) - ((k : ℝ) - 1) * (α : ℝ)) * (b n : ℝ) := by
              rw [hsumR]
          _ = (β : ℝ) * (b n : ℝ) := by ring
      refine isFairTolerantColorableWith_iff.mpr ⟨fun u ↦ u.1.1, ?_⟩
      refine (isRegularOfDegree_isFairTolerantColoringWith_iff hreg (fun u ↦ u.1.1)
        (α : ℝ) (β : ℝ)).mpr
        ⟨fun r ↦ ⟨((r, ⟨0, ha_pos n⟩), ⟨0, Nat.succ_pos _⟩), rfl⟩, hαR, hβR,
          fun v r hne ↦ ?_, fun v ↦ ?_⟩
      · rw [neighborInterCard_fst_shaebaniGraph_of_ne hne, hαb]
      · rw [neighborInterCard_fst_shaebaniGraph_eq v, hβb]

/-- Question 2 (`\label{Q8}`, affirmative answer): for every integer `k > 1` and rational numbers
`α ∈ [0, 1 / (k - 1))` and `β ∈ [0, 1]` satisfying `β + (k - 1) * α = 1`, there exists a finite
nonempty simple graph `G` with positive minimum degree `0 < G.minDegree` admitting a FAT
`k`-coloring with parameters `α` and `β`. -/
theorem exists_minDegree_pos_isFairTolerantColorableWith {k : ℕ} (hk : 1 < k) {α β : ℚ}
    (hα : α ∈ Set.Ico 0 (1 / ((k : ℚ) - 1))) (hβ : β ∈ Set.Icc 0 1)
    (hsum : β + ((k : ℚ) - 1) * α = 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      0 < G.minDegree ∧ IsFairTolerantColorableWith G k (α : ℝ) (β : ℝ) := by
  obtain ⟨V, hFin, hNe, G, hDec, _, hG⟩ :=
    exists_seq_regular_isFairTolerantColorableWith hk hα hβ hsum
  obtain ⟨⟨d, hd_pos, hreg⟩, hfat⟩ := hG 0
  refine ⟨V 0, hFin 0, hNe 0, G 0, hDec 0, ?_, hfat⟩
  have hmin : @SimpleGraph.minDegree (V 0) (G 0) (hFin 0) (hDec 0) = d :=
    @IsRegularOfDegree.minDegree_eq (V 0) (G 0) (hFin 0) (hNe 0) (hDec 0) d hreg
  rw [hmin]
  exact hd_pos

end MainTheorem

/-! ### 4. Concrete Non-Degenerate Joint-Hypothesis Witnesses ($k = 3, \alpha = \beta = 1 / 3$) -/

section ConcreteBenchmarks

/-- Concrete evaluation on `shaebaniGraph 3 5 6`: the graph on `(Fin 3 × Fin 5) × Fin 6` is
`15`-regular with minimum degree `15` and clique number `6`, and `fun u ↦ u.1.1` is a FAT
`3`-coloring with parameters `1 / 3` and `1 / 3`. -/
theorem isFairTolerantColoringWith_shaebaniGraph_three_five_six :
    (shaebaniGraph 3 5 6).IsRegularOfDegree 15 ∧
    (∀ [DecidableRel (shaebaniGraph 3 5 6).Adj], (shaebaniGraph 3 5 6).minDegree = 15) ∧
    (shaebaniGraph 3 5 6).cliqueNum = 6 ∧
    (shaebaniGraph 3 5 6).IsFairTolerantColoringWith (fun u ↦ u.1.1) (1 / 3) (1 / 3) ∧
    IsFairTolerantColorableWith (shaebaniGraph 3 5 6) 3 (1 / 3) (1 / 3) := by
  have hreg : (shaebaniGraph 3 5 6).IsRegularOfDegree 15 :=
    isRegularOfDegree_shaebaniGraph_of_le (k := 3) (a := 5) (b := 15) (by decide)
  have : Nonempty ((Fin 3 × Fin 5) × Fin 6) := ⟨((0, 0), 0)⟩
  have hmin : ∀ [DecidableRel (shaebaniGraph 3 5 6).Adj],
      (shaebaniGraph 3 5 6).minDegree = 15 := by
    intro _
    refine IsRegularOfDegree.minDegree_eq (shaebaniGraph 3 5 6) (fun v ↦ ?_)
    have hv := hreg v
    rw [← ncard_neighborSet] at hv ⊢
    exact hv
  have hcliq : (shaebaniGraph 3 5 6).cliqueNum = 6 :=
    cliqueNum_shaebaniGraph_of_lt (by decide) (by decide) (by decide)
  have hfat : (shaebaniGraph 3 5 6).IsFairTolerantColoringWith (fun u ↦ u.1.1) (1 / 3) (1 / 3) := by
    have h0 := isFairTolerantColoringWith_shaebaniGraph (k := 3) (a := 5) (b := 15)
      (by decide) (by decide) (by decide)
    have hα_eq : (((5 : ℕ) : ℝ) / ((15 : ℕ) : ℝ)) = 1 / 3 := by norm_num
    have hβ_eq :
        ((((15 : ℕ) : ℝ) - (((3 : ℕ) : ℝ) - 1) * ((5 : ℕ) : ℝ)) / ((15 : ℕ) : ℝ)) = 1 / 3 := by
      norm_num
    rwa [hα_eq, hβ_eq] at h0
  exact ⟨hreg, hmin, hcliq, hfat, isFairTolerantColorableWith_iff.mpr ⟨fun u ↦ u.1.1, hfat⟩⟩

/-- Concrete interior-parameter instantiation of
`exists_seq_regular_isFairTolerantColorableWith` at `k = 3` and `α = β = 1 / 3`. -/
theorem exists_seq_regular_isFairTolerantColorableWith_three_one_third :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (_ : ∀ n, Nonempty (V n))
      (G : ∀ n, SimpleGraph (V n)) (_ : ∀ n, DecidableRel (G n).Adj),
      Pairwise (fun i j ↦ ¬ HomEquiv (G i) (G j)) ∧
      ∀ n, (∃ d > 0, (G n).IsRegularOfDegree d) ∧
        IsFairTolerantColorableWith (G n) 3 (1 / 3) (1 / 3) := by
  have h := exists_seq_regular_isFairTolerantColorableWith (k := 3) (α := 1 / 3) (β := 1 / 3)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hcast : (((1 / 3 : ℚ) : ℝ)) = 1 / 3 := by norm_num
  rwa [hcast] at h

/-- Concrete interior-parameter instantiation of
`exists_minDegree_pos_isFairTolerantColorableWith` at `k = 3` and `α = β = 1 / 3`. -/
theorem exists_minDegree_pos_isFairTolerantColorableWith_three_one_third :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      0 < G.minDegree ∧ IsFairTolerantColorableWith G 3 (1 / 3) (1 / 3) := by
  have h := exists_minDegree_pos_isFairTolerantColorableWith (k := 3) (α := 1 / 3) (β := 1 / 3)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
  have hcast : (((1 / 3 : ℚ) : ℝ)) = 1 / 3 := by norm_num
  rwa [hcast] at h

end ConcreteBenchmarks

end Papers.arxiv_2512_11153
