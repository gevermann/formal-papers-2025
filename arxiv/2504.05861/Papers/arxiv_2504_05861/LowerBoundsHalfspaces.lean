module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.Defs

import Papers.arxiv_2504_05861.LowerBoundsLines
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Lower Bounds: Halfspaces and Congruent Balls in `ℝ⁵` (`arXiv:2504.05861`)

This module formalizes Lemma 5.3(d)–(e) from Section 5 of `arXiv:2504.05861`: lifting the 2D
Elekes point-line incidence graph to points and halfspaces in $\mathbb{R}^5$, and then to
red/blue congruent Euclidean balls in $\mathbb{R}^5$.

## Main results

* `lem_K22_d`: Lemma 5.3(d) — $n$ distinct points and $n$ distinct halfspaces in $\mathbb{R}^5$
  whose incidence graph is $K_{2,2}$-free and has $\Omega(n^{4/3})$ edges.
* `lem_K22_e`: Lemma 5.3(e) — $n$ red/blue congruent Euclidean balls in $\mathbb{R}^5$ whose
  bipartite intersection graph is $K_{2,2}$-free and has $\Omega(n^{4/3})$ edges.
-/

public section

namespace Papers.arxiv_2504_05861

open SimpleGraph

/-- Two closed halfspaces in `ℝ^D` have equal point sets only if their normals are positive
scalar multiples of one another. -/
private lemma halfspace_normal_proportional_of_toSet_eq {D : ℕ} {h₁ h₂ : Halfspace D}
    (heq : h₁.toSet = h₂.toSet) :
    ∃ s : ℝ, 0 < s ∧ ∀ k : Fin D, h₂.normal k = s * h₁.normal k := by
  let u := h₁.normal
  let v := h₂.normal
  have hu2_pos : 0 < ∑ k : Fin D, u k ^ 2 := by
    have hex : ∃ k : Fin D, u k ≠ 0 := by
      by_contra h
      push Not at h
      exact h₁.normal_ne_zero (funext h)
    obtain ⟨k₀, hk₀⟩ := hex
    exact Finset.sum_pos' (fun k _ ↦ sq_nonneg (u k)) ⟨k₀, Finset.mem_univ k₀, by positivity⟩
  let u2 : ℝ := ∑ k : Fin D, u k ^ 2
  let x₀ : Fin D → ℝ := fun k ↦ (h₁.offset / u2) * u k
  have hx0_1 : x₀ ∈ h₁.toSet := by
    change ∑ k : Fin D, u k * ((h₁.offset / u2) * u k) ≤ h₁.offset
    have : ∑ k : Fin D, u k * ((h₁.offset / u2) * u k) = (h₁.offset / u2) * u2 := by
      dsimp only [u2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
    rw [this, div_mul_cancel₀ _ hu2_pos.ne']
  have hker : ∀ w : Fin D → ℝ, (∑ k : Fin D, u k * w k) = 0 →
      (∑ k : Fin D, v k * w k) = 0 := by
    intro w hw
    by_contra hvw
    let t : ℝ := (h₂.offset + 1 - ∑ k : Fin D, v k * x₀ k) / (∑ k : Fin D, v k * w k)
    let y : Fin D → ℝ := fun k ↦ x₀ k + t * w k
    have hy1 : y ∈ h₁.toSet := by
      change ∑ k : Fin D, u k * (x₀ k + t * w k) ≤ h₁.offset
      have : ∑ k : Fin D, u k * (x₀ k + t * w k) =
          (∑ k : Fin D, u k * x₀ k) + t * (∑ k : Fin D, u k * w k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      rw [this, hw, mul_zero, add_zero]
      exact hx0_1
    have hy2 : y ∈ h₂.toSet := heq ▸ hy1
    change ∑ k : Fin D, v k * (x₀ k + t * w k) ≤ h₂.offset at hy2
    have hcalc : ∑ k : Fin D, v k * (x₀ k + t * w k) = h₂.offset + 1 := by
      have : ∑ k : Fin D, v k * (x₀ k + t * w k) =
          (∑ k : Fin D, v k * x₀ k) + t * (∑ k : Fin D, v k * w k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      rw [this]; dsimp only [t]; rw [div_mul_cancel₀ _ hvw]; ring
    linarith
  let s : ℝ := (∑ k : Fin D, v k * u k) / u2
  have hvs : ∀ k : Fin D, v k = s * u k := by
    intro k
    let w : Fin D → ℝ := fun j ↦ (if j = k then u2 else 0) - u k * u j
    have huw : ∑ j : Fin D, u j * w j = 0 := by
      simp only [w, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have : ∑ j : Fin D, u j * (u k * u j) = u k * u2 := by
        dsimp only [u2]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [this]; ring
    have hvw := hker w huw
    simp only [w, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hvw
    have : ∑ j : Fin D, v j * (u k * u j) = u k * (∑ j : Fin D, v j * u j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [this] at hvw
    dsimp only [s]
    rw [div_mul_eq_mul_div, eq_div_iff hu2_pos.ne']
    linarith only [hvw]
  have hs_ne : s ≠ 0 := by
    intro hs0
    exact h₂.normal_ne_zero (funext fun k ↦ by change v k = 0; rw [hvs k, hs0, zero_mul])
  have hs_nonneg : 0 ≤ s := by
    by_contra hs_neg
    push Not at hs_neg
    let t : ℝ := (h₂.offset + 1 - ∑ k : Fin D, v k * x₀ k) / (s * u2)
    let t' : ℝ := min (-1) t
    let y : Fin D → ℝ := fun k ↦ x₀ k + t' * u k
    have hy1 : y ∈ h₁.toSet := by
      change ∑ k : Fin D, u k * (x₀ k + t' * u k) ≤ h₁.offset
      have : ∑ k : Fin D, u k * (x₀ k + t' * u k) =
          (∑ k : Fin D, u k * x₀ k) + t' * u2 := by
        dsimp only [u2]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      rw [this]
      have ht'neg : t' ≤ 0 := (min_le_left _ _).trans (by norm_num)
      have hx0_1' : ∑ k : Fin D, u k * x₀ k ≤ h₁.offset := hx0_1
      nlinarith only [hx0_1', ht'neg, hu2_pos]
    have hy2 : y ∈ h₂.toSet := heq ▸ hy1
    change ∑ k : Fin D, v k * (x₀ k + t' * u k) ≤ h₂.offset at hy2
    have hcalc : ∑ k : Fin D, v k * (x₀ k + t' * u k) =
        (∑ k : Fin D, v k * x₀ k) + t' * (s * u2) := by
      have : ∑ k : Fin D, v k * (t' * u k) = t' * (s * u2) := by
        dsimp only [u2]
        calc ∑ k : Fin D, v k * (t' * u k)
            = ∑ k : Fin D, (t' * s) * u k ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hvs k]; ring
          _ = (t' * s) * ∑ k : Fin D, u k ^ 2 := (Finset.mul_sum _ _ _).symm
          _ = t' * (s * ∑ k : Fin D, u k ^ 2) := by ring
      calc ∑ k : Fin D, v k * (x₀ k + t' * u k)
          = (∑ k : Fin D, v k * x₀ k) + ∑ k : Fin D, v k * (t' * u k) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ = (∑ k : Fin D, v k * x₀ k) + t' * (s * u2) := by rw [this]
    have ht'le : t' ≤ t := min_le_right _ _
    have hsu_neg : s * u2 < 0 := mul_neg_of_neg_of_pos hs_neg hu2_pos
    have hmul : t * (s * u2) ≤ t' * (s * u2) := mul_le_mul_of_nonpos_right ht'le hsu_neg.le
    have ht_eq : t * (s * u2) = h₂.offset + 1 - ∑ k : Fin D, v k * x₀ k :=
      div_mul_cancel₀ _ hsu_neg.ne
    linarith
  exact ⟨s, lt_of_le_of_ne hs_nonneg (Ne.symm hs_ne), hvs⟩

/-- **Lemma 5.3(d)** (`lem:K22`, `main.tex:852`): there exists a constant `c > 0` such that for
every `n ≥ 1`, there exist `n` distinct points and `n` distinct halfspaces in `ℝ⁵` whose incidence
graph is `K_{2,2}`-free and has at least `c * n^{4/3}` edges. -/
theorem lem_K22_d :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (P : Fin n → (Fin 5 → ℝ)) (H : Fin n → Halfspace 5),
        Function.Injective P ∧ Function.Injective (fun j ↦ (H j).toSet) ∧
        IsK22Free (incidenceGraph P (fun j ↦ (H j).toSet)) ∧
        c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
          ((incidenceGraph P (fun j ↦ (H j).toSet)).edgeSet.ncard : ℝ) := by
  refine ⟨(1 / 16 : ℝ) ^ ((4 : ℝ) / 3), by positivity, fun n hn ↦ ?_⟩
  obtain ⟨px, py, la, lb, lc, hp_inj, hne0, hL_inj, hprop_inj, hinc⟩ :=
    exists_elekes_int_grid n hn
  let P : Fin n → (Fin 5 → ℝ) := fun i ↦
    ![(px i : ℝ) ^ 2, (px i : ℝ) * (py i : ℝ), (py i : ℝ) ^ 2, (px i : ℝ), (py i : ℝ)]
  let H : Fin n → Halfspace 5 := fun j ↦
    { normal :=
        ![(la j : ℝ) ^ 2, 2 * (la j : ℝ) * (lb j : ℝ), (lb j : ℝ) ^ 2,
          -2 * (la j : ℝ) * (lc j : ℝ), -2 * (lb j : ℝ) * (lc j : ℝ)]
      offset := 1 / 2 - (lc j : ℝ) ^ 2
      normal_ne_zero := by
        intro h0
        rcases hne0 j with h | h
        · have := congrFun h0 0
          simp only [Matrix.cons_val_zero, Pi.zero_apply, sq_eq_zero_iff] at this
          exact Int.cast_ne_zero.mpr h this
        · have := congrFun h0 2
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            Pi.zero_apply, sq_eq_zero_iff] at this
          exact Int.cast_ne_zero.mpr h this }
  have hmem_iff : ∀ i j, P i ∈ (H j).toSet ↔ la j * px i + lb j * py i = lc j := by
    intro i j
    have hdot : ∑ k : Fin 5, (H j).normal k * P i k =
        ((la j : ℝ) * (px i : ℝ) + (lb j : ℝ) * (py i : ℝ) - (lc j : ℝ)) ^ 2 -
          (lc j : ℝ) ^ 2 := by
      simp only [Fin.sum_univ_five, H, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
        Matrix.head_cons, Fin.isValue]
      ring
    change ∑ k : Fin 5, (H j).normal k * P i k ≤ 1 / 2 - (lc j : ℝ) ^ 2 ↔ _
    rw [hdot]
    constructor
    · intro h
      have hint : (la j * px i + lb j * py i - lc j) ^ 2 < 1 := by
        have : ((la j * px i + lb j * py i - lc j : ℤ) : ℝ) ^ 2 < (1 : ℤ) := by
          push_cast; linarith
        exact_mod_cast this
      nlinarith
    · intro h
      have hr : (la j : ℝ) * (px i : ℝ) + (lb j : ℝ) * (py i : ℝ) - (lc j : ℝ) = 0 := by
        have : (la j : ℝ) * (px i : ℝ) + (lb j : ℝ) * (py i : ℝ) = (lc j : ℝ) := by
          exact_mod_cast h
        linarith
      rw [hr]; linarith
  refine ⟨P, H, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ h
    have hx : (px i₁ : ℝ) = (px i₂ : ℝ) := congrFun h 3
    have hy : (py i₁ : ℝ) = (py i₂ : ℝ) := congrFun h 4
    exact hp_inj i₁ i₂ (Int.cast_injective hx) (Int.cast_injective hy)
  · intro j₁ j₂ h
    obtain ⟨s, hs, hvs⟩ := halfspace_normal_proportional_of_toSet_eq h
    exact hprop_inj j₁ j₂ s hs (hvs 0) (hvs 1) (hvs 2) (hvs 3) (hvs 4)
  · rw [incidenceGraph_eq_bipartiteGraph, isK22Free_bipartiteGraph_iff]
    intro i₁ i₂ j₁ j₂ hi hj h11 h12 h21 h22
    rw [hmem_iff] at h11 h12 h21 h22
    have h1nz : (la j₁ : ℝ) ≠ 0 ∨ (lb j₁ : ℝ) ≠ 0 :=
      (hne0 j₁).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have h2nz : (la j₂ : ℝ) ≠ 0 ∨ (lb j₂ : ℝ) ≠ 0 :=
      (hne0 j₂).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have hLne : ({p : Fin 2 → ℝ | (la j₁ : ℝ) * p 0 + (lb j₁ : ℝ) * p 1 = (lc j₁ : ℝ)}) ≠
        ({p : Fin 2 → ℝ | (la j₂ : ℝ) * p 0 + (lb j₂ : ℝ) * p 1 = (lc j₂ : ℝ)}) :=
      fun h ↦ hj (hL_inj j₁ j₂ h)
    have hpeq := line2D_inter_subsingleton h1nz h2nz hLne
      (p₁ := ![(px i₁ : ℝ), (py i₁ : ℝ)]) (p₂ := ![(px i₂ : ℝ), (py i₂ : ℝ)])
      (by simpa using (show (la j₁ : ℝ) * (px i₁ : ℝ) + (lb j₁ : ℝ) * (py i₁ : ℝ) = (lc j₁ : ℝ)
        by exact_mod_cast h11))
      (by simpa using (show (la j₂ : ℝ) * (px i₁ : ℝ) + (lb j₂ : ℝ) * (py i₁ : ℝ) = (lc j₂ : ℝ)
        by exact_mod_cast h12))
      (by simpa using (show (la j₁ : ℝ) * (px i₂ : ℝ) + (lb j₁ : ℝ) * (py i₂ : ℝ) = (lc j₁ : ℝ)
        by exact_mod_cast h21))
      (by simpa using (show (la j₂ : ℝ) * (px i₂ : ℝ) + (lb j₂ : ℝ) * (py i₂ : ℝ) = (lc j₂ : ℝ)
        by exact_mod_cast h22))
    have h0 : (px i₁ : ℝ) = (px i₂ : ℝ) := congrFun hpeq 0
    have h1 : (py i₁ : ℝ) = (py i₂ : ℝ) := congrFun hpeq 1
    exact hi (hp_inj i₁ i₂ (Int.cast_injective h0) (Int.cast_injective h1))
  · classical
    rw [incidenceGraph_eq_bipartiteGraph, bipartiteGraph_edgeSet_ncard]
    have hfilt :
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p ↦ P p.1 ∈ (H p.2).toSet) =
        (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
          fun p ↦ la p.2 * px p.1 + lb p.2 * py p.1 = lc p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, hmem_iff]
    rw [hfilt]
    exact hinc

/-- Two closed Euclidean balls of equal radius `r ≥ 0` intersect iff their centers are at distance
at most `2 * r`. -/
private lemma closedBall_inter_nonempty_iff_dist_le {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ} (_hr : 0 ≤ r) :
    (Metric.closedBall x r ∩ Metric.closedBall y r).Nonempty ↔ dist x y ≤ 2 * r := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [Metric.mem_closedBall] at hzx hzy
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist z x + dist z y := by rw [dist_comm x z]
      _ ≤ r + r := add_le_add hzx hzy
      _ = 2 * r := by ring
  · intro h
    refine ⟨(1 / 2 : ℝ) • (x + y), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have heq : (1 / 2 : ℝ) • (x + y) - x = (1 / 2 : ℝ) • (y - x) := by module
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, _root_.dist_comm]
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have heq : (1 / 2 : ℝ) • (x + y) - y = (1 / 2 : ℝ) • (x - y) := by module
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
      linarith

/-- **Lemma 5.3(e)** (`lem:K22`, `main.tex:853`): there exists a constant `c > 0` such that for
every `n ≥ 2`, there exist `n` red/blue congruent Euclidean balls in `ℝ⁵` whose bipartite
intersection graph is `K_{2,2}`-free and has at least `c * n^{4/3}` edges. -/
theorem lem_K22_e :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
      ∃ (n₁ n₂ : ℕ) (_ : n₁ + n₂ = n) (r : ℝ)
        (R : Fin n₁ → EuclideanBall 5) (B : Fin n₂ → EuclideanBall 5),
        0 < r ∧
        (∀ i, (R i).radius = r) ∧
        (∀ j, (B j).radius = r) ∧
        IsK22Free (bipartiteIntersectionGraph (fun i ↦ (R i).toSet) (fun j ↦ (B j).toSet)) ∧
        c * (n : ℝ) ^ ((4 : ℝ) / 3) ≤
          ((bipartiteIntersectionGraph (fun i ↦ (R i).toSet)
            (fun j ↦ (B j).toSet)).edgeSet.ncard : ℝ) := by
  refine ⟨(1 / 48 : ℝ) ^ ((4 : ℝ) / 3), by positivity, fun n hn ↦ ?_⟩
  let m : ℕ := n / 2
  have hm : 1 ≤ m := by omega
  obtain ⟨px, py, la, lb, lc, hp_inj, hne0, hL_inj, _, hinc⟩ := exists_elekes_int_grid m hm
  let n₁ : ℕ := m
  let n₂ : ℕ := n - m
  have hn12 : n₁ + n₂ = n := by omega
  let pE : Fin m → EuclideanSpace ℝ (Fin 5) := fun i ↦
    WithLp.toLp 2
      ![(px i : ℝ) ^ 2, (px i : ℝ) * (py i : ℝ), (py i : ℝ) ^ 2, (px i : ℝ), (py i : ℝ)]
  let uE : Fin m → EuclideanSpace ℝ (Fin 5) := fun j ↦
    WithLp.toLp 2
      ![(la j : ℝ) ^ 2, 2 * (la j : ℝ) * (lb j : ℝ), (lb j : ℝ) ^ 2,
        -2 * (la j : ℝ) * (lc j : ℝ), -2 * (lb j : ℝ) * (lc j : ℝ)]
  let off : Fin m → ℝ := fun j ↦ 1 / 2 - (lc j : ℝ) ^ 2
  have hu_pos : ∀ j : Fin m, 0 < ‖uE j‖ := by
    intro j
    rw [norm_pos_iff]
    intro h0
    rcases hne0 j with h | h
    · have := congrFun (congrArg WithLp.ofLp h0) 0
      simp only [uE, Matrix.cons_val_zero, WithLp.ofLp_zero, Pi.zero_apply, sq_eq_zero_iff] at this
      exact Int.cast_ne_zero.mpr h this
    · have := congrFun (congrArg WithLp.ofLp h0) 2
      simp only [uE, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        WithLp.ofLp_zero, Pi.zero_apply, sq_eq_zero_iff] at this
      exact Int.cast_ne_zero.mpr h this
  let aE : Fin m → EuclideanSpace ℝ (Fin 5) := fun j ↦ (‖uE j‖⁻¹) • uE j
  let bE : Fin m → ℝ := fun j ↦ off j / ‖uE j‖
  have ha_norm : ∀ j : Fin m, ‖aE j‖ = 1 := by
    intro j
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hu_pos j).ne']
  have hinner : ∀ (i j : Fin m),
      @inner ℝ _ _ (pE i) (aE j) - bE j =
        (((la j : ℝ) * (px i : ℝ) + (lb j : ℝ) * (py i : ℝ) - (lc j : ℝ)) ^ 2 - 1 / 2) /
          ‖uE j‖ := by
    intro i j
    have hdot : @inner ℝ _ _ (pE i) (uE j) =
        ((la j : ℝ) * (px i : ℝ) + (lb j : ℝ) * (py i : ℝ) - (lc j : ℝ)) ^ 2 - (lc j : ℝ) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_five, pE, uE,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
      ring
    rw [show aE j = (‖uE j‖⁻¹) • uE j from rfl, inner_smul_right, hdot]
    dsimp only [bE, off]
    field_simp [(hu_pos j).ne']
    ring
  let Pmax : ℝ := (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    fun i : Fin m ↦ ‖pE i‖) + 1
  let Bmax : ℝ := (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    fun j : Fin m ↦ |bE j|) + 1
  let Umax : ℝ := (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    fun j : Fin m ↦ ‖uE j‖) + 1
  have hPmax_pos : 0 < Pmax := by
    have : 0 ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦ ‖pE i‖) :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun i : Fin m ↦ ‖pE i‖) (Finset.mem_univ ⟨0, hm⟩))
    linarith
  have hBmax_pos : 0 < Bmax := by
    have : 0 ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |bE j|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun j : Fin m ↦ |bE j|) (Finset.mem_univ ⟨0, hm⟩))
    linarith
  have hUmax_pos : 0 < Umax := by
    have : 0 ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ ‖uE j‖) :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun j : Fin m ↦ ‖uE j‖) (Finset.mem_univ ⟨0, hm⟩))
    linarith
  let M : ℝ := (Pmax + Bmax) ^ 2 * Umax + Pmax + Bmax + 1
  have hM_pos : 0 < M := by positivity
  let R : Fin n₁ → EuclideanBall 5 := fun i ↦
    { center := pE i, radius := M / 2, radius_nonneg := by positivity }
  let B : Fin n₂ → EuclideanBall 5 := fun j ↦
    if hj : j.1 < m then
      let jj : Fin m := ⟨j.1, hj⟩
      { center := (bE jj - M) • aE jj, radius := M / 2, radius_nonneg := by positivity }
    else
      { center := WithLp.toLp 2 ![3 * M + Pmax, 0, 0, 0, 0], radius := M / 2,
        radius_nonneg := by positivity }
  have hRB_iff : ∀ (i : Fin n₁) (j : Fin n₂),
      ((R i).toSet ∩ (B j).toSet).Nonempty ↔
        ∃ hj : j.1 < m, la ⟨j.1, hj⟩ * px i + lb ⟨j.1, hj⟩ * py i = lc ⟨j.1, hj⟩ := by
    intro i j
    change (Metric.closedBall (R i).center (R i).radius ∩
      Metric.closedBall (B j).center (B j).radius).Nonempty ↔ _
    have hRrad : (R i).radius = M / 2 := rfl
    have hBrad : (B j).radius = M / 2 := by dsimp only [B]; split_ifs <;> rfl
    rw [hRrad, hBrad, closedBall_inter_nonempty_iff_dist_le (by positivity),
      show 2 * (M / 2) = M by ring, dist_eq_norm]
    by_cases hj : j.1 < m
    · let jj : Fin m := ⟨j.1, hj⟩
      have hBctr : (B j).center = (bE jj - M) • aE jj := by simp [B, hj, jj]
      rw [hBctr]
      change ‖pE i - (bE jj - M) • aE jj‖ ≤ M ↔
        ∃ _ : j.1 < m, la jj * px i + lb jj * py i = lc jj
      have hexp : ‖pE i - (bE jj - M) • aE jj‖ ^ 2 - M ^ 2 =
          ‖pE i - bE jj • aE jj‖ ^ 2 + 2 * M * (@inner ℝ _ _ (pE i) (aE jj) - bE jj) := by
        have hrew : pE i - (bE jj - M) • aE jj = (pE i - bE jj • aE jj) + M • aE jj := by module
        rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hM_pos.le, ha_norm jj, mul_one,
          inner_smul_right, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
          ha_norm jj]
        simp only [conj_trivial, one_pow, mul_one]
        ring
      have hp_le : ‖pE i‖ ≤ Pmax := by
        have := Finset.le_sup' (fun i' : Fin m ↦ ‖pE i'‖) (Finset.mem_univ i)
        dsimp only [Pmax]; linarith
      have hb_le : |bE jj| ≤ Bmax := by
        have := Finset.le_sup' (fun j' : Fin m ↦ |bE j'|) (Finset.mem_univ jj)
        dsimp only [Bmax]; linarith
      have hu_le : ‖uE jj‖ ≤ Umax := by
        have := Finset.le_sup' (fun j' : Fin m ↦ ‖uE j'‖) (Finset.mem_univ jj)
        dsimp only [Umax]; linarith
      have hpb_le : ‖pE i - bE jj • aE jj‖ ≤ Pmax + Bmax := by
        calc ‖pE i - bE jj • aE jj‖ ≤ ‖pE i‖ + ‖bE jj • aE jj‖ := norm_sub_le _ _
          _ = ‖pE i‖ + |bE jj| := by rw [norm_smul, Real.norm_eq_abs, ha_norm jj, mul_one]
          _ ≤ Pmax + Bmax := add_le_add hp_le hb_le
      constructor
      · intro hnorm_le
        refine ⟨hj, ?_⟩
        by_contra hne_inc
        have hgap : (1 : ℝ) ≤ ((la jj : ℝ) * (px i : ℝ) + (lb jj : ℝ) * (py i : ℝ) -
            (lc jj : ℝ)) ^ 2 := by
          have hint : (1 : ℤ) ≤ (la jj * px i + lb jj * py i - lc jj) ^ 2 := by
            have hz : la jj * px i + lb jj * py i - lc jj ≠ 0 := by omega
            rcases lt_or_gt_of_ne hz with hlt | hgt
            · nlinarith only [hlt]
            · nlinarith only [hgt]
          exact_mod_cast hint
        have hmargin : 1 / (2 * ‖uE jj‖) ≤ @inner ℝ _ _ (pE i) (aE jj) - bE jj := by
          rw [hinner]
          have : (1 / 2 : ℝ) ≤ ((la jj : ℝ) * (px i : ℝ) + (lb jj : ℝ) * (py i : ℝ) -
              (lc jj : ℝ)) ^ 2 - 1 / 2 := by linarith only [hgap]
          calc 1 / (2 * ‖uE jj‖) = (1 / 2) / ‖uE jj‖ := by ring
            _ ≤ _ := div_le_div_of_nonneg_right this (hu_pos jj).le
        have hpos : 0 < ‖pE i - (bE jj - M) • aE jj‖ ^ 2 - M ^ 2 := by
          rw [hexp]
          have h1 : 0 ≤ ‖pE i - bE jj • aE jj‖ ^ 2 := sq_nonneg _
          have h2 : 0 < 2 * M * (@inner ℝ _ _ (pE i) (aE jj) - bE jj) :=
            mul_pos (mul_pos two_pos hM_pos)
              (lt_of_lt_of_le (div_pos one_pos (mul_pos two_pos (hu_pos jj))) hmargin)
          linarith only [h1, h2]
        have hsq_le : ‖pE i - (bE jj - M) • aE jj‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        linarith only [hpos, hsq_le]
      · rintro ⟨_, hinc_ij⟩
        have h0 : (la jj : ℝ) * (px i : ℝ) + (lb jj : ℝ) * (py i : ℝ) - (lc jj : ℝ) = 0 := by
          have : (la jj : ℝ) * (px i : ℝ) + (lb jj : ℝ) * (py i : ℝ) = (lc jj : ℝ) := by
            exact_mod_cast hinc_ij
          linarith only [this]
        have hneg : @inner ℝ _ _ (pE i) (aE jj) - bE jj = -(1 / (2 * ‖uE jj‖)) := by
          rw [hinner, h0]; ring
        have hle0 : ‖pE i - (bE jj - M) • aE jj‖ ^ 2 - M ^ 2 ≤ 0 := by
          rw [hexp, hneg]
          have hterm : 2 * M * -(1 / (2 * ‖uE jj‖)) = -(M / ‖uE jj‖) := by
            field_simp [(hu_pos jj).ne']
          rw [hterm]
          have hpb2 : ‖pE i - bE jj • aE jj‖ ^ 2 ≤ (Pmax + Bmax) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hpb_le 2
          have hMU : (Pmax + Bmax) ^ 2 ≤ M / ‖uE jj‖ := by
            rw [le_div_iff₀ (hu_pos jj)]
            have h1 : (Pmax + Bmax) ^ 2 * ‖uE jj‖ ≤ (Pmax + Bmax) ^ 2 * Umax :=
              mul_le_mul_of_nonneg_left hu_le (sq_nonneg _)
            have hMdef : M = (Pmax + Bmax) ^ 2 * Umax + Pmax + Bmax + 1 := rfl
            linarith only [h1, hMdef, hPmax_pos, hBmax_pos]
          linarith only [hpb2, hMU]
        have hsq_le : ‖pE i - (bE jj - M) • aE jj‖ ^ 2 ≤ M ^ 2 := by linarith only [hle0]
        exact (sq_le_sq₀ (norm_nonneg _) hM_pos.le).mp hsq_le
    · constructor
      · intro hnorm_le
        exfalso
        have hBctr : (B j).center = WithLp.toLp 2 ![3 * M + Pmax, 0, 0, 0, 0] := by simp [B, hj]
        rw [hBctr] at hnorm_le
        have hBnorm : ‖WithLp.toLp 2 (![3 * M + Pmax, 0, 0, 0, 0] : Fin 5 → ℝ)‖ = 3 * M + Pmax := by
          rw [EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
            Matrix.head_cons, Fin.isValue, zero_pow two_ne_zero, add_zero,
            Real.norm_eq_abs, sq_abs]
          exact Real.sqrt_sq (by positivity)
        have hp_le : ‖pE i‖ ≤ Pmax := by
          have := Finset.le_sup' (fun i' : Fin m ↦ ‖pE i'‖) (Finset.mem_univ i)
          dsimp only [Pmax]; linarith
        have htri := norm_sub_norm_le (WithLp.toLp 2 (![3 * M + Pmax, 0, 0, 0, 0] : Fin 5 → ℝ))
          (pE i)
        rw [norm_sub_rev] at htri
        change ‖pE i - WithLp.toLp 2 ![3 * M + Pmax, 0, 0, 0, 0]‖ ≤ M at hnorm_le
        linarith
      · rintro ⟨h, _⟩; exact absurd h hj
  refine ⟨n₁, n₂, hn12, M / 2, R, B, by positivity, fun _ ↦ rfl,
    fun j ↦ by dsimp only [B]; split_ifs <;> rfl, ?_, ?_⟩
  · rw [bipartiteIntersectionGraph_eq_bipartiteGraph, isK22Free_bipartiteGraph_iff]
    intro i₁ i₂ j₁ j₂ hi hj h11 h12 h21 h22
    obtain ⟨hj1, e11⟩ := (hRB_iff i₁ j₁).mp h11
    obtain ⟨hj2, e12⟩ := (hRB_iff i₁ j₂).mp h12
    obtain ⟨_, e21⟩ := (hRB_iff i₂ j₁).mp h21
    obtain ⟨_, e22⟩ := (hRB_iff i₂ j₂).mp h22
    let jj₁ : Fin m := ⟨j₁.1, hj1⟩
    let jj₂ : Fin m := ⟨j₂.1, hj2⟩
    have hjj : jj₁ ≠ jj₂ := fun h ↦ hj (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    have h1nz : (la jj₁ : ℝ) ≠ 0 ∨ (lb jj₁ : ℝ) ≠ 0 :=
      (hne0 jj₁).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have h2nz : (la jj₂ : ℝ) ≠ 0 ∨ (lb jj₂ : ℝ) ≠ 0 :=
      (hne0 jj₂).elim (fun h ↦ Or.inl (Int.cast_ne_zero.mpr h))
        (fun h ↦ Or.inr (Int.cast_ne_zero.mpr h))
    have hLne : ({p : Fin 2 → ℝ | (la jj₁ : ℝ) * p 0 + (lb jj₁ : ℝ) * p 1 = (lc jj₁ : ℝ)}) ≠
        ({p : Fin 2 → ℝ | (la jj₂ : ℝ) * p 0 + (lb jj₂ : ℝ) * p 1 = (lc jj₂ : ℝ)}) :=
      fun h ↦ hjj (hL_inj jj₁ jj₂ h)
    have hpeq := line2D_inter_subsingleton h1nz h2nz hLne
      (p₁ := ![(px i₁ : ℝ), (py i₁ : ℝ)]) (p₂ := ![(px i₂ : ℝ), (py i₂ : ℝ)])
      (by simpa using (show (la jj₁ : ℝ) * (px i₁ : ℝ) + (lb jj₁ : ℝ) * (py i₁ : ℝ) = (lc jj₁ : ℝ)
        by exact_mod_cast e11))
      (by simpa using (show (la jj₂ : ℝ) * (px i₁ : ℝ) + (lb jj₂ : ℝ) * (py i₁ : ℝ) = (lc jj₂ : ℝ)
        by exact_mod_cast e12))
      (by simpa using (show (la jj₁ : ℝ) * (px i₂ : ℝ) + (lb jj₁ : ℝ) * (py i₂ : ℝ) = (lc jj₁ : ℝ)
        by exact_mod_cast e21))
      (by simpa using (show (la jj₂ : ℝ) * (px i₂ : ℝ) + (lb jj₂ : ℝ) * (py i₂ : ℝ) = (lc jj₂ : ℝ)
        by exact_mod_cast e22))
    have h0 : (px i₁ : ℝ) = (px i₂ : ℝ) := congrFun hpeq 0
    have h1 : (py i₁ : ℝ) = (py i₂ : ℝ) := congrFun hpeq 1
    exact hi (hp_inj i₁ i₂ (Int.cast_injective h0) (Int.cast_injective h1))
  · classical
    rw [bipartiteIntersectionGraph_eq_bipartiteGraph, bipartiteGraph_edgeSet_ncard]
    let incSet := (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).filter
      fun p ↦ la p.2 * px p.1 + lb p.2 * py p.1 = lc p.2)
    let emb : Fin m × Fin m → Fin n₁ × Fin n₂ := fun ⟨i, j⟩ ↦ (i, ⟨j.1, by omega⟩)
    have hemb_inj : Set.InjOn emb incSet := by
      rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at h
      exact Prod.ext h.1 (Fin.ext h.2)
    have hemb_mem : ∀ p ∈ incSet, emb p ∈
        (((Finset.univ : Finset (Fin n₁)) ×ˢ (Finset.univ : Finset (Fin n₂))).filter
          fun q ↦ ((R q.1).toSet ∩ (B q.2).toSet).Nonempty) := by
      rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, emb]
      exact (hRB_iff i ⟨j.1, by omega⟩).mpr ⟨j.2, (Finset.mem_filter.mp hij).2⟩
    have hcard_le := Finset.card_le_card_of_injOn emb hemb_mem hemb_inj
    have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by
      have : n ≤ 3 * m := by omega
      exact_mod_cast this
    calc (1 / 48 : ℝ) ^ ((4 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3)
        = ((1 / 48 : ℝ) * (n : ℝ)) ^ ((4 : ℝ) / 3) :=
          (Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)).symm
      _ ≤ ((1 / 16 : ℝ) * (m : ℝ)) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (1 / 16 : ℝ) ^ ((4 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3) :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)
      _ ≤ (incSet.card : ℝ) := hinc
      _ ≤ _ := by exact_mod_cast hcard_le

end Papers.arxiv_2504_05861
